// v5: Templated u64/u128 bitmask + min-ratio directed-cycle orbit breaking +
// cached-table parallel binary-lifting verifier for the Euclidean sphere
// view-obstruction problem (supports odd primes up to p = 251, M up to 2^28).
//
// Exact BnB upgrades over verify_vop_primes_v3.cpp:
//   1. Deficit storage D[a] = R + 1 - S[a] (i32) instead of S[a].
//   2. Universal mask domain shrinking (REM >= 2): if D[a] > (REM - 1) * mc2,
//      every remaining pick must have cost[a][c] >= D[a] - (REM - 1) * mc2.
//   3. Hard-row-first scanning inside REM == 2 inline resolution.
//   4. Min-ratio + directed-cycle chain-start orbit canonicalization:
//      Every non-constant tuple in {1..h}^n has minimum folded ratio
//      r = min_{x != y} fold(y / x mod p) with 2 <= r <= fold(r^{-1} mod p).
//      Scaling to (1, r) forbids all pairs with folded ratio < r; in the
//      directed L-cycle graph x -> fold(r * x) on Z_p^* / {+-1}, either some
//      edge starts after an absent predecessor (forbid fold(r^{-1}), L >= 3)
//      or an entire L-cycle appears (seed all L entries, L <= n).
//   5. Templated Mask = uint64_t (p <= 127, h <= 63) or __uint128_t
//      (131 <= p <= 251, 64 <= h <= 125).
//   6. Cached PreTab (u64 entries, built once per (p, l) instead of per orbit)
//      and orbit-level parallelism in 1d / 2plane / dplane lifting.
//
// Compile:
//   g++ -O3 -march=native -std=c++20 -pthread -Wall -Wextra
//       -o verify_vop_primes_v5 verify_vop_primes_v5.cpp

#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <map>
#include <memory>
#include <mutex>
#include <numeric>
#include <set>
#include <sstream>
#include <string>
#include <thread>
#include <type_traits>
#include <vector>

using i32 = int32_t;
using u32 = uint32_t;
using u64 = uint64_t;
using i64 = int64_t;
using u128 = __uint128_t;

static constexpr int MAX_N = 16;

static inline int ctz_m(u64 x) { return __builtin_ctzll(x); }
static inline int ctz_m(u128 x) {
  u64 lo = static_cast<u64>(x);
  return lo ? __builtin_ctzll(lo) : (64 + __builtin_ctzll(static_cast<u64>(x >> 64)));
}
static inline int popcnt_m(u64 x) { return __builtin_popcountll(x); }
static inline int popcnt_m(u128 x) {
  return __builtin_popcountll(static_cast<u64>(x)) +
         __builtin_popcountll(static_cast<u64>(x >> 64));
}

template <typename Mask>
static inline Mask bit_m(int k) {
  return static_cast<Mask>(1) << k;
}

template <typename Mask>
static inline Mask full_m(int h) {
  return (static_cast<Mask>(1) << h) - static_cast<Mask>(1);
}

template <typename Mask>
static inline Mask tail_m(int start_c) {
  return (~static_cast<Mask>(0)) << start_c;
}

static u64 floor_4TnM2_div_Td(u64 Tn, u64 Td, u64 M) {
  assert(Td > 0);
  u128 num = static_cast<u128>(4) * static_cast<u128>(Tn) *
             static_cast<u128>(M) * static_cast<u128>(M);
  u128 q = num / static_cast<u128>(Td);
  assert(q <= static_cast<u128>(std::numeric_limits<u64>::max() / 2));
  return static_cast<u64>(q);
}

static u64 mod_inv(u64 a, u64 m) {
  i64 t = 0, newt = 1;
  i64 r = static_cast<i64>(m), newr = static_cast<i64>(a % m);
  while (newr != 0) {
    i64 q = r / newr;
    i64 tmp_t = t - q * newt; t = newt; newt = tmp_t;
    i64 tmp_r = r - q * newr; r = newr; newr = tmp_r;
  }
  assert(r == 1);
  if (t < 0) t += static_cast<i64>(m);
  return static_cast<u64>(t);
}

static bool is_power_of_two(u64 x) {
  return x >= 2 && (x & (x - 1)) == 0;
}

static bool is_odd_prime(int p) {
  if (p < 3 || (p % 2) == 0) return false;
  for (int d = 3; d * d <= p; d += 2) {
    if (p % d == 0) return false;
  }
  return true;
}

using Vec = std::vector<u64>;

static Vec folded_orbit_rep(const Vec& tup, int p) {
  int h = (p - 1) / 2;
  int n = static_cast<int>(tup.size());
  Vec best, img(n);
  for (int a = 1; a <= h; ++a) {
    for (int i = 0; i < n; ++i) {
      u64 r = (static_cast<u64>(a) * (tup[i] % p)) % p;
      img[i] = std::min(r, static_cast<u64>(p) - r);
    }
    std::sort(img.begin(), img.end());
    if (best.empty() || img < best) best = img;
  }
  return best;
}

template <typename Mask, int MAX_H_T>
struct FastBnB {
  int p, n, h;
  u32 R, max_c2;
  i32 cost_col[MAX_H_T][MAX_H_T];
  Mask top_mask[MAX_H_T][MAX_H_T + 1];
  uint8_t order[MAX_H_T][MAX_H_T];
  std::vector<uint8_t> need_to_q;
  std::vector<std::array<Mask, MAX_H_T>> forbid_ratio;

  FastBnB(int p_, int n_, u64 R_)
      : p(p_), n(n_), h((p_ - 1) / 2), R(static_cast<u32>(R_)),
        max_c2(static_cast<u32>((p_ - 2) * (p_ - 2))) {
    assert(is_odd_prime(p));
    assert(n >= 3 && n <= MAX_N);
    assert(h <= MAX_H_T);
    assert(h < static_cast<int>(sizeof(Mask) * 8));
    assert(R_ < (1ULL << 29));
    assert(static_cast<u64>(n) * static_cast<u64>(p) * static_cast<u64>(p) < (1ULL << 29));

    std::vector<std::vector<u32>> cost_row(h, std::vector<u32>(h));
    for (int a = 0; a < h; ++a) {
      u32 aa = static_cast<u32>(a + 1);
      for (int c = 0; c < h; ++c) {
        u32 r = (aa * static_cast<u32>(c + 1)) % static_cast<u32>(p);
        if (static_cast<u32>(p) - r < r) r = static_cast<u32>(p) - r;
        u32 d = static_cast<u32>(p) - 2 * r;
        u32 v = d * d;
        cost_row[a][c] = v;
        cost_col[c][a] = static_cast<i32>(v);
        order[a][c] = static_cast<uint8_t>(c);
      }
      std::sort(order[a], order[a] + h, [&](uint8_t i, uint8_t j) {
        return cost_row[a][i] > cost_row[a][j];
      });
      top_mask[a][0] = static_cast<Mask>(0);
      for (int q = 1; q <= h; ++q) {
        u32 expected_d = static_cast<u32>(p - 2 * q);
        assert(cost_row[a][order[a][q - 1]] == expected_d * expected_d);
        top_mask[a][q] = top_mask[a][q - 1] | bit_m<Mask>(order[a][q - 1]);
      }
    }

    need_to_q.resize(max_c2 + 1, 0);
    for (u32 need = 1; need <= max_c2; ++need) {
      int q = 0;
      while (q < h) {
        u32 d = static_cast<u32>(p - 2 * (q + 1));
        if (d * d >= need) ++q;
        else break;
      }
      assert(q > 0 && static_cast<u32>((p - 2 * q) * (p - 2 * q)) >= need);
      assert(q == h || static_cast<u32>((p - 2 * (q + 1)) * (p - 2 * (q + 1))) < need);
      need_to_q[need] = static_cast<uint8_t>(q);
    }

    forbid_ratio.resize(h + 1);
    std::vector<u64> inv(h + 1, 0);
    for (int x = 1; x <= h; ++x) inv[x] = mod_inv(static_cast<u64>(x), static_cast<u64>(p));
    for (int r = 0; r <= h; ++r) forbid_ratio[r].fill(static_cast<Mask>(0));
    for (int c = 0; c < h; ++c) {
      u64 cv = static_cast<u64>(c + 1);
      for (int x = 0; x < h; ++x) {
        if (x == c) continue;
        u64 xv = static_cast<u64>(x + 1);
        u64 q1 = (xv * inv[cv]) % p; q1 = std::min(q1, static_cast<u64>(p) - q1);
        u64 q2 = (cv * inv[xv]) % p; q2 = std::min(q2, static_cast<u64>(p) - q2);
        u64 mn = std::min(q1, q2);
        assert(mn >= 2 && mn <= static_cast<u64>(h));
        for (int r = static_cast<int>(mn) + 1; r <= h; ++r) {
          forbid_ratio[r][c] |= bit_m<Mask>(x);
        }
      }
    }
  }

  struct LocalState {
    i32 D[MAX_H_T];
    u64 cur[MAX_N];
    std::set<Vec> orbits;
    u64 raw_cnt = 0;
    u64 nodes = 0;
    const Mask* forbid = nullptr;
  };

  void record_cur(LocalState& st) const {
    ++st.raw_cnt;
    Vec v(st.cur, st.cur + n);
    st.orbits.insert(folded_orbit_rep(v, p));
  }

  void emit_rest(LocalState& st, int depth, int start_c, Mask mask) const {
    if (depth == n) {
      for (int a = 0; a < h; ++a) assert(st.D[a] <= 0);
      record_cur(st);
      return;
    }
    Mask m = mask & tail_m<Mask>(start_c);
    while (m) {
      int c = ctz_m(m);
      m &= m - static_cast<Mask>(1);
      st.cur[depth] = static_cast<u64>(c + 1);
      const i32* cc = cost_col[c];
      for (int a = 0; a < h; ++a) st.D[a] -= cc[a];
      Mask cm = st.forbid ? (mask & ~st.forbid[c]) : mask;
      emit_rest(st, depth + 1, c, cm);
      for (int a = 0; a < h; ++a) st.D[a] += cc[a];
    }
  }

  template <int REM>
  void rec_t(LocalState& __restrict__ st, int depth, Mask mask, Mask unsat) const {
    ++st.nodes;
    if (__builtin_expect(unsat == static_cast<Mask>(0), 0)) {
      emit_rest(st, depth, 0, mask);
      return;
    }
    if (!mask) return;
    const uint8_t* __restrict__ n2q = need_to_q.data();
    const u32 mc2 = max_c2;

    if constexpr (REM == 1) {
      Mask ok = mask;
      Mask u = unsat;
      while (u) {
        int a = ctz_m(u);
        u &= u - static_cast<Mask>(1);
        u32 def_a = static_cast<u32>(st.D[a]);
        if (def_a > mc2) return;
        ok &= top_mask[a][n2q[def_a]];
        if (!ok) return;
      }
      while (ok) {
        int c = ctz_m(ok);
        ok &= ok - static_cast<Mask>(1);
        st.cur[depth] = static_cast<u64>(c + 1);
        record_cur(st);
      }
      return;
    } else if constexpr (REM == 2) {
      const u32 lim2 = 2U * mc2;
      int best_a = -1;
      int best_cnt = h + 1;
      Mask best_valid = static_cast<Mask>(0);
      Mask hard = static_cast<Mask>(0);
      const u32 hard_thr = mc2 >> 1;
      Mask u = unsat;
      bool shrunk = false;
      while (u) {
        int a = ctz_m(u);
        u &= u - static_cast<Mask>(1);
        u32 def_a = static_cast<u32>(st.D[a]);
        if (def_a > lim2) return;
        u32 need = (def_a + 1U) >> 1;
        Mask valid = mask & top_mask[a][n2q[need]];
        if (!valid) return;
        if (def_a > mc2) {
          Mask nm = mask & top_mask[a][n2q[def_a - mc2]];
          if (nm != mask) {
            mask = nm;
            if (!mask) return;
            shrunk = true;
            valid &= mask;
            if (!valid) return;
          }
        }
        if (def_a > hard_thr) hard |= bit_m<Mask>(a);
        int cnt = popcnt_m(valid);
        if (cnt < best_cnt) {
          best_cnt = cnt;
          best_a = a;
          best_valid = valid;
        }
      }
      if (shrunk) {
        best_valid &= mask;
        if (!best_valid) return;
        best_cnt = popcnt_m(best_valid);
      }
      Mask cur_mask = mask;
      const Mask rest_u = unsat ^ hard;
      auto finish_c = [&](int c) {
        const i32* __restrict__ cc = cost_col[c];
        Mask ok = st.forbid ? (cur_mask & ~st.forbid[c]) : cur_mask;
        if (!ok) return;
        Mask uu = hard;
        while (uu) {
          int a = ctz_m(uu);
          uu &= uu - static_cast<Mask>(1);
          i32 d = st.D[a] - cc[a];
          if (d > 0) {
            if (static_cast<u32>(d) > mc2) return;
            ok &= top_mask[a][n2q[d]];
            if (!ok) return;
          }
        }
        uu = rest_u;
        while (uu) {
          int a = ctz_m(uu);
          uu &= uu - static_cast<Mask>(1);
          i32 d = st.D[a] - cc[a];
          if (d > 0) {
            if (static_cast<u32>(d) > mc2) return;
            ok &= top_mask[a][n2q[d]];
            if (!ok) return;
          }
        }
        st.cur[depth] = static_cast<u64>(c + 1);
        while (ok) {
          int c2_pick = ctz_m(ok);
          ok &= ok - static_cast<Mask>(1);
          st.cur[depth + 1] = static_cast<u64>(c2_pick + 1);
          record_cur(st);
        }
      };
      if (best_cnt == 1) {
        finish_c(ctz_m(best_valid));
        return;
      }
      const uint8_t* ord_a = order[best_a];
      int left = best_cnt;
      for (int k = 0; left > 0; ++k) {
        int c = ord_a[k];
        if (!((best_valid >> c) & static_cast<Mask>(1))) continue;
        --left;
        finish_c(c);
        cur_mask &= ~bit_m<Mask>(c);
      }
      return;
    } else {
      const u32 lim = static_cast<u32>(REM) * mc2;
      const u32 lim_prev = static_cast<u32>(REM - 1) * mc2;
      int best_a = -1;
      int best_cnt = h + 1;
      Mask best_valid = static_cast<Mask>(0);
      Mask u = unsat;
      bool shrunk = false;
      while (u) {
        int a = ctz_m(u);
        u &= u - static_cast<Mask>(1);
        u32 def_a = static_cast<u32>(st.D[a]);
        if (def_a > lim) return;
        u32 need = (def_a + static_cast<u32>(REM - 1)) / static_cast<u32>(REM);
        Mask valid = mask & top_mask[a][n2q[need]];
        if (!valid) return;
        if (def_a > lim_prev) {
          Mask nm = mask & top_mask[a][n2q[def_a - lim_prev]];
          if (nm != mask) {
            mask = nm;
            if (!mask) return;
            shrunk = true;
            valid &= mask;
            if (!valid) return;
          }
        }
        int cnt = popcnt_m(valid);
        if (cnt < best_cnt) {
          best_cnt = cnt;
          best_a = a;
          best_valid = valid;
          if (cnt == 1) break;
        }
      }
      if (shrunk) {
        best_valid &= mask;
        if (!best_valid) return;
        best_cnt = popcnt_m(best_valid);
      }
      auto descend = [&](int c, Mask child_mask) {
        if (st.forbid) child_mask &= ~st.forbid[c];
        st.cur[depth] = static_cast<u64>(c + 1);
        const i32* __restrict__ cc = cost_col[c];
        Mask next_unsat = static_cast<Mask>(0);
        Mask uu = unsat;
        while (uu) {
          int a = ctz_m(uu);
          uu &= uu - static_cast<Mask>(1);
          i32 nd = st.D[a] - cc[a];
          st.D[a] = nd;
          if (nd > 0) next_unsat |= bit_m<Mask>(a);
        }
        if (__builtin_expect(next_unsat == static_cast<Mask>(0), 0)) {
          Mask sat = full_m<Mask>(h) & ~unsat;
          while (sat) { int a = ctz_m(sat); sat &= sat - static_cast<Mask>(1); st.D[a] -= cc[a]; }
          emit_rest(st, depth + 1, 0, child_mask);
          sat = full_m<Mask>(h) & ~unsat;
          while (sat) { int a = ctz_m(sat); sat &= sat - static_cast<Mask>(1); st.D[a] += cc[a]; }
        } else {
          rec_t<REM - 1>(st, depth + 1, child_mask, next_unsat);
        }
        uu = unsat;
        while (uu) {
          int a = ctz_m(uu);
          uu &= uu - static_cast<Mask>(1);
          st.D[a] += cc[a];
        }
      };
      if (best_cnt == 1) {
        descend(ctz_m(best_valid), mask);
        return;
      }
      Mask cur_mask = mask;
      const uint8_t* ord_a = order[best_a];
      int left = best_cnt;
      for (int k = 0; left > 0; ++k) {
        int c = ord_a[k];
        if (!((best_valid >> c) & static_cast<Mask>(1))) continue;
        --left;
        descend(c, cur_mask);
        cur_mask &= ~bit_m<Mask>(c);
      }
    }
  }

  void dispatch(LocalState& st, int depth, Mask mask, Mask unsat) const {
    int rem = n - depth;
    switch (rem) {
      case 1:  rec_t<1>(st, depth, mask, unsat); break;
      case 2:  rec_t<2>(st, depth, mask, unsat); break;
      case 3:  rec_t<3>(st, depth, mask, unsat); break;
      case 4:  rec_t<4>(st, depth, mask, unsat); break;
      case 5:  rec_t<5>(st, depth, mask, unsat); break;
      case 6:  rec_t<6>(st, depth, mask, unsat); break;
      case 7:  rec_t<7>(st, depth, mask, unsat); break;
      case 8:  rec_t<8>(st, depth, mask, unsat); break;
      case 9:  rec_t<9>(st, depth, mask, unsat); break;
      case 10: rec_t<10>(st, depth, mask, unsat); break;
      case 11: rec_t<11>(st, depth, mask, unsat); break;
      case 12: rec_t<12>(st, depth, mask, unsat); break;
      case 13: rec_t<13>(st, depth, mask, unsat); break;
      case 14: rec_t<14>(st, depth, mask, unsat); break;
      case 15: rec_t<15>(st, depth, mask, unsat); break;
      default: assert(false && "unsupported rem");
    }
  }

  struct Task {
    i32 D[MAX_H_T];
    u64 cur[MAX_N];
    int depth;
    Mask mask;
    Mask unsat;
    int min_r = 0;
  };

  void collect_tasks(LocalState& st, int depth, Mask mask, Mask unsat, int split_depth,
                     int min_r, std::vector<Task>& tasks) const {
    if (unsat == static_cast<Mask>(0) || depth >= split_depth || n - depth <= 2) {
      Task tk;
      std::copy(st.D, st.D + h, tk.D);
      std::copy(st.cur, st.cur + depth, tk.cur);
      tk.depth = depth; tk.mask = mask; tk.unsat = unsat; tk.min_r = min_r;
      tasks.push_back(tk);
      return;
    }
    if (!mask) return;
    ++st.nodes;
    int rem = n - depth;
    u32 lim = static_cast<u32>(rem) * max_c2;
    int best_a = -1, best_cnt = h + 1;
    Mask best_valid = static_cast<Mask>(0);
    Mask u = unsat;
    while (u) {
      int a = ctz_m(u);
      u &= u - static_cast<Mask>(1);
      u32 def_a = static_cast<u32>(st.D[a]);
      if (def_a > lim) return;
      u32 need = (def_a + static_cast<u32>(rem - 1)) / static_cast<u32>(rem);
      Mask valid = mask & top_mask[a][need_to_q[need]];
      if (!valid) return;
      int cnt = popcnt_m(valid);
      if (cnt < best_cnt) {
        best_cnt = cnt; best_a = a; best_valid = valid;
        if (cnt == 1) break;
      }
    }
    Mask cur_mask = mask;
    const uint8_t* ord_a = order[best_a];
    int left = best_cnt;
    for (int k = 0; left > 0; ++k) {
      int c = ord_a[k];
      if (!((best_valid >> c) & static_cast<Mask>(1))) continue;
      --left;
      st.cur[depth] = static_cast<u64>(c + 1);
      const i32* cc = cost_col[c];
      Mask next_unsat = static_cast<Mask>(0);
      for (int a = 0; a < h; ++a) {
        st.D[a] -= cc[a];
        if (st.D[a] > 0) next_unsat |= bit_m<Mask>(a);
      }
      Mask cm = (min_r >= 3) ? (cur_mask & ~forbid_ratio[min_r][c]) : cur_mask;
      collect_tasks(st, depth + 1, cm, next_unsat, split_depth, min_r, tasks);
      for (int a = 0; a < h; ++a) st.D[a] += cc[a];
      cur_mask &= ~bit_m<Mask>(c);
    }
  }

  std::vector<Vec> run_parallel(unsigned nthreads, u64& out_raw, u64& out_nodes) const {
    LocalState root;
    const Mask fm = full_m<Mask>(h);
    const i32 Rp1 = static_cast<i32>(R + 1);
    // Check constant tuple (1, 1, ..., 1) explicitly.
    {
      bool ok = true;
      for (int a = 0; a < h; ++a) {
        if (static_cast<u64>(n) * static_cast<u64>(cost_col[0][a]) <= R) { ok = false; break; }
      }
      if (ok) {
        for (int i = 0; i < n; ++i) root.cur[i] = 1;
        record_cur(root);
      }
    }
    std::vector<Task> tasks;
    int split_depth = (p >= 97) ? 5 : ((p >= 73) ? 4 : 3);
    auto submit_branch = [&](int depth, Mask m, Mask unsat, int r) {
      if (depth == n) {
        if (unsat == static_cast<Mask>(0)) record_cur(root);
        return;
      }
      if (nthreads <= 1 || p < 47) {
        root.forbid = (r >= 3) ? forbid_ratio[r].data() : nullptr;
        dispatch(root, depth, m, unsat);
      } else {
        collect_tasks(root, depth, m, unsat, std::max(split_depth, depth), r, tasks);
      }
    };
    for (int r = 2; r <= h; ++r) {
      u64 inv_raw = mod_inv(static_cast<u64>(r), static_cast<u64>(p));
      int inv_r = static_cast<int>(std::min(inv_raw, static_cast<u64>(p) - inv_raw));
      if (inv_r < r) continue;
      std::vector<int> cyc;
      int cur_v = 1;
      do {
        cyc.push_back(cur_v);
        u64 nxt = (static_cast<u64>(cur_v) * static_cast<u64>(r)) % static_cast<u64>(p);
        cur_v = static_cast<int>(std::min(nxt, static_cast<u64>(p) - nxt));
      } while (cur_v != 1);
      int L = static_cast<int>(cyc.size());
      assert(L >= 2 && cyc[1] == r && cyc[L - 1] == inv_r);
      if (L >= 3) {
        Mask m = fm & ~forbid_ratio[r][0] & ~forbid_ratio[r][r - 1] & ~bit_m<Mask>(inv_r - 1);
        root.cur[0] = 1;
        root.cur[1] = static_cast<u64>(r);
        Mask unsat = static_cast<Mask>(0);
        for (int a = 0; a < h; ++a) {
          root.D[a] = Rp1 - cost_col[0][a] - cost_col[r - 1][a];
          if (root.D[a] > 0) unsat |= bit_m<Mask>(a);
        }
        submit_branch(2, m, unsat, r);
      }
      if (L <= n) {
        Mask m = fm;
        Mask cyc_bits = static_cast<Mask>(0);
        bool compat = true;
        for (int i = 0; i < L; ++i) {
          int ci = cyc[i] - 1;
          if ((cyc_bits & forbid_ratio[r][ci]) != static_cast<Mask>(0)) { compat = false; break; }
          cyc_bits |= bit_m<Mask>(ci);
          m &= ~forbid_ratio[r][ci];
        }
        if (compat) {
          for (int a = 0; a < h; ++a) root.D[a] = Rp1;
          for (int i = 0; i < L; ++i) {
            int ci = cyc[i] - 1;
            root.cur[i] = static_cast<u64>(cyc[i]);
            for (int a = 0; a < h; ++a) root.D[a] -= cost_col[ci][a];
          }
          Mask unsat = static_cast<Mask>(0);
          for (int a = 0; a < h; ++a) if (root.D[a] > 0) unsat |= bit_m<Mask>(a);
          submit_branch(L, m, unsat, r);
        }
      }
    }
    if (nthreads <= 1 || p < 47 || tasks.empty()) {
      out_raw = root.raw_cnt; out_nodes = root.nodes;
      return std::vector<Vec>(root.orbits.begin(), root.orbits.end());
    }
    unsigned use_t = std::min<unsigned>(nthreads, static_cast<unsigned>(tasks.size()));
    std::vector<LocalState> locals(use_t);
    std::atomic<size_t> next_i{0};
    std::vector<std::thread> threads;
    threads.reserve(use_t);
    for (unsigned t = 0; t < use_t; ++t) {
      threads.emplace_back([&, t]() {
        LocalState& ls = locals[t];
        while (true) {
          size_t idx = next_i.fetch_add(1, std::memory_order_relaxed);
          if (idx >= tasks.size()) break;
          const Task& tk = tasks[idx];
          std::copy(tk.D, tk.D + h, ls.D);
          std::copy(tk.cur, tk.cur + tk.depth, ls.cur);
          ls.forbid = (tk.min_r >= 3) ? forbid_ratio[tk.min_r].data() : nullptr;
          dispatch(ls, tk.depth, tk.mask, tk.unsat);
        }
      });
    }
    for (auto& th : threads) th.join();
    std::set<Vec> merged = std::move(root.orbits);
    u64 tot_raw = root.raw_cnt, tot_nodes = root.nodes;
    for (auto& ls : locals) {
      tot_raw += ls.raw_cnt; tot_nodes += ls.nodes;
      merged.insert(ls.orbits.begin(), ls.orbits.end());
    }
    out_raw = tot_raw; out_nodes = tot_nodes;
    return std::vector<Vec>(merged.begin(), merged.end());
  }
};

static std::vector<Vec> run_bnb_dispatch(int p, int n, u64 R, unsigned nthreads,
                                         u64& out_raw, u64& out_nodes) {
  int h = (p - 1) / 2;
  if (h <= 63) {
    auto bnb = std::make_unique<FastBnB<u64, 63>>(p, n, R);
    return bnb->run_parallel(nthreads, out_raw, out_nodes);
  } else {
    assert(h <= 125);
    auto bnb = std::make_unique<FastBnB<u128, 125>>(p, n, R);
    return bnb->run_parallel(nthreads, out_raw, out_nodes);
  }
}

struct LiftLevel {
  int n;
  u64 p, l, lp, M, rhs, g_min, g_mask, n_a, pre_rows;
  bool apply_gmin;
  std::vector<u64> pre_tab;  // u64 so M > 65,535 never overflows d*d

  LiftLevel(int n_, u64 p_, u64 l_, u64 Tn, u64 Td, u64 g_min_)
      : n(n_), p(p_), l(l_), lp(l_ * p_), M(2 * l_ * p_),
        rhs(floor_4TnM2_div_Td(Tn, Td, 2 * l_ * p_)),
        g_min(g_min_), g_mask(g_min_ - 1), n_a((l_ * p_ + 1) / 2),
        pre_rows(std::min<u64>((l_ * p_ + 1) / 2, 128ULL)),
        apply_gmin(((2 * l_) >= g_min_) && (((2 * l_) % g_min_) == 0)) {
    assert(is_power_of_two(g_min));
    assert(M <= (1ULL << 26));
    assert(static_cast<u128>(n) * M * M < (static_cast<u128>(1) << 62));
    pre_tab.resize(pre_rows * M);
    for (u64 i = 0; i < pre_rows; ++i) {
      u64 aa = 2 * i + 1;
      u64* row = &pre_tab[i * M];
      for (u64 r = 0; r < M; ++r) {
        u64 x = (aa * r) % M;
        i64 d = static_cast<i64>(2 * x) - static_cast<i64>(M);
        row[r] = static_cast<u64>(d * d);
      }
    }
  }
};

static std::vector<u64> lift_step_cached(
    const LiftLevel& lv, const std::vector<u64>& fib_flat,
    size_t max_surv, unsigned nthreads, bool& capped) {
  capped = false;
  const int n = lv.n;
  const u64 lp = lv.lp, M = lv.M, rhs = lv.rhs, g_mask = lv.g_mask;
  const u64 n_a = lv.n_a, pre_rows = lv.pre_rows;
  const bool apply_gmin = lv.apply_gmin;
  const u64* __restrict__ ptab = lv.pre_tab.data();
  const size_t nf = fib_flat.size() / n;
  const u64 nmask = 1ULL << n;
  unsigned use_t = (nf >= 8 && nthreads > 1)
                       ? std::min<unsigned>(nthreads, static_cast<unsigned>(nf))
                       : 1U;
  std::vector<std::vector<u64>> local_outs(use_t);
  std::atomic<size_t> next_fi{0};
  std::atomic<size_t> total_surv{0};
  std::atomic<bool> cap_flag{false};

  auto worker = [&](unsigned tid) {
    auto& lout = local_outs[tid];
    u64 w[MAX_N];
    while (!cap_flag.load(std::memory_order_relaxed)) {
      size_t fi = next_fi.fetch_add(1, std::memory_order_relaxed);
      if (fi >= nf) break;
      const u64* base_w = &fib_flat[fi * n];
      for (u64 m = 0; m < nmask; ++m) {
        int even_cnt = 0, g_cnt = 0;
        for (int j = 0; j < n; ++j) {
          u64 val = base_w[j] + (((m >> j) & 1ULL) ? lp : 0ULL);
          w[j] = val;
          if ((val & 1ULL) == 0ULL) {
            ++even_cnt;
            if (apply_gmin && ((val & g_mask) == 0ULL)) ++g_cnt;
          }
        }
        if (even_cnt == n) continue;
        if (apply_gmin && g_cnt >= n - 1) continue;
        bool killed = false;
        for (u64 i = 0; i < pre_rows; ++i) {
          const u64* __restrict__ row = &ptab[i * M];
          u64 s = 0;
          for (int j = 0; j < n; ++j) s += row[w[j]];
          if (s <= rhs) { killed = true; break; }
        }
        if (!killed && pre_rows < n_a) {
          for (u64 i = pre_rows; i < n_a; ++i) {
            u64 aa = 2 * i + 1;
            u64 s = 0;
            for (int j = 0; j < n; ++j) {
              u64 x = (aa * w[j]) % M;
              i64 d = static_cast<i64>(2 * x) - static_cast<i64>(M);
              s += static_cast<u64>(d * d);
            }
            if (s <= rhs) { killed = true; break; }
          }
        }
        if (!killed) {
          if (use_t == 1) {
            if (lout.size() / n >= max_surv) {
              cap_flag.store(true, std::memory_order_relaxed);
              return;
            }
          } else if (total_surv.fetch_add(1, std::memory_order_relaxed) >= max_surv) {
            cap_flag.store(true, std::memory_order_relaxed);
            return;
          }
          for (int j = 0; j < n; ++j) lout.push_back(w[j]);
        }
      }
    }
  };
  if (use_t == 1) {
    worker(0);
    capped = cap_flag.load();
    return std::move(local_outs[0]);
  }
  std::vector<std::thread> threads;
  threads.reserve(use_t);
  for (unsigned t = 0; t < use_t; ++t) threads.emplace_back(worker, t);
  for (auto& th : threads) th.join();
  capped = cap_flag.load();
  std::vector<u64> out;
  size_t tot = 0;
  for (const auto& lo : local_outs) tot += lo.size();
  out.reserve(tot);
  for (const auto& lo : local_outs) out.insert(out.end(), lo.begin(), lo.end());
  return out;
}

static bool in_v0_line(const u64* w, int n, const Vec& v0, u64 M) {
  u64 v0_ref = 0;
  for (u64 x : v0) if (std::gcd(x, M) == 1) { v0_ref = x % M; break; }
  if (v0_ref == 0) return false;
  Vec target(n);
  for (int i = 0; i < n; ++i) { u64 r = v0[i] % M; target[i] = std::min(r, M - r); }
  std::sort(target.begin(), target.end());
  std::set<u64> tried;
  Vec img(n);
  for (int j = 0; j < n; ++j) {
    if (std::gcd(w[j], M) != 1) continue;
    u64 u = (static_cast<u128>(v0_ref) * mod_inv(w[j], M)) % M;
    if (!tried.insert(u).second) continue;
    for (int i = 0; i < n; ++i) { u64 r = (static_cast<u128>(u) * w[i]) % M; img[i] = std::min(r, M - r); }
    std::sort(img.begin(), img.end());
    if (img == target) return true;
  }
  return false;
}

static Vec canonical_mod_l(const u64* w, int n, u64 l) {
  Vec rem;
  for (int j = 0; j < n; ++j) {
    u64 r = w[j] % l;
    if (r != 0) rem.push_back(r);
  }
  Vec best;
  for (u64 r : rem) {
    if ((r & 1ULL) == 0ULL) continue;
    u64 u = mod_inv(r, l);
    Vec img; img.reserve(rem.size());
    for (u64 x : rem) {
      u64 y = (u * x) % l;
      img.push_back(std::min(y, l - y));
    }
    std::sort(img.begin(), img.end());
    if (best.empty() || img < best) best = img;
  }
  return best;
}

static Vec parse_csv(const std::string& s) {
  Vec res; std::stringstream ss(s); std::string item;
  while (std::getline(ss, item, ',')) if (!item.empty()) res.push_back(std::stoull(item));
  return res;
}

static std::vector<Vec> parse_pat_list(const std::string& s) {
  std::vector<Vec> res;
  std::stringstream ss(s);
  std::string item;
  while (std::getline(ss, item, ';')) {
    if (item.empty()) continue;
    Vec v = parse_csv(item);
    std::sort(v.begin(), v.end());
    res.push_back(v);
  }
  return res;
}

int main(int argc, char** argv) {
  if (argc < 2) return 1;
  std::string mode = argv[1];
  unsigned nthreads = std::min<unsigned>(8, std::max<unsigned>(1, std::thread::hardware_concurrency()));

  if (mode == "1d" || mode == "1d_diag" || mode == "1d_filter") {
    bool diag = (mode == "1d_diag");
    bool filt = (mode == "1d_filter");
    int argi = 2;
    int n = std::stoi(argv[argi++]);
    u64 Tn = std::stoull(argv[argi++]);
    u64 Td = std::stoull(argv[argi++]);
    u64 g_min = std::stoull(argv[argi++]);
    u64 cs_thr_sq = std::stoull(argv[argi++]);
    Vec v0 = parse_csv(argv[argi++]);
    assert(static_cast<int>(v0.size()) == n);
    u64 filt_l = 0;
    std::vector<Vec> filt_pats;
    if (filt) {
      filt_l = std::stoull(argv[argi++]);
      assert(is_power_of_two(filt_l));
      filt_pats = parse_pat_list(argv[argi++]);
    }
    std::vector<int> primes;
    for (int i = argi; i < argc; ++i) primes.push_back(std::stoi(argv[i]));

    auto t_all0 = std::chrono::steady_clock::now();
    bool all_ok = true;
    for (int p : primes) {
      u64 R = floor_4TnM2_div_Td(Tn, Td, p);
      auto t0 = std::chrono::steady_clock::now();
      u64 raw_cnt = 0, nodes = 0;
      auto orbs = run_bnb_dispatch(p, n, R, nthreads, raw_cnt, nodes);
      auto t1 = std::chrono::steady_clock::now();

      u64 need_l = 1;
      while (static_cast<u128>(need_l * p) * (need_l * p) <= static_cast<u128>(cs_thr_sq)) need_l *= 2;
      std::map<u64, std::unique_ptr<LiftLevel>> cache;
      auto get_lv = [&](u64 l) -> const LiftLevel& {
        auto it = cache.find(l);
        if (it == cache.end()) {
          it = cache.emplace(l, std::make_unique<LiftLevel>(n, p, l, Tn, Td, g_min)).first;
        }
        return *it->second;
      };

      u64 v0_cnt = 0, other_cnt = 0;
      bool capped = false;
      std::map<Vec, u64> other_pats, filt_counts;
      for (const auto& orb : orbs) {
        std::vector<u64> fib(orb.begin(), orb.end());
        u64 l = 1;
        while (l < need_l && !fib.empty()) {
          bool is_cap = false;
          fib = lift_step_cached(get_lv(l), fib, 100000, nthreads, is_cap);
          l *= 2;
          if (is_cap) { capped = true; break; }
          if (filt && l == filt_l && !fib.empty()) {
            size_t nf = fib.size() / n;
            std::vector<u64> kept;
            kept.reserve(fib.size());
            for (size_t fi = 0; fi < nf; ++fi) {
              const u64* w = &fib[fi * n];
              Vec pat = canonical_mod_l(w, n, l);
              bool drop = false;
              for (const auto& fp : filt_pats) {
                if (pat == fp) { ++filt_counts[pat]; drop = true; break; }
              }
              if (!drop) kept.insert(kept.end(), w, w + n);
            }
            fib = std::move(kept);
          }
        }
        if (capped) break;
        size_t nf = fib.size() / n;
        u64 M = l * p;
        for (size_t fi = 0; fi < nf; ++fi) {
          if (in_v0_line(&fib[fi * n], n, v0, M)) ++v0_cnt;
          else {
            ++other_cnt;
            if (diag || filt) ++other_pats[canonical_mod_l(&fib[fi * n], n, l)];
          }
        }
      }
      auto t2 = std::chrono::steady_clock::now();
      bool ok = (!capped && other_cnt == 0);
      if (!ok) all_ok = false;
      u64 final_l = orbs.empty() ? 1ULL : need_l;
      std::cout << "1D p=" << p << " orbs=" << orbs.size() << " raw=" << raw_cnt
                << " nodes=" << nodes << " l=" << final_l << " lp=" << (final_l * p)
                << " v0=" << v0_cnt << " other=" << other_cnt
                << " bnb=" << std::chrono::duration<double>(t1 - t0).count()
                << "s lift=" << std::chrono::duration<double>(t2 - t1).count() << "s "
                << (capped ? "CAPPED" : (ok ? "PROVED" : "FAIL"));
      if (filt && !filt_counts.empty()) {
        std::cout << " filtered@" << filt_l << "={";
        bool first = true;
        for (const auto& [pat, cnt] : filt_counts) {
          if (!first) std::cout << ", ";
          first = false;
          std::cout << "(";
          for (size_t i = 0; i < pat.size(); ++i) std::cout << (i ? "," : "") << pat[i];
          std::cout << "):" << cnt;
        }
        std::cout << "}";
      }
      if ((diag || filt) && !other_pats.empty()) {
        std::cout << " pats={";
        bool first = true;
        for (const auto& [pat, cnt] : other_pats) {
          if (!first) std::cout << ", ";
          first = false;
          std::cout << "(";
          for (size_t i = 0; i < pat.size(); ++i) std::cout << (i ? "," : "") << pat[i];
          std::cout << "):" << cnt;
        }
        std::cout << "}";
      }
      std::cout << std::endl;
    }
    double dt_all = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_all0).count();
    std::cout << "1D_SUMMARY n=" << n << " T=" << Tn << "/" << Td
              << " g_min=" << g_min << " cs_thr_sq=" << cs_thr_sq
              << " wall=" << dt_all << "s status=" << (all_ok ? "ALL_PROVED" : "HAS_FAIL") << "\n";
    return all_ok ? 0 : 2;
  }

  if (mode == "2plane" || mode == "dplane") {
    int argi = 2;
    int d_dim = (mode == "2plane") ? 2 : std::stoi(argv[argi++]);
    assert(d_dim >= 2 && d_dim <= 6);
    int n = std::stoi(argv[argi++]);
    u64 Tn = std::stoull(argv[argi++]);
    u64 Td = std::stoull(argv[argi++]);
    u64 g_min = std::stoull(argv[argi++]);
    int max_k = std::stoi(argv[argi++]);
    size_t max_surv = (d_dim == 2) ? 100000 : 200000;
    std::vector<int> primes;
    for (int i = argi; i < argc; ++i) {
      int p = std::stoi(argv[i]); assert(p >= n); primes.push_back(p);
    }
    auto t_all0 = std::chrono::steady_clock::now();
    bool all_ok = true;
    for (int p : primes) {
      u64 R = floor_4TnM2_div_Td(Tn, Td, p);
      auto t0 = std::chrono::steady_clock::now();
      u64 raw_cnt = 0, nodes = 0;
      auto orbs = run_bnb_dispatch(p, n, R, nthreads, raw_cnt, nodes);
      auto t1 = std::chrono::steady_clock::now();

      // Thread-safe lazy cache of LiftLevel per k = 1..max_k (built at most once per prime!).
      std::vector<std::unique_ptr<LiftLevel>> levels(max_k + 1);
      std::mutex lv_mu;
      auto get_lv = [&](int k) -> const LiftLevel& {
        std::lock_guard<std::mutex> lk(lv_mu);
        if (!levels[k]) {
          u64 l = 1ULL << (k - 1);
          levels[k] = std::make_unique<LiftLevel>(n, p, l, Tn, Td, g_min);
        }
        return *levels[k];
      };
      // Pre-build k=1 table up front if there are any orbits.
      if (!orbs.empty() && max_k >= 1) (void)get_lv(1);

      bool proved = true;
      int max_k_used = 0;
      double worst_ratio = -1.0;
      std::string worst;

      if (orbs.size() >= 16 && nthreads > 1) {
        std::atomic<size_t> next_oi{0};
        std::atomic<bool> failed{false};
        std::mutex res_mu;
        unsigned use_t = std::min<unsigned>(nthreads, static_cast<unsigned>(orbs.size()));
        std::vector<std::thread> threads;
        threads.reserve(use_t);
        for (unsigned t = 0; t < use_t; ++t) {
          threads.emplace_back([&]() {
            int l_max_k = 0;
            double l_worst_ratio = -1.0;
            std::string l_worst;
            while (!failed.load(std::memory_order_relaxed)) {
              size_t oi = next_oi.fetch_add(1, std::memory_order_relaxed);
              if (oi >= orbs.size()) break;
              std::vector<u64> fib(orbs[oi].begin(), orbs[oi].end());
              bool ok = false;
              std::ostringstream hist;
              for (int k = 1; k <= max_k; ++k) {
                assert(d_dim * k < 63);
                const LiftLevel& lv = get_lv(k);
                bool is_cap = false;
                fib = lift_step_cached(lv, fib, max_surv, 1, is_cap);
                u64 thr = ((1ULL << d_dim) - 1ULL) * (1ULL << (d_dim * (k - 1)));
                size_t cnt = fib.size() / n;
                if (k > 1) hist << " ";
                if (is_cap) { hist << "k=" << k << ":CAP/" << thr; break; }
                hist << "k=" << k << ":" << cnt << "/" << thr;
                if (cnt < thr) {
                  ok = true;
                  l_max_k = std::max(l_max_k, k);
                  double ratio = static_cast<double>(cnt) / static_cast<double>(thr);
                  if (ratio > l_worst_ratio) { l_worst_ratio = ratio; l_worst = hist.str(); }
                  break;
                }
              }
              if (!ok) {
                std::lock_guard<std::mutex> lk(res_mu);
                if (!failed.exchange(true)) { proved = false; worst = hist.str(); }
                return;
              }
            }
            std::lock_guard<std::mutex> lk(res_mu);
            if (proved) {
              max_k_used = std::max(max_k_used, l_max_k);
              if (l_worst_ratio > worst_ratio) { worst_ratio = l_worst_ratio; worst = l_worst; }
            }
          });
        }
        for (auto& th : threads) th.join();
      } else {
        for (const auto& orb : orbs) {
          std::vector<u64> fib(orb.begin(), orb.end());
          bool ok = false;
          std::ostringstream hist;
          for (int k = 1; k <= max_k; ++k) {
            assert(d_dim * k < 63);
            bool is_cap = false;
            fib = lift_step_cached(get_lv(k), fib, max_surv, nthreads, is_cap);
            u64 thr = ((1ULL << d_dim) - 1ULL) * (1ULL << (d_dim * (k - 1)));
            size_t cnt = fib.size() / n;
            if (k > 1) hist << " ";
            if (is_cap) { hist << "k=" << k << ":CAP/" << thr; break; }
            hist << "k=" << k << ":" << cnt << "/" << thr;
            if (cnt < thr) {
              ok = true;
              max_k_used = std::max(max_k_used, k);
              double ratio = static_cast<double>(cnt) / static_cast<double>(thr);
              if (ratio > worst_ratio) { worst_ratio = ratio; worst = hist.str(); }
              break;
            }
          }
          if (!ok) { proved = false; worst = hist.str(); break; }
        }
      }
      auto t2 = std::chrono::steady_clock::now();
      if (!proved) all_ok = false;
      std::cout << d_dim << "P p=" << p << " orbs=" << orbs.size() << " raw=" << raw_cnt
                << " nodes=" << nodes << " max_k=" << max_k_used
                << " bnb=" << std::chrono::duration<double>(t1 - t0).count()
                << "s lift=" << std::chrono::duration<double>(t2 - t1).count() << "s "
                << (proved ? "PROVED" : "FAIL")
                << (worst.empty() ? "" : (" [" + worst + "]")) << std::endl;
    }
    double dt_all = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_all0).count();
    std::cout << d_dim << "P_SUMMARY n=" << n << " T=" << Tn << "/" << Td
              << " g_min=" << g_min << " wall=" << dt_all
              << "s status=" << (all_ok ? "ALL_PROVED" : "HAS_FAIL") << "\n";
    return all_ok ? 0 : 2;
  }
  return 1;
}
