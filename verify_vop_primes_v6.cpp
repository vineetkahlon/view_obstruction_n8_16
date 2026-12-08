// v6: Optimized templated u64/u128 bitmask + min-ratio directed-cycle + r=2
// max-chain-length (M-split) orbit canonicalization + split-lo/hi u128 loops +
// 2-coordinate sphere GCD rule (g2_min) verifier.
//
// Builds on verify_vop_primes_v5.cpp (which remains archived for n = 15):
//   1. Split lo/hi 64-bit word scanning in u128 mode (eliminates branched ctz,
//      128-bit borrow chains, and 128-bit shifts; MAX_H_T = 75 for p <= 151
//      shrinks top_mask by 40% to fit cleanly in L2 cache).
//   2. Compile-time template dispatch on HAS_FORBID and HAS_MSPLIT (zero extra
//      branches inside the hot loops).
//   3. Direct ctz iteration over best_valid at REM == 2 + removal of dead
//      (d > mc2) check in rest_u (where D[a] <= mc2 >> 1).
//   4. Optional r = 2 max-chain-length canonicalization (-DUSE_MSPLIT=1):
//      partitions r = 2 open chains by max directed x->fold(2x) chain length
//      M in {2, 3, 4, >=5}, seeding [1, 2, ..., fold(2^{M-1})] and dynamically
//      forbidding any residue that would create a (M+1)-chain.
//   5. Optional 2-coordinate sphere GCD filter g2_min (dplane2g mode): discards
//      lifts with >= n - 2 entries divisible by g2_min (when 2*l >= g2_min and
//      g2_min | 2*l), e.g. g2_min = 8 for n = 16 2P at b2 = 1078/1000 since
//      Delta_14 + max(17/128, fourier_a3_mod8) <= 1.0608 < 1.078.
//
// Compile:
//   g++ -O3 -march=native -std=c++20 -pthread -Wall -Wextra
//       -o verify_vop_primes_v6 verify_vop_primes_v6.cpp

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

#ifndef USE_MSPLIT
#define USE_MSPLIT 1
#endif
#ifndef FORCE_U128
#define FORCE_U128 0
#endif

using i32 = int32_t;
using u32 = uint32_t;
using u64 = uint64_t;
using i64 = int64_t;
using u128 = __uint128_t;

static constexpr int MAX_N = 16;

// Uniform 64-bit / 128-bit mask wrapper with branchless split-word iteration.
struct M64 {
  u64 w = 0;
  constexpr M64() = default;
  constexpr explicit M64(u64 x) : w(x) {}
  constexpr bool any() const { return w != 0ULL; }
  constexpr bool none() const { return w == 0ULL; }
  constexpr bool operator==(const M64& o) const { return w == o.w; }
  constexpr bool operator!=(const M64& o) const { return w != o.w; }
  constexpr M64 operator&(const M64& o) const { return M64(w & o.w); }
  constexpr M64 operator|(const M64& o) const { return M64(w | o.w); }
  constexpr M64 operator^(const M64& o) const { return M64(w ^ o.w); }
  constexpr M64 operator~() const { return M64(~w); }
  M64& operator&=(const M64& o) { w &= o.w; return *this; }
  M64& operator|=(const M64& o) { w |= o.w; return *this; }
  constexpr M64 andnot(const M64& o) const { return M64(w & ~o.w); }
  constexpr bool test(int k) const { return ((w >> k) & 1ULL) != 0ULL; }
  inline void set(int k) { w |= (1ULL << k); }
  inline void clear(int k) { w &= ~(1ULL << k); }
  inline int popcnt() const { return __builtin_popcountll(w); }
  inline int ctz() const { return __builtin_ctzll(w); }
  static constexpr M64 zero() { return M64(0ULL); }
  static constexpr M64 bit(int k) { return M64(1ULL << k); }
  static constexpr M64 full(int h) { return M64((1ULL << h) - 1ULL); }
  static constexpr M64 tail(int k) { return M64((~0ULL) << k); }
  template <typename Fn>
  inline bool for_each(Fn&& fn) const {
    u64 x = w;
    while (x) {
      int k = __builtin_ctzll(x);
      x &= x - 1;
      if (!fn(k)) return false;
    }
    return true;
  }
  template <typename Fn>
  inline void for_each_all(Fn&& fn) const {
    u64 x = w;
    while (x) {
      int k = __builtin_ctzll(x);
      x &= x - 1;
      fn(k);
    }
  }
};

struct alignas(16) M128 {
  u64 lo = 0, hi = 0;
  constexpr M128() = default;
  constexpr M128(u64 l, u64 h) : lo(l), hi(h) {}
  inline bool any() const { return (lo | hi) != 0ULL; }
  inline bool none() const { return (lo | hi) == 0ULL; }
  inline bool operator==(const M128& o) const { return ((lo ^ o.lo) | (hi ^ o.hi)) == 0ULL; }
  inline bool operator!=(const M128& o) const { return ((lo ^ o.lo) | (hi ^ o.hi)) != 0ULL; }
  inline M128 operator&(const M128& o) const { return M128(lo & o.lo, hi & o.hi); }
  inline M128 operator|(const M128& o) const { return M128(lo | o.lo, hi | o.hi); }
  inline M128 operator^(const M128& o) const { return M128(lo ^ o.lo, hi ^ o.hi); }
  inline M128 operator~() const { return M128(~lo, ~hi); }
  inline M128& operator&=(const M128& o) { lo &= o.lo; hi &= o.hi; return *this; }
  inline M128& operator|=(const M128& o) { lo |= o.lo; hi |= o.hi; return *this; }
  inline M128 andnot(const M128& o) const { return M128(lo & ~o.lo, hi & ~o.hi); }
  inline bool test(int k) const {
    return (k < 64) ? (((lo >> k) & 1ULL) != 0ULL) : (((hi >> (k - 64)) & 1ULL) != 0ULL);
  }
  inline void set(int k) {
    if (k < 64) lo |= (1ULL << k); else hi |= (1ULL << (k - 64));
  }
  inline void clear(int k) {
    if (k < 64) lo &= ~(1ULL << k); else hi &= ~(1ULL << (k - 64));
  }
  inline int popcnt() const { return __builtin_popcountll(lo) + __builtin_popcountll(hi); }
  inline int ctz() const { return lo ? __builtin_ctzll(lo) : (64 + __builtin_ctzll(hi)); }
  static constexpr M128 zero() { return M128(0ULL, 0ULL); }
  static inline M128 bit(int k) {
    return (k < 64) ? M128(1ULL << k, 0ULL) : M128(0ULL, 1ULL << (k - 64));
  }
  static inline M128 full(int h) {
    if (h < 64) return M128((1ULL << h) - 1ULL, 0ULL);
    if (h == 64) return M128(~0ULL, 0ULL);
    return M128(~0ULL, (1ULL << (h - 64)) - 1ULL);
  }
  static inline M128 tail(int k) {
    return (k < 64) ? M128((~0ULL) << k, ~0ULL) : M128(0ULL, (~0ULL) << (k - 64));
  }
  template <typename Fn>
  inline bool for_each(Fn&& fn) const {
    u64 x = lo;
    while (x) {
      int k = __builtin_ctzll(x);
      x &= x - 1;
      if (!fn(k)) return false;
    }
    u64 y = hi;
    while (y) {
      int k = 64 + __builtin_ctzll(y);
      y &= y - 1;
      if (!fn(k)) return false;
    }
    return true;
  }
  template <typename Fn>
  inline void for_each_all(Fn&& fn) const {
    u64 x = lo;
    while (x) {
      int k = __builtin_ctzll(x);
      x &= x - 1;
      fn(k);
    }
    u64 y = hi;
    while (y) {
      int k = 64 + __builtin_ctzll(y);
      y &= y - 1;
      fn(k);
    }
  }
};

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
  uint8_t dbl_idx[MAX_H_T];   // index of fold(2*(c+1) mod p) - 1
  uint8_t hlf_idx[MAX_H_T];   // index of fold(inv2*(c+1) mod p) - 1
  std::vector<uint8_t> need_to_q;
  std::vector<std::array<Mask, MAX_H_T>> forbid_ratio;

  FastBnB(int p_, int n_, u64 R_)
      : p(p_), n(n_), h((p_ - 1) / 2), R(static_cast<u32>(R_)),
        max_c2(static_cast<u32>((p_ - 2) * (p_ - 2))) {
    assert(is_odd_prime(p));
    assert(n >= 3 && n <= MAX_N);
    assert(h <= MAX_H_T);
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
      top_mask[a][0] = Mask::zero();
      for (int q = 1; q <= h; ++q) {
        u32 expected_d = static_cast<u32>(p - 2 * q);
        assert(cost_row[a][order[a][q - 1]] == expected_d * expected_d);
        top_mask[a][q] = top_mask[a][q - 1] | Mask::bit(order[a][q - 1]);
      }
    }

    for (int c = 0; c < h; ++c) {
      int v = 2 * (c + 1);
      if (v > h) v = p - v;
      dbl_idx[c] = static_cast<uint8_t>(v - 1);
      hlf_idx[v - 1] = static_cast<uint8_t>(c);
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
    for (int r = 0; r <= h; ++r) forbid_ratio[r].fill(Mask::zero());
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
          forbid_ratio[r][c] |= Mask::bit(x);
        }
      }
    }
  }

  // Given that we just added residue c to `picked` (not previously present),
  // update `mask` to forbid any residue that would create a directed x->2x
  // chain of length > max_m (where 2 <= max_m < L).
  inline void apply_msplit_forbid(int c, const Mask& new_picked, int max_m, Mask& mask) const {
    int fwd = 0;
    int cur = dbl_idx[c];
    while (new_picked.test(cur)) {
      ++fwd;
      cur = dbl_idx[cur];
    }
    int gap_r = cur;
    int bwd = 0;
    cur = hlf_idx[c];
    while (new_picked.test(cur)) {
      ++bwd;
      cur = hlf_idx[cur];
    }
    int gap_l = cur;
    int run = 1 + fwd + bwd;
    // Check gap_r: adding gap_r merges `run` + 1 + run_after(gap_r).
    int rf = 0;
    cur = dbl_idx[gap_r];
    while (rf <= max_m && new_picked.test(cur)) { ++rf; cur = dbl_idx[cur]; }
    if (run + 1 + rf > max_m) mask.clear(gap_r);
    // Check gap_l: adding gap_l merges `run` + 1 + run_before(gap_l).
    int lb = 0;
    cur = hlf_idx[gap_l];
    while (lb <= max_m && new_picked.test(cur)) { ++lb; cur = hlf_idx[cur]; }
    if (run + 1 + lb > max_m) mask.clear(gap_l);
  }

  struct LocalState {
    i32 D[MAX_H_T];
    u64 cur[MAX_N];
    std::set<Vec> orbits;
    u64 raw_cnt = 0;
    u64 nodes = 0;
    const Mask* forbid = nullptr;
    int max_m = 0;  // 0 = disabled; 2..4 = forbid directed x->2x chains of length > max_m
  };

  void record_cur(LocalState& st) const {
    ++st.raw_cnt;
    Vec v(st.cur, st.cur + n);
    st.orbits.insert(folded_orbit_rep(v, p));
  }

  void emit_rest(LocalState& st, int depth, int start_c, Mask mask, Mask picked) const {
    if (depth == n) {
      for (int a = 0; a < h; ++a) assert(st.D[a] <= 0);
      record_cur(st);
      return;
    }
    Mask m = mask & Mask::tail(start_c);
    m.for_each_all([&](int c) {
      st.cur[depth] = static_cast<u64>(c + 1);
      const i32* cc = cost_col[c];
      for (int a = 0; a < h; ++a) st.D[a] -= cc[a];
      Mask cm = st.forbid ? mask.andnot(st.forbid[c]) : mask;
      Mask np = picked;
      if (st.max_m && !picked.test(c)) {
        np.set(c);
        apply_msplit_forbid(c, np, st.max_m, cm);
      }
      emit_rest(st, depth + 1, c, cm, np);
      for (int a = 0; a < h; ++a) st.D[a] += cc[a];
    });
  }

  template <int REM, bool HAS_FORBID, bool HAS_MSPLIT>
  void rec_t(LocalState& __restrict__ st, int depth, Mask mask, Mask unsat, Mask picked) const {
    ++st.nodes;
    if (__builtin_expect(unsat.none(), 0)) {
      emit_rest(st, depth, 0, mask, picked);
      return;
    }
    if (mask.none()) return;
    const uint8_t* __restrict__ n2q = need_to_q.data();
    const u32 mc2 = max_c2;

    if constexpr (REM == 1) {
      Mask ok = mask;
      bool alive = unsat.for_each([&](int a) -> bool {
        u32 def_a = static_cast<u32>(st.D[a]);
        if (def_a > mc2) return false;
        ok &= top_mask[a][n2q[def_a]];
        return ok.any();
      });
      if (!alive) return;
      ok.for_each_all([&](int c) {
        st.cur[depth] = static_cast<u64>(c + 1);
        record_cur(st);
      });
      return;
    } else if constexpr (REM == 2) {
      const u32 lim2 = 2U * mc2;
      int best_cnt = h + 1;
      Mask best_valid = Mask::zero();
      Mask hard = Mask::zero();
      const u32 hard_thr = mc2 >> 1;
      bool shrunk = false;
      bool alive = unsat.for_each([&](int a) -> bool {
        u32 def_a = static_cast<u32>(st.D[a]);
        if (def_a > lim2) return false;
        u32 need = (def_a + 1U) >> 1;
        Mask valid = mask & top_mask[a][n2q[need]];
        if (valid.none()) return false;
        if (def_a > mc2) {
          Mask nm = mask & top_mask[a][n2q[def_a - mc2]];
          if (nm != mask) {
            mask = nm;
            if (mask.none()) return false;
            shrunk = true;
            valid &= mask;
            if (valid.none()) return false;
          }
        }
        if (def_a > hard_thr) hard.set(a);
        int cnt = valid.popcnt();
        if (cnt < best_cnt) {
          best_cnt = cnt;
          best_valid = valid;
        }
        return true;
      });
      if (!alive) return;
      if (shrunk) {
        best_valid &= mask;
        if (best_valid.none()) return;
      }
      Mask cur_mask = mask;
      const Mask rest_u = unsat ^ hard;
      auto finish_c = [&](int c) {
        const i32* __restrict__ cc = cost_col[c];
        Mask ok = cur_mask;
        if constexpr (HAS_FORBID) {
          ok = ok.andnot(st.forbid[c]);
          if (ok.none()) return;
        }
        if constexpr (HAS_MSPLIT) {
          if (!picked.test(c)) {
            Mask np = picked;
            np.set(c);
            apply_msplit_forbid(c, np, st.max_m, ok);
            if (ok.none()) return;
          }
        }
        bool ok_h = hard.for_each([&](int a) -> bool {
          i32 d = st.D[a] - cc[a];
          if (d > 0) {
            if (static_cast<u32>(d) > mc2) return false;
            ok &= top_mask[a][n2q[d]];
            return ok.any();
          }
          return true;
        });
        if (!ok_h) return;
        // In rest_u, D[a] <= mc2 >> 1 < mc2, so d <= mc2 is guaranteed!
        bool ok_r = rest_u.for_each([&](int a) -> bool {
          i32 d = st.D[a] - cc[a];
          if (d > 0) {
            ok &= top_mask[a][n2q[d]];
            return ok.any();
          }
          return true;
        });
        if (!ok_r) return;
        st.cur[depth] = static_cast<u64>(c + 1);
        ok.for_each_all([&](int c2_pick) {
          st.cur[depth + 1] = static_cast<u64>(c2_pick + 1);
          record_cur(st);
        });
      };
      // Direct ctz scan over best_valid (any order is exact at REM == 2).
      best_valid.for_each_all([&](int c) {
        finish_c(c);
        cur_mask.clear(c);
      });
      return;
    } else {
      const u32 lim = static_cast<u32>(REM) * mc2;
      const u32 lim_prev = static_cast<u32>(REM - 1) * mc2;
      int best_a = -1;
      int best_cnt = h + 1;
      Mask best_valid = Mask::zero();
      bool shrunk = false;
      bool dead = false;
      bool broke_one = false;
      unsat.for_each([&](int a) -> bool {
        u32 def_a = static_cast<u32>(st.D[a]);
        if (def_a > lim) { dead = true; return false; }
        u32 need = (def_a + static_cast<u32>(REM - 1)) / static_cast<u32>(REM);
        Mask valid = mask & top_mask[a][n2q[need]];
        if (valid.none()) { dead = true; return false; }
        if (def_a > lim_prev) {
          Mask nm = mask & top_mask[a][n2q[def_a - lim_prev]];
          if (nm != mask) {
            mask = nm;
            if (mask.none()) { dead = true; return false; }
            shrunk = true;
            valid &= mask;
            if (valid.none()) { dead = true; return false; }
          }
        }
        int cnt = valid.popcnt();
        if (cnt < best_cnt) {
          best_cnt = cnt;
          best_a = a;
          best_valid = valid;
          if (cnt == 1) { broke_one = true; return false; }
        }
        return true;
      });
      if (dead) return;
      if (shrunk && !broke_one) {
        best_valid &= mask;
        if (best_valid.none()) return;
        best_cnt = best_valid.popcnt();
      }
      auto descend = [&](int c, Mask child_mask) {
        if constexpr (HAS_FORBID) {
          child_mask = child_mask.andnot(st.forbid[c]);
        }
        Mask child_picked = picked;
        if constexpr (HAS_MSPLIT) {
          if (!picked.test(c)) {
            child_picked.set(c);
            apply_msplit_forbid(c, child_picked, st.max_m, child_mask);
          }
        }
        st.cur[depth] = static_cast<u64>(c + 1);
        const i32* __restrict__ cc = cost_col[c];
        Mask next_unsat = Mask::zero();
        unsat.for_each_all([&](int a) {
          i32 nd = st.D[a] - cc[a];
          st.D[a] = nd;
          if (nd > 0) next_unsat.set(a);
        });
        if (__builtin_expect(next_unsat.none(), 0)) {
          Mask sat = Mask::full(h).andnot(unsat);
          sat.for_each_all([&](int a) { st.D[a] -= cc[a]; });
          emit_rest(st, depth + 1, 0, child_mask, child_picked);
          sat.for_each_all([&](int a) { st.D[a] += cc[a]; });
        } else {
          rec_t<REM - 1, HAS_FORBID, HAS_MSPLIT>(st, depth + 1, child_mask, next_unsat, child_picked);
        }
        unsat.for_each_all([&](int a) { st.D[a] += cc[a]; });
      };
      if (best_cnt == 1) {
        descend(best_valid.ctz(), mask);
        return;
      }
      Mask cur_mask = mask;
      const uint8_t* ord_a = order[best_a];
      int left = best_cnt;
      for (int k = 0; left > 0; ++k) {
        int c = ord_a[k];
        if (!best_valid.test(c)) continue;
        --left;
        descend(c, cur_mask);
        cur_mask.clear(c);
      }
    }
  }

  template <bool HAS_FORBID, bool HAS_MSPLIT>
  void dispatch_mode(LocalState& st, int depth, Mask mask, Mask unsat, Mask picked) const {
    int rem = n - depth;
    switch (rem) {
      case 1:  rec_t<1,  HAS_FORBID, HAS_MSPLIT>(st, depth, mask, unsat, picked); break;
      case 2:  rec_t<2,  HAS_FORBID, HAS_MSPLIT>(st, depth, mask, unsat, picked); break;
      case 3:  rec_t<3,  HAS_FORBID, HAS_MSPLIT>(st, depth, mask, unsat, picked); break;
      case 4:  rec_t<4,  HAS_FORBID, HAS_MSPLIT>(st, depth, mask, unsat, picked); break;
      case 5:  rec_t<5,  HAS_FORBID, HAS_MSPLIT>(st, depth, mask, unsat, picked); break;
      case 6:  rec_t<6,  HAS_FORBID, HAS_MSPLIT>(st, depth, mask, unsat, picked); break;
      case 7:  rec_t<7,  HAS_FORBID, HAS_MSPLIT>(st, depth, mask, unsat, picked); break;
      case 8:  rec_t<8,  HAS_FORBID, HAS_MSPLIT>(st, depth, mask, unsat, picked); break;
      case 9:  rec_t<9,  HAS_FORBID, HAS_MSPLIT>(st, depth, mask, unsat, picked); break;
      case 10: rec_t<10, HAS_FORBID, HAS_MSPLIT>(st, depth, mask, unsat, picked); break;
      case 11: rec_t<11, HAS_FORBID, HAS_MSPLIT>(st, depth, mask, unsat, picked); break;
      case 12: rec_t<12, HAS_FORBID, HAS_MSPLIT>(st, depth, mask, unsat, picked); break;
      case 13: rec_t<13, HAS_FORBID, HAS_MSPLIT>(st, depth, mask, unsat, picked); break;
      case 14: rec_t<14, HAS_FORBID, HAS_MSPLIT>(st, depth, mask, unsat, picked); break;
      case 15: rec_t<15, HAS_FORBID, HAS_MSPLIT>(st, depth, mask, unsat, picked); break;
      default: assert(false && "unsupported rem");
    }
  }

  void dispatch(LocalState& st, int depth, Mask mask, Mask unsat, Mask picked) const {
    if (st.forbid) {
      dispatch_mode<true, false>(st, depth, mask, unsat, picked);
    } else if (st.max_m) {
      dispatch_mode<false, true>(st, depth, mask, unsat, picked);
    } else {
      dispatch_mode<false, false>(st, depth, mask, unsat, picked);
    }
  }

  struct Task {
    i32 D[MAX_H_T];
    u64 cur[MAX_N];
    int depth;
    Mask mask;
    Mask unsat;
    Mask picked;
    int min_r = 0;
    int max_m = 0;
  };

  void collect_tasks(LocalState& st, int depth, Mask mask, Mask unsat, Mask picked,
                     int split_depth, int min_r, int max_m, std::vector<Task>& tasks) const {
    if (unsat.none() || depth >= split_depth || n - depth <= 2) {
      Task tk;
      std::copy(st.D, st.D + h, tk.D);
      std::copy(st.cur, st.cur + depth, tk.cur);
      tk.depth = depth; tk.mask = mask; tk.unsat = unsat; tk.picked = picked;
      tk.min_r = min_r; tk.max_m = max_m;
      tasks.push_back(tk);
      return;
    }
    if (mask.none()) return;
    ++st.nodes;
    int rem = n - depth;
    u32 lim = static_cast<u32>(rem) * max_c2;
    int best_a = -1, best_cnt = h + 1;
    Mask best_valid = Mask::zero();
    bool dead = false;
    unsat.for_each([&](int a) -> bool {
      u32 def_a = static_cast<u32>(st.D[a]);
      if (def_a > lim) { dead = true; return false; }
      u32 need = (def_a + static_cast<u32>(rem - 1)) / static_cast<u32>(rem);
      Mask valid = mask & top_mask[a][need_to_q[need]];
      if (valid.none()) { dead = true; return false; }
      int cnt = valid.popcnt();
      if (cnt < best_cnt) {
        best_cnt = cnt; best_a = a; best_valid = valid;
        if (cnt == 1) return false;
      }
      return true;
    });
    if (dead) return;
    Mask cur_mask = mask;
    const uint8_t* ord_a = order[best_a];
    int left = best_cnt;
    for (int k = 0; left > 0; ++k) {
      int c = ord_a[k];
      if (!best_valid.test(c)) continue;
      --left;
      st.cur[depth] = static_cast<u64>(c + 1);
      const i32* cc = cost_col[c];
      Mask next_unsat = Mask::zero();
      for (int a = 0; a < h; ++a) {
        st.D[a] -= cc[a];
        if (st.D[a] > 0) next_unsat.set(a);
      }
      Mask cm = (min_r >= 3) ? cur_mask.andnot(forbid_ratio[min_r][c]) : cur_mask;
      Mask np = picked;
      if (max_m && !picked.test(c)) {
        np.set(c);
        apply_msplit_forbid(c, np, max_m, cm);
      }
      collect_tasks(st, depth + 1, cm, next_unsat, np, split_depth, min_r, max_m, tasks);
      for (int a = 0; a < h; ++a) st.D[a] += cc[a];
      cur_mask.clear(c);
    }
  }

  std::vector<Vec> run_parallel(unsigned nthreads, u64& out_raw, u64& out_nodes,
                                size_t shard_i = 0, size_t shard_k = 1) const {
    LocalState root;
    const Mask fm = Mask::full(h);
    const i32 Rp1 = static_cast<i32>(R + 1);
    if (shard_i == 0) {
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
    auto submit_branch = [&](int depth, Mask m, Mask unsat, Mask picked, int r, int max_m) {
      if (depth == n) {
        if (unsat.none() && shard_i == 0) record_cur(root);
        return;
      }
      if (shard_k == 1 && (nthreads <= 1 || p < 47)) {
        root.forbid = (r >= 3) ? forbid_ratio[r].data() : nullptr;
        root.max_m = max_m;
        dispatch(root, depth, m, unsat, picked);
      } else {
        collect_tasks(root, depth, m, unsat, picked, std::max(split_depth, depth), r, max_m, tasks);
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
#if USE_MSPLIT
        if (r == 2 && L >= 4) {
          // Partition open x->2x chains by maximum chain length M in {2, 3, 4, >=5} (capped at min(L-1, n)).
          int cap_m = std::min({5, L - 1, n});
          for (int M = 2; M <= cap_m; ++M) {
            bool is_tail = (M == 5 && 5 < std::min(L - 1, n));
            Mask m = fm;
            Mask pk = Mask::zero();
            m.clear(inv_r - 1);
            if (!is_tail && M < L) m.clear(cyc[M] - 1);
            for (int a = 0; a < h; ++a) root.D[a] = Rp1;
            for (int i = 0; i < M; ++i) {
              int ci = cyc[i] - 1;
              root.cur[i] = static_cast<u64>(cyc[i]);
              pk.set(ci);
              for (int a = 0; a < h; ++a) root.D[a] -= cost_col[ci][a];
            }
            Mask unsat = Mask::zero();
            for (int a = 0; a < h; ++a) if (root.D[a] > 0) unsat.set(a);
            int enforce_m = is_tail ? 0 : M;
            submit_branch(M, m, unsat, pk, 2, enforce_m);
          }
        } else
#endif
        {
          Mask m = fm.andnot(forbid_ratio[r][0]).andnot(forbid_ratio[r][r - 1]);
          m.clear(inv_r - 1);
          root.cur[0] = 1;
          root.cur[1] = static_cast<u64>(r);
          Mask pk = Mask::zero();
          pk.set(0); pk.set(r - 1);
          Mask unsat = Mask::zero();
          for (int a = 0; a < h; ++a) {
            root.D[a] = Rp1 - cost_col[0][a] - cost_col[r - 1][a];
            if (root.D[a] > 0) unsat.set(a);
          }
          submit_branch(2, m, unsat, pk, r, 0);
        }
      }
      if (L <= n) {
        Mask m = fm;
        Mask cyc_bits = Mask::zero();
        bool compat = true;
        for (int i = 0; i < L; ++i) {
          int ci = cyc[i] - 1;
          if ((cyc_bits & forbid_ratio[r][ci]).any()) { compat = false; break; }
          cyc_bits.set(ci);
          m = m.andnot(forbid_ratio[r][ci]);
        }
        if (compat) {
          for (int a = 0; a < h; ++a) root.D[a] = Rp1;
          for (int i = 0; i < L; ++i) {
            int ci = cyc[i] - 1;
            root.cur[i] = static_cast<u64>(cyc[i]);
            for (int a = 0; a < h; ++a) root.D[a] -= cost_col[ci][a];
          }
          Mask unsat = Mask::zero();
          for (int a = 0; a < h; ++a) if (root.D[a] > 0) unsat.set(a);
          submit_branch(L, m, unsat, cyc_bits, r, 0);
        }
      }
    }
    if ((shard_k == 1 && (nthreads <= 1 || p < 47)) || tasks.empty()) {
      out_raw = root.raw_cnt; out_nodes = root.nodes;
      return std::vector<Vec>(root.orbits.begin(), root.orbits.end());
    }
    unsigned use_t = std::min<unsigned>(nthreads, static_cast<unsigned>(tasks.size()));
    std::vector<LocalState> locals(use_t);
    std::atomic<size_t> next_i{shard_i};
    std::vector<std::thread> threads;
    threads.reserve(use_t);
    for (unsigned t = 0; t < use_t; ++t) {
      threads.emplace_back([&, t]() {
        LocalState& ls = locals[t];
        while (true) {
          size_t idx = next_i.fetch_add(shard_k, std::memory_order_relaxed);
          if (idx >= tasks.size()) break;
          const Task& tk = tasks[idx];
          std::copy(tk.D, tk.D + h, ls.D);
          std::copy(tk.cur, tk.cur + tk.depth, ls.cur);
          ls.forbid = (tk.min_r >= 3) ? forbid_ratio[tk.min_r].data() : nullptr;
          ls.max_m = tk.max_m;
          dispatch(ls, tk.depth, tk.mask, tk.unsat, tk.picked);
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
#if !FORCE_U128
  if (h <= 63) {
    auto bnb = std::make_unique<FastBnB<M64, 63>>(p, n, R);
    return bnb->run_parallel(nthreads, out_raw, out_nodes);
  }
#endif
  if (h <= 75) {
    auto bnb = std::make_unique<FastBnB<M128, 75>>(p, n, R);
    return bnb->run_parallel(nthreads, out_raw, out_nodes);
  }
  assert(h <= 125);
  auto bnb = std::make_unique<FastBnB<M128, 125>>(p, n, R);
  return bnb->run_parallel(nthreads, out_raw, out_nodes);
}

struct LiftLevel {
  int n;
  u64 p, l, lp, M, rhs, g_min, g_mask, g2_min, g2_mask, n_a, pre_rows;
  bool apply_gmin, apply_g2min;
  std::vector<u64> pre_tab;

  LiftLevel(int n_, u64 p_, u64 l_, u64 Tn, u64 Td, u64 g_min_, u64 g2_min_ = 0)
      : n(n_), p(p_), l(l_), lp(l_ * p_), M(2 * l_ * p_),
        rhs(floor_4TnM2_div_Td(Tn, Td, 2 * l_ * p_)),
        g_min(g_min_), g_mask(g_min_ - 1),
        g2_min(g2_min_), g2_mask(g2_min_ ? (g2_min_ - 1) : 0ULL),
        n_a((l_ * p_ + 1) / 2),
        pre_rows(std::min<u64>((l_ * p_ + 1) / 2, 128ULL)),
        apply_gmin(((2 * l_) >= g_min_) && (((2 * l_) % g_min_) == 0)),
        apply_g2min(g2_min_ > 0 && ((2 * l_) >= g2_min_) && (((2 * l_) % g2_min_) == 0)) {
    assert(is_power_of_two(g_min));
    assert(g2_min == 0 || is_power_of_two(g2_min));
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
  const u64 lp = lv.lp, M = lv.M, rhs = lv.rhs, g_mask = lv.g_mask, g2_mask = lv.g2_mask;
  const u64 n_a = lv.n_a, pre_rows = lv.pre_rows;
  const bool apply_gmin = lv.apply_gmin, apply_g2min = lv.apply_g2min;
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
        int even_cnt = 0, g_cnt = 0, g2_cnt = 0;
        for (int j = 0; j < n; ++j) {
          u64 val = base_w[j] + (((m >> j) & 1ULL) ? lp : 0ULL);
          w[j] = val;
          if ((val & 1ULL) == 0ULL) {
            ++even_cnt;
            if (apply_gmin && ((val & g_mask) == 0ULL)) ++g_cnt;
            if (apply_g2min && ((val & g2_mask) == 0ULL)) ++g2_cnt;
          }
        }
        if (even_cnt == n) continue;
        if (apply_gmin && g_cnt >= n - 1) continue;
        if (apply_g2min && g2_cnt >= n - 2) continue;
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

static Vec parse_csv(const std::string& s) {
  Vec res; std::stringstream ss(s); std::string item;
  while (std::getline(ss, item, ',')) if (!item.empty()) res.push_back(std::stoull(item));
  return res;
}

int main(int argc, char** argv) {
  if (argc < 2) return 1;
  std::string mode = argv[1];
  unsigned nthreads = std::min<unsigned>(8, std::max<unsigned>(1, std::thread::hardware_concurrency()));

  if (mode == "1d") {
    int n = std::stoi(argv[2]);
    u64 Tn = std::stoull(argv[3]);
    u64 Td = std::stoull(argv[4]);
    u64 g_min = std::stoull(argv[5]);
    u64 cs_thr_sq = std::stoull(argv[6]);
    Vec v0 = parse_csv(argv[7]);
    assert(static_cast<int>(v0.size()) == n);
    std::vector<int> primes;
    for (int i = 8; i < argc; ++i) primes.push_back(std::stoi(argv[i]));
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
        if (it == cache.end())
          it = cache.emplace(l, std::make_unique<LiftLevel>(n, p, l, Tn, Td, g_min)).first;
        return *it->second;
      };
      u64 v0_cnt = 0, other_cnt = 0;
      bool capped = false;
      for (const auto& orb : orbs) {
        std::vector<u64> fib(orb.begin(), orb.end());
        u64 l = 1;
        while (l < need_l && !fib.empty()) {
          bool is_cap = false;
          fib = lift_step_cached(get_lv(l), fib, 100000, nthreads, is_cap);
          l *= 2;
          if (is_cap) { capped = true; break; }
        }
        if (capped) break;
        size_t nf = fib.size() / n;
        u64 M = l * p;
        for (size_t fi = 0; fi < nf; ++fi) {
          if (in_v0_line(&fib[fi * n], n, v0, M)) ++v0_cnt;
          else ++other_cnt;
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
                << (capped ? "CAPPED" : (ok ? "PROVED" : "FAIL")) << std::endl;
    }
    double dt_all = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_all0).count();
    std::cout << "1D_SUMMARY n=" << n << " T=" << Tn << "/" << Td
              << " g_min=" << g_min << " cs_thr_sq=" << cs_thr_sq
              << " wall=" << dt_all << "s status=" << (all_ok ? "ALL_PROVED" : "HAS_FAIL") << "\n";
    return all_ok ? 0 : 2;
  }

  if (mode == "dplane" || mode == "dplane2g") {
    bool has_g2 = (mode == "dplane2g");
    int argi = 2;
    int d_dim = std::stoi(argv[argi++]);
    assert(d_dim >= 2 && d_dim <= 6);
    int n = std::stoi(argv[argi++]);
    u64 Tn = std::stoull(argv[argi++]);
    u64 Td = std::stoull(argv[argi++]);
    u64 g_min = std::stoull(argv[argi++]);
    u64 g2_min = has_g2 ? std::stoull(argv[argi++]) : 0ULL;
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
      std::vector<std::unique_ptr<LiftLevel>> levels(max_k + 1);
      std::mutex lv_mu;
      auto get_lv = [&](int k) -> const LiftLevel& {
        std::lock_guard<std::mutex> lk(lv_mu);
        if (!levels[k])
          levels[k] = std::make_unique<LiftLevel>(n, p, 1ULL << (k - 1), Tn, Td, g_min, g2_min);
        return *levels[k];
      };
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
                bool is_cap = false;
                fib = lift_step_cached(get_lv(k), fib, max_surv, 1, is_cap);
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
              << " g_min=" << g_min << " g2_min=" << g2_min << " wall=" << dt_all
              << "s status=" << (all_ok ? "ALL_PROVED" : "HAS_FAIL") << "\n";
    return all_ok ? 0 : 2;
  }
  return 1;
}
