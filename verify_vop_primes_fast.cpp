// High-speed, mathematically transparent, multi-threaded prime-divisibility +
// binary-lifting verifier for the Euclidean sphere view-obstruction problem.
//
// Identical mathematical pruning to verify_vop_primes.cpp, accelerated via:
//   1. Transposed uint32_t cost_col[c][a] (contiguous L1 cache).
//   2. 64-bit unsat row bitmask (permanently skips rows with S[a] > R).
//   3. Precomputed top_mask[a][q] + need_to_q[need] + popcountll (O(1) per row).
//   4. Early break on forced moves (cnt == 1) and direct bitwise-AND at rem == 1.
//   5. Intra-prime parallel tree splitting across all worker threads (depth == 2).
//   6. Lazy row-cached uint32_t cost_tab in lift_step_prim (tiny RAM even at M ~ 30k).
//
// Compile: g++ -O3 -march=native -std=c++20 -pthread -Wall -Wextra -o verify_vop_primes_fast verify_vop_primes_fast.cpp

#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <mutex>
#include <numeric>
#include <set>
#include <sstream>
#include <string>
#include <thread>
#include <vector>

using u32 = uint32_t;
using u64 = uint64_t;
using i64 = int64_t;
using u128 = __uint128_t;

static constexpr int MAX_N = 16;
static constexpr int MAX_H = 63;  // supports odd primes up to p = 127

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

struct FastBnB {
  int p, n, h;
  u32 R;
  u32 cost_col[MAX_H][MAX_H];     // cost_col[c][a] = (p - 2*fold((a+1)*(c+1)))^2
  u64 top_mask[MAX_H][MAX_H + 1]; // bitmask of c with cost[a][c] >= vals[q-1] (0 if q==0)
  uint8_t order[MAX_H][MAX_H];    // order[a][j] = c with j-th largest cost in row a
  std::vector<uint8_t> need_to_q; // need_to_q[need] = # of odd squares >= need (for 1 <= need <= R+1)

  FastBnB(int p_, int n_, u64 R_) : p(p_), n(n_), h((p_ - 1) / 2), R(static_cast<u32>(R_)) {
    assert(is_odd_prime(p));
    assert(n >= 3 && n <= MAX_N);
    assert(h <= MAX_H);
    assert(R_ < (1ULL << 30));
    assert(static_cast<u64>(n) * static_cast<u64>(p) * static_cast<u64>(p) < (1ULL << 30));

    u32 cost_row[MAX_H][MAX_H];
    for (int a = 0; a < h; ++a) {
      u32 aa = static_cast<u32>(a + 1);
      for (int c = 0; c < h; ++c) {
        u32 r = (aa * static_cast<u32>(c + 1)) % static_cast<u32>(p);
        if (static_cast<u32>(p) - r < r) r = static_cast<u32>(p) - r;
        u32 d = static_cast<u32>(p) - 2 * r;
        u32 v = d * d;
        cost_row[a][c] = v;
        cost_col[c][a] = v;
        order[a][c] = static_cast<uint8_t>(c);
      }
      std::sort(order[a], order[a] + h, [&](uint8_t i, uint8_t j) {
        return cost_row[a][i] > cost_row[a][j];
      });
      top_mask[a][0] = 0ULL;
      for (int q = 1; q <= h; ++q) {
        u32 expected_d = static_cast<u32>(p - 2 * q);
        assert(cost_row[a][order[a][q - 1]] == expected_d * expected_d);
        top_mask[a][q] = top_mask[a][q - 1] | (1ULL << order[a][q - 1]);
      }
    }

    // Build exact need_to_q lookup and verify every entry.
    need_to_q.resize(R + 2, 0);
    for (u32 need = 1; need <= R + 1; ++need) {
      int q = 0;
      while (q < h) {
        u32 d = static_cast<u32>(p - 2 * (q + 1));
        if (d * d >= need) ++q;
        else break;
      }
      if (q > 0) {
        u32 d_in = static_cast<u32>(p - 2 * q);
        assert(d_in * d_in >= need);
      }
      if (q < h) {
        u32 d_out = static_cast<u32>(p - 2 * (q + 1));
        assert(d_out * d_out < need);
      }
      need_to_q[need] = static_cast<uint8_t>(q);
    }
  }

  struct LocalState {
    u32 S[MAX_H];
    u64 cur[MAX_N];
    std::set<Vec> orbits;
    u64 raw_cnt = 0;
    u64 nodes = 0;
  };

  void record_cur(LocalState& st) const {
    ++st.raw_cnt;
    Vec v(st.cur, st.cur + n);
    st.orbits.insert(folded_orbit_rep(v, p));
  }

  void emit_rest(LocalState& st, int depth, int start_c, u64 mask) const {
    if (depth == n) {
      for (int a = 0; a < h; ++a) assert(st.S[a] > R);
      record_cur(st);
      return;
    }
    u64 m = mask & (~0ULL << start_c);
    while (m) {
      int c = __builtin_ctzll(m);
      m &= m - 1;
      st.cur[depth] = static_cast<u64>(c + 1);
      const u32* cc = cost_col[c];
      for (int a = 0; a < h; ++a) st.S[a] += cc[a];
      emit_rest(st, depth + 1, c, mask);
      for (int a = 0; a < h; ++a) st.S[a] -= cc[a];
    }
  }

  void rec(LocalState& st, int depth, u64 mask, u64 unsat) const {
    ++st.nodes;
    if (unsat == 0ULL) {
      emit_rest(st, depth, 0, mask);
      return;
    }
    int rem = n - depth;
    const uint8_t* n2q = need_to_q.data();
    const u32 Rv = R;

    if (rem == 1) {
      u64 ok = mask;
      u64 u = unsat;
      while (u) {
        int a = __builtin_ctzll(u);
        u &= u - 1;
        u32 def_a = Rv + 1 - st.S[a];
        ok &= top_mask[a][n2q[def_a]];
        if (!ok) return;
      }
      while (ok) {
        int c = __builtin_ctzll(ok);
        ok &= ok - 1;
        st.cur[depth] = static_cast<u64>(c + 1);
        record_cur(st);
      }
      return;
    }

    int best_a = -1;
    int best_cnt = h + 1;
    u64 best_valid = 0ULL;
    u64 u = unsat;
    while (u) {
      int a = __builtin_ctzll(u);
      u &= u - 1;
      u32 def_a = Rv + 1 - st.S[a];
      u32 need = (def_a + static_cast<u32>(rem) - 1) / static_cast<u32>(rem);
      u64 valid = mask & top_mask[a][n2q[need]];
      if (!valid) return;
      int cnt = __builtin_popcountll(valid);
      if (cnt < best_cnt) {
        best_cnt = cnt;
        best_a = a;
        best_valid = valid;
        if (cnt == 1) break;
      }
    }

    if (best_cnt == 1) {
      int c = __builtin_ctzll(best_valid);
      st.cur[depth] = static_cast<u64>(c + 1);
      const u32* cc = cost_col[c];
      u64 next_unsat = 0ULL;
      u64 uu = unsat;
      while (uu) {
        int a = __builtin_ctzll(uu);
        uu &= uu - 1;
        u32 ns = st.S[a] + cc[a];
        st.S[a] = ns;
        if (ns <= Rv) next_unsat |= (1ULL << a);
      }
      if (next_unsat == 0ULL) {
        // Restore full S before emit_rest? Only needed for debug assert; update satisfied rows too if hitting emit_rest.
        u64 sat = ((1ULL << h) - 1ULL) & ~unsat;
        while (sat) { int a = __builtin_ctzll(sat); sat &= sat - 1; st.S[a] += cc[a]; }
        emit_rest(st, depth + 1, 0, mask);
        sat = ((1ULL << h) - 1ULL) & ~unsat;
        while (sat) { int a = __builtin_ctzll(sat); sat &= sat - 1; st.S[a] -= cc[a]; }
      } else {
        rec(st, depth + 1, mask, next_unsat);
      }
      uu = unsat;
      while (uu) {
        int a = __builtin_ctzll(uu);
        uu &= uu - 1;
        st.S[a] -= cc[a];
      }
      return;
    }

    // Iterate valid candidates in descending order of cost[best_a][c] so largest costs are pruned first.
    u64 cur_mask = mask;
    const uint8_t* ord_a = order[best_a];
    int left = best_cnt;
    for (int k = 0; left > 0; ++k) {
      int c = ord_a[k];
      if (!((best_valid >> c) & 1ULL)) continue;
      --left;
      st.cur[depth] = static_cast<u64>(c + 1);
      const u32* cc = cost_col[c];
      u64 next_unsat = 0ULL;
      u64 uu = unsat;
      while (uu) {
        int a = __builtin_ctzll(uu);
        uu &= uu - 1;
        u32 ns = st.S[a] + cc[a];
        st.S[a] = ns;
        if (ns <= Rv) next_unsat |= (1ULL << a);
      }
      if (next_unsat == 0ULL) {
        u64 sat = ((1ULL << h) - 1ULL) & ~unsat;
        while (sat) { int a = __builtin_ctzll(sat); sat &= sat - 1; st.S[a] += cc[a]; }
        emit_rest(st, depth + 1, 0, cur_mask);
        sat = ((1ULL << h) - 1ULL) & ~unsat;
        while (sat) { int a = __builtin_ctzll(sat); sat &= sat - 1; st.S[a] -= cc[a]; }
      } else {
        rec(st, depth + 1, cur_mask, next_unsat);
      }
      uu = unsat;
      while (uu) {
        int a = __builtin_ctzll(uu);
        uu &= uu - 1;
        st.S[a] -= cc[a];
      }
      cur_mask &= ~(1ULL << c);
    }
  }

  struct Task {
    u32 S[MAX_H];
    u64 cur[MAX_N];
    int depth;
    u64 mask;
    u64 unsat;
  };

  void collect_tasks(LocalState& st, int depth, u64 mask, u64 unsat, int split_depth,
                     std::vector<Task>& tasks) const {
    if (unsat == 0ULL || depth >= split_depth || n - depth <= 2) {
      Task tk;
      std::copy(st.S, st.S + h, tk.S);
      std::copy(st.cur, st.cur + depth, tk.cur);
      tk.depth = depth;
      tk.mask = mask;
      tk.unsat = unsat;
      tasks.push_back(tk);
      return;
    }
    ++st.nodes;
    int rem = n - depth;
    int best_a = -1, best_cnt = h + 1;
    u64 best_valid = 0ULL;
    u64 u = unsat;
    while (u) {
      int a = __builtin_ctzll(u);
      u &= u - 1;
      u32 def_a = R + 1 - st.S[a];
      u32 need = (def_a + static_cast<u32>(rem) - 1) / static_cast<u32>(rem);
      u64 valid = mask & top_mask[a][need_to_q[need]];
      if (!valid) return;
      int cnt = __builtin_popcountll(valid);
      if (cnt < best_cnt) {
        best_cnt = cnt;
        best_a = a;
        best_valid = valid;
        if (cnt == 1) break;
      }
    }
    u64 cur_mask = mask;
    const uint8_t* ord_a = order[best_a];
    int left = best_cnt;
    for (int k = 0; left > 0; ++k) {
      int c = ord_a[k];
      if (!((best_valid >> c) & 1ULL)) continue;
      --left;
      st.cur[depth] = static_cast<u64>(c + 1);
      const u32* cc = cost_col[c];
      u64 next_unsat = 0ULL;
      for (int a = 0; a < h; ++a) {
        st.S[a] += cc[a];
        if (st.S[a] <= R) next_unsat |= (1ULL << a);
      }
      collect_tasks(st, depth + 1, cur_mask, next_unsat, split_depth, tasks);
      for (int a = 0; a < h; ++a) st.S[a] -= cc[a];
      cur_mask &= ~(1ULL << c);
    }
  }

  std::vector<Vec> run_parallel(unsigned nthreads, u64& out_raw, u64& out_nodes) const {
    LocalState root;
    u64 full_mask = (1ULL << h) - 1ULL;
    root.cur[0] = 1;
    u64 unsat = 0ULL;
    for (int a = 0; a < h; ++a) {
      root.S[a] = cost_col[0][a];
      if (root.S[a] <= R) unsat |= (1ULL << a);
    }
    if (nthreads <= 1 || p < 47) {
      rec(root, 1, full_mask, unsat);
      out_raw = root.raw_cnt;
      out_nodes = root.nodes;
      return std::vector<Vec>(root.orbits.begin(), root.orbits.end());
    }
    int split_depth = (p >= 73) ? 4 : 3;
    std::vector<Task> tasks;
    collect_tasks(root, 1, full_mask, unsat, split_depth, tasks);
    if (tasks.empty()) {
      out_raw = root.raw_cnt;
      out_nodes = root.nodes;
      return {};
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
          std::copy(tk.S, tk.S + h, ls.S);
          std::copy(tk.cur, tk.cur + tk.depth, ls.cur);
          rec(ls, tk.depth, tk.mask, tk.unsat);
        }
      });
    }
    for (auto& th : threads) th.join();
    std::set<Vec> merged = std::move(root.orbits);
    u64 tot_raw = root.raw_cnt, tot_nodes = root.nodes;
    for (auto& ls : locals) {
      tot_raw += ls.raw_cnt;
      tot_nodes += ls.nodes;
      merged.insert(ls.orbits.begin(), ls.orbits.end());
    }
    out_raw = tot_raw;
    out_nodes = tot_nodes;
    return std::vector<Vec>(merged.begin(), merged.end());
  }
};

// Naive brute-force cross-checker.
static std::vector<Vec> bruteforce_orbits(int p, int n, u64 R) {
  int h = (p - 1) / 2;
  std::vector<std::vector<u64>> cost(h, std::vector<u64>(h));
  for (int a = 0; a < h; ++a) {
    for (int c = 0; c < h; ++c) {
      u64 r = (static_cast<u64>(a + 1) * static_cast<u64>(c + 1)) % p;
      r = std::min(r, static_cast<u64>(p) - r);
      u64 d = static_cast<u64>(p) - 2 * r;
      cost[a][c] = d * d;
    }
  }
  Vec cur(n); cur[0] = 1;
  std::vector<u64> S(h);
  for (int a = 0; a < h; ++a) S[a] = cost[a][0];
  std::set<Vec> orbs;
  auto dfs = [&](auto&& self, int depth, int start_c) -> void {
    if (depth == n) {
      for (int a = 0; a < h; ++a) if (S[a] <= R) return;
      orbs.insert(folded_orbit_rep(cur, p));
      return;
    }
    for (int c = start_c; c < h; ++c) {
      cur[depth] = static_cast<u64>(c + 1);
      for (int a = 0; a < h; ++a) S[a] += cost[a][c];
      self(self, depth + 1, c);
      for (int a = 0; a < h; ++a) S[a] -= cost[a][c];
    }
  };
  dfs(dfs, 1, 0);
  return std::vector<Vec>(orbs.begin(), orbs.end());
}

// Exact binary lift from l*p to 2*l*p with lazy row caching (small RAM even for M ~ 50k)
// and multi-threading over base lifts when nf is sizable.
static std::vector<u64> lift_step_prim(
    const std::vector<u64>& fib_flat, int n, u64 p, u64 l,
    u64 Tn, u64 Td, u64 g_min, size_t max_surv, unsigned nthreads, bool& capped) {
  capped = false;
  assert(is_power_of_two(g_min));
  const u64 lp = l * p;
  const u64 M = 2 * lp;
  assert(M <= 65535ULL);  // so (2*x - M)^2 <= M^2 < 2^32 fits in u32
  assert(static_cast<u128>(n) * M * M < (static_cast<u128>(1) << 62));
  const u64 rhs = floor_4TnM2_div_Td(Tn, Td, M);
  const bool apply_gmin = ((2 * l) >= g_min) && (((2 * l) % g_min) == 0);
  const u64 g_mask = g_min - 1;
  const u64 n_a = (lp + 1) / 2;

  // Precompute the first PRE_ROWS rows (kills >99.9% of candidates), compute deeper rows on the fly!
  const u64 pre_rows = std::min<u64>(n_a, 128ULL);
  std::vector<u32> pre_tab(pre_rows * M);
  for (u64 i = 0; i < pre_rows; ++i) {
    u64 aa = 2 * i + 1;
    u32* row = &pre_tab[i * M];
    for (u64 r = 0; r < M; ++r) {
      u64 x = (aa * r) % M;
      i64 d = static_cast<i64>(2 * x) - static_cast<i64>(M);
      row[r] = static_cast<u32>(d * d);
    }
  }

  const size_t nf = fib_flat.size() / n;
  const u64 nmask = 1ULL << n;
  unsigned use_t = (nf >= 8 && nthreads > 1) ? std::min<unsigned>(nthreads, static_cast<unsigned>(nf)) : 1U;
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
        int even_cnt = 0;
        int g_cnt = 0;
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
          const u32* row = &pre_tab[i * M];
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
          if (total_surv.fetch_add(1, std::memory_order_relaxed) >= max_surv) {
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
  } else {
    std::vector<std::thread> threads;
    for (unsigned t = 0; t < use_t; ++t) threads.emplace_back(worker, t);
    for (auto& th : threads) th.join();
  }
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
  for (u64 x : v0) {
    if (std::gcd(x, M) == 1) { v0_ref = x % M; break; }
  }
  if (v0_ref == 0) return false;
  Vec target(n);
  for (int i = 0; i < n; ++i) {
    u64 r = v0[i] % M;
    target[i] = std::min(r, M - r);
  }
  std::sort(target.begin(), target.end());
  std::set<u64> tried;
  Vec img(n);
  for (int j = 0; j < n; ++j) {
    if (std::gcd(w[j], M) != 1) continue;
    u64 u = (static_cast<u128>(v0_ref) * mod_inv(w[j], M)) % M;
    if (!tried.insert(u).second) continue;
    for (int i = 0; i < n; ++i) {
      u64 r = (static_cast<u128>(u) * w[i]) % M;
      img[i] = std::min(r, M - r);
    }
    std::sort(img.begin(), img.end());
    if (img == target) return true;
  }
  return false;
}

static Vec parse_csv(const std::string& s) {
  Vec res;
  std::stringstream ss(s);
  std::string item;
  while (std::getline(ss, item, ',')) {
    if (!item.empty()) res.push_back(std::stoull(item));
  }
  return res;
}

int main(int argc, char** argv) {
  if (argc < 2) {
    std::cerr << "Usage: " << argv[0] << " <1d|2plane|xcheck> ...\n";
    return 1;
  }
  std::string mode = argv[1];
  unsigned nthreads = std::min<unsigned>(8, std::max<unsigned>(1, std::thread::hardware_concurrency()));

  if (mode == "xcheck") {
    int n = std::stoi(argv[2]);
    u64 Tn = std::stoull(argv[3]);
    u64 Td = std::stoull(argv[4]);
    int p = std::stoi(argv[5]);
    u64 R = floor_4TnM2_div_Td(Tn, Td, p);
    FastBnB bnb(p, n, R);
    u64 raw = 0, nodes = 0;
    auto o1 = bnb.run_parallel(nthreads, raw, nodes);
    auto o2 = bruteforce_orbits(p, n, R);
    bool eq = (o1 == o2);
    std::cout << "xcheck n=" << n << " T=" << Tn << "/" << Td << " p=" << p
              << " R=" << R << " fast=" << o1.size() << " (raw=" << raw
              << ", nodes=" << nodes << ") bf=" << o2.size()
              << " match=" << (eq ? "YES" : "NO") << "\n";
    return eq ? 0 : 2;
  }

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
      FastBnB bnb(p, n, R);
      u64 raw_cnt = 0, nodes = 0;
      auto orbs = bnb.run_parallel(nthreads, raw_cnt, nodes);
      auto t1 = std::chrono::steady_clock::now();

      u64 need_l = 1;
      while (static_cast<u128>(need_l * p) * (need_l * p) <= static_cast<u128>(cs_thr_sq)) {
        need_l *= 2;
      }
      u64 v0_cnt = 0, other_cnt = 0;
      bool capped = false;
      std::string sample_other;
      for (const auto& orb : orbs) {
        std::vector<u64> fib(orb.begin(), orb.end());
        u64 l = 1;
        while (l < need_l && !fib.empty()) {
          bool is_cap = false;
          fib = lift_step_prim(fib, n, p, l, Tn, Td, g_min, 100000, nthreads, is_cap);
          l *= 2;
          if (is_cap) { capped = true; break; }
        }
        if (capped) break;
        size_t nf = fib.size() / n;
        u64 M = l * p;
        for (size_t fi = 0; fi < nf; ++fi) {
          if (in_v0_line(&fib[fi * n], n, v0, M)) {
            ++v0_cnt;
          } else {
            ++other_cnt;
            if (sample_other.empty()) {
              std::ostringstream oss;
              oss << "mod " << M << ":[";
              for (int j = 0; j < n; ++j) oss << (j ? "," : "") << fib[fi * n + j];
              oss << "]";
              sample_other = oss.str();
            }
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
                << (capped ? "CAPPED" : (ok ? "PROVED" : "FAIL"))
                << (sample_other.empty() ? "" : (" " + sample_other)) << std::endl;
    }
    double dt_all = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_all0).count();
    std::cout << "1D_SUMMARY n=" << n << " T=" << Tn << "/" << Td
              << " g_min=" << g_min << " cs_thr_sq=" << cs_thr_sq
              << " wall=" << dt_all << "s status=" << (all_ok ? "ALL_PROVED" : "HAS_FAIL") << "\n";
    return all_ok ? 0 : 2;
  }

  if (mode == "2plane") {
    int n = std::stoi(argv[2]);
    u64 Tn = std::stoull(argv[3]);
    u64 Td = std::stoull(argv[4]);
    u64 g_min = std::stoull(argv[5]);
    int max_k = std::stoi(argv[6]);
    std::vector<int> primes;
    for (int i = 7; i < argc; ++i) {
      int p = std::stoi(argv[i]);
      assert(p >= n);
      primes.push_back(p);
    }

    auto t_all0 = std::chrono::steady_clock::now();
    bool all_ok = true;
    for (int p : primes) {
      u64 R = floor_4TnM2_div_Td(Tn, Td, p);
      auto t0 = std::chrono::steady_clock::now();
      FastBnB bnb(p, n, R);
      u64 raw_cnt = 0, nodes = 0;
      auto orbs = bnb.run_parallel(nthreads, raw_cnt, nodes);
      auto t1 = std::chrono::steady_clock::now();

      bool proved = true;
      int max_k_used = 0;
      double worst_ratio = -1.0;
      std::string worst;
      for (const auto& orb : orbs) {
        std::vector<u64> fib(orb.begin(), orb.end());
        u64 l = 1;
        bool ok = false;
        std::ostringstream hist;
        for (int k = 1; k <= max_k; ++k) {
          bool is_cap = false;
          fib = lift_step_prim(fib, n, p, l, Tn, Td, g_min, 100000, nthreads, is_cap);
          l *= 2;
          u64 thr = 3ULL * (1ULL << (2 * (k - 1)));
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
      auto t2 = std::chrono::steady_clock::now();
      if (!proved) all_ok = false;
      std::cout << "2P p=" << p << " orbs=" << orbs.size() << " raw=" << raw_cnt
                << " nodes=" << nodes << " max_k=" << max_k_used
                << " bnb=" << std::chrono::duration<double>(t1 - t0).count()
                << "s lift=" << std::chrono::duration<double>(t2 - t1).count() << "s "
                << (proved ? "PROVED" : "FAIL")
                << (worst.empty() ? "" : (" [" + worst + "]")) << std::endl;
    }
    double dt_all = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_all0).count();
    std::cout << "2P_SUMMARY n=" << n << " T=" << Tn << "/" << Td
              << " g_min=" << g_min << " wall=" << dt_all
              << "s status=" << (all_ok ? "ALL_PROVED" : "HAS_FAIL") << "\n";
    return all_ok ? 0 : 2;
  }

  std::cerr << "Unknown mode: " << mode << "\n";
  return 1;
}
