// Independent standalone verifier for prime-divisibility + binary-lifting
// certificates for the Euclidean sphere view-obstruction problem.
//
// Compile: g++ -O3 -std=c++20 -pthread -Wall -Wextra -o verify_vop_primes verify_vop_primes.cpp
//
// Modes:
//   1d <n> <Tn> <Td> <g_min> <cs_thr_sq> <v0_csv> <p1> [p2 ...]
//      Proves that every primitive v in Z_{>0}^n with d_n(v) > Tn/Td,
//      ||v||_2^2 <= A_max (where cs_thr_sq = rho_0 * A_max), and p not dividing
//      prod(v_i) must satisfy v == c * sigma(eps * v0) (mod l*p) for some l*p
//      with (l*p)^2 > cs_thr_sq (hence locks to a permutation of v0 by Cauchy-Schwarz).
//      Requires: g_min is a power of 2 with Delta_{n-1} + 1/(4*g_min^2) <= Tn/Td.
//
//   2plane <n> <Tn> <Td> <g_min> <max_k> <p1> [p2 ...]
//      Proves that for every prime p >= n in the list, every level-1 orbit orb
//      at threshold Tn/Td has |F_{2^k}^prim(orb)| < 3 * 4^{k-1} for some 1 <= k <= max_k.
//      Hence every saturated full-support 2-plane W = span(a, b) in R^n with
//      beta(W) > Tn/Td has p | prod_i gcd(a_i, b_i).
//      Requires: p >= n (odd prime), g_min a power of 2 with Delta_{n-1} + 1/(4*g_min^2) <= Tn/Td.
//
//   xcheck <n> <Tn> <Td> <p>
//      Cross-checks the BnB level-1 orbit enumeration against naive multiset brute force.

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

using u64 = uint64_t;
using i64 = int64_t;
using u128 = __uint128_t;

static constexpr int MAX_N = 16;
static constexpr int MAX_H = 62;  // supports odd primes up to p = 127

static u64 floor_4TnM2_div_Td(u64 Tn, u64 Td, u64 M) {
  assert(Td > 0);
  u128 num = static_cast<u128>(4) * static_cast<u128>(Tn) *
             static_cast<u128>(M) * static_cast<u128>(M);
  u128 q = num / static_cast<u128>(Td);
  assert(q <= static_cast<u128>(std::numeric_limits<u64>::max() / 2));
  return static_cast<u64>(q);
}

static u64 mod_inv(u64 a, u64 m) {
  // Extended Euclidean algorithm; asserts gcd(a, m) == 1.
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

struct BnB {
  int p, n, h;
  u64 R;
  u64 cost[MAX_H][MAX_H];
  int order[MAX_H][MAX_H];
  u64 S[MAX_H];
  u64 cur[MAX_N];
  std::set<Vec> orbits;
  u64 raw_cnt = 0;
  u64 nodes = 0;

  BnB(int p_, int n_, u64 R_) : p(p_), n(n_), h((p_ - 1) / 2), R(R_) {
    assert(is_odd_prime(p));
    assert(n >= 2 && n <= MAX_N);
    assert(h <= MAX_H);
    assert(static_cast<u128>(n) * p * p < (static_cast<u128>(1) << 60));
    for (int a = 0; a < h; ++a) {
      u64 aa = static_cast<u64>(a + 1);
      for (int c = 0; c < h; ++c) {
        u64 r = (aa * static_cast<u64>(c + 1)) % p;
        if (static_cast<u64>(p) - r < r) r = static_cast<u64>(p) - r;
        u64 d = static_cast<u64>(p) - 2 * r;
        cost[a][c] = d * d;
        order[a][c] = c;
      }
      std::sort(order[a], order[a] + h, [&](int i, int j) {
        return cost[a][i] > cost[a][j];
      });
    }
  }

  void record_cur() {
    ++raw_cnt;
    Vec v(cur, cur + n);
    orbits.insert(folded_orbit_rep(v, p));
  }

  void emit_rest(int depth, int start_c, u64 mask) {
    if (depth == n) {
      for (int a = 0; a < h; ++a) assert(S[a] > R);
      record_cur();
      return;
    }
    for (int c = start_c; c < h; ++c) {
      if ((mask >> c) & 1ULL) {
        cur[depth] = static_cast<u64>(c + 1);
        for (int a = 0; a < h; ++a) S[a] += cost[a][c];
        emit_rest(depth + 1, c, mask);
        for (int a = 0; a < h; ++a) S[a] -= cost[a][c];
      }
    }
  }

  void rec(int depth, u64 mask) {
    ++nodes;
    int rem = n - depth;
    if (rem == 0) {
      for (int a = 0; a < h; ++a) {
        if (S[a] <= R) return;
      }
      record_cur();
      return;
    }
    int best_a = -1;
    int best_cnt = h + 1;
    for (int a = 0; a < h; ++a) {
      if (S[a] <= R) {
        u64 def_a = R + 1 - S[a];
        u64 need = (def_a + static_cast<u64>(rem) - 1) / static_cast<u64>(rem);
        int cnt = 0;
        for (int k = 0; k < h; ++k) {
          int c = order[a][k];
          if (cost[a][c] < need) break;
          if ((mask >> c) & 1ULL) ++cnt;
        }
        if (cnt == 0) return;
        if (cnt < best_cnt) {
          best_cnt = cnt;
          best_a = a;
        }
      }
    }
    if (best_a == -1) {
      emit_rest(depth, 0, mask);
      return;
    }
    u64 def_a = R + 1 - S[best_a];
    u64 need = (def_a + static_cast<u64>(rem) - 1) / static_cast<u64>(rem);
    int cands[MAX_H];
    int ci = 0;
    for (int k = 0; k < h; ++k) {
      int c = order[best_a][k];
      if (cost[best_a][c] < need) break;
      if ((mask >> c) & 1ULL) cands[ci++] = c;
    }
    u64 cur_mask = mask;
    for (int i = 0; i < ci; ++i) {
      int c = cands[i];
      cur[depth] = static_cast<u64>(c + 1);
      for (int a = 0; a < h; ++a) S[a] += cost[a][c];
      rec(depth + 1, cur_mask);
      for (int a = 0; a < h; ++a) S[a] -= cost[a][c];
      cur_mask &= ~(1ULL << c);
    }
  }

  std::vector<Vec> run() {
    u64 full_mask = (1ULL << h) - 1ULL;
    cur[0] = 1;
    for (int a = 0; a < h; ++a) S[a] = cost[a][0];
    rec(1, full_mask);
    return std::vector<Vec>(orbits.begin(), orbits.end());
  }
};

// Naive brute-force over all non-decreasing multisets with cur[0] = 1.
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
  Vec cur(n);
  cur[0] = 1;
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

// Exact binary lift from l*p to 2*l*p.
// Returns surviving lifts in [0, 2*l*p)^n, or sets capped=true if count exceeds max_surv.
static std::vector<u64> lift_step_prim(
    const std::vector<u64>& fib_flat, int n, u64 p, u64 l,
    u64 Tn, u64 Td, u64 g_min, size_t max_surv, bool& capped) {
  capped = false;
  assert(is_power_of_two(g_min));
  const u64 lp = l * p;
  const u64 M = 2 * lp;
  // Ensure sum_{j=0}^{n-1} (2*x - M)^2 <= n * M^2 fits safely in u64.
  assert(static_cast<u128>(n) * M * M < (static_cast<u128>(1) << 62));
  const u64 rhs = floor_4TnM2_div_Td(Tn, Td, M);
  const bool apply_gmin = ((2 * l) >= g_min) && (((2 * l) % g_min) == 0);
  const u64 g_mask = g_min - 1;

  // Odd numerators a in [1, lp]: count is (lp + 1) / 2.
  // (For l=1, lp=p is odd, so a = 1, 3, ..., p covers [1, M/2];
  //  for l>=2, lp is even, so a = 1, 3, ..., lp-1 covers [1, M/2).)
  const u64 n_a = (lp + 1) / 2;
  std::vector<u64> cost_tab(n_a * M);
  for (u64 i = 0; i < n_a; ++i) {
    u64 aa = 2 * i + 1;
    u64* row = &cost_tab[i * M];
    for (u64 r = 0; r < M; ++r) {
      u64 x = (aa * r) % M;
      i64 d = static_cast<i64>(2 * x) - static_cast<i64>(M);
      row[r] = static_cast<u64>(d * d);
    }
  }

  const size_t nf = fib_flat.size() / n;
  const u64 nmask = 1ULL << n;
  std::vector<u64> out;
  out.reserve(std::min(max_surv, nf * 8 + 64) * n);
  u64 w[MAX_N];

  for (size_t fi = 0; fi < nf; ++fi) {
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
      if (even_cnt == n) continue;                 // all-even impossible (primitive / saturated)
      if (apply_gmin && g_cnt >= n - 1) continue;  // GCD rule: d_n(w) <= Delta_{n-1} + 1/(4*g_min^2) <= Tn/Td

      bool killed = false;
      for (u64 i = 0; i < n_a; ++i) {
        const u64* row = &cost_tab[i * M];
        u64 s = 0;
        for (int j = 0; j < n; ++j) s += row[w[j]];
        if (s <= rhs) {
          killed = true;
          break;
        }
      }
      if (!killed) {
        if (out.size() / n >= max_surv) {
          capped = true;
          return out;
        }
        for (int j = 0; j < n; ++j) out.push_back(w[j]);
      }
    }
  }
  return out;
}

// Checks whether w == c * sigma(eps * v0) (mod M) for some unit c in (Z/MZ)^x,
// signs eps in {+-1}^n, and permutation sigma in S_n.
// Works even when 1 is NOT in v0 (e.g. v9 = (2,3,5,7,8,11,13,15,18))!
static bool in_v0_line(const u64* w, int n, const Vec& v0, u64 M) {
  // Find an entry v0_ref of v0 coprime to M.
  u64 v0_ref = 0;
  for (u64 x : v0) {
    if (std::gcd(x, M) == 1) {
      v0_ref = x % M;
      break;
    }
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

  if (mode == "xcheck") {
    int n = std::stoi(argv[2]);
    u64 Tn = std::stoull(argv[3]);
    u64 Td = std::stoull(argv[4]);
    int p = std::stoi(argv[5]);
    u64 R = floor_4TnM2_div_Td(Tn, Td, p);
    BnB bnb(p, n, R);
    auto o1 = bnb.run();
    auto o2 = bruteforce_orbits(p, n, R);
    bool eq = (o1 == o2);
    std::cout << "xcheck n=" << n << " T=" << Tn << "/" << Td << " p=" << p
              << " R=" << R << " bnb=" << o1.size() << " (raw=" << bnb.raw_cnt
              << ", nodes=" << bnb.nodes << ") bf=" << o2.size()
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

    struct Res1D {
      int p;
      size_t orbs;
      u64 raw_cnt, nodes, final_l, v0_cnt, other_cnt;
      bool capped;
      double dt_bnb, dt_lift;
      std::string sample_other;
    };
    std::vector<Res1D> results(primes.size());
    std::atomic<size_t> next_idx{0};
    unsigned nthreads = std::min<unsigned>(8, std::max<unsigned>(1, std::thread::hardware_concurrency()));
    nthreads = std::min<unsigned>(nthreads, static_cast<unsigned>(primes.size()));

    auto t_all0 = std::chrono::steady_clock::now();
    std::vector<std::thread> threads;
    for (unsigned t = 0; t < nthreads; ++t) {
      threads.emplace_back([&]() {
        while (true) {
          size_t idx = next_idx.fetch_add(1);
          if (idx >= primes.size()) break;
          int p = primes[idx];
          u64 R = floor_4TnM2_div_Td(Tn, Td, p);
          auto t0 = std::chrono::steady_clock::now();
          BnB bnb(p, n, R);
          auto orbs = bnb.run();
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
              fib = lift_step_prim(fib, n, p, l, Tn, Td, g_min, 50000, is_cap);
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
          results[idx] = Res1D{
            p, orbs.size(), bnb.raw_cnt, bnb.nodes, orbs.empty() ? 1ULL : need_l,
            v0_cnt, other_cnt, capped,
            std::chrono::duration<double>(t1 - t0).count(),
            std::chrono::duration<double>(t2 - t1).count(),
            sample_other
          };
        }
      });
    }
    for (auto& th : threads) th.join();
    double dt_all = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_all0).count();

    std::sort(results.begin(), results.end(), [](const Res1D& a, const Res1D& b) { return a.p < b.p; });
    bool all_ok = true;
    for (const auto& r : results) {
      bool ok = (!r.capped && r.other_cnt == 0);
      if (!ok) all_ok = false;
      std::cout << "1D p=" << r.p << " orbs=" << r.orbs << " raw=" << r.raw_cnt
                << " nodes=" << r.nodes << " l=" << r.final_l << " lp=" << (r.final_l * r.p)
                << " v0=" << r.v0_cnt << " other=" << r.other_cnt
                << " bnb=" << r.dt_bnb << "s lift=" << r.dt_lift << "s "
                << (r.capped ? "CAPPED" : (ok ? "PROVED" : "FAIL"))
                << (r.sample_other.empty() ? "" : (" " + r.sample_other)) << "\n";
    }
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

    struct Res2P {
      int p;
      size_t orbs;
      u64 raw_cnt, nodes;
      int max_k_used;
      bool proved;
      double dt_bnb, dt_lift;
      std::string worst;
    };
    std::vector<Res2P> results(primes.size());
    std::atomic<size_t> next_idx{0};
    unsigned nthreads = std::min<unsigned>(8, std::max<unsigned>(1, std::thread::hardware_concurrency()));
    nthreads = std::min<unsigned>(nthreads, static_cast<unsigned>(primes.size()));

    auto t_all0 = std::chrono::steady_clock::now();
    std::vector<std::thread> threads;
    for (unsigned t = 0; t < nthreads; ++t) {
      threads.emplace_back([&]() {
        while (true) {
          size_t idx = next_idx.fetch_add(1);
          if (idx >= primes.size()) break;
          int p = primes[idx];
          u64 R = floor_4TnM2_div_Td(Tn, Td, p);
          auto t0 = std::chrono::steady_clock::now();
          BnB bnb(p, n, R);
          auto orbs = bnb.run();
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
              fib = lift_step_prim(fib, n, p, l, Tn, Td, g_min, 50000, is_cap);
              l *= 2;
              u64 thr = 3ULL * (1ULL << (2 * (k - 1)));
              size_t cnt = fib.size() / n;
              if (k > 1) hist << " ";
              if (is_cap) {
                hist << "k=" << k << ":CAP/" << thr;
                break;
              }
              hist << "k=" << k << ":" << cnt << "/" << thr;
              if (cnt < thr) {
                ok = true;
                max_k_used = std::max(max_k_used, k);
                double ratio = static_cast<double>(cnt) / static_cast<double>(thr);
                if (ratio > worst_ratio) {
                  worst_ratio = ratio;
                  worst = hist.str();
                }
                break;
              }
            }
            if (!ok) {
              proved = false;
              worst = hist.str();
              break;
            }
          }
          auto t2 = std::chrono::steady_clock::now();
          results[idx] = Res2P{
            p, orbs.size(), bnb.raw_cnt, bnb.nodes, max_k_used, proved,
            std::chrono::duration<double>(t1 - t0).count(),
            std::chrono::duration<double>(t2 - t1).count(),
            worst
          };
        }
      });
    }
    for (auto& th : threads) th.join();
    double dt_all = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_all0).count();

    std::sort(results.begin(), results.end(), [](const Res2P& a, const Res2P& b) { return a.p < b.p; });
    bool all_ok = true;
    for (const auto& r : results) {
      if (!r.proved) all_ok = false;
      std::cout << "2P p=" << r.p << " orbs=" << r.orbs << " raw=" << r.raw_cnt
                << " nodes=" << r.nodes << " max_k=" << r.max_k_used
                << " bnb=" << r.dt_bnb << "s lift=" << r.dt_lift << "s "
                << (r.proved ? "PROVED" : "FAIL")
                << (r.worst.empty() ? "" : (" [" + r.worst + "]")) << "\n";
    }
    std::cout << "2P_SUMMARY n=" << n << " T=" << Tn << "/" << Td
              << " g_min=" << g_min << " wall=" << dt_all
              << "s status=" << (all_ok ? "ALL_PROVED" : "HAS_FAIL") << "\n";
    return all_ok ? 0 : 2;
  }

  std::cerr << "Unknown mode: " << mode << "\n";
  return 1;
}
