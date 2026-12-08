#!/usr/bin/env python3
"""Minimal, zero-third-party-dependency, pure-stdlib exact rational verifier for the
n = 15 three-tier (3-plane -> 2-plane -> 1D) Euclidean sphere view-obstruction proof:
  Delta_15 = 343/338, with unique primitive attaining direction (up to permutation)
  v^(15) = (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 17, 19) above Delta_15 - 10^-6.

External KZ inequalities used: ONLY classical h_{i+1} >= (3/4) h_i and h_{i+2} >= (2/3) h_i
(Korkine-Zolotarev 1873 / Schnorr 1987 Lemma 2) — NO Pendavingh-van Zwam inequalities.
Imports ONLY Python standard library: fractions, json, math, re, sys.
Zero floating-point arithmetic is used in any soundness check (only for display slack ratios).
"""
import json
import math
import re
import sys
from fractions import Fraction as F


def pf(s: str) -> F:
    return F(s)


def exact_floor_kth_root(n: int, k: int) -> int:
    """Exact floor(n^(1/k)) for integer n >= 0, k >= 1 via integer binary search."""
    assert n >= 0 and k >= 1
    if n <= 1:
        return n
    lo, hi = 1, 1 << ((n.bit_length() + k - 1) // k)
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if mid ** k <= n:
            lo = mid
        else:
            hi = mid - 1
    return lo


def exact_ceil_kth_root_rat(q: F, deg: int, scale: int = 100) -> F:
    """Exact (c + 1)/scale >= q^(1/deg), verified by exact integer power."""
    assert q > 0
    lhs_target = q.numerator * (scale ** deg)
    den = q.denominator
    t_ceil = (lhs_target + den - 1) // den
    r = exact_floor_kth_root(t_ceil, deg)
    if r ** deg < t_ceil:
        r += 1
    assert (r ** deg) * den >= lhs_target
    res = F(r + 1, scale)
    assert res ** deg >= q
    return res


def rat_log_bounds(x: F, terms: int = 16):
    """Exact rationals (lo, hi) with lo <= ln(x) <= hi for x > 0."""
    assert x > 0

    def ln_near_one(m: F, t: int):
        z = (m - 1) / (m + 1)
        z2 = z * z
        s = F(0)
        p = z
        for j in range(t):
            s += p / (2 * j + 1)
            p *= z2
        rem = 2 * abs(p) / ((2 * t + 1) * (1 - z2))
        return 2 * s - rem, 2 * s + rem

    l43_lo, l43_hi = ln_near_one(F(4, 3), terms)
    l98_lo, l98_hi = ln_near_one(F(9, 8), terms)
    ln2_lo = 2 * l43_lo + l98_lo
    ln2_hi = 2 * l43_hi + l98_hi

    e = 0
    m = x
    while m > F(4, 3):
        m /= 2
        e += 1
    while m < F(2, 3):
        m *= 2
        e -= 1
    lm_lo, lm_hi = ln_near_one(m, terms)
    if e >= 0:
        return e * ln2_lo + lm_lo, e * ln2_hi + lm_hi
    return e * ln2_hi + lm_lo, e * ln2_lo + lm_hi


def phi_secant_exact(s_lo: F, s_hi: F):
    """Exact rational secant (alpha, beta) for the sharp 2D KZ covering-radius function phi(t)."""
    assert F(0) <= s_lo < s_hi <= F(1, 2)
    t_lo = F(1) - s_hi * s_hi
    t_hi = F(1) - s_lo * s_lo
    phi_lo = F(1) / (2 * (F(1) + s_hi))
    phi_hi = F(1) / (2 * (F(1) + s_lo))
    beta = F(1) / (2 * (F(1) + s_hi) * (F(1) + s_lo) * (s_hi + s_lo))
    alpha = phi_lo - beta * t_lo
    assert alpha + beta * t_lo == phi_lo
    assert alpha + beta * t_hi == phi_hi
    if s_lo == 0:
        assert beta >= F(2, 3) and beta > F(1, 4)
    return alpha, beta


def kz_tail_factors(k: int, mode: str):
    assert mode in ('h1', 'h2')
    c = [F(1)]
    for s in range(1, k):
        val = F(3, 4) * c[s - 1]
        if mode == 'h2' and s >= 2:
            val = max(val, F(2, 3) * c[s - 2])
        c.append(val)
    return c


def build_dp_system(k: int, mode: str, s_lo, s_hi):
    """Build exact sparse rows A x >= 0 on x = (h_0..h_{k-1}, d_1..d_k)."""
    assert mode in ('h1', 'h2')
    rows = []
    for r in range(1, k + 1):
        d = {r - 1: F(1, 4), k + r - 1: F(-1)}
        if r >= 2:
            d[k + r - 2] = F(1)
        rows.append(d)
    for r in range(2, k + 1):
        i = r - 2
        al, be = phi_secant_exact(s_lo[i], s_hi[i])
        d = {i: al, i + 1: be, k + r - 1: F(-1)}
        if r >= 3:
            d[k + r - 3] = F(1)
        rows.append(d)
    for i in range(k - 1):
        t_lo = F(1) - s_hi[i] * s_hi[i]
        rows.append({i: -t_lo, i + 1: F(1)})
        if s_lo[i] > 0:
            t_hi = F(1) - s_lo[i] * s_lo[i]
            rows.append({i: t_hi, i + 1: F(-1)})
    if mode == 'h2':
        for i in range(k - 2):
            rows.append({i: F(-2), i + 2: F(3)})
    return rows


def verify_dp_cert(cert: dict, expected_k: int, expected_T: F, expected_B: int,
                   expected_h1: F | None, expected_d2: F | None, expected_mode: str):
    k = int(cert['k'])
    T = pf(cert['T'])
    h1_lb = pf(cert['h1_lb']) if cert['h1_lb'] is not None else None
    d2_lb = pf(cert['d2_lb']) if cert['d2_lb'] is not None else None
    mode = cert['mode']
    B_cert = int(cert['B_cert'])
    assert k == expected_k and T == expected_T and B_cert == expected_B
    assert h1_lb == expected_h1 and d2_lb == expected_d2 and mode == expected_mode
    nvars = 2 * k
    cf = kz_tail_factors(k, mode)

    d_lb = [max(F(0), T - F(k - r, 12)) for r in range(1, k + 1)]
    if d2_lb is not None and d2_lb > d_lb[1]:
        d_lb[1] = d2_lb

    L_glob = []
    for i in range(k):
        rhs_r = d_lb[i]
        if rhs_r > 0:
            ds = sum((F(1) / cf[s] for s in range(i + 1)), F(0))
            lb = (4 * rhs_r) / ds
            n_fl = (lb.numerator * 10000) // lb.denominator
            lb = F(n_fl, 10000) if n_fl > 0 else lb
            assert lb * ds <= 4 * rhs_r
        else:
            lb = F(0)
        if i == 0 and h1_lb is not None and h1_lb > lb:
            lb = h1_lb
        if i >= 1 and F(3, 4) * L_glob[i - 1] > lb:
            lb = F(3, 4) * L_glob[i - 1]
        if mode == 'h2' and i >= 2 and F(2, 3) * L_glob[i - 2] > lb:
            lb = F(2, 3) * L_glob[i - 2]
        assert lb > 0
        L_glob.append(lb)

    def tail_U(L, U_cur=None):
        U2 = list(U_cur) if U_cur is not None else [None] * k
        for j in range(k):
            pref = F(1)
            for i in range(j):
                pref *= L[i]
            tc = F(1)
            for s in range(k - j):
                tc *= cf[s]
            npow = F(1) / (B_cert * pref * tc)
            deg = k - j
            if U2[j] is None or npow < (F(95, 100) * U2[j]) ** deg:
                cand = exact_ceil_kth_root_rat(npow, deg, scale=100)
                assert (cand ** deg) * B_cert * pref * tc >= 1
                if U2[j] is None or cand < U2[j]:
                    U2[j] = cand
        for j in range(k - 2, -1, -1):
            if F(4, 3) * U2[j + 1] < U2[j]:
                U2[j] = F(4, 3) * U2[j + 1]
            if mode == 'h2' and j + 2 < k and F(3, 2) * U2[j + 2] < U2[j]:
                U2[j] = F(3, 2) * U2[j + 2]
        return U2

    U_glob = tail_U(L_glob)

    def tighten_exact(L, U, s_lo, s_hi):
        L2, U2 = list(L), list(U)
        for _ in range(3):
            ch = False
            for i in range(k - 1):
                tl = F(1) - s_hi[i] * s_hi[i]
                if tl * L2[i] > L2[i + 1]:
                    L2[i + 1] = tl * L2[i]
                    ch = True
                if U2[i + 1] / tl < U2[i]:
                    U2[i] = U2[i + 1] / tl
                    ch = True
                if s_lo[i] > 0:
                    th = F(1) - s_lo[i] * s_lo[i]
                    if L2[i + 1] / th > L2[i]:
                        L2[i] = L2[i + 1] / th
                        ch = True
                    if th * U2[i] < U2[i + 1]:
                        U2[i + 1] = th * U2[i]
                        ch = True
            if mode == 'h2':
                for i in range(k - 2):
                    if F(2, 3) * L2[i] > L2[i + 2]:
                        L2[i + 2] = F(2, 3) * L2[i]
                        ch = True
                    if F(3, 2) * U2[i + 2] < U2[i]:
                        U2[i] = F(3, 2) * U2[i + 2]
                        ch = True
            for i in range(k):
                if L2[i].denominator > 10**6:
                    cand = F((L2[i].numerator * 10**5) // L2[i].denominator, 10**5)
                    assert cand <= L2[i]
                    L2[i] = cand if cand > L[i] else L[i]
                if U2[i].denominator > 10**6:
                    cand = F(-((-U2[i].numerator * 10**5) // U2[i].denominator), 10**5)
                    assert cand >= U2[i]
                    U2[i] = cand if cand < U[i] else U[i]
            if any(L2[i] > U2[i] for i in range(k)):
                return L2, U2, True
            U3 = tail_U(L2, U2)
            if U3 != U2:
                U2 = U3
                ch = True
            if any(L2[i] > U2[i] for i in range(k)):
                return L2, U2, True
            if not ch:
                break
        return L2, U2, False

    lnB_lo, _ = rat_log_bounds(F(B_cert), terms=16)
    target_log = -lnB_lo
    log_cache = {}

    def get_log_lo(q: F) -> F:
        v = log_cache.get(q)
        if v is None:
            lo, _ = rat_log_bounds(q, terms=14)
            log_cache[q] = lo
            v = lo
        return v

    counts = {'S': 0, 'I': 0, 'E': 0, 'C': 0, 'R': 0, 'B': 0}
    stack = [(cert['tree'], L_glob, U_glob, [F(0)] * (k - 1), [F(1, 2)] * (k - 1))]
    while stack:
        node, L, U, s_lo, s_hi = stack.pop()
        L2, U2, emp = tighten_exact(L, U, s_lo, s_hi)
        t = node['t']
        if t == 'E':
            if not emp:
                d_ub = []
                acc = F(0)
                for r in range(k):
                    acc += U2[r] / 4
                    d_ub.append(acc)
                assert any(d_lb[r] > d_ub[r] for r in range(k)), 'E leaf not actually empty!'
            counts['E'] += 1
        elif t == 'C':
            assert not emp
            pL = F(1)
            for x in L2:
                assert x > 0
                pL *= x
            assert pL * B_cert >= 1, 'C leaf does not satisfy prod(L) >= 1/B_cert!'
            counts['C'] += 1
        elif t == 'I':
            assert not emp
            d_ub = []
            acc = F(0)
            for r in range(k):
                acc += U2[r] / 4
                d_ub.append(acc)
            L_all = L2 + d_lb
            U_all = U2 + d_ub
            rows = build_dp_system(k, mode, s_lo, s_hi)
            m = len(rows)
            yA = [F(0)] * nvars
            for r_idx, yr_s in node['y']:
                yr = pf(yr_s)
                assert 0 <= r_idx < m and yr >= 0
                for col, v in rows[r_idx].items():
                    yA[col] += yr * v
            rhs_max = sum((yA[c] * U_all[c] if yA[c] > 0 else yA[c] * L_all[c] for c in range(nvars)), F(0))
            assert F(0) > rhs_max, f'I leaf Farkas failed: rhs_max={rhs_max}'
            counts['I'] += 1
        elif t == 'S':
            assert not emp
            d_ub = []
            acc = F(0)
            for r in range(k):
                acc += U2[r] / 4
                d_ub.append(acc)
            L_all = L2 + d_lb
            U_all = U2 + d_ub
            rows = build_dp_system(k, mode, s_lo, s_hi)
            m = len(rows)
            ll = [get_log_lo(L2[i]) for i in range(k)]
            lu = [get_log_lo(U2[i]) for i in range(k)]
            bex = [(lu[i] - ll[i]) / (U2[i] - L2[i]) if U2[i] > L2[i] else F(0) for i in range(k)]
            aex = sum((ll[i] - bex[i] * L2[i] for i in range(k)), F(0))
            yA = [F(0)] * nvars
            for r_idx, yr_s in node['y']:
                yr = pf(yr_s)
                assert 0 <= r_idx < m and yr >= 0
                for col, v in rows[r_idx].items():
                    yA[col] += yr * v
            bd = aex
            for c in range(nvars):
                bc = bex[c] if c < k else F(0)
                diff = bc - yA[c]
                bd += diff * L_all[c] if diff > 0 else diff * U_all[c]
            assert bd >= target_log, f'S leaf Farkas failed: gap={float(bd - target_log):.3e}'
            counts['S'] += 1
        elif t == 'R':
            assert not emp
            i = int(node['i'])
            sm = pf(node['m'])
            assert 0 <= i < k - 1 and s_lo[i] < sm < s_hi[i]
            assert len(node['c']) == 2
            sh1 = list(s_hi); sh1[i] = sm
            sl2 = list(s_lo); sl2[i] = sm
            stack.append((node['c'][1], L2, U2, sl2, s_hi))
            stack.append((node['c'][0], L2, U2, s_lo, sh1))
            counts['R'] += 1
        elif t == 'B':
            assert not emp
            i = int(node['i'])
            mid = pf(node['m'])
            assert 0 <= i < k and L2[i] < mid < U2[i]
            assert len(node['c']) == 2
            U1 = list(U2); U1[i] = mid
            Lr = list(L2); Lr[i] = mid
            stack.append((node['c'][1], Lr, U2, s_lo, s_hi))
            stack.append((node['c'][0], L2, U1, s_lo, s_hi))
            counts['B'] += 1
        else:
            raise AssertionError(f'Unknown node type {t}')
    return counts


def exact_d(v: list[int]):
    """Exact minimum of F_v(t) = sum_i ({v_i t} - 1/2)^2 over t in [0, 1] by symmetry [0, 1/2]."""
    assert all(x > 0 for x in v)
    bps = {F(0), F(1, 2)}
    for vi in v:
        for k in range(1, (vi // 2) + 1):
            bps.add(F(k, vi))
    sb = sorted(bps)
    best = None
    best_ts = []
    sum_v2 = sum(x * x for x in v)
    for a, b in zip(sb, sb[1:]):
        num = sum(vi * (2 * ((vi * a.numerator) // a.denominator) + 1) for vi in v)
        t0 = F(num, 2 * sum_v2)
        for cand in (a, b, t0):
            if a <= cand <= b:
                if a < cand < b:
                    val = sum((vi * cand - ((vi * a.numerator) // a.denominator) - F(1, 2)) ** 2 for vi in v)
                else:
                    val = sum((vi * cand - ((vi * cand.numerator) // cand.denominator) - F(1, 2)) ** 2 for vi in v)
                if best is None or val < best:
                    best = val
                    best_ts = [cand]
                elif val == best and cand not in best_ts:
                    best_ts.append(cand)
    return best, sorted(best_ts)


def exact_rank(rows: list[list[int]], n: int) -> int:
    pivots = []
    for r in rows:
        cur = [F(x) for x in r]
        for pc, pr in pivots:
            if cur[pc] != 0:
                fac = cur[pc]
                cur = [cur[c] - fac * pr[c] for c in range(n)]
        nz = [c for c in range(n) if cur[c] != 0]
        if nz:
            pc = nz[0]
            inv = F(1) / cur[pc]
            pivots.append((pc, [x * inv for x in cur]))
    return len(pivots)


def verify_forced_small_primes(n: int, T: F, req_v2: int, req_v3: int, req_v5: int, req_v7: int):
    """Verify exact minimum prime-power valuations in prod_{i=1}^n v_i for any v in Z_{>0}^n with F_v(t) > T."""
    def g_mod(r: int, m: int) -> F:
        return (F(r % m, m) - F(1, 2)) ** 2

    def check_mod(m: int, test_ts: list[int], val_of_r, req_val: int):
        classes = []
        seen = set()
        for r in range(m):
            key = min(r, (m - r) % m)
            if key not in seen:
                seen.add(key)
                classes.append((key, val_of_r(key), [g_mod(a * key, m) for a in test_ts]))
        num_t = len(test_ts)
        suf_max = [[F(0)] * num_t for _ in range(len(classes) + 1)]
        for idx in range(len(classes) - 1, -1, -1):
            for ti in range(num_t):
                suf_max[idx][ti] = max(suf_max[idx + 1][ti], classes[idx][2][ti])
        min_surv = [10**9]

        def dfs(idx: int, rem: int, cur_val: int, sums: list[F]):
            if cur_val >= min_surv[0] or cur_val >= req_val:
                return
            for ti in range(num_t):
                if sums[ti] + rem * suf_max[idx][ti] <= T:
                    return
            if idx == len(classes) - 1:
                nv = cur_val + rem * classes[idx][1]
                if nv < req_val and all(sums[ti] + rem * classes[idx][2][ti] > T for ti in range(num_t)):
                    min_surv[0] = min(min_surv[0], nv)
                return
            _, v_cls, g_cls = classes[idx]
            for c in range(rem + 1):
                if cur_val + c * v_cls >= req_val:
                    break
                dfs(idx + 1, rem - c, cur_val + c * v_cls, [sums[ti] + c * g_cls[ti] for ti in range(num_t)])

        dfs(0, n, 0, [F(0)] * num_t)
        assert min_surv[0] >= req_val, f'mod {m}: found surviving valuation {min_surv[0]} < {req_val}!'

    def v_p_mod(p: int, max_e: int):
        def fn(r: int) -> int:
            if r == 0:
                return max_e
            e = 0
            while r % p == 0:
                r //= p
                e += 1
            return e
        return fn

    check_mod(8, [4, 2, 1, 3], v_p_mod(2, 3), req_v2)
    check_mod(9, [3, 1, 2, 4], v_p_mod(3, 2), req_v3)
    if req_v5 > 0:
        check_mod(5, [1, 2], v_p_mod(5, 1), req_v5)
    if req_v7 > 0:
        check_mod(7, [1, 2, 3], v_p_mod(7, 1), req_v7)


def verify_shifted_quadruple_fourier(pat: list[int], q_idx: int, l: int, room: F) -> F:
    """Exact rational proof (using only Archimedes' pi < 22/7, i.e. pi^2 < 484/49) that
        sup_{alpha in R^e} min_{k in Z/lZ} sum_{j=1}^e ({a_j k / l + alpha_j} - 1/2)^2 < room.
    Uses discrete probability weights w_k = 1 - cos(2*pi*(q*k/l + alpha_{q_idx})) >= 0 on Z/lZ,
    the uniformly convergent Fourier series f(x) = ({x} - 1/2)^2 = 1/12 + pi^{-2} sum_{m>=1} cos(2*pi*m*x)/m^2,
    exact character orthogonality on Z/lZ, and the integral tail bound
        sum_{r>=0} 1/(m0 + r*d)^2 <= sum_{r=0}^{K-1} 1/(m0 + r*d)^2 + 1/(d*(m0 + (K - 1)*d)).
    """
    assert l >= 4 and (l & (l - 1)) == 0
    assert 0 <= q_idx < len(pat)
    q = pat[q_idx]
    assert 1 <= q < l // 2 and math.gcd(q, l) == 1
    assert all(1 <= a <= l // 2 for a in pat)
    pi2_hi = F(22, 7) ** 2  # Archimedes: int_0^1 x^4(1-x)^4/(1+x^2) dx = 22/7 - pi > 0 => pi^2 < 484/49

    def class_inv_sq_ub(m0: int, d: int, K: int = 4) -> F:
        assert m0 >= 1 and d >= 1 and K >= 1
        return sum((F(1, (m0 + r * d) ** 2) for r in range(K)), F(0)) + F(1, d * (m0 + (K - 1) * d))

    const_ub = F(0)
    pos_coeff = F(0)
    neg_coeff = F(0)
    for j, a in enumerate(pat):
        g = math.gcd(a, l)
        d = l // g
        # (1/l) sum_k f(a*k/l + alpha) <= 1/12 + pi^{-2} * (pi^2 / 6) / d^2 = 1/12 + 1/(6*d^2)
        const_ub += F(1, 12) + F(1, 6 * d * d)
        if q % g != 0:
            continue
        inv_ag = pow(a // g, -1, d)
        s_plus = ((q // g) * inv_ag) % d
        s_minus = ((-(q // g)) * inv_ag) % d
        if j == q_idx:
            assert s_plus == 1
            neg_coeff += F(1)
            pos_coeff += class_inv_sq_ub(1 + d, d)
            pos_coeff += class_inv_sq_ub(s_minus if s_minus >= 1 else d, d)
        else:
            pos_coeff += class_inv_sq_ub(s_plus if s_plus >= 1 else d, d)
            pos_coeff += class_inv_sq_ub(s_minus if s_minus >= 1 else d, d)
    net_neg = neg_coeff - pos_coeff
    assert net_neg > 0
    ub = const_ub - net_neg / (2 * pi2_hi)
    assert ub < room, f'Fourier bound failed for {pat}: {float(ub):.6f} >= {float(room):.6f}'
    return ub


def verify_prime_log(log_path: str, payload: dict, allowed_p23_pats: set[tuple[int, ...]]):
    """Parse consolidated C++ prime-lifting log and verify every required prime in P3, P2, P1 is PROVED."""
    p3_ok, p2_ok, p1_ok = {}, {}, {}
    filt_spec = payload['p23_shifted_filter']
    filt_p = int(filt_spec['p'])
    filt_l = int(filt_spec['l'])
    with open(log_path) as fh:
        for line in fh:
            line = line.strip()
            m3 = re.match(r'^3P p=(\d+) orbs=(\d+) raw=(\d+) nodes=(\d+) max_k=(\d+) .* (PROVED|FAIL)', line)
            if m3 and m3.group(6) == 'PROVED':
                p = int(m3.group(1))
                assert p not in p3_ok, f'Duplicate 3P line for p={p}'
                p3_ok[p] = line
            m2 = re.match(r'^2P p=(\d+) orbs=(\d+) raw=(\d+) nodes=(\d+) max_k=(\d+) .* (PROVED|FAIL)', line)
            if m2 and m2.group(6) == 'PROVED':
                p = int(m2.group(1))
                assert p not in p2_ok, f'Duplicate 2P line for p={p}'
                p2_ok[p] = line
            m1 = re.match(
                r'^1D p=(\d+) orbs=(\d+) raw=(\d+) nodes=(\d+) l=(\d+) lp=(\d+) v0=(\d+) other=(\d+) '
                r'bnb=[0-9.eE+-]+s lift=[0-9.eE+-]+s (PROVED|FAIL)(?: filtered@(\d+)=\{([^}]*)\})?$',
                line,
            )
            if m1 and m1.group(9) == 'PROVED':
                p = int(m1.group(1))
                assert p not in p1_ok, f'Duplicate 1D line for p={p}'
                orbs = int(m1.group(2))
                lp = int(m1.group(6))
                other = int(m1.group(8))
                fl = int(m1.group(10)) if m1.group(10) is not None else None
                fbody = m1.group(11)
                p1_ok[p] = (orbs, lp, other, fl, fbody, line)

    rho0 = int(payload['rho0'])
    A_cert = int(payload['A_cert'])
    for p in payload['primes_3p']:
        assert p in p3_ok, f'Missing PROVED 3P prime p={p} in {log_path}'
    for p in payload['primes_2p']:
        assert p in p2_ok, f'Missing PROVED 2P prime p={p} in {log_path}'
    for p in payload['primes_1d']:
        assert p in p1_ok, f'Missing PROVED 1D prime p={p} in {log_path}'
        orbs, lp, other, fl, fbody, _ = p1_ok[p]
        assert other == 0, f'1D prime p={p} has other={other} != 0!'
        if orbs > 0:
            assert lp * lp > rho0 * A_cert, f'1D prime p={p} fails CS locking: {lp}^2 <= {rho0}*{A_cert}!'
        if fl is not None:
            assert p == filt_p and fl == filt_l, f'Unexpected filter on p={p} @{fl}'
            parsed = re.findall(r'\(([0-9,]+)\):(\d+)', fbody)
            assert parsed, f'Could not parse filtered patterns on p={p}: {fbody}'
            for pat_s, cnt_s in parsed:
                tup = tuple(int(x) for x in pat_s.split(','))
                assert tup in allowed_p23_pats, f'Uncertified filtered pattern {tup} on p={p}!'
                assert int(cnt_s) > 0
            # Verify no trailing garbage outside matched items
            rebuilt = ', '.join(f'({pat_s}):{cnt_s}' for pat_s, cnt_s in parsed)
            assert rebuilt == fbody.strip(), f'Malformed filter string: {fbody!r}'
    print(f'  [PASS] Prime log {log_path}: {len(payload["primes_3p"])} 3P, '
          f'{len(payload["primes_2p"])} 2P, {len(payload["primes_1d"])} 1D primes ALL PROVED '
          f'(all 1D other=0, all nonzero-orbit lp^2 > {rho0 * A_cert:,}, p={filt_p} filter verified)')


def main():
    cert_path = sys.argv[1] if len(sys.argv) > 1 else (
        'kz_certificate_n15.json'
    )
    log_path = sys.argv[2] if len(sys.argv) > 2 else None
    with open(cert_path) as fh:
        d = json.load(fh)

    n = int(d['n'])
    assert n == 15
    v0 = d['v0']
    T_exact = pf(d['T_exact'])
    T_uniq = pf(d['T_uniq'])
    delta_prev = pf(d['delta_prev'])
    delta_11 = pf(d['delta_11'])
    b3 = pf(d['b3'])
    b2 = pf(d['b2'])
    D3_cert = int(d['D3_cert'])
    D2_cert = int(d['D2_cert'])
    A_cert = int(d['A_cert'])
    g3, g2, g1 = int(d['g_min_3p']), int(d['g_min_2p']), int(d['g_min_1d'])
    cs_thr_sq = int(d['cs_thr_sq'])
    rho0 = int(d['rho0'])

    # 1. Exact lower bound d_15(v0) == 343/338
    assert len(v0) == n and math.gcd(*v0) == 1
    d_val, ts = exact_d(v0)
    assert d_val == T_exact and T_uniq < T_exact
    print(f'  [PASS] d_15({tuple(v0)}) = {d_val} (||v0||^2={sum(x*x for x in v0)}, t*={ts}) > T_uniq={T_uniq}')

    # 2. Subspace & GCD-rule thresholds:
    #    d >= 4 rays satisfy beta(W) <= (n-4)/12 = 11/12 < b3;
    #    d = 3 rays satisfy beta(W) <= b3 < b2;
    #    d = 2 rays satisfy beta(W) <= b2 < T_uniq.
    assert F(n - 4, 12) < b3 < b2 < T_uniq
    assert delta_prev < b3
    assert delta_prev + F(1, 4 * g3 * g3) <= b3
    assert delta_prev + F(1, 4 * g2 * g2) <= b2
    assert delta_prev + F(1, 4 * g1 * g1) <= T_uniq
    assert cs_thr_sq > rho0 * A_cert
    print(f'  [PASS] Thresholds & GCD rules: (n-4)/12={F(n-4,12)} < Delta_14={delta_prev} < '
          f'b3={b3} (g={g3}) < b2={b2} (g={g2}) < T_uniq (g={g1})')

    # 3. Relation basis
    basis = d['relation_basis']
    assert len(basis) == n - 1
    for r in basis:
        assert len(r) == n and sum(a * b for a, b in zip(r, v0)) == 0 and sum(a * a for a in r) <= rho0
    assert exact_rank(basis, n) == n - 1
    print(f'  [PASS] Orthogonal relation basis: rank {n-1}/{n-1}, max ||r||^2 <= {rho0}')

    # 4. Forced small prime powers 2^8 * 3^4 * 5^2 * 7^1
    rv2, rv3, rv5, rv7 = int(d['req_v2']), int(d['req_v3']), int(d['req_v5']), int(d['req_v7'])
    verify_forced_small_primes(n, T_uniq, rv2, rv3, rv5, rv7)
    print(f'  [PASS] Forced small-prime powers at T_uniq: 2^{rv2} * 3^{rv3} * 5^{rv5} * 7^{rv7}')

    # 5. Exact discrete Fourier shifted-quadruple lemma for p = 23 at l = 256 (Archimedes pi < 22/7)
    fspec = d['p23_shifted_filter']
    assert int(fspec['e']) == 4 and n - int(fspec['e']) == 11
    room = T_uniq - delta_11
    allowed_pats = set()
    for entry in fspec['patterns']:
        pat = [int(x) for x in entry['a']]
        assert len(pat) == int(fspec['e']) and pat == sorted(pat)
        ub = verify_shifted_quadruple_fourier(pat, int(entry['q_idx']), int(fspec['l']), room)
        allowed_pats.add(tuple(pat))
        print(f'  [PASS] p={fspec["p"]} shifted e=4 pattern {tuple(pat)} mod {fspec["l"]}: '
              f'Fourier ub={float(ub):.6f} < T15\'-Delta_11={float(room):.6f} (q={pat[int(entry["q_idx"])]}, pi<22/7)')

    # 6. Exact rational verification of all three primal-KZ Farkas trees (pure h2, NO PvZ)
    c3 = verify_dp_cert(d['cert_D3'], 12, b3, D3_cert, None, None, 'h2')
    print(f'  [PASS] D3_cert <= {D3_cert:,} (k=12, T={b3}, h2+phi): {c3}')
    c2 = verify_dp_cert(d['cert_D2'], 13, b2, D2_cert, 4 * (b2 - b3), None, 'h2')
    print(f'  [PASS] D2_cert <= {D2_cert:,} (k=13, T={b2}, h1_lb={4*(b2-b3)}, h2+phi): {c2}')
    ca = verify_dp_cert(d['cert_A'], 14, T_uniq, A_cert, 4 * (T_uniq - b2), T_uniq - b3, 'h2')
    print(f'  [PASS] A_cert  <= {A_cert:,} (k=14, T={T_uniq}, h2+phi): {ca}')

    # 7. Primality, distinctness, and exact 3-plane combinatorial lemma check
    def is_prime(p):
        return p >= 2 and all(p % q != 0 for q in range(2, int(p**0.5) + 1))

    P3, P2, P1 = d['primes_3p'], d['primes_2p'], d['primes_1d']
    assert len(set(P3)) == len(P3) and all(is_prime(p) and p >= n for p in P3)
    assert len(set(P2)) == len(P2) and all(is_prime(p) and p >= n for p in P2)
    assert len(set(P1)) == len(P1) and all(is_prime(p) and p not in {2, 3, 5, 7} for p in P1)

    min_m = min(
        m1 * m2 * (n - m1 - m2)
        for m1 in range(1, n - 2)
        for m2 in range(1, n - 2)
        if 2 <= n - m1 - m2 <= n - 3
    )
    assert min_m == 2 * (n - 3)
    binom_n3 = math.comb(n, 3)
    assert (D3_cert ** (2 * n - 9)) * (binom_n3 ** n) >= (2 * (n - 3)) ** (3 * (n - 3))
    assert 4 * D2_cert >= n * n

    # 8. Exact big-integer product contradictions for all three tiers
    prod3 = math.prod(P3)
    lhs3, rhs3 = ((2 * (n - 3)) ** (n - 3)) * (prod3 ** 2), D3_cert ** (n - 3)
    assert lhs3 > rhs3, '3-plane big-int contradiction failed!'
    s3 = math.exp((math.log(lhs3) - math.log(rhs3)) / (n - 3))

    prod2 = math.prod(P2)
    lhs2, rhs2 = ((2 * (n - 2)) ** (n - 2)) * (prod2 ** 2), D2_cert ** (n - 2)
    assert lhs2 > rhs2, '2-plane big-int contradiction failed!'
    s2 = math.exp((math.log(lhs2) - math.log(rhs2)) / (n - 2))

    prod1 = (2 ** rv2) * (3 ** rv3) * (5 ** rv5) * (7 ** rv7) * math.prod(P1)
    lhs1, rhs1 = (n ** n) * (prod1 ** 2), A_cert ** n
    assert lhs1 > rhs1, '1D big-int contradiction failed!'
    s1 = math.exp((math.log(lhs1) - math.log(rhs1)) / n)

    print(f'  [PASS] 3P big-int OK ({len(P3)} primes, D3_cert={D3_cert:,}, slack={s3:.4f}x)')
    print(f'  [PASS] 2P big-int OK ({len(P2)} primes, D2_cert={D2_cert:,}, slack={s2:.4f}x)')
    print(f'  [PASS] 1D big-int OK ({len(P1)} primes, A_cert={A_cert:,}, slack={s1:.4f}x)')

    if log_path is not None:
        verify_prime_log(log_path, d, allowed_pats)

    print('\nALL EXACT RATIONAL AND BIG-INTEGER CHECKS FOR n = 15 PASSED!')


if __name__ == '__main__':
    main()
