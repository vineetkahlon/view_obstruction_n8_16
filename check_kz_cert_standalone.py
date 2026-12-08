#!/usr/bin/env python3
"""Minimal, zero-dependency, pure-stdlib exact rational verifier for:
  1. Primal-KZ Farkas box-tree certificates (using ONLY h_{i+1} >= (3/4) h_i,
     Tan-Zhang Lemma 2.2, Lemma 3.1, and Lemma 3.2).
  2. Exact lower bounds d_n(v^(n)) = T_n (complete half-period clipped sweep).
  3. Exact rank-(n-1) short orthogonal relation bases R for v^(n).
  4. Exact forced prime-power divisors 2^a * 3^b from t in {1/2, 1/4, 1/8, 3/8, 1/3, 1/9, 2/9, 4/9}.
  5. Exact rational GCD-rule thresholds Delta_{n-1} + 1/(4*g_min^2) <= threshold.
  6. Exact big-integer product contradictions (zero floating-point operations!).

Imports ONLY Python standard library: fractions, json, math, sys.
"""
import json
import math
import sys
from fractions import Fraction as F


def pf(s: str) -> F:
    """Parse exact rational string 'num/den' or 'int'."""
    return F(s)


def rat_log_bounds(x: F, terms: int = 16):
    """Exact rationals (lo, hi) with lo <= ln(x) <= hi for x > 0.
    Uses x = 2^e * m with m in [2/3, 4/3], ln(2) = 2*ln(4/3) + ln(9/8),
    and ln(m) = 2 * sum_{j=0}^{t-1} z^{2j+1}/(2j+1) + R_t with z = (m-1)/(m+1),
    |R_t| <= 2 * |z|^{2t+1} / ((2t+1)*(1 - z^2)).
    """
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


def matchings(r: int):
    res = set()
    def rec(i, cur):
        res.add(tuple(cur))
        for j in range(i, r - 1):
            rec(j + 2, cur + [j])
    rec(0, [])
    return sorted(res)


def build_polyhedron_minimal(k: int, T: F, h1_lb: F | None):
    """Build exact A, b for A h >= b using ONLY:
      - optional h_0 >= h1_lb (from 2-plane bound: h_0 >= 4*(T - b_2))
      - U_{r, M}(h) >= T - (k - r)/12 for 1 <= r <= k and disjoint adjacent matchings M
      - elementary KZ inequality 4 h_{i+1} - 3 h_i >= 0 for 0 <= i <= k - 2.
    """
    A, b = [], []
    if h1_lb is not None:
        assert h1_lb > 0
        row = [F(0)] * k
        row[0] = F(1)
        A.append(row)
        b.append(h1_lb)
    for r in range(1, k + 1):
        rhs = T - F(k - r, 12)
        if rhs <= 0:
            continue
        for M in matchings(r):
            row = [F(1, 4) if i < r else F(0) for i in range(k)]
            for i in M:
                row[i] -= F(5, 12)
                row[i + 1] += F(5, 12)
            A.append(row)
            b.append(rhs)
    for i in range(k - 1):
        row = [F(0)] * k
        row[i] = F(-3)
        row[i + 1] = F(4)
        A.append(row)
        b.append(F(0))
    return A, b


def verify_kz_cert(cert: dict):
    """Independently verify that every h in R_{>0}^k with A h >= b has prod(h) >= 1 / B_cert."""
    label = cert['label']
    k = int(cert['k'])
    T = pf(cert['T'])
    h1_lb = pf(cert['h1_lb']) if cert['h1_lb'] is not None else None
    B_cert = int(cert['B_cert'])
    assert B_cert >= 1
    A, b = build_polyhedron_minimal(k, T, h1_lb)
    m = len(A)

    # 1. Verify global lower bounds L_glob[i] > 0 from elementary h_0 bound + h_{i+1} >= (3/4) h_i
    #    (or optional dual certificate y >= 0 with y^T A <= e_i^T, y^T b >= L_glob[i]).
    L_glob = [pf(s) for s in cert['L_glob']]
    assert len(L_glob) == k
    for i, proof in enumerate(cert['L_proofs']):
        assert L_glob[i] > 0
        if proof['type'] == 'h0_direct':
            assert i == 0
            lb = h1_lb if h1_lb is not None else 4 * (T - F(k - 1, 12))
            assert lb > 0 and L_glob[0] <= lb
        elif proof['type'] == 'kz_step':
            assert i >= 1 and L_glob[i] <= F(3, 4) * L_glob[i - 1]
        elif proof['type'] == 'dual':
            yA = [F(0)] * k
            yb = F(0)
            for r_idx, y_str in proof['y']:
                yr = pf(y_str)
                assert 0 <= r_idx < m and yr >= 0
                yb += yr * b[r_idx]
                for j in range(k):
                    if A[r_idx][j]:
                        yA[j] += yr * A[r_idx][j]
            for j in range(k):
                assert yA[j] <= (F(1) if j == i else F(0))
            assert L_glob[i] <= yb
        else:
            raise AssertionError(f'unknown L_proof type: {proof["type"]}')

    # 2. Verify global upper bounds U_glob[j]: any h >= L_glob with h_{i+1} >= 3/4 h_i and h_j >= U_glob[j]
    #    automatically satisfies prod(h) >= 1 / B_cert.
    cf = [F(3, 4) ** s for s in range(k)]
    def check_tail_ub(L, j, Uj):
        pref = F(1)
        for i in range(j):
            pref *= L[i]
        tail_c = F(1)
        for s in range(k - j):
            tail_c *= cf[s]
        assert pref * tail_c * (Uj ** (k - j)) * B_cert >= 1

    U_glob = [pf(s) for s in cert['U_glob']]
    assert len(U_glob) == k
    for j in range(k):
        check_tail_ub(L_glob, j, U_glob[j])

    # Exact target: -ln_lo(B_cert) >= -ln(B_cert)
    lnB_lo, _ = rat_log_bounds(F(B_cert), terms=16)
    target_log = -lnB_lo
    log_cache = {}
    def get_log_lo(q: F) -> F:
        if q not in log_cache:
            lo, _ = rat_log_bounds(q, terms=14)
            # Round down slightly to compact rational to keep arithmetic blazing fast
            den = 10**12
            n_lo = (lo.numerator * den) // lo.denominator
            res = F(n_lo, den)
            assert res <= lo
            log_cache[q] = res
        return log_cache[q]

    counts = {'CORNER': 0, 'TAIL_EMPTY': 0, 'INFEAS': 0, 'SECANT': 0, 'SPLIT': 0}

    def check_node(node, L, U):
        # Optional exact upper-bound tightenings using current box L
        if 'tighten' in node:
            U = list(U)
            for j, u_str in node['tighten']:
                uj = pf(u_str)
                assert uj <= U[j]
                check_tail_ub(L, j, uj)
                U[j] = uj
        tp = node['t']
        counts[tp] += 1
        if tp == 'TAIL_EMPTY':
            assert any(L[i] > U[i] for i in range(k))
            return
        if tp == 'CORNER':
            pL = F(1)
            for x in L:
                pL *= x
            assert pL * B_cert >= 1
            return
        if tp == 'INFEAS':
            yA = [F(0)] * k
            yb = F(0)
            for r_idx, y_str in node['y']:
                yr = pf(y_str)
                assert 0 <= r_idx < m and yr >= 0
                yb += yr * b[r_idx]
                row = A[r_idx]
                for j in range(k):
                    if row[j]:
                        yA[j] += yr * row[j]
            rhs_max = sum((yA[j] * U[j] if yA[j] > 0 else yA[j] * L[j] for j in range(k)), F(0))
            assert yb > rhs_max
            return
        if tp == 'SECANT':
            ll = [get_log_lo(L[i]) for i in range(k)]
            lu = [get_log_lo(U[i]) for i in range(k)]
            beta = [(lu[i] - ll[i]) / (U[i] - L[i]) if U[i] > L[i] else F(0) for i in range(k)]
            alpha = sum((ll[i] - beta[i] * L[i] for i in range(k)), F(0))
            yA = [F(0)] * k
            yb = F(0)
            for r_idx, y_str in node['y']:
                yr = pf(y_str)
                assert 0 <= r_idx < m and yr >= 0
                yb += yr * b[r_idx]
                row = A[r_idx]
                for j in range(k):
                    if row[j]:
                        yA[j] += yr * row[j]
            bound = alpha + yb
            for j in range(k):
                diff = beta[j] - yA[j]
                bound += diff * L[j] if diff > 0 else diff * U[j]
            assert bound >= target_log
            return
        if tp == 'SPLIT':
            idx = int(node['i'])
            mid = pf(node['m'])
            assert 0 <= idx < k and L[idx] < mid < U[idx]
            U1 = list(U); U1[idx] = mid
            L2 = list(L); L2[idx] = mid
            check_node(node['l'], L, U1)
            check_node(node['r'], L2, U)
            return
        raise AssertionError(f'unknown node type: {tp}')

    check_node(cert['tree'], L_glob, U_glob)
    print(f"  [PASS] {label:32s}: prod(h) >= 1/{B_cert:,}  {counts}")


def exact_d(v):
    A = sum(x * x for x in v)
    pts = {F(0), F(1, 2)}
    for vi in v:
        assert vi > 0
        for k in range(1, vi):
            t = F(k, vi)
            if t < F(1, 2):
                pts.add(t)
    pts = sorted(pts)
    best = None
    for a, b in zip(pts, pts[1:]):
        mid = (a + b) / 2
        z = [2 * int(vi * mid) + 1 for vi in v]
        vz = sum(vi * zi for vi, zi in zip(v, z))
        zz = sum(zi * zi for zi in z)
        t0 = F(vz, 2 * A)
        tc = a if t0 < a else (b if t0 > b else t0)
        val = sum((vi * tc - F(zi, 2)) ** 2 for vi, zi in zip(v, z))
        if best is None or val < best:
            best = val
    return best


def exact_rank(rows, n):
    M = [[F(x) for x in r] for r in rows]
    rank = 0
    for col in range(n):
        piv = next((r for r in range(rank, len(M)) if M[r][col] != 0), None)
        if piv is None:
            continue
        M[rank], M[piv] = M[piv], M[rank]
        pv = M[rank][col]
        M[rank] = [x / pv for x in M[rank]]
        for r in range(len(M)):
            if r != rank and M[r][col] != 0:
                fac = M[r][col]
                M[r] = [M[r][c] - fac * M[rank][c] for c in range(n)]
        rank += 1
    return rank


def verify_forced_small_primes(n: int, T: F, req_v2: int, req_v3: int, req_v5: int = 0, req_v7: int = 0):
    # t = 1/2, 1/4, 1/8, 3/8 (primitive => odd >= 1)
    for b0 in range(n + 1):
        for b4 in range(n + 1 - b0):
            for b2 in range(n + 1 - b0 - b4):
                odd = n - b0 - b4 - b2
                if odd == 0:
                    continue
                if 3 * b0 + 2 * b4 + b2 >= req_v2:
                    continue
                for b1a in range(odd + 1):
                    b1b = odd - b1a
                    assert not (
                        F(b0 + b4 + b2, 4) > T and
                        F(b0 + b4, 4) + F(odd, 16) > T and
                        F(b0, 4) + F(b2, 16) + F(9 * b1a + b1b, 64) > T and
                        F(b0, 4) + F(b2, 16) + F(b1a + 9 * b1b, 64) > T
                    ), f'forced 2^{req_v2} failed at n={n}: {(b0,b4,b2,b1a,b1b)}'
    # t = 1/3, 1/9, 2/9, 4/9 (primitive => rem >= 1)
    for c0 in range(n):
        for c3 in range(n - c0):
            rem = n - c0 - c3
            if 2 * c0 + c3 >= req_v3:
                continue
            if F(c0 + c3, 4) + F(rem, 36) <= T:
                continue
            for r1 in range(rem + 1):
                for r2 in range(rem + 1 - r1):
                    r4 = rem - r1 - r2
                    assert not (
                        F(c0, 4) + F(c3, 36) + F(49 * r1 + 25 * r2 + r4, 324) > T and
                        F(c0, 4) + F(c3, 36) + F(25 * r1 + r2 + 49 * r4, 324) > T and
                        F(c0, 4) + F(c3, 36) + F(r1 + 49 * r2 + 25 * r4, 324) > T
                    ), f'forced 3^{req_v3} failed at n={n}: {(c0,c3,r1,r2,r4)}'
    # t = 1/5, 2/5 (primitive => rem >= 1; 0 mod 5 -> 1/4, +-1 -> 9/100 & 1/100, +-2 -> 1/100 & 9/100)
    if req_v5 > 0:
        for c0 in range(min(req_v5, n)):
            rem = n - c0
            for r1 in range(rem + 1):
                r2 = rem - r1
                assert not (
                    F(c0, 4) + F(9 * r1 + r2, 100) > T and
                    F(c0, 4) + F(r1 + 9 * r2, 100) > T
                ), f'forced 5^{req_v5} failed at n={n}: {(c0,r1,r2)}'
    # t = 1/7, 2/7, 3/7 (primitive => rem >= 1; 0 mod 7 -> 1/4, +-1,+-2,+-3 -> cycle of 25, 9, 1 / 196)
    if req_v7 > 0:
        for c0 in range(min(req_v7, n)):
            rem = n - c0
            for r1 in range(rem + 1):
                for r2 in range(rem + 1 - r1):
                    r3 = rem - r1 - r2
                    assert not (
                        F(c0, 4) + F(25 * r1 + 9 * r2 + r3, 196) > T and
                        F(c0, 4) + F(9 * r1 + r2 + 25 * r3, 196) > T and
                        F(c0, 4) + F(r1 + 25 * r2 + 9 * r3, 196) > T
                    ), f'forced 7^{req_v7} failed at n={n}: {(c0,r1,r2,r3)}'


def main():
    path = sys.argv[1]
    with open(path) as f:
        data = json.load(f)
    print('=== 1. Pure-stdlib exact rational verification of primal-KZ Farkas box trees ===')
    for cert in data['kz_certs']:
        verify_kz_cert(cert)

    print('\n=== 2. Exact rational verification of algebraic deductions ===')
    for entry in data['dimensions']:
        n = entry['n']
        delta_prev = pf(entry['delta_prev'])
        b2 = pf(entry['b2'])
        T_exact = pf(entry['T_exact'])
        T_uniq = pf(entry['T_uniq'])
        v0 = entry['v0']
        D_cert = int(entry['D_cert'])
        A_cert = int(entry['A_cert'])
        g_min_2p = int(entry['g_min_2p'])
        g_min_1d = int(entry['g_min_1d'])
        primes_2p = entry['primes_2p']
        primes_1d = entry['primes_1d']
        req_v2 = int(entry['req_v2'])
        req_v3 = int(entry['req_v3'])
        req_v5 = int(entry.get('req_v5', 0))
        req_v7 = int(entry.get('req_v7', 0))
        rho0 = int(entry['rho0'])
        basis = entry['relation_basis']

        # Check lower bound d_n(v0) == T_exact > T_uniq
        assert len(v0) == n and math.gcd(*v0) == 1
        assert exact_d(v0) == T_exact and T_exact > T_uniq

        # Check subspace margins (incl. irrational rays: b2 < T_uniq and (n-3)/12 < T_uniq)
        assert delta_prev < b2 < T_uniq
        assert F(n - 3, 12) < T_uniq
        assert delta_prev + F(1, 4 * g_min_2p * g_min_2p) <= b2
        assert delta_prev + F(1, 4 * g_min_1d * g_min_1d) <= T_uniq

        # Check short relation basis R: rank n-1, R @ v0 == 0, max ||r||^2 == rho0
        assert len(basis) == n - 1
        for r in basis:
            assert len(r) == n
            assert sum(a * b for a, b in zip(r, v0)) == 0
            assert sum(a * a for a in r) <= rho0
        assert exact_rank(basis, n) == n - 1

        # Check distinctness & primality of prime sets (disjoint from forced small primes)
        def is_prime(p):
            return p >= 2 and all(p % d != 0 for d in range(2, int(p**0.5) + 1))
        forced_set = {2, 3} | ({5} if req_v5 > 0 else set()) | ({7} if req_v7 > 0 else set())
        assert len(set(primes_2p)) == len(primes_2p) and all(is_prime(p) and p >= n for p in primes_2p)
        assert len(set(primes_1d)) == len(primes_1d) and all(is_prime(p) and p not in forced_set for p in primes_1d)

        # Check exact forced 2^req_v2 * 3^req_v3 * 5^req_v5 * 7^req_v7 at T_uniq
        verify_forced_small_primes(n, T_uniq, req_v2, req_v3, req_v5, req_v7)

        # Check Cauchy-Binet hypothesis D_cert >= n^2 / 4 and EXACT big-int 2-plane contradiction:
        # (2*(n-2))^(n-2) * (prod primes_2p)^2 > D_cert^(n-2)
        assert 4 * D_cert >= n * n
        prod_2p = 1
        for p in primes_2p:
            prod_2p *= p
        lhs_2p = ((2 * (n - 2)) ** (n - 2)) * (prod_2p ** 2)
        rhs_2p = D_cert ** (n - 2)
        assert lhs_2p > rhs_2p, f'2-plane product failed for n={n}'

        # Check EXACT big-int 1D contradiction:
        # n^n * (2^req_v2 * 3^req_v3 * 5^req_v5 * 7^req_v7 * prod primes_1d)^2 > A_cert^n
        prod_1d = (2 ** req_v2) * (3 ** req_v3) * (5 ** req_v5) * (7 ** req_v7)
        for p in primes_1d:
            prod_1d *= p
        lhs_1d = (n ** n) * (prod_1d ** 2)
        rhs_1d = A_cert ** n
        assert lhs_1d > rhs_1d, f'1D product failed for n={n}'

        # Compute exact slack ratios (for display only)
        r2p = math.exp((math.log(lhs_2p) - math.log(rhs_2p)) / (n - 2))
        r1d = math.exp((math.log(lhs_1d) - math.log(rhs_1d)) / n)
        f_str = f'2^{req_v2}*3^{req_v3}' + (f'*5^{req_v5}' if req_v5 > 0 else '') + (f'*7^{req_v7}' if req_v7 > 0 else '')
        print(f"  [PASS] n={n:2d}: d(v0)={T_exact} | rank(R)={n-1}/{n-1} (rho0={rho0}) | "
              f"2P bigint OK (D_cert={D_cert:,}, slack={r2p:.3f}x) | "
              f"1D bigint OK (A_cert={A_cert:,}, {f_str}, slack={r1d:.3f}x)")

    print('\nALL EXACT RATIONAL AND BIG-INTEGER CHECKS PASSED!')


if __name__ == '__main__':
    main()
