#!/usr/bin/env python3
"""Generate complete exact rational primal-KZ Farkas box-tree certificates (using ONLY
h_{i+1} >= (3/4) h_i, Tan-Zhang Lemma 2.2, Lemma 3.1, Lemma 3.2) and save them to JSON
for independent verification by check_kz_cert_standalone.py (zero-scipy, pure stdlib).
"""
import itertools
import json
import math
import time
from fractions import Fraction as F

import numpy as np
from scipy.optimize import linprog


def fs(q: F) -> str:
    return f'{q.numerator}' if q.denominator == 1 else f'{q.numerator}/{q.denominator}'


def rat_log_bounds(x: F, terms: int = 14):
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
        m /= 2; e += 1
    while m < F(2, 3):
        m *= 2; e -= 1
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
    A, b = [], []
    if h1_lb is not None:
        assert h1_lb > 0
        row = [F(0)] * k; row[0] = F(1)
        A.append(row); b.append(h1_lb)
    for r in range(1, k + 1):
        rhs = T - F(k - r, 12)
        if rhs <= 0:
            continue
        for M in matchings(r):
            row = [F(1, 4) if i < r else F(0) for i in range(k)]
            for i in M:
                row[i] -= F(5, 12)
                row[i + 1] += F(5, 12)
            A.append(row); b.append(rhs)
    for i in range(k - 1):
        row = [F(0)] * k; row[i] = F(-3); row[i + 1] = F(4)
        A.append(row); b.append(F(0))
    return A, b


def compact_rat(x: float, max_den: int = 10**5) -> F:
    if x <= 0.0:
        return F(0)
    return F(x).limit_denominator(max_den)


def build_kz_cert(label: str, k: int, T: F, B_cert: int, h1_lb: F | None = None):
    t0 = time.time()
    A_ex, b_ex = build_polyhedron_minimal(k, T, h1_lb)
    m = len(A_ex)
    A_ub = np.array([[-float(x) for x in row] for row in A_ex], dtype=np.float64)
    b_ub = np.array([-float(x) for x in b_ex], dtype=np.float64)

    L_glob, L_proofs = [], []
    for i in range(k):
        c_vec = np.zeros(k); c_vec[i] = 1.0
        res = linprog(c_vec, A_ub=A_ub, b_ub=b_ub, bounds=[(0.0, None)] * k, method='highs')
        assert res.status == 0 and res.fun > 1e-12
        y_f = np.maximum(0.0, -res.ineqlin.marginals)
        nz = [(r, compact_rat(float(y_f[r]), 10**5)) for r in range(m) if y_f[r] > 1e-12]
        yA = [F(0)] * k
        for r, yr in nz:
            for j in range(k):
                if A_ex[r][j]:
                    yA[j] += yr * A_ex[r][j]
        if all(yA[j] <= (F(1) if j == i else F(0)) for j in range(k)):
            yb = sum((yr * b_ex[r] for r, yr in nz), F(0))
            lb = F(math.floor(float(yb) * 10000), 10000)
            while lb > yb:
                lb -= F(1, 10000)
            if lb > 0:
                L_glob.append(lb)
                L_proofs.append({'type': 'dual', 'y': [[r, fs(yr)] for r, yr in nz]})
                continue
        if i == 0:
            lb = h1_lb if h1_lb is not None else 4 * (T - F(k - 1, 12))
            assert lb > 0
            L_glob.append(lb)
            L_proofs.append({'type': 'h0_direct'})
        else:
            L_glob.append(F(3, 4) * L_glob[i - 1])
            L_proofs.append({'type': 'kz_step'})

    cf = [F(3, 4) ** s for s in range(k)]
    U_glob = []
    for j in range(k):
        pref = F(1)
        for i in range(j):
            pref *= L_glob[i]
        tail_c = F(1)
        for s in range(k - j):
            tail_c *= cf[s]
        need_pow = F(1) / (B_cert * pref * tail_c)
        deg = k - j
        u_rat = F(math.ceil(float(need_pow) ** (1.0 / deg) * 100) + 1, 100)
        while u_rat ** deg < need_pow:
            u_rat += F(1, 100)
        U_glob.append(u_rat)

    lnB_lo, _ = rat_log_bounds(F(B_cert), terms=16)
    target_log = -lnB_lo
    log_cache = {}
    def get_log_lo(q: F) -> F:
        if q not in log_cache:
            lo, _ = rat_log_bounds(q, terms=14)
            den = 10**12
            res = F((lo.numerator * den) // lo.denominator, den)
            assert res <= lo
            log_cache[q] = res
        return log_cache[q]

    stats = {'CORNER': 0, 'TAIL_EMPTY': 0, 'INFEAS': 0, 'SECANT': 0, 'SPLIT': 0}

    def solve(L, U):
        tighten = []
        U2 = list(U)
        for j in range(k):
            pref = F(1)
            for i in range(j):
                pref *= L[i]
            tail_c = F(1)
            for s in range(k - j):
                tail_c *= cf[s]
            need_pow = F(1) / (B_cert * pref * tail_c)
            deg = k - j
            u_approx = float(need_pow) ** (1.0 / deg)
            if u_approx < float(U2[j]) * 0.95:
                cand = F(math.ceil(u_approx * 100) + 1, 100)
                if cand < U2[j] and cand ** deg >= need_pow:
                    U2[j] = cand
                    tighten.append([j, fs(cand)])
        U = U2
        def wrap(d):
            if tighten:
                d['tighten'] = tighten
            return d

        if any(L[i] > U[i] for i in range(k)):
            stats['TAIL_EMPTY'] += 1
            return wrap({'t': 'TAIL_EMPTY'})

        pL = F(1)
        for x in L:
            pL *= x
        if pL * B_cert >= 1:
            stats['CORNER'] += 1
            return wrap({'t': 'CORNER'})

        Lf = [float(x) for x in L]
        Uf = [float(x) for x in U]
        lL = [math.log(x) for x in Lf]
        lU = [math.log(x) for x in Uf]
        beta_f = np.array([(lU[i] - lL[i]) / (Uf[i] - Lf[i]) if Uf[i] > Lf[i] else 0.0 for i in range(k)])
        alpha_f = sum(lL[i] - beta_f[i] * Lf[i] for i in range(k))
        bnds = list(zip(Lf, Uf))
        res = linprog(beta_f, A_ub=A_ub, b_ub=b_ub, bounds=bnds, method='highs')
        if res.status == 2:
            A_p1 = np.hstack([A_ub, -np.ones((m, 1))])
            c_p1 = np.zeros(k + 1); c_p1[k] = 1.0
            r1 = linprog(c_p1, A_ub=A_p1, b_ub=b_ub, bounds=bnds + [(0.0, None)], method='highs')
            if r1.status == 0 and r1.fun > 1e-10:
                yf = np.maximum(0.0, -r1.ineqlin.marginals)
                nz = [(r, compact_rat(float(yf[r]), 10**5)) for r in range(m) if yf[r] > 1e-12]
                yA = [F(0)] * k
                yb = F(0)
                for r, yr in nz:
                    yb += yr * b_ex[r]
                    for j in range(k):
                        if A_ex[r][j]:
                            yA[j] += yr * A_ex[r][j]
                rhs_max = sum((yA[j] * U[j] if yA[j] > 0 else yA[j] * L[j] for j in range(k)), F(0))
                if yb > rhs_max:
                    stats['INFEAS'] += 1
                    return wrap({'t': 'INFEAS', 'y': [[r, fs(yr)] for r, yr in nz]})
            hstar = np.array([0.5 * (Lf[i] + Uf[i]) for i in range(k)])
        elif res.status == 0:
            if alpha_f + res.fun > -math.log(B_cert) + 1e-7:
                ll = [get_log_lo(L[i]) for i in range(k)]
                lu = [get_log_lo(U[i]) for i in range(k)]
                beta_ex = [(lu[i] - ll[i]) / (U[i] - L[i]) if U[i] > L[i] else F(0) for i in range(k)]
                alpha_ex = sum((ll[i] - beta_ex[i] * L[i] for i in range(k)), F(0))
                yf = np.maximum(0.0, -res.ineqlin.marginals)
                nz = [(r, compact_rat(float(yf[r]), 10**5)) for r in range(m) if yf[r] > 1e-12]
                yA = [F(0)] * k
                yb = F(0)
                for r, yr in nz:
                    yb += yr * b_ex[r]
                    for j in range(k):
                        if A_ex[r][j]:
                            yA[j] += yr * A_ex[r][j]
                bound_ex = alpha_ex + yb
                for j in range(k):
                    diff = beta_ex[j] - yA[j]
                    bound_ex += diff * L[j] if diff > 0 else diff * U[j]
                if bound_ex >= target_log:
                    stats['SECANT'] += 1
                    return wrap({'t': 'SECANT', 'y': [[r, fs(yr)] for r, yr in nz]})
            hstar = res.x
        else:
            hstar = np.array([0.5 * (Lf[i] + Uf[i]) for i in range(k)])

        best_i = -1; best_gap = -1.0
        for i in range(k):
            lf, uf = Lf[i], Uf[i]
            if uf <= lf * (1 + 1e-7):
                continue
            hs = min(max(float(hstar[i]), lf), uf)
            sec = lL[i] + (lU[i] - lL[i]) * (hs - lf) / (uf - lf)
            gap = math.log(hs) - sec
            if gap < 1e-9:
                gap = 0.02 * ((lU[i] - lL[i]) ** 2)
            if gap > best_gap:
                best_gap = gap; best_i = i
        assert best_i >= 0
        lf, uf = Lf[best_i], Uf[best_i]
        hs = float(hstar[best_i])
        mid_f = hs if lf + 0.15 * (uf - lf) < hs < uf - 0.15 * (uf - lf) else math.sqrt(lf * uf)
        mid = F(mid_f).limit_denominator(1000)
        if not (L[best_i] < mid < U[best_i]):
            mid = (L[best_i] + U[best_i]) / 2
        U1 = list(U); U1[best_i] = mid
        L2 = list(L); L2[best_i] = mid
        stats['SPLIT'] += 1
        return wrap({'t': 'SPLIT', 'i': best_i, 'm': fs(mid), 'l': solve(L, U1), 'r': solve(L2, U)})

    tree = solve(L_glob, U_glob)
    dt = time.time() - t0
    print(f'Generated {label:32s}: <= {B_cert:,}  {stats}  ({dt:.2f}s)')
    return {
        'label': label,
        'k': k,
        'T': fs(T),
        'h1_lb': fs(h1_lb) if h1_lb is not None else None,
        'B_cert': B_cert,
        'L_glob': [fs(x) for x in L_glob],
        'L_proofs': L_proofs,
        'U_glob': [fs(x) for x in U_glob],
        'tree': tree,
    }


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


def find_basis(v, extra_rows=()):
    n = len(v)
    cands = []
    for i, j in itertools.combinations(range(n), 2):
        if v[i] == v[j]:
            r = [0] * n; r[i] = 1; r[j] = -1
            cands.append((2, r))
    for i, j in itertools.combinations(range(n), 2):
        s = v[i] + v[j]
        for k in range(n):
            if k != i and k != j and v[k] == s:
                r = [0] * n; r[i] = 1; r[j] = 1; r[k] = -1
                cands.append((3, r))
    for r in extra_rows:
        cands.append((sum(x * x for x in r), list(r)))
    cands.sort(key=lambda x: x[0])
    basis = []
    rho0 = 0
    for ns, r in cands:
        assert sum(a * b for a, b in zip(r, v)) == 0
        if exact_rank(basis + [r], n) > len(basis):
            basis.append(r)
            rho0 = max(rho0, ns)
            if len(basis) == n - 1:
                break
    assert len(basis) == n - 1
    return rho0, basis


def main():
    eps = F(1, 10**6)
    configs = [
        {
            'n': 8, 'delta_prev': F(73, 180), 'b2': F(23, 50),
            'T_exact': F(8, 17), 'T_uniq': F(8, 17) - eps,
            'v0': [1, 2, 3, 4, 5, 7, 9, 11], 'extra': [],
            'D_cert': 3000, 'A_cert': 40000, 'g_min_2p': 4, 'g_min_1d': 2,
            'req_v2': 3, 'req_v3': 2,
            'primes_2p': [11, 13, 17, 19, 23, 29],
            'primes_1d': [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41],
        },
        {
            'n': 9, 'delta_prev': F(8, 17), 'b2': F(53, 100),
            'T_exact': F(1087, 1980), 'T_uniq': F(1087, 1980) - eps,
            'v0': [2, 3, 5, 7, 8, 11, 13, 15, 18],
            'extra': [[-1, 1, -1, -1, 0, 1, 0, 0, 0]],  # -2+3-5-7+11 = 0, norm^2 = 5
            'D_cert': 12000, 'A_cert': 100000, 'g_min_2p': 4, 'g_min_1d': 2,
            'req_v2': 4, 'req_v3': 2,
            'primes_2p': [13, 17, 19, 23, 29, 31, 37, 41],
            'primes_1d': [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47],
        },
        {
            'n': 10, 'delta_prev': F(1087, 1980), 'b2': F(3, 5),
            'T_exact': F(7, 11), 'T_uniq': F(7, 11) - eps,
            'v0': [1, 1, 2, 3, 4, 5, 6, 7, 8, 9], 'extra': [],
            'D_cert': 38000, 'A_cert': 160000, 'g_min_2p': 4, 'g_min_1d': 2,
            'req_v2': 5, 'req_v3': 2,
            'primes_2p': [19, 23, 29, 31, 37, 41, 43, 47, 53],
            'primes_1d': [5, 7, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59],
        },
        {
            'n': 11, 'delta_prev': F(7, 11), 'b2': F(17, 25),
            'T_exact': F(83, 119), 'T_uniq': F(83, 119) - eps,
            'v0': [1, 3, 4, 5, 6, 7, 10, 11, 13, 16, 17], 'extra': [],
            'D_cert': 170000, 'A_cert': 1800000, 'g_min_2p': 4, 'g_min_1d': 4,
            'req_v2': 4, 'req_v3': 2, 'req_v5': 0,
            'primes_2p': [13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59],
            'primes_1d': [5, 7, 11, 13, 17, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73],
        },
        {
            'n': 12, 'delta_prev': F(83, 119), 'b2': F(19, 25),
            'T_exact': F(109, 141), 'T_uniq': F(109, 141) - eps,
            'v0': [1, 2, 3, 5, 7, 8, 9, 10, 11, 12, 13, 19], 'extra': [],
            'D_cert': 1000000, 'A_cert': 14500000, 'g_min_2p': 2, 'g_min_1d': 2,
            'req_v2': 7, 'req_v3': 3, 'req_v5': 2, 'req_v7': 0,
            'primes_2p': [17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73],
            'primes_1d': [7, 11, 13, 17, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89],
        },
        {
            'n': 13, 'delta_prev': F(109, 141), 'b2': F(21, 25),
            'T_exact': F(205, 241), 'T_uniq': F(205, 241) - eps,
            'v0': [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 17], 'extra': [],
            'D_cert': 13000000, 'A_cert': 110000000, 'g_min_2p': 2, 'g_min_1d': 2,
            'req_v2': 7, 'req_v3': 4, 'req_v5': 2, 'req_v7': 1,
            'primes_2p': [17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97],
            'primes_1d': [11, 13, 17, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107],
        },
    ]
    kz_certs = []
    dims = []
    for c in configs:
        n = c['n']
        kz_certs.append(build_kz_cert(f'n={n} D_max (b2={fs(c["b2"])})', n - 2, c['b2'], c['D_cert']))
        kz_certs.append(build_kz_cert(
            f'n={n} A_max uniq (b2={fs(c["b2"])})',
            n - 1, c['T_uniq'], c['A_cert'],
            h1_lb=4 * (c['T_uniq'] - c['b2']),
        ))
        rho0, basis = find_basis(c['v0'], c['extra'])
        dims.append({
            'n': n,
            'delta_prev': fs(c['delta_prev']),
            'b2': fs(c['b2']),
            'T_exact': fs(c['T_exact']),
            'T_uniq': fs(c['T_uniq']),
            'v0': c['v0'],
            'D_cert': c['D_cert'],
            'A_cert': c['A_cert'],
            'g_min_2p': c['g_min_2p'],
            'g_min_1d': c['g_min_1d'],
            'req_v2': c['req_v2'],
            'req_v3': c['req_v3'],
            'req_v5': c.get('req_v5', 0),
            'req_v7': c.get('req_v7', 0),
            'rho0': rho0,
            'cs_thr_sq': rho0 * c['A_cert'],
            'relation_basis': basis,
            'primes_2p': c['primes_2p'],
            'primes_1d': c['primes_1d'],
        })

    out_path = 'kz_certificates_n8_n13.json'
    with open(out_path, 'w') as f:
        json.dump({'kz_certs': kz_certs, 'dimensions': dims}, f, separators=(',', ':'))
    print(f'Wrote {out_path}')


if __name__ == '__main__':
    main()
