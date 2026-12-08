#!/usr/bin/env python3
"""Generate the complete exact rational 3-tier primal-KZ Farkas certificate for n = 14:
  - 3-plane tier (d = 3): b_3 = 9/10,  k = 11, D_3_cert = 800,000   (pure linear Lemma 3.2 + h2)
  - 2-plane tier (d = 2): b_2 = 23/25, k = 12, D_2_cert = 8,500,000 (pure linear Lemma 3.2 + h2, using h_0 >= 4*(b_2 - b_3))
  - 1D tier      (d = 1): T_14' = 7589/8180 - 10^-6, k = 13, A_cert = 95,000,000
                          (h2 + sharp exact-phi(t) 2D KZ secants, using h_0 >= 4*(T_14' - b_2) and d_2 >= T_14' - b_3)

External KZ inequalities used: ONLY classical h_{i+1} >= (3/4) h_i and h_{i+2} >= (2/3) h_i
(Korkine-Zolotarev 1873 / Schnorr 1987 Lemma 2). NO Pendavingh-van Zwam inequalities, NO p = 23 shifted triples!
Outputs: kz_certificate_n14.json (independently verified by check_kz_cert_n14_standalone.py, zero third-party imports).
"""
import json
import math
import os
import sys
import time
from fractions import Fraction as F

import numpy as np
from scipy.optimize import linprog

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import certify_n14_ratio_exact as C


def fs(q: F) -> str:
    return f'{q.numerator}' if q.denominator == 1 else f'{q.numerator}/{q.denominator}'


def build_cert_tree(
    label: str,
    k: int,
    T: F,
    B_cert: int,
    h1_lb: F | None = None,
    d2_lb: F | None = None,
    mode: str = 'h2',
    allow_phi_split: bool = False,
    max_nodes: int = 20000,
):
    """Build exact rational Farkas branch-and-bound certificate tree.
    Each node records ONLY its split/leaf witness; the standalone verifier independently re-derives
    and checks every tightened bound L2, U2 from the parent L, U (never trusts cached bounds).
    """
    t0 = time.time()
    nvars = 2 * k
    s_lo0 = [F(0)] * (k - 1)
    s_hi0 = [F(1, 2)] * (k - 1)
    cf = C.kz_tail_factors(k, mode)
    d_lb = [max(F(0), T - F(k - r, 12)) for r in range(1, k + 1)]
    if d2_lb is not None and d2_lb > d_lb[1]:
        d_lb[1] = d2_lb

    # Global lower bounds L_glob (exact closed-form prefix_sum + h1_lb + KZ chains)
    L_glob = []
    for i in range(k):
        rhs_r = d_lb[i]
        if rhs_r > 0:
            ds = sum((F(1) / cf[s] for s in range(i + 1)), F(0))
            lb = (4 * rhs_r) / ds
            n_fl = (lb.numerator * 10000) // lb.denominator
            lb = F(n_fl, 10000) if n_fl > 0 else lb
        else:
            lb = F(0)
        if i == 0 and h1_lb is not None and h1_lb > lb:
            lb = h1_lb
        if i >= 1 and F(3, 4) * L_glob[i - 1] > lb:
            lb = F(3, 4) * L_glob[i - 1]
        if mode in ('h2', 'pvz') and i >= 2 and F(2, 3) * L_glob[i - 2] > lb:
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
            ua = float(npow) ** (1.0 / deg)
            if U2[j] is None or ua < float(U2[j]) * 0.95:
                cand = F(math.ceil(ua * 100) + 1, 100)
                while cand ** deg < npow:
                    cand += F(1, 100)
                if U2[j] is None or cand < U2[j]:
                    U2[j] = cand
        for j in range(k - 2, -1, -1):
            if F(4, 3) * U2[j + 1] < U2[j]:
                U2[j] = F(4, 3) * U2[j + 1]
            if mode in ('h2', 'pvz') and j + 2 < k and F(3, 2) * U2[j + 2] < U2[j]:
                U2[j] = F(3, 2) * U2[j + 2]
        return U2

    U_glob = tail_U(L_glob)
    target_log = -C.rat_log_lo_fast(F(B_cert), prec_den=10**9)
    target_log_f = -math.log(B_cert)
    lc = {}

    def gll(q: F) -> F:
        v = lc.get(q)
        if v is None:
            v = C.rat_log_lo_fast(q, prec_den=10**9)
            lc[q] = v
        return v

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
            if mode in ('h2', 'pvz'):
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
                    L2[i] = cand if cand > L[i] else L[i]
                if U2[i].denominator > 10**6:
                    cand = F(-((-U2[i].numerator * 10**5) // U2[i].denominator), 10**5)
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

    stats = {'S': 0, 'I': 0, 'E': 0, 'C': 0, 'R': 0, 'B': 0}

    def solve(L, U, s_lo, s_hi):
        if sum(stats.values()) >= max_nodes:
            return None
        L2, U2, emp = tighten_exact(L, U, s_lo, s_hi)
        if emp:
            stats['E'] += 1
            return {'t': 'E'}
        pL = F(1)
        for x in L2:
            pL *= x
        if pL * B_cert >= 1:
            stats['C'] += 1
            return {'t': 'C'}
        d_ub = []
        acc = F(0)
        for r in range(k):
            acc += U2[r] / 4
            d_ub.append(acc)
        if any(d_lb[r] > d_ub[r] for r in range(k)):
            stats['E'] += 1
            return {'t': 'E'}

        L_all = L2 + d_lb
        U_all = U2 + d_ub
        rows, rhss = C.build_dp_system(k, T, h1_lb, mode, s_lo, s_hi)
        A_ub, b_ub = C.rows_to_numpy(rows, rhss, nvars)
        Lf = [float(x) for x in L2]
        Uf = [float(x) for x in U2]
        lL = [math.log(x) for x in Lf]
        lU = [math.log(x) for x in Uf]
        c_vec = np.zeros(nvars, dtype=np.float64)
        af = 0.0
        for i in range(k):
            bi = (lU[i] - lL[i]) / (Uf[i] - Lf[i]) if Uf[i] > Lf[i] else 0.0
            c_vec[i] = bi
            af += lL[i] - bi * Lf[i]
        bnds = [(float(L_all[c]), float(U_all[c])) for c in range(nvars)]
        res = linprog(c_vec, A_ub=A_ub, b_ub=b_ub, bounds=bnds, method='highs')

        if res.status == 2:
            m = len(rows)
            r1 = linprog(
                np.array([0.0] * nvars + [1.0]),
                A_ub=np.hstack([A_ub, -np.ones((m, 1))]),
                b_ub=b_ub,
                bounds=bnds + [(0.0, None)],
                method='highs',
            )
            if r1.status == 0 and r1.fun > 1e-11:
                yf = np.maximum(0.0, -r1.ineqlin.marginals)
                for mden in (10**5, 10**7, 10**9):
                    nz = [(r, C.compact_rat(float(yf[r]), mden)) for r in range(m) if yf[r] > 1e-13]
                    yA = [F(0)] * nvars
                    yb = F(0)
                    for r, yr in nz:
                        yb += yr * rhss[r]
                        for col, v in rows[r].items():
                            yA[col] += yr * v
                    rhs_max = sum((yA[c] * U_all[c] if yA[c] > 0 else yA[c] * L_all[c] for c in range(nvars)), F(0))
                    if yb > rhs_max:
                        stats['I'] += 1
                        return {'t': 'I', 'y': [[r, fs(yr)] for r, yr in nz]}
            hs = [0.5 * (Lf[i] + Uf[i]) for i in range(k)]
            yf_opt = None
        else:
            lb_f = af + float(res.fun)
            if lb_f > target_log_f + 1e-7:
                ll = [gll(L2[i]) for i in range(k)]
                lu = [gll(U2[i]) for i in range(k)]
                bex = [(lu[i] - ll[i]) / (U2[i] - L2[i]) if U2[i] > L2[i] else F(0) for i in range(k)]
                aex = sum((ll[i] - bex[i] * L2[i] for i in range(k)), F(0))
                yf = np.maximum(0.0, -res.ineqlin.marginals)
                for mden in (10**5, 10**7, 10**9):
                    nz = [(r, C.compact_rat(float(yf[r]), mden)) for r in range(len(rows)) if yf[r] > 1e-13]
                    yA = [F(0)] * nvars
                    yb = F(0)
                    for r, yr in nz:
                        yb += yr * rhss[r]
                        for col, v in rows[r].items():
                            yA[col] += yr * v
                    bd = aex + yb
                    for c in range(nvars):
                        bc = bex[c] if c < k else F(0)
                        diff = bc - yA[c]
                        bd += diff * L_all[c] if diff > 0 else diff * U_all[c]
                    if bd >= target_log:
                        stats['S'] += 1
                        return {'t': 'S', 'y': [[r, fs(yr)] for r, yr in nz]}
            hs = [float(res.x[i]) for i in range(k)]
            yf_opt = np.maximum(0.0, -res.ineqlin.marginals)

        pt_log = sum(math.log(max(x, 1e-15)) for x in hs)
        if allow_phi_split and pt_log <= target_log_f + 1e-4:
            best_i = -1
            best_g = -1.0
            for i in range(k - 1):
                if float(s_hi[i] - s_lo[i]) < 1e-4:
                    continue
                tv = hs[i + 1] / max(hs[i], 1e-12)
                if tv >= 1.0 - 1e-8:
                    continue
                al, be = C.phi_secant_exact(s_lo[i], s_hi[i])
                gap = max(0.0, float(al) * hs[i] + float(be) * hs[i + 1] - hs[i] * C.phi_float(tv))
                sc = gap * max(float(yf_opt[k + i]) if yf_opt is not None else 1.0, 1e-3)
                if sc > best_g:
                    best_g = sc
                    best_i = i
            if best_i >= 0 and best_g > 1e-9:
                i = best_i
                tv = min(max(hs[i + 1] / max(hs[i], 1e-12), 0.75), 1.0)
                ss = math.sqrt(max(0.0, 1.0 - tv))
                sm = F(3, 16) if (s_lo[i] == 0 and s_hi[i] == F(1, 2)) else F(round(ss * 64), 64)
                if not (s_lo[i] < sm < s_hi[i]):
                    sm = (s_lo[i] + s_hi[i]) / 2
                stats['R'] += 1
                sh1 = list(s_hi); sh1[i] = sm
                sl2 = list(s_lo); sl2[i] = sm
                c1 = solve(L2, U2, s_lo, sh1)
                if c1 is None:
                    return None
                c2 = solve(L2, U2, sl2, s_hi)
                if c2 is None:
                    return None
                return {'t': 'R', 'i': i, 'm': fs(sm), 'c': [c1, c2]}

        bi = max(
            range(k),
            key=lambda i: (
                math.log(min(max(hs[i], Lf[i]), Uf[i]))
                - (lL[i] + (lU[i] - lL[i]) * (min(max(hs[i], Lf[i]), Uf[i]) - Lf[i]) / (Uf[i] - Lf[i]))
            )
            if Uf[i] > Lf[i] * (1 + 1e-7)
            else -1.0,
        )
        lf, uf = Lf[bi], Uf[bi]
        mf = hs[bi] if (lf + 0.15 * (uf - lf) < hs[bi] < uf - 0.15 * (uf - lf)) else math.sqrt(lf * uf)
        mid = F(mf).limit_denominator(500)
        if not (L2[bi] < mid < U2[bi]):
            mid = (L2[bi] + U2[bi]) / 2
        stats['B'] += 1
        U1 = list(U2); U1[bi] = mid
        Lr = list(L2); Lr[bi] = mid
        c1 = solve(L2, U1, s_lo, s_hi)
        if c1 is None:
            return None
        c2 = solve(Lr, U2, s_lo, s_hi)
        if c2 is None:
            return None
        return {'t': 'B', 'i': bi, 'm': fs(mid), 'c': [c1, c2]}

    sys.setrecursionlimit(20000)
    tree = solve(L_glob, U_glob, s_lo0, s_hi0)
    dt = time.time() - t0
    assert tree is not None, f'Failed to certify {label} within max_nodes={max_nodes}: {stats}'
    leaves = stats['S'] + stats['I'] + stats['E'] + stats['C']
    print(f'  [CERT] {label:40s}: <= {B_cert:11,} | leaves={leaves:,} {stats} ({dt:.2f}s)', flush=True)
    return {
        'label': label,
        'k': k,
        'T': fs(T),
        'h1_lb': fs(h1_lb) if h1_lb is not None else None,
        'd2_lb': fs(d2_lb) if d2_lb is not None else None,
        'mode': mode,
        'B_cert': B_cert,
        'stats': stats,
        'tree': tree,
    }


def main():
    v14 = [1, 2, 4, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23]
    T_exact = F(7589, 8180)
    T_uniq = T_exact - F(1, 10**6)
    assert T_uniq == F(379449591, 409000000)
    delta_prev = F(205, 241)
    b3 = F(9, 10)
    b2 = F(23, 25)

    # Explicit rank-13 norm-3 orthogonal basis for v14 (rho0 = 3)
    rel_pairs = [
        (1, 6, 7), (1, 7, 8), (1, 8, 9), (1, 9, 10), (1, 10, 11),
        (2, 4, 6), (2, 6, 8), (2, 11, 13), (2, 13, 15), (2, 15, 17),
        (2, 17, 19), (4, 6, 10), (4, 19, 23),
    ]
    basis = []
    for a, b, c in rel_pairs:
        r = [0] * 14
        r[v14.index(a)] = 1
        r[v14.index(b)] = 1
        r[v14.index(c)] = -1
        basis.append(r)

    def primes_in(lo, hi, skip=()):
        return [p for p in range(lo, hi + 1) if p not in skip and all(p % d for d in range(2, int(p**0.5) + 1))]

    print('=== Generating exact rational 3-tier primal-KZ certificate for n = 14 ===')
    cert_d3 = build_cert_tree('n=14 D3 (b3=9/10, h2)', 11, b3, 800_000, None, None, 'h2', False)
    cert_d2 = build_cert_tree('n=14 D2 (b2=23/25 | b3=9/10, h2)', 12, b2, 8_500_000, 4 * (b2 - b3), None, 'h2', False)
    cert_a = build_cert_tree(
        'n=14 A  (T14\' | b2=23/25, b3=9/10, h2+phi)',
        13,
        T_uniq,
        95_000_000,
        4 * (T_uniq - b2),
        T_uniq - b3,
        'h2',
        True,
        max_nodes=20000,
    )

    payload = {
        'n': 14,
        'v0': v14,
        'T_exact': fs(T_exact),
        'T_uniq': fs(T_uniq),
        'delta_prev': fs(delta_prev),
        'b3': fs(b3),
        'b2': fs(b2),
        'D3_cert': 800_000,
        'D2_cert': 8_500_000,
        'A_cert': 95_000_000,
        'g_min_3p': 4,
        'g_min_2p': 2,
        'g_min_1d': 2,
        'cs_thr_sq': 450_000_000,
        'rho0': 3,
        'req_v2': 7,
        'req_v3': 4,
        'req_v5': 2,
        'req_v7': 1,
        'primes_3p': primes_in(19, 83),
        'primes_2p': primes_in(19, 103, skip=(23,)),
        'primes_1d': primes_in(11, 113, skip=(17, 23)),
        'relation_basis': basis,
        'kz_inputs': 'h_{i+1} >= (3/4) h_i and h_{i+2} >= (2/3) h_i (no Pendavingh-van Zwam); exact 2D KZ secant phi(t) for A_cert',
        'cert_D3': cert_d3,
        'cert_D2': cert_d2,
        'cert_A': cert_a,
    }
    out_path = 'kz_certificate_n14.json'
    with open(out_path, 'w') as fh:
        json.dump(payload, fh, separators=(',', ':'))
    import os
    print(f'Wrote {out_path} ({os.path.getsize(out_path):,} bytes)')


if __name__ == '__main__':
    main()
