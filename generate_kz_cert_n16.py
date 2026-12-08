#!/usr/bin/env python3
"""Generate the complete exact rational 3-tier primal-KZ Farkas certificate for n = 16 (Route B):
  - 3-plane tier (d = 3): b_3 = 211/200 (1.055), k = 13, D_3_cert = 3,800,000   (pvz + phi)
  - 2-plane tier (d = 2): b_2 = 539/500 (1.078), k = 14, D_2_cert = 39,000,000  (pvz + phi, h_0 >= 4*(b_2 - b_3))
  - 1D tier      (d = 1): T_16' = 1007/924 - 10^-6 = 251749769/231000000, k = 15, A_cert = 750,000,000
                          (pvz + phi, h_0 >= 4*(T_16' - b_2), d_2 >= T_16' - b_3)

External KZ inequalities used:
  - Classical: 3 h_i <= 4 h_{i+1}, 2 h_i <= 3 h_{i+2} (Korkine-Zolotarev 1873 / Schnorr 1987 Lemma 2)
  - Pendavingh-van Zwam (2007, SIAM J. Optim. 18(1), Theorems 6.1-6.2; Tan-Zhang arXiv:2611.10782 eq. (19)),
    with positive error terms retained:
      25 h_i + 36 h_{i+1} <= 48 h_{i+2} + (40 + 7/10^6) h_{i+3}
      5 h_i               <= 2 h_{i+3} + (8 + 3/10^4) h_{i+4}
      4 h_i + 3 h_{i+2}   <= 4 h_{i+3} + (8 + 1/20000) h_{i+4}
  - Sharp 2D KZ covering-radius bound phi(t) = 1/(2(1 + sqrt(1 - t))) on [3/4, 1], (1 + t)/4 on [1, inf).

No p = 23 shifted-quadruple filter and no g2_min = 8 filter are needed on Route B.
Every root/slice lower-bound tightening ('L' node) and every leaf ('S', 'I', 'E', 'C') carries an
exact rational Farkas certificate verified independently by check_kz_cert_n16_standalone.py.
"""
import json
import math
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F

import numpy as np
from scipy.optimize import linprog

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import certify_n14_ratio_exact as C


def fs(q: F) -> str:
    return f'{q.numerator}' if q.denominator == 1 else f'{q.numerator}/{q.denominator}'


def primes_in(lo: int, hi: int, skip=()):
    return [
        p for p in range(lo, hi + 1)
        if p not in skip and all(p % d for d in range(2, int(p**0.5) + 1))
    ]


def exact_floor_kth_root(n: int, k: int) -> int:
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
    lhs_target = q.numerator * (scale ** deg)
    den = q.denominator
    t_ceil = (lhs_target + den - 1) // den
    r = exact_floor_kth_root(t_ceil, deg)
    if r ** deg < t_ceil:
        r += 1
    res = F(r + 1, scale)
    assert res ** deg >= q
    return res


def init_global_bounds(k: int, T: F, B_cert: int, h1_lb: F | None, d2_lb: F | None, mode: str):
    cf = C.kz_tail_factors(k, mode)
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
    return cf, d_lb, L_glob


def make_tail_U(k: int, B_cert: int, cf, mode: str):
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
                if U2[j] is None or cand < U2[j]:
                    U2[j] = cand
        for j in range(k - 2, -1, -1):
            if F(4, 3) * U2[j + 1] < U2[j]:
                U2[j] = F(4, 3) * U2[j + 1]
            if mode in ('h2', 'pvz') and j + 2 < k and F(3, 2) * U2[j + 2] < U2[j]:
                U2[j] = F(3, 2) * U2[j + 2]
        return U2
    return tail_U


def make_tighten_exact(k: int, B_cert: int, mode: str, tail_U):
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
            # Direct product upper bound: h_i <= 1 / (B_cert * prod_{j != i} L2[j])
            p_all = F(1)
            for x in L2:
                p_all *= x
            for i in range(k):
                ui = L2[i] / (B_cert * p_all)
                if ui < U2[i]:
                    U2[i] = ui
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
    return tighten_exact


def build_subtree_worker(args):
    """Build an exact rational Farkas subtree on the box derived from (L_in, U_in) at root s=[0, 1/2].
    First performs 2 rounds of exact Farkas LP lower-bound tightening, emitting an 'L' wrapper node
    so the standalone verifier re-derives and checks every tightened lower bound from scratch.
    """
    label, k, Tn, Td, B_cert, h1n, h1d, d2n, d2d, mode, L_in_s, U_in_s, max_nodes = args
    t0 = time.time()
    T = F(Tn, Td)
    h1_lb = F(h1n, h1d) if h1n is not None else None
    d2_lb = F(d2n, d2d) if d2n is not None else None
    nvars = 2 * k
    sm0 = F(1, 4)
    s_lo0 = [F(0)] * (k - 1)
    s_hi0 = [F(1, 2)] * (k - 1)
    cf, d_lb, _ = init_global_bounds(k, T, B_cert, h1_lb, d2_lb, mode)
    tail_U = make_tail_U(k, B_cert, cf, mode)
    tighten_exact = make_tighten_exact(k, B_cert, mode, tail_U)

    L_cur = [F(s) for s in L_in_s]
    U_cur = [F(s) for s in U_in_s]
    L_cur, U_cur, emp = tighten_exact(L_cur, U_cur, s_lo0, s_hi0)
    if emp:
        return label, {'t': 'E'}, {'S': 0, 'I': 0, 'E': 1, 'C': 0, 'R': 0, 'B': 0, 'L': 0}, time.time() - t0

    # 2 rounds of exact Farkas LP lower-bound tightening, recorded explicitly as sequential 'L' steps
    rows0, rhss0 = C.build_dp_system(k, T, h1_lb, mode, s_lo0, s_hi0)
    A_ub0, b_ub0 = C.rows_to_numpy(rows0, rhss0, nvars)
    l_steps = []
    for _it in range(2):
        d_ub0 = []
        acc = F(0)
        for r in range(k):
            acc += U_cur[r] / 4
            d_ub0.append(acc)
        if any(d_lb[r] > d_ub0[r] for r in range(k)):
            break
        L_all0 = L_cur + d_lb
        U_all0 = U_cur + d_ub0
        bnds0 = [(float(L_all0[c]), float(U_all0[c])) for c in range(nvars)]
        round_proofs = []
        new_L = list(L_cur)
        for i in range(k):
            cv = np.zeros(nvars)
            cv[i] = 1.0
            res = linprog(cv, A_ub=A_ub0, b_ub=b_ub0, bounds=bnds0, method='highs')
            if res.status == 0 and res.fun > float(L_cur[i]) + 1e-5:
                yf = np.maximum(0.0, -res.ineqlin.marginals)
                for mden in (10**6, 10**8):
                    nz = [(r, C.compact_rat(float(yf[r]), mden)) for r in range(len(rows0)) if yf[r] > 1e-13]
                    yA = [F(0)] * nvars
                    for r, yr in nz:
                        assert rhss0[r] == 0
                        for col, v in rows0[r].items():
                            yA[col] += yr * v
                    bd = F(0)
                    for c in range(nvars):
                        diff = (F(1) if c == i else F(0)) - yA[c]
                        bd += diff * (L_all0[c] if diff > 0 else U_all0[c])
                    cand = F((bd.numerator * 10**4) // bd.denominator, 10**4)
                    if cand > L_cur[i] and cand <= bd:
                        new_L[i] = cand
                        round_proofs.append([i, fs(cand), [[r, fs(yr)] for r, yr in nz]])
                        break
        if not round_proofs:
            break
        l_steps.append(round_proofs)
        L_cur = new_L
        L_cur, U_cur, emp = tighten_exact(L_cur, U_cur, s_lo0, s_hi0)
        if emp:
            node = {'t': 'E'}
            for rp in reversed(l_steps):
                node = {'t': 'L', 'p': rp, 'c': node}
            return label, node, {'S': 0, 'I': 0, 'E': 1, 'C': 0, 'R': 0, 'B': 0, 'L': len(l_steps)}, time.time() - t0

    target_log = -C.rat_log_lo_fast(F(B_cert), prec_den=10**9)
    target_log_f = -math.log(B_cert)
    lc = {}

    def gll(q: F) -> F:
        v = lc.get(q)
        if v is None:
            v = C.rat_log_lo_fast(q, prec_den=10**9)
            lc[q] = v
        return v

    stats = {'S': 0, 'I': 0, 'E': 0, 'C': 0, 'R': 0, 'B': 0, 'L': len(l_steps)}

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
                    for r, yr in nz:
                        for col, v in rows[r].items():
                            yA[col] += yr * v
                    rhs_max = sum((yA[c] * U_all[c] if yA[c] > 0 else yA[c] * L_all[c] for c in range(nvars)), F(0))
                    if F(0) > rhs_max:
                        stats['I'] += 1
                        return {'t': 'I', 'y': [[r, fs(yr)] for r, yr in nz]}
            hs = [0.5 * (Lf[i] + Uf[i]) for i in range(k)]
            yf_opt = np.ones(len(rows))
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
                    for r, yr in nz:
                        for col, v in rows[r].items():
                            yA[col] += yr * v
                    bd = aex
                    for c in range(nvars):
                        bc = bex[c] if c < k else F(0)
                        diff = bc - yA[c]
                        bd += diff * (L_all[c] if diff > 0 else U_all[c])
                    if bd >= target_log:
                        stats['S'] += 1
                        return {'t': 'S', 'y': [[r, fs(yr)] for r, yr in nz]}
            hs = [float(res.x[i]) for i in range(k)]
            yf_opt = np.maximum(0.0, -res.ineqlin.marginals)

        best_bi, best_bg = -1, -1.0
        for i in range(k):
            if Uf[i] > Lf[i] * (1 + 1e-9):
                xv = min(max(hs[i], Lf[i]), Uf[i])
                g = math.log(xv) - (lL[i] + (lU[i] - lL[i]) * (xv - Lf[i]) / (Uf[i] - Lf[i]))
                if g > best_bg:
                    best_bg = g
                    best_bi = i
        best_ri, best_rg = -1, -1.0
        for i in range(k - 1):
            if float(s_hi[i] - s_lo[i]) < 1e-6:
                continue
            tv = hs[i + 1] / max(hs[i], 1e-12)
            if tv >= 1.0 - 1e-9:
                continue
            al, be = C.phi_secant_exact(s_lo[i], s_hi[i])
            gap = max(0.0, float(al) * hs[i] + float(be) * hs[i + 1] - hs[i] * C.phi_float(tv))
            sc = gap * float(yf_opt[k + i])
            if sc > best_rg:
                best_rg = sc
                best_ri = i

        if best_ri >= 0 and (best_rg > best_bg or best_bi < 0) and best_rg > 1e-9:
            i = best_ri
            tv = min(max(hs[i + 1] / max(hs[i], 1e-12), 0.75), 1.0)
            ss = math.sqrt(max(0.0, 1.0 - tv))
            sm = sm0 if (s_lo[i] == 0 and s_hi[i] == F(1, 2)) else F(round(ss * 32), 32)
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

        assert best_bi >= 0, f'{label}: could not split!'
        bi = best_bi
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
    sub = solve(L_cur, U_cur, s_lo0, s_hi0)
    assert sub is not None, f'Failed to certify {label} within max_nodes={max_nodes}: {stats}'
    node = sub
    for rp in reversed(l_steps):
        node = {'t': 'L', 'p': rp, 'c': node}
    return label, node, stats, time.time() - t0


def build_cert_payload(label: str, k: int, T: F, B_cert: int, h1_lb: F | None,
                       d2_lb: F | None, mode: str, tree: dict, stats: dict):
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
    t_all = time.time()
    v16 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23]
    T_exact = F(1007, 924)
    T_uniq = T_exact - F(1, 10**6)
    assert T_uniq == F(251749769, 231000000)
    delta_prev = F(343, 338)
    b3 = F(211, 200)  # 1055/1000
    b2 = F(539, 500)  # 1078/1000
    D3_cert = 3_800_000
    D2_cert = 39_000_000
    A_cert = 750_000_000
    h1_d2 = 4 * (b2 - b3)
    h1_a = 4 * (T_uniq - b2)
    d2_a = T_uniq - b3

    # Explicit rank-15 norm-3 orthogonal basis for v16 (rho0 = 3)
    rel_pairs = [
        (1, 2, 3), (1, 3, 4), (1, 4, 5), (1, 5, 6), (1, 6, 7),
        (1, 7, 8), (1, 8, 9), (1, 9, 10), (1, 10, 11), (2, 11, 13),
        (2, 13, 15), (2, 15, 17), (2, 17, 19), (4, 19, 23), (2, 3, 5),
    ]
    basis = []
    for a, b, c in rel_pairs:
        assert a + b == c and a != b
        r = [0] * 16
        r[v16.index(a)] = 1
        r[v16.index(b)] = 1
        r[v16.index(c)] = -1
        basis.append(r)

    # Prepare D3, D2, and 6 h_0-sliced A tasks to run in parallel on 8 cores!
    jobs = []
    # 0: D3
    cf3, _, L3 = init_global_bounds(13, b3, D3_cert, None, None, 'pvz')
    U3 = make_tail_U(13, D3_cert, cf3, 'pvz')(L3)
    jobs.append(('D3 <= 3.8M', 13, b3.numerator, b3.denominator, D3_cert,
                 None, None, None, None, 'pvz', [fs(x) for x in L3], [fs(x) for x in U3], 10000))
    # 1: D2
    cf2, _, L2 = init_global_bounds(14, b2, D2_cert, h1_d2, None, 'pvz')
    U2 = make_tail_U(14, D2_cert, cf2, 'pvz')(L2)
    jobs.append(('D2 <= 39M', 14, b2.numerator, b2.denominator, D2_cert,
                 h1_d2.numerator, h1_d2.denominator, None, None, 'pvz',
                 [fs(x) for x in L2], [fs(x) for x in U2], 25000))

    # 2..7: A <= 750M sliced by exact root B-splits on i = 0 (re-deriving exact tightened boxes at each cut!)
    cuts = [F(7, 100), F(12, 100), F(25, 100), F(55, 100), F(85, 100)]
    cfa, _, La = init_global_bounds(15, T_uniq, A_cert, h1_a, d2_a, 'pvz')
    tUa = make_tail_U(15, A_cert, cfa, 'pvz')
    tga = make_tighten_exact(15, A_cert, 'pvz', tUa)
    Ua = tUa(La)
    s_lo_a = [F(0)] * 14
    s_hi_a = [F(1, 2)] * 14
    cur_L, cur_U = La, Ua
    slice_boxes = []
    for cm in cuts:
        L_t, U_t, emp = tga(cur_L, cur_U, s_lo_a, s_hi_a)
        assert not emp and L_t[0] < cm < U_t[0]
        U_left = list(U_t); U_left[0] = cm
        L_right = list(L_t); L_right[0] = cm
        slice_boxes.append((L_t, U_left))
        cur_L, cur_U = L_right, U_t
    slice_boxes.append((cur_L, cur_U))
    for idx, (sL, sU) in enumerate(slice_boxes):
        lbl = f'A750 slice {idx} [{float(sL[0]):.4f},{float(sU[0]):.3f}]'
        jobs.append((lbl, 15, T_uniq.numerator, T_uniq.denominator, A_cert,
                     h1_a.numerator, h1_a.denominator, d2_a.numerator, d2_a.denominator, 'pvz',
                     [fs(x) for x in sL], [fs(x) for x in sU], 60000))

    print('=== Generating exact rational 3-tier primal-KZ certificate for n = 16 (Route B, PvZ+phi) ===', flush=True)
    with ProcessPoolExecutor(max_workers=8) as ex:
        results = list(ex.map(build_subtree_worker, jobs))

    for lbl, _, st, dt in results:
        leaves = st['S'] + st['I'] + st['E'] + st['C']
        print(f'  [CERT] {lbl:32s}: leaves={leaves:6,} {st} ({dt:.2f}s)', flush=True)

    _, tree_d3, st_d3, _ = results[0]
    _, tree_d2, st_d2, _ = results[1]
    # Assemble A <= 750M right-nested B-split tree on i = 0 matching slice_boxes exactly
    tree_a = results[2 + len(cuts)][1]
    st_a = dict(results[2 + len(cuts)][2])
    for idx in range(len(cuts) - 1, -1, -1):
        _, left_tree, left_st, _ = results[2 + idx]
        tree_a = {'t': 'B', 'i': 0, 'm': fs(cuts[idx]), 'c': [left_tree, tree_a]}
        for key in st_a:
            st_a[key] += left_st[key]
        st_a['B'] += 1

    tot_leaves = sum(st['S'] + st['I'] + st['E'] + st['C'] for st in (st_d3, st_d2, st_a))
    print(f'  [TOTAL] D3+D2+A leaves = {tot_leaves:,} (wall={time.time() - t_all:.2f}s)', flush=True)

    payload = {
        'n': 16,
        'route': 'B',
        'v0': v16,
        'T_exact': fs(T_exact),
        'T_uniq': fs(T_uniq),
        'delta_prev': fs(delta_prev),
        'b3': fs(b3),
        'b2': fs(b2),
        'D3_cert': D3_cert,
        'D2_cert': D2_cert,
        'A_cert': A_cert,
        'g_min_3p': 4,
        'g_min_2p': 2,
        'g_min_1d': 2,
        'cs_thr_sq': 2_260_000_000,
        'rho0': 3,
        'req_v2': 8,
        'req_v3': 4,
        'req_v5': 2,
        'req_v7': 1,
        'req_v11': 1,
        'primes_3p': primes_in(41, 113),
        'primes_2p': primes_in(31, 137),
        'primes_1d': primes_in(13, 149),
        'relation_basis': basis,
        'kz_inputs': (
            'Classical 3 h_i <= 4 h_{i+1} and 2 h_i <= 3 h_{i+2} (KZ 1873 / Schnorr 1987 Lemma 2); '
            'Pendavingh-van Zwam (2007, SIAM J. Optim. 18(1), Thms 6.1-6.2; Tan-Zhang arXiv:2611.10782 eq. (19)) '
            'with positive error terms retained: 25 h_i + 36 h_{i+1} <= 48 h_{i+2} + (40 + 7/10^6) h_{i+3}, '
            '5 h_i <= 2 h_{i+3} + (8 + 3/10^4) h_{i+4}, 4 h_i + 3 h_{i+2} <= 4 h_{i+3} + (8 + 1/20000) h_{i+4}; '
            'sharp 2D KZ covering-radius secants phi(t).'
        ),
        'cert_D3': build_cert_payload('n=16 D3 (b3=211/200, pvz+phi)', 13, b3, D3_cert, None, None, 'pvz', tree_d3, st_d3),
        'cert_D2': build_cert_payload('n=16 D2 (b2=539/500 | b3=211/200, pvz+phi)', 14, b2, D2_cert, h1_d2, None, 'pvz', tree_d2, st_d2),
        'cert_A': build_cert_payload("n=16 A  (T16' | b2=539/500, b3=211/200, pvz+phi)", 15, T_uniq, A_cert, h1_a, d2_a, 'pvz', tree_a, st_a),
    }
    out_path = 'kz_certificate_n16.json'
    with open(out_path, 'w') as fh:
        json.dump(payload, fh, separators=(',', ':'))
    print(f'Wrote {out_path} ({os.path.getsize(out_path):,} bytes)', flush=True)


if __name__ == '__main__':
    main()
