#!/usr/bin/env python3
"""Exact rational ratio-splitting Farkas certifier for primal-KZ bounds using the
sharp 2D Korkine-Zolotarev covering-radius bound rho_2^2(h_i, h_{i+1}) <= h_i * phi(h_{i+1}/h_i):

    phi(t) = 1 / (2 * (1 + sqrt(1 - t)))   for 3/4 <= t <= 1,
    phi(t) = (1 + t) / 4                   for t >= 1.

Compact DP formulation: variables x = (h_0..h_{k-1}, d_1..d_k) (2k variables, ~4k rows).
For each adjacent pair i in {0..k-2}, we maintain exact rational bounds 0 <= s_lo[i] < s_hi[i] <= 1/2
representing:
    h_{i+1} >= (1 - s_hi[i]^2) * h_i,
    h_{i+1} <= (1 - s_lo[i]^2) * h_i   (only when s_lo[i] > 0; when s_lo[i] == 0, t is unbounded above).

Since phi is strictly convex on [3/4, 1], on [1 - s_hi^2, 1 - s_lo^2] (and on [1 - s_hi^2, inf)
when s_lo == 0, because beta = 1/(2*s_hi*(1+s_hi)) >= 2/3 > 1/4):
    phi(t) <= alpha + beta * t,
    beta  = 1 / (2 * (1 + s_hi) * (1 + s_lo) * (s_hi + s_lo)),
    alpha = 1 / (2 * (1 + s_hi)) - beta * (1 - s_hi^2).

Every leaf (CORNER, TAIL_EMPTY, INFEAS, SECANT) is verified in exact fractions.Fraction;
HiGHS floating-point output is used ONLY as an untrusted oracle for dual multipliers and splits.
"""
import json
import math
import sys
import time
from fractions import Fraction as F

import numpy as np
from scipy.optimize import linprog


def fs(q: F) -> str:
    return f'{q.numerator}' if q.denominator == 1 else f'{q.numerator}/{q.denominator}'


def phi_float(t: float) -> float:
    if t >= 1.0:
        return 0.25 * (1.0 + t)
    s = math.sqrt(max(0.0, 1.0 - t))
    return 0.5 / (1.0 + s)


def phi_secant_exact(s_lo: F, s_hi: F):
    """Exact rational (alpha, beta) with phi(t) <= alpha + beta * t on [1 - s_hi^2, 1 - s_lo^2]
    (and on [1 - s_hi^2, inf) when s_lo == 0)."""
    assert F(0) <= s_lo < s_hi <= F(1, 2)
    t_lo = F(1) - s_hi * s_hi
    phi_lo = F(1) / (2 * (F(1) + s_hi))
    beta = F(1) / (2 * (F(1) + s_hi) * (F(1) + s_lo) * (s_hi + s_lo))
    alpha = phi_lo - beta * t_lo
    return alpha, beta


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
        m /= 2
        e += 1
    while m < F(2, 3):
        m *= 2
        e -= 1
    lm_lo, lm_hi = ln_near_one(m, terms)
    if e >= 0:
        return e * ln2_lo + lm_lo, e * ln2_hi + lm_hi
    return e * ln2_hi + lm_lo, e * ln2_lo + lm_hi


def rat_log_lo_fast(x: F, prec_den: int = 10**9) -> F:
    lo, _ = rat_log_bounds(x, terms=12)
    n = (lo.numerator * prec_den) // lo.denominator
    res = F(n, prec_den)
    assert res <= lo
    return res


def kz_tail_factors(k: int, mode: str):
    c = [F(1)]
    for s in range(1, k):
        val = F(3, 4) * c[s - 1]
        if mode in ('h2', 'pvz') and s >= 2:
            val = max(val, F(2, 3) * c[s - 2])
        c.append(val)
    return c


def build_dp_system(k: int, T: F, h1_lb: F | None, mode: str, s_lo, s_hi):
    """Build exact sparse rows (list of dict {col: F}, rhs: F) for A x >= b.
    Variables: cols 0..k-1 are h_0..h_{k-1}; cols k..2k-1 are d_1..d_k.
    """
    rows = []
    rhss = []
    # 1. DP 1-step: d_r <= d_{r-1} + (1/4) h_{r-1}  (with d_0 = 0)
    for r in range(1, k + 1):
        d = {r - 1: F(1, 4), k + r - 1: F(-1)}
        if r >= 2:
            d[k + r - 2] = F(1)
        rows.append(d)
        rhss.append(F(0))
    # 2. DP 2-step: d_r <= d_{r-2} + alpha_{r-2} h_{r-2} + beta_{r-2} h_{r-1}
    for r in range(2, k + 1):
        i = r - 2
        al, be = phi_secant_exact(s_lo[i], s_hi[i])
        d = {i: al, i + 1: be, k + r - 1: F(-1)}
        if r >= 3:
            d[k + r - 3] = F(1)
        rows.append(d)
        rhss.append(F(0))
    # 3. Ratio constraints: h_{i+1} >= (1 - s_hi[i]^2) h_i, and if s_lo[i] > 0: h_{i+1} <= (1 - s_lo[i]^2) h_i
    for i in range(k - 1):
        t_lo = F(1) - s_hi[i] * s_hi[i]
        rows.append({i: -t_lo, i + 1: F(1)})
        rhss.append(F(0))
        if s_lo[i] > 0:
            t_hi = F(1) - s_lo[i] * s_lo[i]
            rows.append({i: t_hi, i + 1: F(-1)})
            rhss.append(F(0))
    # 4. Optional h2: 3 h_{i+2} - 2 h_i >= 0
    if mode in ('h2', 'pvz'):
        for i in range(k - 2):
            rows.append({i: F(-2), i + 2: F(3)})
            rhss.append(F(0))
    # 5. Optional Pendavingh-van Zwam (Tan-Zhang eq. (19))
    if mode == 'pvz':
        for i in range(k - 3):
            rows.append({i: F(-25), i + 1: F(-36), i + 2: F(48), i + 3: F(40) + F(7, 10**6)})
            rhss.append(F(0))
        for i in range(k - 4):
            rows.append({i: F(-5), i + 3: F(2), i + 4: F(8) + F(3, 10**4)})
            rhss.append(F(0))
            rows.append({i: F(-4), i + 2: F(-3), i + 3: F(4), i + 4: F(8) + F(1, 20000)})
            rhss.append(F(0))
    # Note: lower bounds h_0 >= h1_lb and d_r >= max(0, T - (k - r)/12) are also kept in box bounds,
    # and we include them here only via box bounds for clean Farkas accounting.
    return rows, rhss


def rows_to_numpy(rows, rhss, nvars):
    m = len(rows)
    A_ub = np.zeros((m, nvars), dtype=np.float64)
    b_ub = np.zeros(m, dtype=np.float64)
    for r, (d, rhs) in enumerate(zip(rows, rhss)):
        for c, v in d.items():
            A_ub[r, c] = -float(v)
        b_ub[r] = -float(rhs)
    return A_ub, b_ub


def compact_rat(x: float, max_den: int = 10**6) -> F:
    if x <= 0.0:
        return F(0)
    return F(x).limit_denominator(max_den)


def compute_d_bounds(k: int, T: F, U_h):
    """Exact valid bounds d_lb[r-1] <= d_r <= d_ub[r-1] for r = 1..k."""
    d_lb = []
    d_ub = []
    acc = F(0)
    for r in range(1, k + 1):
        acc += U_h[r - 1] / 4
        rhs = T - F(k - r, 12)
        d_lb.append(rhs if rhs > 0 else F(0))
        d_ub.append(acc)
    return d_lb, d_ub


def certify_ratio_exact(
    label: str,
    k: int,
    T: F,
    B_cert: int,
    h1_lb: F | None = None,
    mode: str = 'h1',
    max_nodes: int = 4000,
    record_tree: bool = False,
    verbose: bool = True,
):
    """Exactly certify prod_{i=0}^{k-1} h_i >= 1 / B_cert using ratio-splitting + box-splitting."""
    t0 = time.time()
    nvars = 2 * k
    s_lo0 = [F(0)] * (k - 1)
    s_hi0 = [F(1, 2)] * (k - 1)
    cf = kz_tail_factors(k, mode)

    # 1. Exact global positive lower bounds L_glob[i] > 0 using root DP system + exact duals!
    rows0, rhss0 = build_dp_system(k, T, h1_lb, mode, s_lo0, s_hi0)
    A_ub0, b_ub0 = rows_to_numpy(rows0, rhss0, nvars)
    d_lb0 = [max(F(0), T - F(k - r, 12)) for r in range(1, k + 1)]
    bnds0 = [(float(h1_lb) if (i == 0 and h1_lb is not None) else 0.0, None) for i in range(k)]
    bnds0 += [(float(d_lb0[r]), None) for r in range(k)]

    L_glob = []
    L_proofs = []
    for i in range(k):
        # 1a. Closed-form exact bound from r = i+1 empty matching:
        #     sum_{j=0}^i h_j >= 4*(T - (k - (i+1))/12), and h_j <= h_i / cf[i - j],
        #     so h_i >= 4*(T - (k - i - 1)/12) / sum_{s=0}^i (1 / cf[s]).
        rhs_r = T - F(k - (i + 1), 12)
        if rhs_r > 0:
            denom_sum = sum((F(1) / cf[s] for s in range(i + 1)), F(0))
            best_lb = (4 * rhs_r) / denom_sum
            # Round down cleanly to 1/10000 to keep denominators tiny
            n_fl = (best_lb.numerator * 10000) // best_lb.denominator
            best_lb = F(n_fl, 10000) if n_fl > 0 else best_lb
            best_pr = {'type': 'prefix_sum', 'r': i + 1}
        else:
            best_lb = F(0)
            best_pr = None
        if i == 0 and h1_lb is not None and h1_lb > best_lb:
            best_lb = h1_lb
            best_pr = {'type': 'h0_direct'}
        if i >= 1 and F(3, 4) * L_glob[i - 1] > best_lb:
            best_lb = F(3, 4) * L_glob[i - 1]
            best_pr = {'type': 'kz1', 'from': i - 1}
        if mode in ('h2', 'pvz') and i >= 2 and F(2, 3) * L_glob[i - 2] > best_lb:
            best_lb = F(2, 3) * L_glob[i - 2]
            best_pr = {'type': 'kz2', 'from': i - 2}
        assert best_lb > 0
        L_glob.append(best_lb)
        L_proofs.append(best_pr)

    # 2. Exact global upper bounds U_glob[j] from KZ tail
    def compute_tail_U(L, U_cur=None):
        U2 = list(U_cur) if U_cur is not None else [None] * k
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
            if U2[j] is None or u_approx < float(U2[j]) * 0.95:
                cand = F(math.ceil(u_approx * 100) + 1, 100)
                while cand ** deg < need_pow:
                    cand += F(1, 100)
                if U2[j] is None or cand < U2[j]:
                    U2[j] = cand
        return U2

    U_glob = compute_tail_U(L_glob)
    # 3. Also tighten U_glob by exact ratio propagation: h_i <= h_{i+1} / (3/4) = (4/3) h_{i+1},
    #    and h_i <= (3/2) h_{i+2} when mode in ('h2', 'pvz') — wait, only if we also tighten L_glob upward via L_{i+1} >= (3/4) L_i!
    #    Actually let's propagate exact U_{j} from L and tail first, then cap U_j <= (4/3) U_{j+1}!
    for j in range(k - 2, -1, -1):
        cand = F(4, 3) * U_glob[j + 1]
        if cand < U_glob[j]:
            U_glob[j] = cand
        if mode in ('h2', 'pvz') and j + 2 < k:
            cand2 = F(3, 2) * U_glob[j + 2]
            if cand2 < U_glob[j]:
                U_glob[j] = cand2

    target_log = -rat_log_lo_fast(F(B_cert), prec_den=10**9)
    target_log_f = -math.log(B_cert)
    log_cache = {}

    def get_log_lo(q: F) -> F:
        v = log_cache.get(q)
        if v is None:
            v = rat_log_lo_fast(q, prec_den=10**9)
            log_cache[q] = v
        return v

    def tighten_box(L, U, s_lo, s_hi):
        """Exact bound propagation using ratio intervals and tail-product."""
        L2 = list(L)
        U2 = list(U)
        for _ in range(3):
            changed = False
            for i in range(k - 1):
                t_lo = F(1) - s_hi[i] * s_hi[i]
                nl = t_lo * L2[i]
                if nl > L2[i + 1]:
                    L2[i + 1] = nl
                    changed = True
                nu = U2[i + 1] / t_lo
                if nu < U2[i]:
                    U2[i] = nu
                    changed = True
                if s_lo[i] > 0:
                    t_hi = F(1) - s_lo[i] * s_lo[i]
                    nl0 = L2[i + 1] / t_hi
                    if nl0 > L2[i]:
                        L2[i] = nl0
                        changed = True
                    nu1 = t_hi * U2[i]
                    if nu1 < U2[i + 1]:
                        U2[i + 1] = nu1
                        changed = True
            if mode in ('h2', 'pvz'):
                for i in range(k - 2):
                    nl = F(2, 3) * L2[i]
                    if nl > L2[i + 2]:
                        L2[i + 2] = nl
                        changed = True
                    nu = F(3, 2) * U2[i + 2]
                    if nu < U2[i]:
                        U2[i] = nu
                        changed = True
            # Round L2 down / U2 up slightly to avoid denominator blowup!
            for i in range(k):
                if L2[i].denominator > 10**6:
                    n = (L2[i].numerator * 10**5) // L2[i].denominator
                    cand = F(n, 10**5)
                    if cand > L[i]:
                        L2[i] = cand
                    else:
                        L2[i] = L[i]
                if U2[i].denominator > 10**6:
                    n = -((-U2[i].numerator * 10**5) // U2[i].denominator)
                    cand = F(n, 10**5)
                    if cand < U[i]:
                        U2[i] = cand
                    else:
                        U2[i] = U[i]
            if any(L2[i] > U2[i] for i in range(k)):
                return L2, U2, True
            U3 = compute_tail_U(L2, U2)
            if U3 != U2:
                U2 = U3
                changed = True
            if any(L2[i] > U2[i] for i in range(k)):
                return L2, U2, True
            if not changed:
                break
        return L2, U2, False

    def verify_farkas_infeas(rows, rhss, L_all, U_all, yf):
        for max_den in (10**5, 10**7, 10**9):
            nz = [(r, compact_rat(float(yf[r]), max_den)) for r in range(len(rows)) if yf[r] > 1e-13]
            yA = [F(0)] * nvars
            yb = F(0)
            for r, yr in nz:
                yb += yr * rhss[r]
                for c, v in rows[r].items():
                    yA[c] += yr * v
            rhs_max = sum((yA[c] * U_all[c] if yA[c] > 0 else yA[c] * L_all[c] for c in range(nvars)), F(0))
            if yb > rhs_max:
                return nz
        return None

    def verify_farkas_secant(rows, rhss, L_all, U_all, beta_ex, alpha_ex, yf):
        for max_den in (10**5, 10**7, 10**9):
            nz = [(r, compact_rat(float(yf[r]), max_den)) for r in range(len(rows)) if yf[r] > 1e-13]
            yA = [F(0)] * nvars
            yb = F(0)
            for r, yr in nz:
                yb += yr * rhss[r]
                for c, v in rows[r].items():
                    yA[c] += yr * v
            bound_ex = alpha_ex + yb
            for c in range(nvars):
                bc = beta_ex[c] if c < k else F(0)
                diff = bc - yA[c]
                bound_ex += diff * L_all[c] if diff > 0 else diff * U_all[c]
            if bound_ex >= target_log:
                return nz
        return None

    stats = {'corner': 0, 'empty': 0, 'infeas': 0, 'secant': 0, 'rsplit': 0, 'bsplit': 0}

    def solve_node(L, U, s_lo, s_hi):
        total = sum(stats.values())
        if total >= max_nodes:
            return None
        L2, U2, is_empty = tighten_box(L, U, s_lo, s_hi)
        if is_empty:
            stats['empty'] += 1
            return {'t': 'E', 'L': [fs(x) for x in L2], 'U': [fs(x) for x in U2]} if record_tree else True
        # Corner check
        pL = F(1)
        for x in L2:
            pL *= x
        if pL * B_cert >= 1:
            stats['corner'] += 1
            return {'t': 'C', 'L': [fs(x) for x in L2], 'U': [fs(x) for x in U2]} if record_tree else True

        d_lb, d_ub = compute_d_bounds(k, T, U2)
        if any(d_lb[r] > d_ub[r] for r in range(k)):
            stats['empty'] += 1
            return {'t': 'E', 'L': [fs(x) for x in L2], 'U': [fs(x) for x in U2]} if record_tree else True

        L_all = L2 + d_lb
        U_all = U2 + d_ub
        rows, rhss = build_dp_system(k, T, h1_lb, mode, s_lo, s_hi)
        A_ub, b_ub = rows_to_numpy(rows, rhss, nvars)

        Lf = [float(x) for x in L2]
        Uf = [float(x) for x in U2]
        lL = [math.log(x) for x in Lf]
        lU = [math.log(x) for x in Uf]
        c_vec = np.zeros(nvars, dtype=np.float64)
        alpha_f = 0.0
        for i in range(k):
            if Uf[i] > Lf[i]:
                bi = (lU[i] - lL[i]) / (Uf[i] - Lf[i])
            else:
                bi = 0.0
            c_vec[i] = bi
            alpha_f += lL[i] - bi * Lf[i]
        bnds = [(float(L_all[c]), float(U_all[c])) for c in range(nvars)]
        res = linprog(c_vec, A_ub=A_ub, b_ub=b_ub, bounds=bnds, method='highs')

        if res.status == 2:
            # Phase-I LP for exact Farkas certificate
            m = len(rows)
            A_p1 = np.hstack([A_ub, -np.ones((m, 1))])
            c_p1 = np.zeros(nvars + 1)
            c_p1[nvars] = 1.0
            r1 = linprog(c_p1, A_ub=A_p1, b_ub=b_ub, bounds=bnds + [(0.0, None)], method='highs')
            if r1.status == 0 and r1.fun > 1e-11:
                yf = np.maximum(0.0, -r1.ineqlin.marginals)
                nz = verify_farkas_infeas(rows, rhss, L_all, U_all, yf)
                if nz is not None:
                    stats['infeas'] += 1
                    if record_tree:
                        return {
                            't': 'I',
                            'L': [fs(x) for x in L2],
                            'U': [fs(x) for x in U2],
                            'y': [[r, fs(yr)] for r, yr in nz],
                        }
                    return True
            hstar = [0.5 * (Lf[i] + Uf[i]) for i in range(k)]
        elif res.status != 0:
            hstar = [0.5 * (Lf[i] + Uf[i]) for i in range(k)]
        else:
            lb_f = alpha_f + float(res.fun)
            if lb_f > target_log_f + 1e-8:
                ll = [get_log_lo(L2[i]) for i in range(k)]
                lu = [get_log_lo(U2[i]) for i in range(k)]
                beta_ex = [(lu[i] - ll[i]) / (U2[i] - L2[i]) if U2[i] > L2[i] else F(0) for i in range(k)]
                alpha_ex = sum((ll[i] - beta_ex[i] * L2[i] for i in range(k)), F(0))
                yf = np.maximum(0.0, -res.ineqlin.marginals)
                nz = verify_farkas_secant(rows, rhss, L_all, U_all, beta_ex, alpha_ex, yf)
                if nz is not None:
                    stats['secant'] += 1
                    if record_tree:
                        return {
                            't': 'S',
                            'L': [fs(x) for x in L2],
                            'U': [fs(x) for x in U2],
                            'y': [[r, fs(yr)] for r, yr in nz],
                        }
                    return True
            hstar = [float(res.x[i]) for i in range(k)]

        # Decide whether to split a ratio s_i or a box coordinate h_i!
        # Score 1: weighted phi-secant gap using dual weights on the 2-step DP rows (indices k .. 2k-2)
        best_ri = -1
        best_rgap = 0.0
        yf_opt = np.maximum(0.0, -res.ineqlin.marginals) if (res.status == 0 and res.ineqlin is not None) else None
        for i in range(k - 1):
            if float(s_hi[i] - s_lo[i]) < 1e-4:
                continue
            hi0 = max(hstar[i], 1e-12)
            t_val = hstar[i + 1] / hi0
            if t_val >= 1.0 - 1e-9:
                continue
            al, be = phi_secant_exact(s_lo[i], s_hi[i])
            sec_v = float(al) * hi0 + float(be) * hstar[i + 1]
            ex_v = hi0 * phi_float(t_val)
            raw_gap = max(0.0, sec_v - ex_v)
            w = float(yf_opt[k + i]) if yf_opt is not None else 1.0
            score = raw_gap * max(w, 0.05)
            if score > best_rgap:
                best_rgap = score
                best_ri = i

        # Score 2: log-secant concavity gap sum_i (ln h*_i - sec_i(h*_i))
        best_bi = -1
        best_bgap = -1.0
        for i in range(k):
            lf, uf = Lf[i], Uf[i]
            if uf <= lf * (1.0 + 1e-7):
                continue
            hs = min(max(hstar[i], lf), uf)
            sec = math.log(lf) + (math.log(uf) - math.log(lf)) * (hs - lf) / (uf - lf)
            gap = math.log(hs) - sec
            if gap > best_bgap:
                best_bgap = gap
                best_bi = i

        # Compare both in log-product units! (raw_gap * dual_weight IS already in log-product units!)
        if best_ri >= 0 and best_rgap >= max(best_bgap, 1e-5):
            i = best_ri
            t_val = min(max(hstar[i + 1] / max(hstar[i], 1e-12), 0.75), 1.0)
            s_star = math.sqrt(max(0.0, 1.0 - t_val))
            slo_f, shi_f = float(s_lo[i]), float(s_hi[i])
            if slo_f + 0.15 * (shi_f - slo_f) < s_star < shi_f - 0.15 * (shi_f - slo_f):
                sm_f = s_star
            else:
                sm_f = 0.5 * (slo_f + shi_f)
            # Clean dyadic / small-denominator rational
            s_mid = F(round(sm_f * 64), 64)
            if not (s_lo[i] < s_mid < s_hi[i]):
                s_mid = F(sm_f).limit_denominator(512)
            if not (s_lo[i] < s_mid < s_hi[i]):
                s_mid = (s_lo[i] + s_hi[i]) / 2
            stats['rsplit'] += 1
            # Child 1: s in [s_lo[i], s_mid] (t >= 1 - s_mid^2)
            s_hi1 = list(s_hi); s_hi1[i] = s_mid
            # Child 2: s in [s_mid, s_hi[i]] (t <= 1 - s_mid^2)
            s_lo2 = list(s_lo); s_lo2[i] = s_mid
            c1 = solve_node(L2, U2, s_lo, s_hi1)
            if c1 is None:
                return None
            c2 = solve_node(L2, U2, s_lo2, s_hi)
            if c2 is None:
                return None
            if record_tree:
                return {'t': 'R', 'L': [fs(x) for x in L2], 'U': [fs(x) for x in U2], 'i': i, 'm': fs(s_mid), 'c': [c1, c2]}
            return True

        # Otherwise split box coordinate
        if best_bi < 0 or best_bgap < 1e-10:
            # Pick widest log-width coordinate
            best_bi = max(range(k), key=lambda j: math.log(Uf[j] / Lf[j]))
        i = best_bi
        lf, uf = Lf[i], Uf[i]
        hs = float(hstar[i])
        if lf + 0.15 * (uf - lf) < hs < uf - 0.15 * (uf - lf):
            mid_f = hs
        else:
            mid_f = math.sqrt(lf * uf)
        mid = F(mid_f).limit_denominator(1000)
        if not (L2[i] < mid < U2[i]):
            mid = (L2[i] + U2[i]) / 2
        stats['bsplit'] += 1
        U1 = list(U2); U1[i] = mid
        L_r = list(L2); L_r[i] = mid
        c1 = solve_node(L2, U1, s_lo, s_hi)
        if c1 is None:
            return None
        c2 = solve_node(L_r, U2, s_lo, s_hi)
        if c2 is None:
            return None
        if record_tree:
            return {'t': 'B', 'L': [fs(x) for x in L2], 'U': [fs(x) for x in U2], 'i': i, 'm': fs(mid), 'c': [c1, c2]}
        return True

    # Iterative stack? Recursion depth is small (~25-40), bump limit just in case.
    sys.setrecursionlimit(10000)
    tree = solve_node(L_glob, U_glob, s_lo0, s_hi0)
    dt = time.time() - t0
    ok = tree is not None
    if verbose:
        st = 'EXACTLY CERTIFIED' if ok else f'HIT max={max_nodes}'
        print(
            f'  {label:30s}: {st:17s} <= {B_cert:12,}  '
            f'(S={stats["secant"]} I={stats["infeas"]} E={stats["empty"]} C={stats["corner"]} '
            f'R={stats["rsplit"]} B={stats["bsplit"]}, {dt:.2f}s)',
            flush=True,
        )
    if not ok:
        return None
    if record_tree:
        return {
            'k': k,
            'T': fs(T),
            'h1_lb': fs(h1_lb) if h1_lb is not None else None,
            'mode': mode,
            'B_cert': B_cert,
            'L_glob': [fs(x) for x in L_glob],
            'L_proofs': L_proofs,
            'U_glob': [fs(x) for x in U_glob],
            'stats': stats,
            'tree': tree,
        }
    return stats


def _self_test():
    # Verify phi_secant_exact algebra
    for s_lo, s_hi in [(F(0), F(1, 2)), (F(0), F(1, 4)), (F(1, 8), F(3, 8)), (F(1, 4), F(1, 2))]:
        al, be = phi_secant_exact(s_lo, s_hi)
        assert al + be * (1 - s_hi * s_hi) == F(1) / (2 * (1 + s_hi))
        assert al + be * (1 - s_lo * s_lo) == F(1) / (2 * (1 + s_lo))
        if s_lo == 0:
            assert be >= F(2, 3)
    # Cross-check n=12 and n=13 quick runs, AND check that D(23/25, h2) <= 8M does NOT falsely prove with rsplit=0!
    print('=== Self-test on n=12 (h1) ===')
    certify_ratio_exact('n=12 D (19/25, h1)', 10, F(19, 25), 1_000_000, None, 'h1', max_nodes=2000)
    certify_ratio_exact('n=12 A (19/25, h1)', 11, F(109, 141) - F(1, 10**6), 14_500_000,
                        4 * (F(109, 141) - F(1, 10**6) - F(19, 25)), 'h1', max_nodes=2000)
    # Sanity negative check: D(23/25, h2) <= 1,000,000 MUST NOT certify (true max >= 1.7M at b2=0.918, wait check at 23/25=0.92!)
    T14 = F(7589, 8180) - F(1, 10**6)
    print('\n=== n=14 exact rational ratio-splitting scan ===')
    for b2_num, b2_den in [(459, 500), (919, 1000), (23, 25), (921, 1000)]:
        b2 = F(b2_num, b2_den)
        h1_lb = 4 * (T14 - b2)
        print(f'\n--- b2 = {b2_num}/{b2_den} = {float(b2):.4f} ---')
        certify_ratio_exact(f'D({b2_num}/{b2_den}, h2) <= 18M', 12, b2, 18_000_000, None, 'h2', max_nodes=1500)
        certify_ratio_exact(f'D({b2_num}/{b2_den}, h2) <= 8M', 12, b2, 8_000_000, None, 'h2', max_nodes=1500)
        certify_ratio_exact(f'D({b2_num}/{b2_den}, pvz) <= 8M', 12, b2, 8_000_000, None, 'pvz', max_nodes=1500)
        certify_ratio_exact(f'D({b2_num}/{b2_den}, h1) <= 18M', 12, b2, 18_000_000, None, 'h1', max_nodes=1500)
        certify_ratio_exact(f'A({b2_num}/{b2_den}, pvz) <= 75M', 13, T14, 75_000_000, h1_lb, 'pvz', max_nodes=1500)
        certify_ratio_exact(f'A({b2_num}/{b2_den}, pvz) <= 95M', 13, T14, 95_000_000, h1_lb, 'pvz', max_nodes=1500)
        certify_ratio_exact(f'A({b2_num}/{b2_den}, h2) <= 149M', 13, T14, 149_000_000, h1_lb, 'h2', max_nodes=1500)


if __name__ == '__main__':
    _self_test()
