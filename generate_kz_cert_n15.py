#!/usr/bin/env python3
"""Generate the complete exact rational 3-tier primal-KZ Farkas certificate for n = 15:
  - 3-plane tier (d = 3): b_3 = 97/100,   k = 12, D_3_cert = 1,680,000   (h2 + phi)
  - 2-plane tier (d = 2): b_2 = 991/1000, k = 13, D_2_cert = 19,000,000  (h2 + phi, using h_0 >= 4*(b_2 - b_3))
  - 1D tier      (d = 1): T_15' = 343/338 - 10^-6 = 171499831/169000000, k = 14, A_cert = 220,000,000
                          (h2 + phi, using h_0 >= 4*(T_15' - b_2) and d_2 >= T_15' - b_3)

External KZ inequalities used: ONLY classical h_{i+1} >= (3/4) h_i and h_{i+2} >= (2/3) h_i
(Korkine-Zolotarev 1873 / Schnorr 1987 Lemma 2). NO Pendavingh-van Zwam inequalities are used.
Outputs: kz_certificate_n15.json (independently verified by check_kz_cert_n15_standalone.py).
"""
import json
import os
import sys
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from generate_kz_cert_n14 import build_cert_tree, fs


def primes_in(lo: int, hi: int, skip=()):
    return [
        p for p in range(lo, hi + 1)
        if p not in skip and all(p % d for d in range(2, int(p**0.5) + 1))
    ]


def main():
    v15 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 17, 19]
    T_exact = F(343, 338)
    T_uniq = T_exact - F(1, 10**6)
    assert T_uniq == F(171499831, 169000000)
    delta_prev = F(7589, 8180)
    delta_11 = F(83, 119)
    b3 = F(97, 100)
    b2 = F(991, 1000)

    # Explicit rank-14 norm-3 orthogonal basis for v15 (rho0 = 3)
    rel_pairs = [
        (1, 2, 3), (1, 3, 4), (1, 4, 5), (1, 5, 6), (1, 6, 7),
        (1, 7, 8), (1, 8, 9), (1, 9, 10), (1, 10, 11), (2, 11, 13),
        (1, 13, 14), (3, 14, 17), (2, 17, 19), (2, 3, 5),
    ]
    basis = []
    for a, b, c in rel_pairs:
        assert a + b == c and a != b
        r = [0] * 15
        r[v15.index(a)] = 1
        r[v15.index(b)] = 1
        r[v15.index(c)] = -1
        basis.append(r)

    print('=== Generating exact rational 3-tier primal-KZ certificate for n = 15 (pure h2, NO PvZ) ===')
    cert_d3 = build_cert_tree('n=15 D3 (b3=97/100, h2+phi)', 12, b3, 1_680_000, None, None, 'h2', True, max_nodes=4000)
    cert_d2 = build_cert_tree(
        'n=15 D2 (b2=991/1000 | b3=97/100, h2+phi)',
        13, b2, 19_000_000, 4 * (b2 - b3), None, 'h2', True, max_nodes=4000,
    )
    cert_a = build_cert_tree(
        "n=15 A  (T15' | b2=991/1000, b3=97/100, h2+phi)",
        14, T_uniq, 220_000_000, 4 * (T_uniq - b2), T_uniq - b3, 'h2', True, max_nodes=6000,
    )

    payload = {
        'n': 15,
        'v0': v15,
        'T_exact': fs(T_exact),
        'T_uniq': fs(T_uniq),
        'delta_prev': fs(delta_prev),
        'delta_11': fs(delta_11),
        'b3': fs(b3),
        'b2': fs(b2),
        'D3_cert': 1_680_000,
        'D2_cert': 19_000_000,
        'A_cert': 220_000_000,
        'g_min_3p': 4,
        'g_min_2p': 2,
        'g_min_1d': 2,
        'cs_thr_sq': 665_000_000,
        'rho0': 3,
        'req_v2': 8,
        'req_v3': 4,
        'req_v5': 2,
        'req_v7': 1,
        'primes_3p': primes_in(37, 103),
        'primes_2p': primes_in(29, 113),
        'primes_1d': primes_in(13, 131),
        'p23_shifted_filter': {
            'p': 23,
            'l': 256,
            'e': 4,
            'patterns': [
                {'a': [1, 1, 2, 3], 'q_idx': 3},
                {'a': [1, 3, 126, 127], 'q_idx': 1},
                {'a': [1, 4, 5, 6], 'q_idx': 2},
            ],
        },
        'relation_basis': basis,
        'kz_inputs': 'h_{i+1} >= (3/4) h_i and h_{i+2} >= (2/3) h_i (no Pendavingh-van Zwam); exact 2D KZ secant phi(t)',
        'cert_D3': cert_d3,
        'cert_D2': cert_d2,
        'cert_A': cert_a,
    }
    out_path = 'kz_certificate_n15.json'
    with open(out_path, 'w') as fh:
        json.dump(payload, fh, separators=(',', ':'))
    print(f'Wrote {out_path} ({os.path.getsize(out_path):,} bytes)')


if __name__ == '__main__':
    main()
