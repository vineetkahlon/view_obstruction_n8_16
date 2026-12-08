# The view-obstruction problem for spheres in dimensions eight through sixteen — code and data

This deposit contains the exact rational certificates, pure-stdlib Python
verifiers, C++20 modular prime-lifting programs, consolidated prime logs, and
certificate generators accompanying:

> V. Kahlon, *The view-obstruction problem for spheres in dimensions eight through sixteen*.
>
> - **Theorem A** ($n = 8, \dots, 15$, classical Korkine–Zolotarev inequalities only; assumes $\Delta_7 = 73/180$ from arXiv:2610.37711v2): exact values of $\Delta_n$ and uniqueness of the primitive attaining direction $v^{(n)}$ (up to coordinate permutation, with isolation gap $10^{-6}$).
> - **Theorem B** ($n = 16$, adjoining Pendavingh–van Zwam 2007 with positive error terms retained): $\Delta_{16} = 1007/924$, uniquely attained by permutations of $(1,2,3,4,5,6,7,8,9,10,11,13,15,17,19,23)$.

All certificate verification programs use **only the Python standard library**
(`fractions`, `json`, `math`, `re`, `sys`) and exact integer/rational
arithmetic. No floating-point value enters any verification decision.

## Summary of certified results

| $n$ | Tier | Unique primitive $v^{(n)}$ | $\Delta_n$ | $\|v^{(n)}\|_2^2$ | $T_n' = \Delta_n - 10^{-6}$ |
|---:|:---|:---|---:|---:|---:|
| 8 | Thm. A | `(1,2,3,4,5,7,9,11)` | `8/17` | 306 | `7999983/17000000` |
| 9 | Thm. A | `(2,3,5,7,8,11,13,15,18)` | `1087/1980` | 990 | `54349901/99000000` |
| 10 | Thm. A | `(1,1,2,3,4,5,6,7,8,9)` | `7/11` | 286 | `6999989/11000000` |
| 11 | Thm. A | `(1,3,4,5,6,7,10,11,13,16,17)` | `83/119` | 1071 | `82999881/119000000` |
| 12 | Thm. A | `(1,2,3,5,7,8,9,10,11,12,13,19)` | `109/141` | 1128 | `108999859/141000000` |
| 13 | Thm. A | `(1,2,3,4,5,6,7,8,9,10,11,13,17)` | `205/241` | 964 | `204999759/241000000` |
| 14 | Thm. A | `(1,2,4,6,7,8,9,10,11,13,15,17,19,23)` | `7589/8180` | 2045 | `379449591/409000000` |
| 15 | Thm. A | `(1,2,3,4,5,6,7,8,9,10,11,13,14,17,19)` | `343/338` | 1521 | `171499831/169000000` |
| 16 | Thm. B | `(1,2,3,4,5,6,7,8,9,10,11,13,15,17,19,23)` | `1007/924` | 2079 | `251749769/231000000` |

## Requirements

- **Certificate and log verification (fast path, ~3.1 min total):**
  - Python ≥ 3.10 (tested on Python 3.13.18, Linux x86-64).
  - No third-party packages. No compilation.
- **Optional C++20 prime-lifting reproduction (~11.70 h total on 8 cores):**
  - `g++` with C++20 and POSIX threads (tested on `g++ (Debian 15.2.0-17) 15.2.0`, x86-64 AVX2, 31 GB RAM).
- **Optional certificate regeneration:**
  - Floating-point LP solvers are used *only* inside `generate_kz_cert*.py` to discover witness dual multipliers and split points; they play no role in verification.
  - The generators need NumPy and SciPy. Each one writes its certificate to the current directory under the archived file name, so run it in a copy of this folder if you want to keep the archived certificate.

## Layout (26 archived files + `MANIFEST.sha256`)

All 26 files sit in a flat directory matching `MANIFEST.sha256` (total JSON certificate size: 20,416,309 bytes / 20.4 MB, 44,576 Farkas leaves across 21 trees):

- **Exact rational certificates (JSON, 4 files):**
  - `kz_certificates_n8_n13.json` (1,107,993 B) — 12 Farkas trees (`h1`, $n = 8\text{--}13$, 4,497 leaves)
  - `kz_certificate_n14.json` (2,960,131 B) — 3 Farkas trees (`h2`/`h2+φ`, $n = 14$, 7,199 leaves)
  - `kz_certificate_n15.json` (825,083 B) — 3 Farkas trees (`h2+φ`, $n = 15$, 1,787 leaves)
  - `kz_certificate_n16.json` (15,523,102 B) — 3 Farkas trees (`pvz+φ`, $n = 16$, 31,093 leaves)
- **Standalone pure-stdlib Python verifiers (4 files):**
  - `check_kz_cert_standalone.py` (16,578 B) — verifies $n = 8\text{--}13$ certificates, extremal $d_n(v^{(n)})$, orthogonal bases, forced small prime powers, and big-integer product contradictions
  - `check_kz_cert_n14_standalone.py` (26,106 B) — verifies $n = 14$ certificate + `verify_vop_primes_n14.log`
  - `check_kz_cert_n15_standalone.py` (28,057 B) — verifies $n = 15$ certificate + `n=15, p=23` Fourier lemma + `verify_vop_primes_n15.log`
  - `check_kz_cert_n16_standalone.py` (27,951 B) — verifies $n = 16$ certificate (including PvZ positive error terms) + `verify_vop_primes_n16.log`
- **C++20 modular prime-lifting verifiers (6 files):**
  - `verify_vop_primes.cpp` (20,239 B) — `v1`, reference verifier ($n = 8\text{--}12$, parallel across primes)
  - `verify_vop_primes_fast.cpp` (25,372 B) — `fast`, bitmask + intra-prime parallel verifier ($n = 13$)
  - `verify_vop_primes_v2.cpp` (25,599 B) — `v2`, template-REM + LUT verifier ($n = 14$ 2P/1D)
  - `verify_vop_primes_v3.cpp` (28,409 B) — `v3`, general $d$-plane verifier ($n = 14$ 3P)
  - `verify_vop_primes_v5.cpp` (39,045 B) — `v5`, min-ratio cycle canonicalization + `__uint128_t` ($n = 15$)
  - `verify_vop_primes_v6.cpp` (44,465 B) — `v6`, split-`lo`/`hi` `M128` verifier ($n = 16$)
- **Consolidated prime-lifting logs (7 files; 362 required prime checks):**
  - `verify_vop_primes_n8_n11.log` (10,681 B)
  - `verify_vop_primes_n12.log` (4,204 B)
  - `verify_vop_primes_n13.log` (4,464 B)
  - `verify_vop_primes_n14.log` (6,838 B) — also includes optional `2P p=107`
  - `n14_1d_p23_diag.log` (249 B) — bonus diagnostic for `n=14 1D p=23`
  - `verify_vop_primes_n15.log` (6,726 B)
  - `verify_vop_primes_n16.log` (7,647 B)
- **Certificate generators and helper module (5 files):**
  - `generate_kz_certificates.py` (16,209 B)
  - `generate_kz_cert_n14.py` (15,505 B)
  - `generate_kz_cert_n15.py` (3,933 B)
  - `generate_kz_cert_n16.py` (23,239 B)
  - `certify_n14_ratio_exact.py` (24,884 B) — shared DP + $\varphi(t)$ secant helper module

Full SHA-256 checksums for all 26 files are listed in `MANIFEST.sha256` and Appendix C of the paper.

## Step 1: Verify file integrity

Run from the directory containing the 26 deposited files:

```bash
sha256sum -c MANIFEST.sha256
```

Expected output: `OK` on all 26 lines, exit status `0`.

## Step 2: Pure-stdlib exact rational verification (~3.1 min total)

```bash
python3 check_kz_cert_standalone.py kz_certificates_n8_n13.json                                  # ~3.4 s
python3 check_kz_cert_n14_standalone.py kz_certificate_n14.json verify_vop_primes_n14.log        # ~28.8 s
python3 check_kz_cert_n15_standalone.py kz_certificate_n15.json verify_vop_primes_n15.log        # ~7.1 s
python3 check_kz_cert_n16_standalone.py kz_certificate_n16.json verify_vop_primes_n16.log        # ~148.2 s
```

Each script checks exact extremal evaluation $d_n(v^{(n)}) = \Delta_n$, rank-$(n-1)$ orthogonal relation bases, exact rational logarithms and Farkas tree soundness (re-deriving every tightened box from its parent), forced small prime powers $S_n$, log completeness (rejecting duplicates and uncertified filters), and strict big-integer product contradictions. Expected exit status: `0` for all four commands.

> **Audit note (`check_kz_cert_n15_standalone.py`, line 483):** An earlier version of `class_inv_sq_ub` wrote `1 / (d * (m0 + K * d))` instead of the strict integral tail bound `1 / (d * (m0 + (K - 1) * d))` ($K = 4, d = 256$), omitting the single $r = K$ term $(m_0 + K d)^{-2}$. This deposit includes the patched script implementing the strict bound (Lemma 5.6 and Table 3 of the paper), which increases the three upper bounds by less than $3 \times 10^{-7}$ (`0.29398766 -> 0.29398794`, `0.28836833 -> 0.28836860`, `0.28479925 -> 0.28479943`), compared to margins exceeding `0.023` below $T_{15}' - \Delta_{11} \approx 0.31731291$ ($> 80{,}000\times$ larger).

## Step 3: Optional C++20 prime-lifting reproduction (~11.70 h on 8 cores)

All 362 required prime checks (50 3-plane, 132 2-plane, 180 1D; 771,726,131,505 BnB nodes) break down as **1.44 h** (`5,179.3 s`) for Theorem A ($n = 8\text{--}15$) plus **10.26 h** (`36,929.1 s`) for Theorem B ($n = 16$).

Example compilation and CLI invocation for `verify_vop_primes_v6.cpp` ($n = 16$, Route B):

```bash
g++ -O3 -march=native -std=c++20 -pthread -DUSE_MSPLIT=0 -DFORCE_U128=0 \
  verify_vop_primes_v6.cpp -o verify_vop_primes_v6

# 3-plane tier (b_3 = 211/200, g_min = 4, max_k = 4, 18 primes 41..113; ~0.59 h):
./verify_vop_primes_v6 dplane 3 16 211 200 4 4 \
  41 43 47 53 59 61 67 71 73 79 83 89 97 101 103 107 109 113

# 2-plane tier (b_2 = 539/500, g_min = 2, max_k = 5, 23 primes 31..137; ~2.69 h):
./verify_vop_primes_v6 dplane 2 16 539 500 2 5 \
  31 37 41 43 47 53 59 61 67 71 73 79 83 89 97 101 103 107 109 113 127 131 137

# 1D tier (T_16' = 251749769/231000000, g_min = 2, cs_thr_sq = 2260000000, 30 primes 13..149; ~6.98 h):
./verify_vop_primes_v6 1d 16 251749769 231000000 2 2260000000 \
  1,2,3,4,5,6,7,8,9,10,11,13,15,17,19,23 \
  13 17 19 23 29 31 37 41 43 47 53 59 61 67 71 73 79 83 89 97 101 103 107 109 113 127 131 137 139 149
```

The parameters for $n = 8\text{--}15$ are recorded in the headers and command lines of the consolidated `verify_vop_primes_n*.log` files and in Table 5 / Appendix B of the paper. A compiler invocation is recorded only in the $n = 16$ log; Section 7.1 of the paper gives the flags used for all runs, `g++ -O3 -march=native -std=c++20 -pthread`, and only `verify_vop_primes_v6.cpp` has compile-time options (`-DUSE_MSPLIT`, `-DFORCE_U128`).

## Implementation notes

Nothing in this section is needed for the proofs of Theorems A and B; the paper
refers to this README for implementation details, benchmarks, and development
history.

Notation follows the paper. The three tiers are 3P, 2P, 1D (3-plane, 2-plane,
line). The height-inequality modes C2, C3, PvZ are named `h1`, `h2`, `pvz` in
the files. The secant coefficients of the covering function $\varphi$ are
$(\gamma_i, \zeta_i)$, the auxiliary covering variables are $\omega_r$, and $l$
is the lifting modulus (a power of two). The six C++20 verifiers
`verify_vop_primes*.cpp` are referred to as `v1` (no suffix), `fast`, `v2`,
`v3`, `v5`, `v6`.

### 1. Generating the certificate trees

Floating-point LP calls (SciPy's HiGHS solver) are used *only* while generating
the trees, to suggest dual multipliers (rounded to compact rationals via
`limit_denominator`) and split coordinates; they play no role in verification.

In mode C3 ($n = 14, 15$), extremal height sequences alternate near the
endpoints $t = \frac{3}{4}, \frac{8}{9}$, where the root chord of $\varphi$ is
only $1.2\times$–$1.4\times$ loose (at $n = 15$, root-secant maxima are
$2.03\text{M}$, $23.5\text{M}$, $307.1\text{M}$).

In mode PvZ ($n = 16$), the Pendavingh–van Zwam inequalities forbid consecutive
$t = \frac{3}{4}$ steps, pushing active ratios into the interior
$t \in [0.78, 0.89]$ ($s \in [0.34, 0.47]$), where the root chord of $\varphi$
is $2.6\times$–$3.0\times$ loose ($6.91\text{M}$ for the 3P tier,
$75.85\text{M}$ for the 2P tier, $1{,}116.0\text{M}$ for the 1D tier). Three
devices closed all three $n = 16$ trees in $31{,}093$ leaves:

- comparing the dual-weighted secant gap
  $y_{k+i}(\gamma_i h_i + \zeta_i h_{i+1} - h_i \varphi(h_{i+1}/h_i))$ directly
  against the single-coordinate log-chord gap (both already in units of
  $\sum \ln h_i$) when choosing what to split;
- splitting the initial ratio brackets at $s_{\mathrm{mid}} = \frac{1}{4}$,
  which immediately drops the secant gap $2.6\times$–$3.0\times$;
- wrapping each root (or each $h_1$-slice of the 1D tier, split at
  $7/100, 12/100, 25/100, 55/100, 85/100$) in an exact `L`-node.

### 2. Search implementation

**Canonicalization.** Surviving tuples are canonicalized to their
lexicographically minimal $G_p$-orbit representative (`std::set<Vec>`) before
binary lifting. In the min-ratio search, when $r \ge 3$ every picked residue
$c$ immediately masks out the precomputed set `forbid_ratio[r][c]` of all
residues $x$ with $\rho(x, c) < r$, shrinking the $r = 3$ tree by
$\sim 35\times$ and $r \ge 4$ by $> 1000\times$; consequently, at $n = 16$ over
$97\%$ of all search nodes reside in the $r = 2$ branch (where
`forbid_ratio[2]` is empty).

**Pruning.** With $\mathrm{REM} = n - \mathrm{depth}$ picks remaining, the
search keeps exact signed $32$-bit deficits (written $\operatorname{def}(a)$ in
the paper), an `unsat` bitmask of rows with positive deficit, and an
allowed-residue bitmask `mask`. For the pigeonhole rule it looks up the
precomputed bitmask `top_mask[a][need_to_q[need]]` and branches on the row $a$
minimizing $|\texttt{mask} \cap \texttt{top\_mask}[a][\cdot]|$ (breaking
immediately on a singleton). At $\mathrm{REM} = 2$, rows are split into `hard`
($\operatorname{def}(a) > M_2/2$) and `rest_u`
($\operatorname{def}(a) \le M_2/2$, where
$\operatorname{def}(a) - C(a, c) \le M_2$ automatically), testing `hard` rows
first and iterating `best_valid` directly by trailing-zero count (`ctz`).

**Bitmask widths at $n = 16$.** `verify_vop_primes_v6.cpp` is compiled with
`-DUSE_MSPLIT=0 -DFORCE_U128=0`. Primes $p \le 127$ ($h \le 63$) use a single
`uint64_t` wrapper `M64`, while $p \in \{131, 137, 139, 149\}$
($h \in \{65, 68, 69, 74\}$) use a split-`lo`/`hi` `M128` wrapper
(`MAX_H_T = 75`) that scans the two `uint64_t` halves without branched
$128$-bit `ctz` or shifts. This is $2.15\times$ faster than `v5`'s
`__uint128_t` on $n = 13$, $p = 131$ (`81.95 s` $\to$ `38.20 s`, identical
$681{,}578{,}701$ nodes) and sustains $21.89\text{M}$ nodes/s on $n = 16$, 2P,
$p = 131$ (virtually matching `M64`'s $22.20\text{M}$ nodes/s at $p = 127$).

### 3. Cross-checks between verifier versions

The naive multiset brute force of the paper's cross-check (1) is `xcheck`; the
128-bit instantiation tested in cross-check (6) is `FastBnB<M128, 75>`, and the
plain reference search there uses no bitmasks, no `top_mask`, and no min-ratio
canonicalization.

Verifier progression (`v1` $\to$ `fast` $\to$ `v2` $\to$ `v3` $\to$ `v5` $\to$
`v6`): bit-for-bit matches on orbit, raw, and lift counts at every step,
including:

- `v5` vs. `v3` on $n = 15$ 1D $p \in \{19, 29, 31, 47\}$;
- `v5` vs. `v3` on $n = 15$ 1D $p = 23$ (`l = 256`, identical $6{,}656$ pattern
  histogram);
- `v5` vs. `v3` on $n = 15$ 2P across all $9$ primes $p = 17 \dots 47$
  ($1{,}228$ orbits total, exercising short cycles $L = 4, 5, 11$);
- `v5` vs. `v3` on $n = 14$ 3P $p \in \{19, 23, 47\}$;
- `v5` vs. `v3` on $n = 10$ 1D $p = 127$ (the $h = 63$ boundary and
  full-$7$-cycle case $2^7 \equiv 1 \pmod{127}$);
- `v6` (`USE_MSPLIT=0`) vs. `v5` on $n = 16$, $p = 47$ across all three tiers
  at full Route B parameters (exact `orbs / raw / nodes / lift` identity:
  1D `61 / 248 / 1,687,270 / l=1024 / v0=512 / other=0`;
  2P `188 / 749 / 1,941,328 / max_k=2`;
  3P `2,045 / 7,689 / 2,414,051 / max_k=3`);
- `v6` vs. `v5` on $n = 16$ 1D $p \in \{31, 61, 79\}$ and $n = 13$ 1D $p = 131$
  (`2 / 4 / 681,578,701`).

### 4. Issues caught during development

- **Under-shot heuristic LP estimates.** Repeatedly, multi-start successive
  linear programming (SLP) missed higher true optima that the exact Farkas
  certifier immediately uncovered: at $n = 12$ (`492k` vs. $\approx 726\text{k}$);
  at $n = 14$, the scaled cubic tail $h = (\frac{1}{3}, \dots, \frac{1}{3})$
  ($3^{11} = 177{,}147$), which motivated introducing the $3$-plane tier; and at
  $n = 16$, flat-top `pvz` sequences ($2.52\text{M}$ for the 3P tier,
  $29.08\text{M}$ for the 2P tier at $h_1 = 0.6931$, and $614.8\text{M}$ for
  the 1D tier at $h_1 = 4(T_{16}' - b_2)$, versus earlier SLP estimates of
  $2.34\text{M}$, $24.57\text{M}$, and $423\text{M}$). Every bound in the
  paper's table of certificate trees is strictly above these extrema and
  verified in exact rational arithmetic.
- **New extremal directions discovered by lifting.** At $n = 14$, the sieve
  rejected the initial candidate $285/308$ ($p = 17$ capped), uncovering first
  $3829/4132$ ($(1,2,3,4,5,5,6,7,8,9,11,12,13,17)$) and then the unique
  maximizer $7589/8180$. At $n = 15$, three weaker candidates ($2387/2386$,
  $3503/3484$, and $3493/3468$) were surpassed by $343/338$.
- **Lifter table overflow in `v3`.** In `v3`, `pre_tab` stored `uint32_t`
  entries (`assert(M <= 65535)`) and was rebuilt per orbit. In `v5` and `v6`,
  `pre_tab` was widened to `uint64_t` (supporting $M$ up to $2^{26}$) and
  cached once per `(p, l)`.
- **Integral-tail index in the $n = 15$ standalone checker.** See the audit
  note under Step 2 above.

### 5. Auxiliary results not needed in the archived runs

Three side results established during the exploration may prove useful in
higher dimensions; none is required by Theorems A or B.

1. **Unconditional weight-2 mod-2 counting.** For any saturated rank-$d$
   sublattice $\Lambda \subset \mathbb{Z}^n$, the reduction
   $\Lambda / 2\Lambda \cong \mathbb{F}_2^d$ contains at most $d$ standard basis
   vectors of Hamming weight $1$. Thus at least $(2^d - 1 - d)(l/2)^d$ lifts
   mod $l$ unconditionally have at least two odd coordinates, allowing
   `g_min = 2` to be applied in $d$-plane lifting even when
   $b_d \le \Delta_{n-1} + \frac{1}{16}$.
2. **A 2-coordinate sphere GCD rule (`g2_min = 8`).** At $n = 16$ and
   $b_2 = 539/500$, the $2$-plane prime $p = 29$ hits a locked $3 (l/2)^2$
   family consisting solely of vectors with $14$ coordinates divisible by $8$
   and $2$ odd coordinates $(a, b)$. After shifting by $t_k = (s^* + k)/8$ and
   applying $k \mapsto a^{-1} k \pmod{8}$ (plus sign flip), only
   $c \equiv b a^{-1} \in \{1, 3\} \pmod{8}$ remain for arbitrary shifts
   $\alpha, \beta \in \mathbb{R}$: $c = 1$ yields at most $17/128 = 0.1328125$
   and $c = 3$ yields at most $0.13301$ via discrete Fourier averaging
   ($\pi < 22/7$), both strictly below
   $b_2 - \Delta_{14} = 15363/102250 \approx 0.15025$. Enabling this rule in
   `v6` (`dplane2g`) proves 2P $p = 29$ in $3.75\text{ s}$ (`k=4: 128/192`),
   which would drop 2P $p = 137$ once $D_{2,\mathrm{cert}} \le 31.6\text{M}$ is
   certified; in Theorem B we kept 2P $p = 137$
   ($D_{2,\mathrm{cert}} = 39\text{M}$, $4{,}938$ leaves) to keep the proof
   simpler.
3. **Bonus $n = 14$ checks.** The archived log `verify_vop_primes_n14.log` also
   contains 2P $p = 107$ ($190.66\text{ s}$), and `n14_1d_p23_diag.log`
   documents the $12{,}288$ shifted lifts with $e = 3$ free coordinates at
   $n = 14$, $p = 23$, $l = 1024$.

### 6. Engineering notes for $n \ge 17$

At $n = 16$, 1D search-node counts scaled roughly as $p^{10.0}$
($32.1\text{B}$ at $p = 127$ to $168.9\text{B}$ at $p = 149$), with over $97\%$
in the $r = 2$ branch. Pushing to $n = 17$ ($p \sim 157\text{–}167$) will
benefit from multi-machine sharding (basic `shard_i/shard_k` hooks are already
present in `v6`), shrinking `cost_col` to `uint16_t` to improve L1 cache
residency, and stronger symmetry breaking or multi-row bounds inside the
$r = 2$ branch. In our benchmarks, splitting $r = 2$ by maximum directed
$x \mapsto \operatorname{fold}(2x)$ chain length saved $29\%$–$45\%$ of nodes
at dense $p \le 79$, but only $4\%$ at sparse $n/h \approx 0.20$, where
`USE_MSPLIT=0` was faster.

## Note on the LaTeX source (not in `MANIFEST.sha256`)

The companion submission draft files (`vop_spheres_n8_n16.tex`, `appendix_bases.tex`, `appendix_primes.tex`, `appendix_manifest.tex`, `vop_spheres_n8_n16.pdf`) compile cleanly with standard `pdflatex` (three passes, zero warnings). Replace the placeholder Zenodo DOI `10.5281/zenodo.XXXXXXX` in `vop_spheres_n8_n16.tex` after reserving a record.

## License and citation

MIT for code, CC-BY-4.0 for data.
