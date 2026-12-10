# `fq-char2-superpoly-chowla`

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25012626.svg)](https://doi.org/10.5281/zenodo.25012626)

**Elementary Sub-Exponential ($\exp(-c\sqrt{n})$) Chowla–Walsh–Gowers–BDH Cancellation and Fixed $q=2$ / $\mathbb{F}_{2^r}[T]$ Positive Linear-Bandwidth Complex Type II & Binary-Goldbach Semiprime Cancellation (Lean 4.36 Formalization & Python Verification)**

**特征 2 有限域 $\mathbb{F}_{2^r}[T]$ 上初等亚指数（$\exp(-c\sqrt{n})$）Chowla–Walsh–Gowers–BDH 抵消与固定 $q=2$ 正线性带宽复权 Type II / 二元哥德巴赫半素数抵消（Lean 4.36 形式化与 Python 验证）**

---

## Overview / 概述 (`v0.3.0`)

This standalone repository provides a kernel-verified **Lean 4.36.0** formalization (`SuperPolyChar2`, **96 proof modules**, **52,809 lines**, **1,088 theorems/lemmas**, **106 headline theorems audited via `#print axioms`**, 0 `sorry`/0 `admit`/0 custom axioms) together with five independent **Python** verification suites, proving unconditional (zero Weil Riemann Hypothesis) theorems over every finite field $K = \mathbb{F}_{2^r}$ of characteristic $2$ — and explicitly at the fixed smallest modulus $q = 2$ ($\mathbb{F}_2[T]$).

本独立仓库提供经过 Lean 4.36.0 内核验证的形式化证明库（`SuperPolyChar2`，共 **96 个证明模块**、**52,809 行**、**1,088 条定理/引理**、**106 条核心定理经 `#print axioms` 全检**，零 `sorry`/零 `admit`/零自定义公理）及五套独立 Python 验证脚本，针对任意特征 2 有限域 $K = \mathbb{F}_{2^r}$（特别是固定最小域 $q = 2$ 即 $\mathbb{F}_2[T]$）无条件（不依赖 Weil 黎曼猜想）建立以下核心结果：

---

## Headline Breakthroughs (`v0.3.0`: `Part37`–`Part40`) / 核心新突破

1. **Positive Linear-Bandwidth Complex-Weighted Bilinear Type II Cancellation** (`Part39s`–`Part39t`, `Part39w`, `Part40d`, `Part40f`):
   - **Fixed shifts over $\mathbb{F}_2[T]$** (`Part39t.complexBilinearMu_fixed_linear_bound`): for every fixed $h \neq 0$, all sufficiently large $A$, every $B \le \lfloor A/2000 \rfloor$ (giving a fixed positive proportion $B = \lfloor n/2001 \rfloor$ at total degree $n = A + B$), and arbitrary $1$-bounded complex weights $\alpha, \beta$,
     ```math
     \left|2^{-(A+B)} \sum_{a \in \mathcal{M}_A, b \in \mathcal{M}_B} \alpha(a)\beta(b) \mu(ab + h)\right|^2 \le 80 \exp(-c_h \sqrt{A}) + 16 \cdot 2^{-B}.
     ```
     For $h = 1$, `Part39s.complexBilinearMuOne_linear_F2` widens the bandwidth to $B \le A/1000$, and `Part39w.complex_bilinear_liouville_one_linear_F2` gives uniform complex-weighted Liouville $\lambda$ cancellation up to $B \le A/4000$.
   - **Full moving-shift range over every fixed $\mathbb{F}_{2^r}[T]$** (`Part40f.full_mobius_typeII`, `Part40f.full_liouville_typeII`): for both $f \in \lbrace \mu_K, \lambda_K \rbrace$, every nonzero shift $h$ with $\deg h \le A + B + 1$ (including $\deg h = A + B$ leading-term cancellation and non-monic degree $(A+B+1)$ shifts), arbitrary $1$-bounded complex weights, and $B \le A / [80000 (3(q+1)+1)]$, the normalized sum is bounded by $C_q (q^{-B/2} + \exp(-c_q \sqrt{A}))$ (with zero $\varepsilon$ loss on the diagonal exponent $1/2$). In the monic $\deg N = A + B + 1$ specialization (`Part40d.moving_mobius_typeII`, `Part40d.moving_liouville_typeII`), the diagonal term carries bare coefficient $1$.

2. **Square-Root Exponential Decay $\exp(-c_k \sqrt{n})$ via Pairwise Witness Variance** (`Part39a`–`Part39n`, `Part39x`, `Part38b`):
   - By counting medium-degree prime divisors on each axis and exploiting exact pairwise ($2$-axis) CRT mixed second moments without iterated outer Cauchy–Schwarz:
     - **Over $\mathbb{F}_2[T]$** (`Part39h.chowla_sqrt_F2`, `Part39n.moving_walsh_sqrt_F2`): for every fixed $k \ge 1$, all sufficiently large $n$, all pairwise distinct shifts $h_1,\dots,h_k$ with $\deg h_i < n$, and all additive Walsh characters $\psi$,
       ```math
       \left|2^{-n} \sum_{F \in \mathcal{M}_n} \psi(F) \prod_{i=1}^k \mu(F + h_i)\right| \le \exp(-c_k \sqrt{n}),
       ```
       extending to $\exp(-c\sqrt{n})$ bounds over $\mathbb{F}_2[T]$ for Gowers $U^s$ (`Part39k.sqrt_gowers`), Level-1 BDH single $\mu$ variance (`Part39k.sqrt_bdh_single`), and single-Liouville Walsh (`Part38b.sqrt_liouville_walsh`).
     - **Over every fixed characteristic-2 finite field $\mathbb{F}_{2^r}[T]$** (`Part39x.fullSpaceCorrK_uniform_moving_sqrt`): the untwisted uniform moving-shift $k$-point Möbius correlation obeys $|\mathcal{C}_{K,h}(n)| \le \exp(-c_{K,k} \sqrt{n})$ for all sufficiently large $n$.

3. **Positive Linear-Bandwidth Shifted Semiprimes, Moving Binary-Goldbach Semiprimes & $r$-Almost Primes** (`Part37f`–`Part37m`, `Part39r`, `Part39v`, `Part39x`, `Part39y`):
   - **Shifted semiprimes**: normalized by $I_q(A) I_q(B)$, $\mu(PQ+1)$ over $\mathbb{F}_2[T]$ achieves $\le \sqrt{6/A}$ on $A^3 \le 2^B, B \le A/1000$ and $\le \exp(-v\sqrt{A})$ on $\sqrt{A} \le B \le A/1000$ (`Part39r`); multi-point shifted semiprimes over every $\mathbb{F}_{2^r}[T]$ reach positive linear bandwidth for both $\mu$ and $\lambda$ (`Part37f`, `Part37i`).
   - **Uniform moving-target binary Goldbach semiprimes** (`Part39v.movingPrimePair_sqrt_to_linear`, `Part39x.movingLiouvillePrimePair_sqrt_to_linear`): uniformly over every monic $N$ of degree $A + B + 1$, both $\mu(N + PQ)$ and $\lambda(N + PQ)$ achieve positive linear bandwidth ($B \le A/100000$ for $\mu$ and $B \le A/400000$ for $\lambda$ at $q = 2$) with $\exp(-v\sqrt{A})$ decay on $\sqrt{A} \le B \le \theta A$.
   - **$r$-Almost primes** (`Part37j`, `Part37m`): fixed and moving-target linear-bandwidth cancellation for $\mu$ and $\lambda$ on products of $r$ primes.
   - *(Honest boundary: the single-prime sum $\sum_{P \in \mathcal{I}_n} \mu(P + h)$ still requires balanced Type II control across $[n/3, n/2]$ and remains open.)*

4. **Critical Boundary $c = 1/\ln 2$ & Multi-Axis Obstructions** (`Part38a`–`Part38c`, `Part39k`):
   - Attains the exact critical boundary $-\frac{1}{\ln 2}(\ln n)(\ln\ln n) + \frac{1}{\ln 2}(\ln n)(\ln\ln\ln n) + O(\ln n)$ across all `Part32`/`Part34`/`Part35` families (with exact root-extraction losses $2^{-(s-1)}$, $2^{-(D-1)}$, $2^{-s}$), paired with rigorous multi-axis obstruction theorems (`Part38c`).

---

## Foundation Suite (`v0.1.0`–`v0.2.0`: `Part32`–`Part36` & `FrobRankNullityObstruction`) / 基础体系

1. **Arbitrary-Polynomial & Super-Polynomial Möbius Chowla** (`Part32a`–`Part32d2`): $|\mathcal{C}_{K,h}(n)| \le C (\ln n)^d / n^d$ ($\forall d \ge 1$) and $\le C \exp(-c (\ln n)(\ln \ln n))$ ($\forall c < 1/\ln 2$) over every $\mathbb{F}_{2^r}[T]$.
2. **Arbitrary-Polynomial & Super-Polynomial Liouville $\lambda$-Chowla, Single $\lambda$ Walsh $L^\infty$ & $U^2$** (`Part34a1`–`Part34c`): matching $O((\ln n)^d / n^d)$ and $\exp(-c (\ln n)(\ln \ln n))$ ($c < 1/\ln 2$) bounds for $\lambda$-Chowla, single $\lambda$ Walsh ($c < 1/\ln 2$), and $U^2$ ($c < 1/(2\ln 2)$).
3. **Uniform Moving-Shift Super-Polynomial Walsh $L^\infty$, All-Order Gowers $U^s$, ANF Sarnak, GvN & Level-1 BDH** (`Part35a1`–`Part35c`): uniform over all injective $\deg h_i < n$ and all $\gamma : K[T] \to \mathbb{F}_2$, with exact single $\mu$ BDH relative asymptotic down to $n - D \le \frac{c_0}{\ln q}(\ln n)(\ln\ln n)$.
4. **Exact Frobenius Obstructions & $K[T]/(P^2)$ Conductor-Squared Barrier** (`FrobRankNullityObstruction`, `Part36a`): sharp rank–nullity degree gap $\deg(\mathrm{split}_1(\Lambda(ab+h))) + 1 \ge \dim_K W + (\deg b - \deg R_b)$, pointwise Chen–Möbius identity, exact Frobenius-freezing identities for $\lambda$ and $\mu$, strict non-periodicity mod $P$ & exact 2D DFT RMS $\sqrt{1 - q^{-d}} q^d$ on $K[T]/(P^2)$, and the $[1/3, 1/2]$ subset-sum partition lemma.
5. **Sublinear $B = o(n)$ General Type II & Semiprime / Binary-Goldbach Baseline** (`Part33a`–`Part33c`, `Part36b`–`Part36c`): zero-Weil-RH general Type II on all sublinear $B = o(n)$ and shifted-semiprime / uniform binary-Goldbach cancellation for $\mu$ and $\lambda$.

---

## Upstream Ecosystem & Attribution / 上游生态与署名

This repository depends on the `Char2Chowla` Lean 4.36 library from Part I and sits alongside the companion characteristic-2 Chowla series:

- **Part I (Upstream dependency, MIT)**: [`CappuChira/fq-char2-full-chowla-collapse`](https://github.com/CappuChira/fq-char2-full-chowla-collapse) — elementary fixed $q$ Chowla collapse over $\mathbb{F}_{2^r}[T]$ ($O((\log n)^2 / n^2)$ all-order Chowla, Liouville, and $T$-dual quadrant infrastructure `Part1`–`Part30c`). Pinned via Lake at commit `14025b636c5397ba9719350473e1b0e2361b17de` (`subDir = "lean"`).
- **Part II (Companion)**: [`CappuChira/fq-char2-chowla-monodromy`](https://github.com/CappuChira/fq-char2-chowla-monodromy) — monodromy, Cartan $\tau_4 \ge 2$ gap, 2-adic Walsh calculus, and base-4 automaton for characteristic-2 Chowla over $\mathbb{F}_{2^r}[T]$.

---

## Verified Headline Theorems / 核心内核验证定理（106 条）

All **106 headline theorems** are audited in `lean/SuperPolyChar2/AxiomsCheck.lean` via `#print axioms`, depending strictly on Lean's three standard axioms `[propext, Classical.choice, Quot.sound]`:

| Suite | Modules | Audited Theorems | Summary |
|---|---|---:|---|
| **Part32** (`Part32a`–`Part32d2`) | 10 | 4 | Arbitrary-poly $O((\ln n)^d/n^d)$ & super-poly $\exp(-c(\ln n)(\ln\ln n))$ ($c < 1/\ln 2$) Möbius Chowla over $\mathbb{F}_2[T]$ & $\mathbb{F}_{2^r}[T]$ |
| **FrobObstruction** (`FrobRankNullityObstruction`) | 1 | 3 | Exact Frobenius rank–nullity degree-gap obstruction & pointwise Chen–Möbius identity over $\mathbb{F}_2[T]$ & $\mathbb{F}_{2^r}[T]$ |
| **Part33** (`Part33a`–`Part33c`) | 4 | 5 | Fixed $q=2$ & general $\mathbb{F}_{2^r}[T]$ shifted-semiprime $\mu$-Chowla, zero-shift stripping & uniform binary-Goldbach $\mu(N+PQ)$ |
| **Part34** (`Part34a1`–`Part34c`) | 10 | 10 | Arbitrary-poly & super-poly Liouville $\lambda$-Chowla ($c < 1/\ln 2$), single $\lambda$ Walsh $L^\infty$ ($c < 1/\ln 2$) & $U^2$ ($c < 1/(2\ln 2)$) |
| **Part35** (`Part35a1`–`Part35c`) | 5 | 22 | Uniform moving-shift Walsh $L^\infty$, all-order Gowers $U^s$, all-degree ANF Sarnak, GvN & Level-1 BDH variance/asymptotics |
| **Part36** (`Part36a`–`Part36c`) | 8 | 16 | Frobenius-freezing identities, $K[T]/(P^2)$ conductor-squared barrier, $[1/3,1/2]$ subset-sum, sublinear $B=o(n)$ general Type II ($\mu,\lambda$, uniform $N$) & semiprime/Goldbach Liouville $\lambda$ |
| **Part37** (`Part37a`–`Part37m`) | 13 | 9 | Zero-rare-pairs axes, linear-bandwidth multi-point shifted semiprimes ($\mu,\lambda$ over $\mathbb{F}_{2^r}[T]$) & fixed/moving $r$-almost primes |
| **Part38** (`Part38a`–`Part38c`) | 3 | 9 | Exact critical boundary $c = 1/\ln 2$ across $\mu,\lambda$, Walsh families + $\exp(-c\sqrt{n})$ single $\lambda$ Walsh + multi-axis obstruction theorems |
| **Part39** (`Part39a`–`Part39y`) | 34 | 23 | Pairwise witness variance $\exp(-c\sqrt{n})$ Chowla/Walsh/Gowers/BDH (over $\mathbb{F}_2[T]$ & untwisted $\mathbb{F}_{2^r}[T]$), linear-bandwidth fixed-shift complex Type II ($\mu,\lambda$), moving semiprimes & super-poly windows |
| **Part40** (`Part40a`–`Part40f`) | 8 | 5 | Full-range ($\deg h \le A+B+1$, incl. degree-drop & non-monic) positive linear-bandwidth complex Type II ($\mu,\lambda$) over every $\mathbb{F}_{2^r}[T]$, with bare diagonal coefficient $1$ for monic $\deg N = A+B+1$ |

---

## Repository Layout / 仓库结构

```text
.
├── CITATION.cff
├── LICENSE
├── README.md
├── lean/
│   ├── lean-toolchain                          # leanprover/lean4:v4.36.0
│   ├── lakefile.toml                           # depends on mathlib4 + Char2Chowla (subDir = "lean")
│   ├── lake-manifest.json
│   ├── SuperPolyChar2.lean                     # root aggregator (96 proof modules)
│   └── SuperPolyChar2/
│       ├── Part32a..Part32d2 (10 files)        # d-axis super-polynomial Mobius Chowla
│       ├── FrobRankNullityObstruction.lean     # Frobenius rank-nullity obstruction & Chen-Mobius
│       ├── Part33a..Part33c (4 files)          # shifted-semiprime Chowla & binary-Goldbach Mobius
│       ├── Part34a1..Part34c (10 files)        # dilated square-reduction & super-poly Liouville lambda
│       ├── Part35a1..Part35c (5 files)         # uniform moving-shift Walsh, Gowers U^s, ANF, GvN & BDH
│       ├── Part36a..Part36c (8 files)          # K[T]/(P^2) barrier, sublinear Type II & semiprime Liouville
│       ├── Part37a..Part37m (13 files)         # zero-rare-pairs, linear semiprimes & r-almost primes
│       ├── Part38a..Part38c (3 files)          # exact c = 1/ln 2 critical boundary & multi-axis obstructions
│       ├── Part39a..Part39y (34 files)         # pairwise witness variance exp(-c sqrt(n)) & linear Type II
│       ├── Part40a..Part40f (8 files)          # full moving-shift linear complex Type II over every F_{2^r}[T]
│       └── AxiomsCheck.lean                    # `#print axioms` audit on all 106 headline theorems
└── python/
    ├── verify_frontier_4a_v2.py                # 7 independent verification suites for super-poly Mobius Chowla
    ├── verify_frontier_4b_v2.py                # 4 independent verification suites for obstruction & semiprime/Goldbach
    ├── verify_frontier_5a.py                   # verification suite for Part34/Part35 (Liouville, moving-shift, Gowers, BDH)
    ├── verify_frontier_5b_v2.py                # 6 independent verification suites for Part36 & patched Weil-1948 Type I notes
    └── verify_prime_factor_witnesses.py        # exact CRT rank & 2^20 mixed-moment checks for pairwise witness variance
```

---

## Reproducing the Verification / 复现验证

### 1. Lean 4.36 Kernel Build & Axiom Audit

Requires Lean `v4.36.0` (`elan`) and network access on first build to fetch `mathlib4` (cached oleans via `lake exe cache get`) and upstream `Char2Chowla`:

```bash
cd lean
lake exe cache get
lake --wfail build SuperPolyChar2 AxiomsCheck
lake env lean SuperPolyChar2/AxiomsCheck.lean
```

The `--wfail` flag enforces zero warnings across the entire 96-module build, and `AxiomsCheck.lean` prints the exact axiom list for each of the 106 headline theorems (verified to be strictly `[propext, Classical.choice, Quot.sound]`).

### 2. Python Verification Suites

Requires Python 3.10+ (tested with Python 3.14, standard library only):

```bash
python python/verify_frontier_4a_v2.py
python python/verify_frontier_4b_v2.py
python python/verify_frontier_5a.py
python python/verify_frontier_5b_v2.py
python python/verify_prime_factor_witnesses.py
```

All five scripts exit with code `0` and `0` failures.

---

## License

MIT License — see [`LICENSE`](LICENSE). Copyright (c) 2026 Changlong Du.
Upstream `Char2Chowla` dependency (`CappuChira/fq-char2-full-chowla-collapse`) is MIT-licensed; Mathlib4 is Apache-2.0-licensed.
