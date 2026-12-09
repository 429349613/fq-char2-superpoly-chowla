# `fq-char2-superpoly-chowla`

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25012626.svg)](https://doi.org/10.5281/zenodo.25012626)

**Elementary Super-Polynomial Chowla Cancellation and Fixed $q=2$ Binary-Goldbach Möbius Cancellation over $\mathbb{F}_{2^r}[T]$ (Lean 4.36 Formalization & Python Verification)**

**特征 2 有限域 $\mathbb{F}_{2^r}[T]$ 上初等超多项式 Chowla 抵消与固定 $q=2$ 二元哥德巴赫莫比乌斯抵消（Lean 4.36 形式化与 Python 验证）**

---

## Overview / 概述

This standalone repository provides a kernel-verified **Lean 4.36.0** formalization (`SuperPolyChar2`, 15 modules, 15,293 lines, 282 theorems/lemmas, 0 `sorry`/`admit`/`axiom`) together with two independent **Python** numerical verification suites, proving unconditional (zero Weil Riemann Hypothesis) cancellation theorems over every finite field $K = \mathbb{F}_{2^r}$ of characteristic $2$ — and explicitly at the fixed smallest modulus $q = 2$ ($\mathbb{F}_2[T]$):

本独立仓库提供经过 Lean 4.36.0 内核验证的形式化证明库（`SuperPolyChar2`，共 15 个模块、15,293 行、282 条定理/引理，零 `sorry`/零 `admit`/零自定义公理）及两套独立 Python 验证脚本，针对任意特征 2 有限域 $K = \mathbb{F}_{2^r}$（特别是固定最小域 $q = 2$ 即 $\mathbb{F}_2[T]$）无条件（不依赖 Weil 黎曼猜想）建立以下三组主要结果：

1. **Unconditional Arbitrary-Polynomial & Super-Polynomial Chowla Cancellation** (`Part32a`–`Part32d2`):
   - For every $k \ge 1$, every injective tuple $h : \mathrm{Fin}(k) \to K[T]$, and every $d \ge 1$,
     ```math
     |\mathcal{C}_{K,h}(n)| \le C \frac{(\ln n)^d}{n^d} \quad (n \ge 2).
     ```
   - Optimizing the axis dimension $d = d(n)$ yields super-polynomial decay for every $c < 1/\ln 2 \approx 1.442695$:
     ```math
     |\mathcal{C}_{K,h}(n)| \le C \exp\bigl(-c (\ln n)(\ln \ln n)\bigr) \quad (n \ge 3).
     ```
2. **Exact Frobenius Rank–Nullity Degree-Gap Obstruction & Chen–Möbius Identity** (`FrobRankNullityObstruction`):
   - Sharp rank–nullity obstruction showing why any $a$-independent linear multiplier $\Lambda \in K[T] \setminus \lbrace 0 \rbrace$ applied to $a \cdot b + h$ either has trivial Frobenius-freezing kernel ($\dim_K W = 0$) or incurs an exact degree gap
     ```math
     \deg\bigl(\mathrm{split}_1(\Lambda(ab+h))\bigr) + 1 \ge \dim_K W + (\deg b - \deg R_b),
     ```
     together with the exact pointwise Chen–Möbius identity over $\mathbb{F}_2[T]$ and $K[T]$.
3. **Unconditional Fixed $q=2$ & General $\mathbb{F}_{2^r}[T]$ Shifted-Semiprime Chowla and Uniform Binary-Goldbach Möbius Cancellation** (`Part33a`–`Part33c`):
   - **Shifted-Semiprime Chowla**: for every $k \ge 1$, $B \ge 2$, $A \ge 100 k^2 B$, and pairwise distinct nonzero shifts $h_1,\dots,h_k \in K[T]$ of degree $< B$,
     ```math
     \left|\frac{1}{I_q(A) I_q(B)} \sum_{P \in \mathcal{I}_A} \sum_{Q \in \mathcal{I}_B} \prod_{i=1}^k \mu(PQ + h_i)\right| \le C \left(\sqrt{\frac{(A+B)B}{q^B}} + \frac{B + \ln(A+B)}{\sqrt{A+B}}\right),
     ```
     plus the zero-shift stripping corollary at $q = 2$ (`cor_q2_strip_zero_shift`).
   - **Uniform Binary-Goldbach Möbius Cancellation**: for all $n \ge 4$, $B \ge 2$ with $100B \le n - 1 - B$, and **uniformly over every** monic $N \in \mathcal{M}_n(K)$ (in particular over $\mathbb{F}_2[T]$),
     ```math
     \left|\frac{1}{I_q(n-1-B) I_q(B)} \sum_{P \in \mathcal{I}_{n-1-B}} \sum_{Q \in \mathcal{I}_B} \mu(N + PQ)\right| \le C \left(\sqrt{\frac{nB}{q^B}} + \frac{B + \ln n}{\sqrt{n}}\right),
     ```
     which is $o(1)$ uniformly in $N$ whenever $3 \log_q n \le B(n) = o(\sqrt{n})$.

---

## Upstream Ecosystem & Attribution / 上游生态与署名

This repository depends on the `Char2Chowla` Lean 4.36 library from Part I and sits alongside the companion characteristic-2 Chowla series:

- **Part I (Upstream dependency, MIT)**: [`CappuChira/fq-char2-full-chowla-collapse`](https://github.com/CappuChira/fq-char2-full-chowla-collapse) — elementary fixed $q$ Chowla collapse over $\mathbb{F}_{2^r}[T]$ ($O((\log n)^2 / n^2)$ all-order Chowla, Liouville, and $T$-dual quadrant infrastructure `Part27*`, `Part29a`–`Part29d`). Pinned via Lake at commit `14025b636c5397ba9719350473e1b0e2361b17de` (`subDir = "lean"`).
- **Part II (Companion)**: [`CappuChira/fq-char2-chowla-monodromy`](https://github.com/CappuChira/fq-char2-chowla-monodromy) — monodromy, Cartan $\tau_4 \ge 2$ gap, 2-adic Walsh calculus, and base-4 automaton for characteristic-2 Chowla over $\mathbb{F}_{2^r}[T]$.

---

## Verified Headline Theorems / 核心内核验证定理（12 条）

All 12 headline theorems are checked in `lean/SuperPolyChar2/AxiomsCheck.lean` via `#print axioms`, depending strictly on Lean's three standard axioms `[propext, Classical.choice, Quot.sound]`:

| # | Lean Identifier | Module | Statement Summary |
|---|---|---|---|
| 1 | `SuperPolyChar2.Part32d.thm_arbitrary_poly_chowla_F2` | `Part32d2SuperPolyChowlaClosure.lean` | Arbitrary-polynomial $O((\ln n)^d / n^d)$ Chowla over $\mathbb{F}_2[T]$ ($\forall d \ge 1$) |
| 2 | `SuperPolyChar2.Part32d.thm_arbitrary_poly_chowla_Fq` | `Part32d2SuperPolyChowlaClosure.lean` | Arbitrary-polynomial $O((\ln n)^d / n^d)$ Chowla over any char-2 finite field $K[T]$ |
| 3 | `SuperPolyChar2.Part32d.thm_superpoly_chowla_F2` | `Part32d2SuperPolyChowlaClosure.lean` | Super-polynomial $\exp(-c(\ln n)(\ln\ln n))$ Chowla over $\mathbb{F}_2[T]$ ($\forall c < 1/\ln 2$) |
| 4 | `SuperPolyChar2.Part32d.thm_superpoly_chowla_Fq` | `Part32d2SuperPolyChowlaClosure.lean` | Super-polynomial $\exp(-c(\ln n)(\ln\ln n))$ Chowla over any char-2 finite field $K[T]$ |
| 5 | `SuperPolyChar2.FrobObstruction.thm_frob_rank_nullity_obstruction_F2` | `FrobRankNullityObstruction.lean` | Frobenius rank–nullity degree-gap obstruction over $\mathbb{F}_2[T]$ |
| 6 | `SuperPolyChar2.FrobObstruction.thm_frob_rank_nullity_obstruction_Fq` | `FrobRankNullityObstruction.lean` | Frobenius rank–nullity degree-gap obstruction over any char-2 finite field $K[T]$ |
| 7 | `SuperPolyChar2.FrobObstruction.chen_mobius_identity_F2` | `FrobRankNullityObstruction.lean` | Exact pointwise Chen–Möbius identity over $\mathbb{F}_2[T]$ |
| 8 | `SuperPolyChar2.Part33c.thm_q2_shifted_semiprime_chowla` | `Part33cSemiprimeChowlaAndGoldbach.lean` | Unconditional fixed $q=2$ $k$-point shifted-semiprime Chowla over $\mathbb{F}_2[T]$ |
| 9 | `SuperPolyChar2.Part33c.cor_q2_strip_zero_shift` | `Part33cSemiprimeChowlaAndGoldbach.lean` | Zero-shift stripping corollary for $(k+1)$-point shifted-semiprime Chowla over $\mathbb{F}_2[T]$ |
| 10 | `SuperPolyChar2.Part33c.thm_q2_binary_goldbach_mobius_uniform` | `Part33cSemiprimeChowlaAndGoldbach.lean` | Unconditional fixed $q=2$ uniform binary-Goldbach Möbius cancellation $\mu(N + PQ)$ over $\mathbb{F}_2[T]$ |
| 11 | `SuperPolyChar2.Part33c.thm_Fq_shifted_semiprime_chowla` | `Part33cSemiprimeChowlaAndGoldbach.lean` | Unconditional $k$-point shifted-semiprime Chowla over any char-2 finite field $K[T]$ |
| 12 | `SuperPolyChar2.Part33c.thm_Fq_binary_goldbach_mobius_uniform` | `Part33cSemiprimeChowlaAndGoldbach.lean` | Unconditional uniform binary-Goldbach Möbius cancellation $\mu(N + PQ)$ over any char-2 finite field $K[T]$ |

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
│   ├── SuperPolyChar2.lean                     # root aggregator
│   └── SuperPolyChar2/
│       ├── Part32aAxisFrobeniusAndXC.lean      # (1,697 lines) d-axis Frobenius splitting & X_C/M_C bounds
│       ├── Part32b1GenLamLocalFactors.lean     # (  777 lines) general-Λ local factors & 3-step annihilation
│       ├── Part32b2GenLamVdCEngine.lean        # (1,093 lines) general-Λ multi-fibre VdC engine
│       ├── Part32bGeneralAxisVdC.lean          # (  499 lines) axis VdC assembly
│       ├── Part32c1DirSelectionAndMertens.lean # (  591 lines) direction selection & Mertens estimates
│       ├── Part32c2TwoVarSelbergSieve.lean     # (  876 lines) 2-variable Selberg sieve in K[T]
│       ├── Part32c3CofactorSumClosure.lean     # (  776 lines) cofactor sum closure
│       ├── Part32d1aAxisSubgroupsAndCrossColl.lean # (1,013 lines) axis subgroups & cross-collision bounds
│       ├── Part32d1bAxisVdCMaster.lean         # (1,157 lines) master axis VdC inequality
│       ├── Part32d2SuperPolyChowlaClosure.lean # (1,239 lines) Theorems 4A-1 & 4A-2 (F_2 & F_{2^r})
│       ├── FrobRankNullityObstruction.lean     # (  830 lines) Frobenius rank-nullity obstruction & Chen-Mobius
│       ├── Part33aSelberg1DApModQ.lean         # (1,229 lines) 1D Selberg sieve in APs mod Q
│       ├── Part33bRankinGcdAndDegDrop.lean     # (1,329 lines) Rankin gcd & degree-drop bounds
│       ├── Part33c1OffDiagParamsAndSteps.lean  # (  954 lines) off-diagonal bilinear parameters & VdC steps
│       ├── Part33cSemiprimeChowlaAndGoldbach.lean # (1,233 lines) shifted-semiprime Chowla & Goldbach Mobius
│       └── AxiomsCheck.lean                    # `#print axioms` audit on all 12 headline theorems
└── python/
    ├── verify_frontier_4a_v2.py                # 7 independent verification suites for super-poly Chowla
    └── verify_frontier_4b_v2.py                # 4 independent verification suites for obstruction & semiprime/Goldbach
```

---

## Reproducing the Verification / 复现验证

### 1. Lean 4.36 Kernel Build & Axiom Audit

Requires Lean `v4.36.0` (`elan`) and network access on first build to fetch `mathlib4` (cached oleans via `lake exe cache get`) and upstream `Char2Chowla`:

```bash
cd lean
lake exe cache get
lake --wfail build SuperPolyChar2 AxiomsCheck
```

The `--wfail` flag enforces zero warnings across the entire build, and `AxiomsCheck` prints the exact axiom list for each of the 12 headline theorems (verified to be strictly `[propext, Classical.choice, Quot.sound]`).

### 2. Python Verification Suites

Requires Python 3.10+ (tested with Python 3.14, standard library only):

```bash
python python/verify_frontier_4a_v2.py
python python/verify_frontier_4b_v2.py
```

Both scripts exit with code `0` and `0` failures:
- `verify_frontier_4a_v2.py`: validates exact $X_C$ independence, $M_C$ bounds, 3-step `subgroupFNK(R)` annihilation (552 cases), $r_0$ selection (30,000+ cases), exhaustive 3-case selector (25,444 partitions), Case 3 Walsh exponent, $\mathrm{PGL}_2(\mathbb{F}_4)$ checks (4,864 cases), and optimal $d(n)$ convergence toward $1/\ln 2$.
- `verify_frontier_4b_v2.py`: validates the Frobenius rank–nullity obstruction (17,174 exhaustive cases, 186/186 core equality witnesses), Chen–Möbius identity, general $\Lambda$ Frobenius-norm scaling (7,936 cases), shifted-semiprime & uniform binary-Goldbach Möbius cancellation (4,801 $(N, Q_1, Q_2)$ pairs, Rankin $E_{\gcd}$ and degree-drop bounds), and Kloosterman / $L$-polynomial checks.

---

## License

MIT License — see [`LICENSE`](LICENSE). Copyright (c) 2026 Changlong Du.
Upstream `Char2Chowla` dependency (`CappuChira/fq-char2-full-chowla-collapse`) is MIT-licensed; Mathlib4 is Apache-2.0-licensed.
