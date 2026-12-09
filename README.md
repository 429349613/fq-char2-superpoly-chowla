# `fq-char2-superpoly-chowla`

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25012626.svg)](https://doi.org/10.5281/zenodo.25012626)

**Elementary Super-Polynomial Chowla–Liouville–Sarnak–Gowers–BDH Cancellation and Fixed $q=2$ Sublinear Type II / Binary-Goldbach Möbius Cancellation over $\mathbb{F}_{2^r}[T]$ (Lean 4.36 Formalization & Python Verification)**

**特征 2 有限域 $\mathbb{F}_{2^r}[T]$ 上初等超多项式 Chowla–Liouville–Sarnak–Gowers–BDH 抵消与固定 $q=2$ 次线性 Type II / 二元哥德巴赫莫比乌斯抵消（Lean 4.36 形式化与 Python 验证）**

---

## Overview / 概述

This standalone repository provides a kernel-verified **Lean 4.36.0** formalization (`SuperPolyChar2`, **38 proof modules**, **38,654 lines**, **627 theorems/lemmas**, **60 headline theorems audited via `#print axioms`**, 0 `sorry`/0 `admit`/0 custom axioms) together with four independent **Python** verification suites, proving unconditional (zero Weil Riemann Hypothesis) theorems over every finite field $K = \mathbb{F}_{2^r}$ of characteristic $2$ — and explicitly at the fixed smallest modulus $q = 2$ ($\mathbb{F}_2[T]$):

本独立仓库提供经过 Lean 4.36.0 内核验证的形式化证明库（`SuperPolyChar2`，共 **38 个证明模块**、**38,654 行**、**627 条定理/引理**、**60 条核心定理经 `#print axioms` 全检**，零 `sorry`/零 `admit`/零自定义公理）及四套独立 Python 验证脚本，针对任意特征 2 有限域 $K = \mathbb{F}_{2^r}$（特别是固定最小域 $q = 2$ 即 $\mathbb{F}_2[T]$）无条件（不依赖 Weil 黎曼猜想）建立以下六组主要结果：

1. **Unconditional Arbitrary-Polynomial & Super-Polynomial Möbius Chowla Cancellation** (`Part32a`–`Part32d2`):
   - For every $k \ge 1$, every injective tuple $h : \mathrm{Fin}(k) \to K[T]$, and every $d \ge 1$,
     ```math
     |\mathcal{C}_{K,h}(n)| \le C \frac{(\ln n)^d}{n^d} \quad (n \ge 2).
     ```
   - Optimizing the axis dimension $d = d(n)$ yields super-polynomial decay for every $c < 1/\ln 2 \approx 1.442695$:
     ```math
     |\mathcal{C}_{K,h}(n)| \le C \exp\bigl(-c (\ln n)(\ln \ln n)\bigr) \quad (n \ge 3).
     ```
2. **Unconditional Arbitrary-Polynomial & Super-Polynomial Liouville $\lambda$-Chowla, Single $\lambda$ Walsh $L^\infty$ & $U^2$** (`Part34a1`–`Part34c`):
   - For every $k \ge 1$, injective $h : \mathrm{Fin}(k) \to K[T]$, every $d \ge 1$, and every $c < 1/\ln 2$,
     ```math
     |\mathcal{C}^\lambda_{K,h}(n)| \le C \frac{(\ln n)^d}{n^d} \quad (n \ge 2), \qquad |\mathcal{C}^\lambda_{K,h}(n)| \le C' \exp\bigl(-c (\ln n)(\ln \ln n)\bigr) \quad (n \ge 3),
     ```
     together with single-Liouville super-polynomial Walsh $L^\infty$ ($c < 1/\ln 2$) and Gowers $U^2$ ($c < 1/(2\ln 2)$).
3. **Uniform Moving-Shift Super-Polynomial Walsh $L^\infty$, All-Order Gowers $U^s$, All-Degree ANF Sarnak, Generalized von Neumann & Level-1 BDH** (`Part35a1`–`Part35c`):
   - Completely uniform over all injective moving shifts $\deg h_i < n$ and all additive phases $\gamma : K[T] \to \mathbb{F}_2$:
     - **Walsh $L^\infty$**: $\le C \exp(-c (\ln n)(\ln\ln n))$ for every $c < 1/\ln 2$ (and $O(n^{-A})$ for all $A \ge 1$);
     - **All-order Gowers $U^s$ ($s \ge 2$)**: $\le C \exp(-c (\ln n)(\ln\ln n))$ for every $c < 1/(2^{s-1}\ln 2)$;
     - **All-degree $D \ge 1$ ANF / polynomial-phase Sarnak**: $\le C \exp(-c (\ln n)(\ln\ln n))$ for every $c < 1/(2^{D-1}\ln 2)$ via direct $(D-1)$-step Weyl differencing;
     - **Finite-complexity Generalized von Neumann ($\mathbb{F}_2[T]$, complexity $s \ge 1$)**: $\le C \exp(-c (\ln n)(\ln\ln n))$ for every $c < 1/(2^s\ln 2)$;
     - **Level-1 BDH Variance ($1 \le D < n$)**: $\mathrm{bdhVariance}_K(h, n, D) \le (1 + L^2) q^{D - n} + C \exp(-c (\ln n)(\ln\ln n))$ for every $c < 1/\ln 2$, with exact asymptotic $(1 + o(1))(1 - q^{-1}) q^{D - n}$ for $L = 1$ down to $n - D \le \frac{c_0}{\ln q}(\ln n)(\ln\ln n)$.
4. **Exact Frobenius Obstructions: Rank–Nullity Degree Gap, Chen–Möbius Identity & $K[T]/(P^2)$ Conductor-Squared Barrier** (`FrobRankNullityObstruction`, `Part36a`):
   - Sharp rank–nullity obstruction showing why any $a$-independent linear multiplier $\Lambda \in K[T] \setminus \lbrace 0 \rbrace$ applied to $a \cdot b + h$ either has trivial Frobenius-freezing kernel ($\dim_K W = 0$) or incurs an exact degree gap
     ```math
     \deg\bigl(\mathrm{split}_1(\Lambda(ab+h))\bigr) + 1 \ge \dim_K W + (\deg b - \deg R_b),
     ```
     together with the exact pointwise Chen–Möbius identity and exact characteristic-2 Frobenius-freezing identities $\lambda(ba+h) = \lambda(b)\lambda(b^2a+bh)$ and $\mu(ba+h) = \mu(S_b)\mu(c_b^2 a + S_b h)$.
   - **$K[T]/(P^2)$ Conductor-Squared Barrier**: proves that the local Stickelberger–Berlekamp–Dalén phase $\Phi_P$ is strictly non-periodic modulo $P$ and has exact 2D Fourier RMS $\sqrt{1 - q^{-d}} \cdot q^d$ on $K[T]/(P^2)$, together with the $[1/3, 1/2]$ subset-sum partition lemma for Heath-Brown $k=3$ reduction.
5. **Unconditional Sublinear $B = o(n)$ General Bilinear Type II Cancellation for Both $\mu$ and $\lambda$** (`Part36b1a`–`Part36b`):
   - For arbitrary $1$-bounded weights $|\alpha(a)|, |\beta(b)| \le 1$, both $f \in \lbrace \mu_K, \lambda_K \rbrace$, fixed shifts and uniform moving $N \in \mathcal{M}_n(K)$, and every $\varepsilon > 0$:
     ```math
     \left|\frac{1}{q^A q^B} \sum_{a \in \mathcal{M}_A} \sum_{b \in \mathcal{M}_B} \alpha(a)\beta(b) f(ab + N)\right| \le C_{K,\varepsilon} \left(q^{-(1/2-\varepsilon)B} + \frac{B + \ln n}{n}\right) \to 0 \qquad (B \to \infty,\; B = o(n)).
     ```
6. **Unconditional Fixed $q=2$ & General $\mathbb{F}_{2^r}[T]$ Shifted-Semiprime Chowla and Uniform Binary-Goldbach Cancellation ($\mu$ and $\lambda$)** (`Part33a`–`Part33c`, `Part36c`):
   - **Shifted-Semiprime Chowla ($\mu$ and $\lambda$)**: for every $k \ge 1$, $B \ge 2$, $A \ge 100 k^2 B$, and pairwise distinct nonzero shifts $h_1,\dots,h_k \in K[T]$ of degree $< B$,
     ```math
     \left|\frac{1}{I_q(A) I_q(B)} \sum_{P \in \mathcal{I}_A} \sum_{Q \in \mathcal{I}_B} \prod_{i=1}^k f(PQ + h_i)\right| \le C \left(\sqrt{\frac{(A+B)B}{q^B}} + \frac{B + \ln(A+B)}{\sqrt{A+B}}\right),
     ```
     plus the zero-shift stripping corollary at $q = 2$ (`cor_q2_strip_zero_shift`).
   - **Uniform Binary-Goldbach Cancellation ($\mu$ and $\lambda$)**: for all $n \ge 4$, $B \ge 2$ with $100B \le n - 1 - B$, and **uniformly over every** monic $N \in \mathcal{M}_n(K)$ (in particular over $\mathbb{F}_2[T]$),
     ```math
     \left|\frac{1}{I_q(n-1-B) I_q(B)} \sum_{P \in \mathcal{I}_{n-1-B}} \sum_{Q \in \mathcal{I}_B} f(N + PQ)\right| \le C \left(\sqrt{\frac{nB}{q^B}} + \frac{B + \ln n}{\sqrt{n}}\right),
     ```
     which is $o(1)$ uniformly in $N$ whenever $3 \log_q n \le B(n) = o(\sqrt{n})$.

---

## Upstream Ecosystem & Attribution / 上游生态与署名

This repository depends on the `Char2Chowla` Lean 4.36 library from Part I and sits alongside the companion characteristic-2 Chowla series:

- **Part I (Upstream dependency, MIT)**: [`CappuChira/fq-char2-full-chowla-collapse`](https://github.com/CappuChira/fq-char2-full-chowla-collapse) — elementary fixed $q$ Chowla collapse over $\mathbb{F}_{2^r}[T]$ ($O((\log n)^2 / n^2)$ all-order Chowla, Liouville, and $T$-dual quadrant infrastructure `Part1`–`Part30c`). Pinned via Lake at commit `14025b636c5397ba9719350473e1b0e2361b17de` (`subDir = "lean"`).
- **Part II (Companion)**: [`CappuChira/fq-char2-chowla-monodromy`](https://github.com/CappuChira/fq-char2-chowla-monodromy) — monodromy, Cartan $\tau_4 \ge 2$ gap, 2-adic Walsh calculus, and base-4 automaton for characteristic-2 Chowla over $\mathbb{F}_{2^r}[T]$.

---

## Verified Headline Theorems / 核心内核验证定理（60 条）

All **60 headline theorems** are audited in `lean/SuperPolyChar2/AxiomsCheck.lean` via `#print axioms`, depending strictly on Lean's three standard axioms `[propext, Classical.choice, Quot.sound]`:

| Suite | Modules | Audited Theorems | Summary |
|---|---|---:|---|
| **Part32** (`Part32a`–`Part32d2`) | 10 | 4 | Arbitrary-poly $O((\ln n)^d/n^d)$ & super-poly $\exp(-c(\ln n)(\ln\ln n))$ ($c < 1/\ln 2$) Möbius Chowla over $\mathbb{F}_2[T]$ & $\mathbb{F}_{2^r}[T]$ |
| **FrobObstruction** (`FrobRankNullityObstruction`) | 1 | 3 | Exact Frobenius rank–nullity degree-gap obstruction & pointwise Chen–Möbius identity over $\mathbb{F}_2[T]$ & $\mathbb{F}_{2^r}[T]$ |
| **Part33** (`Part33a`–`Part33c`) | 4 | 5 | Fixed $q=2$ & general $\mathbb{F}_{2^r}[T]$ shifted-semiprime $\mu$-Chowla, zero-shift stripping & uniform binary-Goldbach $\mu(N+PQ)$ |
| **Part34** (`Part34a1`–`Part34c`) | 10 | 10 | Arbitrary-poly & super-poly Liouville $\lambda$-Chowla ($c < 1/\ln 2$), single $\lambda$ Walsh $L^\infty$ ($c < 1/\ln 2$) & $U^2$ ($c < 1/(2\ln 2)$) |
| **Part35** (`Part35a1`–`Part35c`) | 5 | 22 | Uniform moving-shift Walsh $L^\infty$, all-order Gowers $U^s$, all-degree ANF Sarnak, GvN & Level-1 BDH variance/asymptotics |
| **Part36** (`Part36a`–`Part36c`) | 8 | 16 | Frobenius-freezing identities, $K[T]/(P^2)$ conductor-squared barrier, $[1/3,1/2]$ subset-sum, sublinear $B=o(n)$ general Type II ($\mu,\lambda$, uniform $N$) & semiprime/Goldbach Liouville $\lambda$ |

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
│   ├── SuperPolyChar2.lean                     # root aggregator (38 proof modules)
│   └── SuperPolyChar2/
│       ├── Part32a..Part32d2 (10 files)        # d-axis super-polynomial Mobius Chowla
│       ├── FrobRankNullityObstruction.lean     # Frobenius rank-nullity obstruction & Chen-Mobius
│       ├── Part33a..Part33c (4 files)          # shifted-semiprime Chowla & binary-Goldbach Mobius
│       ├── Part34a1..Part34c (10 files)        # dilated square-reduction & super-poly Liouville lambda
│       ├── Part35a1..Part35c (5 files)         # uniform moving-shift Walsh, Gowers U^s, ANF, GvN & BDH
│       ├── Part36a..Part36c (8 files)          # K[T]/(P^2) barrier, sublinear Type II & semiprime Liouville
│       └── AxiomsCheck.lean                    # `#print axioms` audit on all 60 headline theorems
└── python/
    ├── verify_frontier_4a_v2.py                # 7 independent verification suites for super-poly Mobius Chowla
    ├── verify_frontier_4b_v2.py                # 4 independent verification suites for obstruction & semiprime/Goldbach
    ├── verify_frontier_5a.py                   # verification suite for Part34/Part35 (Liouville, moving-shift, Gowers, BDH)
    └── verify_frontier_5b_v2.py                # 6 independent verification suites for Part36 & patched Weil-1948 Type I notes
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

The `--wfail` flag enforces zero warnings across the entire 38-module build, and `AxiomsCheck.lean` prints the exact axiom list for each of the 60 headline theorems (verified to be strictly `[propext, Classical.choice, Quot.sound]`).

### 2. Python Verification Suites

Requires Python 3.10+ (tested with Python 3.14, standard library only):

```bash
python python/verify_frontier_4a_v2.py
python python/verify_frontier_4b_v2.py
python python/verify_frontier_5a.py
python python/verify_frontier_5b_v2.py
```

All four scripts exit with code `0` and `0` failures.

---

## License

MIT License — see [`LICENSE`](LICENSE). Copyright (c) 2026 Changlong Du.
Upstream `Char2Chowla` dependency (`CappuChira/fq-char2-full-chowla-collapse`) is MIT-licensed; Mathlib4 is Apache-2.0-licensed.
