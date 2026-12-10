# Möbius and Liouville estimates in characteristic two

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25012626.svg)](https://doi.org/10.5281/zenodo.25012626)

This Lean 4.36 library studies correlations on monic polynomials and bilinear sums over $K[T]$, where $K$ is a fixed finite field of characteristic two. It depends on the Part I library, `Char2Chowla`. The Python scripts check finite examples.

本库用 Lean 4.36 形式化特征二有限域上多项式的莫比乌斯与刘维尔函数估计。v0.3.0 的结果包括移动位移相关和、带复权的双线性和，以及在两个不可约多项式的乘积上取平均的估计。下文分别列出适用的域、次数范围和定理出处。

## Results in v0.3.0 / 本版结果

### Correlations over monic polynomials

Fix $K=\mathbb F_q$ of characteristic two and $k\ge 1$. For sufficiently large $n$, the normalized average of $\prod_{i=1}^k\mu(F+h_i)$ over all degree-$n$ monic $F$ has absolute value at most $\exp(-c_{q,k}\sqrt n)$. The bound is uniform over pairwise distinct shifts of degree less than $n$. Over $\mathbb F_2[T]$ it also holds after multiplication by any additive Walsh character. The proof uses mixed second moments for pairs of prime-divisor counts. [Untwisted theorem](lean/SuperPolyChar2/Part39xOddLeadingRows.lean) · [Walsh theorem](lean/SuperPolyChar2/Part39nUniformWalshSqrt.lean)

Over $\mathbb F_2[T]$, there are related bounds for fixed-order Gowers norms, for the error in the single-Möbius BDH variance formula, and for Walsh coefficients of the Liouville function. See `Part39k.sqrt_gowers`, `Part39k.sqrt_bdh_single`, and `Part38b.sqrt_liouville_walsh`.

### Weighted bilinear sums (Type II)

Let $a,b$ range over monic polynomials of degrees $A,B$, respectively. The weights $\alpha(a),\beta(b)$ may be complex and have absolute value at most one.

- Over $\mathbb F_2[T]$, for each fixed nonzero $h$, sufficiently large $A$, and $B\le A/2000$, the normalized average of $\alpha(a)\beta(b)\mu(ab+h)$ satisfies
  $$|\mathrm{avg}|^2 \le 80\exp(-c_h\sqrt A)+16\cdot 2^{-B}.$$
  For $h=1$, the normalized averages tend to zero as $B$ tends to infinity in the ranges $B\le A/1000$ for Möbius and $B\le A/4000$ for Liouville (`Part39s`, `Part39w`). [Fixed-shift theorem](lean/SuperPolyChar2/Part39tFixedShiftTypeII.lean)
- Over each fixed $\mathbb F_q[T]$ of characteristic two, take $f=\mu$ or $\lambda$. For sufficiently large $A$, $B\le A/[80000(3(q+1)+1)]$, and any nonzero $h$ of degree at most $A+B+1$, the absolute normalized average for $f(ab+h)$ is bounded by
  $$C_q\big(q^{-B/2}+\exp(-c_q\sqrt A)\big).$$
  For monic $h$ of degree exactly $A+B+1$, `Part40d` gives coefficient $1$ on $q^{-B/2}$. [General-shift theorems](lean/SuperPolyChar2/Part40fChangeVariable.lean)

### Averages over products of irreducibles

Here $P,Q$ range over monic irreducibles of degrees $A,B$. The sums are divided by the number of ordered pairs.

- Over $\mathbb F_2[T]$, the absolute mean of $\mu(PQ+1)$ is at most $\exp(-v\sqrt A)$ for sufficiently large $A$ and $\sqrt A\le B\le A/1000$ (`Part39r`).
- For monic $N$ of degree $A+B+1$, the corresponding means of $\mu(N+PQ)$ and $\lambda(N+PQ)$ satisfy bounds of this form, uniformly in $N$. At $q=2$ the upper endpoints are $A/100000$ and $A/400000$, respectively (`Part39v`, `Part39x`). These are signed averages over $P,Q$. Counting representations of $N$ as a sum of two irreducibles is a separate problem.
- `Part37f` and `Part37i` treat several shifts over fixed characteristic-two fields. `Part37j` and `Part37m` treat products of a fixed number of irreducible factors. The single-prime average of $\mu(P+h)$ for general fixed nonzero $h$ remains open in this project.

### Bounds from logarithmic depth

`Part38a` gives upper bounds for Möbius and Liouville correlations and for Walsh twists by choosing the number of differencing steps as a function of $n$. With $L=\log n$, the exponent in these bounds is $-L\log L/\log 2+L\log\log L/\log 2+O(L)$. `Part38c` proves obstructions for sequential axes and completion on a single fibre. [Logarithmic-depth estimates](lean/SuperPolyChar2/Part38aCriticalBoundary.lean) · [Obstruction statements](lean/SuperPolyChar2/Part38cAxisObstructions.lean)

## Related repositories / 相关仓库

- [Part I](https://github.com/CappuChira/fq-char2-full-chowla-collapse) supplies the `Char2Chowla` dependency. Lake pins commit `14025b636c5397ba9719350473e1b0e2361b17de`.
- [Part II](https://github.com/CappuChira/fq-char2-chowla-monodromy) studies monodromy and related estimates in characteristic two.

## Module index and axiom checks / 模块与公理检查

[`AxiomsCheck.lean`](lean/SuperPolyChar2/AxiomsCheck.lean) lists 106 declarations and uses `#print axioms` to report their dependencies. The expected axioms are `propext`, `Classical.choice`, and `Quot.sound`.

| Suite | Modules | Declarations checked | Summary |
|---|---|---:|---|
| **Part32** (`Part32a`–`Part32d2`) | 10 | 4 | Arbitrary-poly $O((\ln n)^d/n^d)$ & super-poly $\exp(-c(\ln n)(\ln\ln n))$ ($c < 1/\ln 2$) Möbius Chowla over $\mathbb{F}_2[T]$ & $\mathbb{F}_{2^r}[T]$ |
| **FrobObstruction** (`FrobRankNullityObstruction`) | 1 | 3 | Exact Frobenius rank–nullity degree-gap obstruction & pointwise Chen–Möbius identity over $\mathbb{F}_2[T]$ & $\mathbb{F}_{2^r}[T]$ |
| **Part33** (`Part33a`–`Part33c`) | 4 | 5 | Fixed $q=2$ & general $\mathbb{F}_{2^r}[T]$ shifted-semiprime $\mu$-Chowla, zero-shift stripping & moving-target $\mu(N+PQ)$ |
| **Part34** (`Part34a1`–`Part34c`) | 10 | 10 | Arbitrary-poly & super-poly Liouville $\lambda$-Chowla ($c < 1/\ln 2$), single $\lambda$ Walsh $L^\infty$ ($c < 1/\ln 2$) & $U^2$ ($c < 1/(2\ln 2)$) |
| **Part35** (`Part35a1`–`Part35c`) | 5 | 22 | Moving-shift Walsh estimates, fixed-order Gowers norms, polynomial-phase correlations, a generalized von Neumann bound over $\mathbb F_2$, and BDH variance estimates |
| **Part36** (`Part36a`–`Part36c`) | 8 | 16 | Frobenius-freezing identities, $K[T]/(P^2)$ conductor-squared barrier, $[1/3,1/2]$ subset-sum, real-weight Type II bounds for $\mu,\lambda$ with uniform shifts (cancellation when $B\to\infty$ and $B=o(A+B)$) & Liouville averages on shifted semiprimes |
| **Part37** (`Part37a`–`Part37m`) | 13 | 9 | Zero-rare-pairs axes, linear-bandwidth multi-point shifted semiprimes ($\mu,\lambda$ over $\mathbb{F}_{2^r}[T]$) & averages over products of a fixed number of irreducibles |
| **Part38** (`Part38a`–`Part38c`) | 3 | 9 | Logarithmic-depth upper bounds at $c = 1/\ln 2$ across $\mu,\lambda$, Walsh families + $\exp(-c\sqrt{n})$ single $\lambda$ Walsh + multi-axis obstruction theorems |
| **Part39** (`Part39a`–`Part39y`) | 34 | 23 | Moving-shift Möbius correlations over fixed characteristic-two fields. Walsh, Gowers and BDH error estimates at $q=2$. Fixed-shift bilinear sums and semiprime averages. |
| **Part40** (`Part40a`–`Part40f`) | 8 | 5 | Moving shifts ($\deg h \le A+B+1$, incl. degree-drop & non-monic) positive linear-bandwidth complex Type II ($\mu,\lambda$) over every $\mathbb{F}_{2^r}[T]$, with diagonal coefficient $1$ for monic $\deg N = A+B+1$ |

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
│       ├── Part33a..Part33c (4 files)          # shifted-semiprime Chowla & moving-target Mobius averages
│       ├── Part34a1..Part34c (10 files)        # dilated square-reduction & super-poly Liouville lambda
│       ├── Part35a1..Part35c (5 files)         # uniform moving-shift Walsh, Gowers U^s, ANF, GvN & BDH
│       ├── Part36a..Part36c (8 files)          # K[T]/(P^2) barrier, sublinear Type II & semiprime Liouville
│       ├── Part37a..Part37m (13 files)         # zero-rare-pairs, linear semiprimes & r-almost primes
│       ├── Part38a..Part38c (3 files)          # logarithmic depth at c = 1/ln 2 & multi-axis obstructions
│       ├── Part39a..Part39y (34 files)         # pairwise witness variance exp(-c sqrt(n)) & linear Type II
│       ├── Part40a..Part40f (8 files)          # full moving-shift linear complex Type II over every F_{2^r}[T]
│       └── AxiomsCheck.lean                    # `#print axioms` audit on all 106 listed declarations
└── python/
    ├── verify_frontier_4a_v2.py                # 7 groups of finite checks for super-poly Mobius Chowla
    ├── verify_frontier_4b_v2.py                # 4 groups of finite checks for obstructions and semiprime averages
    ├── verify_frontier_5a.py                   # verification suite for Part34/Part35 (Liouville, moving-shift, Gowers, BDH)
    ├── verify_frontier_5b_v2.py                # 6 groups of finite checks for Part36 & patched Weil-1948 Type I notes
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

Lake treats build warnings as errors with `--wfail`. The second Lean command prints the axiom dependencies for the declarations listed in the audit.

### 2. Python Verification Suites

Requires Python 3.10+ (tested with Python 3.14, standard library only):

```bash
python python/verify_frontier_4a_v2.py
python python/verify_frontier_4b_v2.py
python python/verify_frontier_5a.py
python python/verify_frontier_5b_v2.py
python python/verify_prime_factor_witnesses.py
```

The scripts test identities, counts, and inequalities on the inputs specified in each file.

---

## License

MIT License — see [`LICENSE`](LICENSE). Copyright (c) 2026 Changlong Du.
Upstream `Char2Chowla` dependency (`CappuChira/fq-char2-full-chowla-collapse`) is MIT-licensed; Mathlib4 is Apache-2.0-licensed.
