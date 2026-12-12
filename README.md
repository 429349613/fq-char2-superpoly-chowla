# Möbius and Liouville estimates in characteristic two

[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25012626-blue.svg)](https://doi.org/10.5281/zenodo.25012626)

This Lean 4.36 library studies correlations on monic polynomials and bilinear sums over $K[T]$, where $K$ is a fixed finite field of characteristic two. It depends on the Part I library, `Char2Chowla`. The Python scripts check finite examples.

本库研究固定特征二有限域上的莫比乌斯与刘维尔函数。v0.6.0 对每个固定非零移位 $h$，在次数恰为 $n$ 的全部首一不可约多项式 $P$ 上，证明两个移位均值均以 $O_{q,h}((\log n)^2/(n\log\log n))$ 趋于零。证明复用三分之一带宽的 Type II 估计和两步 Buchstab 恒等式，无需 Weil 倒根界。

## Extensions to v0.8.1

The following results are part of this branch. The versioned sections below describe the earlier releases.

- [Uniform thresholds](lean/SuperPolyChar2/ExtensionThreshold.lean) and [affine restrictions](lean/SuperPolyChar2/ExtensionAffine.lean). For each fixed positive correlation order, one degree threshold works simultaneously for every finite field of characteristic two. The Walsh estimates transfer to affine subspaces, with loss equal to their index.
- [Signs at shifted primes](lean/SuperPolyChar2/ExtensionSigns.lean) and [reciprocal roots](lean/SuperPolyChar2/ExtensionWeakRoots.lean). For a fixed nonzero shift, the two Möbius signs occur with equal limiting proportions on the squarefree support. The two Liouville signs each have limiting proportion one half on the full prime layer. The one-point Walsh estimate gives a weak reciprocal-root bound for nonprincipal characters of arbitrary monic modulus.
- [Linearized values](lean/SuperPolyChar2/ExtensionLinearized.lean). Normalization treats any nonzero common multiplier of the nonlinear coefficients. The family is `Q (Σ_{j=0}^d c_j F^(2^j))² + AF + B`, with `Q A c_d ≠ 0`.
- [Binary correlations](lean/SuperPolyChar2/ExtensionDigits.lean). For the shift one the valuation-two count through degree `N ≥ 4` differs from `3N/π²` by at most [`12√N`](lean/SuperPolyChar2/ExtensionDensity.lean). The [third-digit and signed correlation series](lean/SuperPolyChar2/ExtensionSeries.lean) are transcendental over `F₂(z)` and `ℚ(z)`, respectively.
- [Strict rough layers](lean/SuperPolyChar2/ExtensionRough.lean). For fixed `u > 1`, the unsigned, Möbius and Liouville sums over shifted binary primes, divided by `S(h) 2^n/n²`, converge in probability to `u ω(u)`, `−ρ(u−1)` and `−ρ(u−1)`, respectively. The probability space consists of the nonzero shifts of degree below `n` divisible by `X(X+1)`. These three limits use no external analytic hypotheses.

### Quantitative comparison with explicit analytic inputs

The [finite Fourier and residue identities](lean/SuperPolyChar2/ExtensionTransfer.lean), [nonunit estimates](lean/SuperPolyChar2/ExtensionNonunit.lean), [ratio comparison](lean/SuperPolyChar2/ExtensionRatio.lean) and [degree-pattern bounds](lean/SuperPolyChar2/ExtensionPatterns.lean) separate the elementary steps from the external results. The quantitative endpoints in [ExtensionEstimates](lean/SuperPolyChar2/ExtensionEstimates.lean) have explicit hypotheses.

| Input | Scope |
| --- | --- |
| [HayesInput](lean/SuperPolyChar2/ExtensionHayes.lean) | Binary rational-frequency approximation and denominator estimate from [Pollack, Lemmas 2.2 and 2.3](https://www.pollack-math.net/gcremarks-ijnt.pdf) |
| [GorodetskyInput](lean/SuperPolyChar2/ExtensionTwist.lean) | Dirichlet specialization of the factorization-function estimate in [Gorodetsky, Theorem 2.1, (2.2)](https://arxiv.org/pdf/1810.00483#page=5) |
| [PollackInput](lean/SuperPolyChar2/ExtensionPollack.lean) | The prime-pair mean square in [Pollack, Theorem 1.1](https://www.pollack-math.net/gcremarks-ijnt.pdf), with both leading coefficients equal to one |

The first two inputs suffice for `rough_centered_bound`. All three enter `rough_ratio_bound` and `pattern_bound`, the latter via [a maximum over degree patterns before averaging](lean/SuperPolyChar2/ExtensionPatternLimit.lean). The exponential error concerns the comparison with the finite population for fixed `u` and `0 < η < min(1/2,2/u)`. Passage to the Dickman–Buchstab limit is separate. These implications leave the three cited estimates as propositions in the theorem statements. No prescribed-shift prime-pair asymptotic follows from an average over shifts.

## New in v0.8.1: the signed Chen transition over `F₂[X]`

For the fixed shift `h = X² + X`, the actual signed Chen weight has Buchstab transition error `o(2^n/n²)`. This is an unconditional, zero-Weil transition estimate: it assumes no Weil reciprocal-root bound and uses the existing native finite-field Hasse theorem. It compares the degree-`n` prime sum with the scheduled sieve sum and controls their difference. It covers the balanced semiprime strip and the rough triple correction. It does not bound the remaining linearly supported weighted signed main term, break the parity barrier, or cross the ordinary prime distribution level `0.5207n`.

[Lean theorem](lean/SuperPolyChar2/Part54CActualTransitionEnd.lean) · [v0.8.1 release notes](RELEASE-NOTES-v0.8.1.md)

v0.8.1 新增固定移位 `X²+X` 的实际陈氏带符号权过渡误差定理：误差是 `o(2^n/n²)`。此过渡定理无条件，不假设 Weil 倒根界，只用已有原生 Hasse 界。它控制平衡半素数条带与粗糙三素因子修正；线性支撑的带权主项仍未解决，未破奇偶障碍，也未突破普通素数 `0.5207n` 分布水平。

## Results in v0.8.0 / 本版结果

- **Part52:** zero-Weil prime progression estimates and cancellation on sublinear rough layers over fixed finite fields of characteristic two. [Main theorem](lean/SuperPolyChar2/Part52Main.lean)
- **Part53:** over `F₂[X]`, for every fixed real `u>1`, the [Möbius and Liouville ratios](lean/SuperPolyChar2/Part53BinaryGeneralRatio.lean) on the layer with all prime factors of `P+h` of degree greater than `n/u` converge in probability to `−ρ(u−1)/(u·ω(u))` on admissible shifts. The [ordered prime-pair count](lean/SuperPolyChar2/Part53BinaryGoldbach.lean) has main term `S(h) I₂(n)/n` for almost all nonzero `h` of degree below `n` divisible by `X(X+1)`. [Pollack (2011), Theorems 1.1–1.2](https://www.pollack-math.net/gcremarks-ijnt.pdf) already covers this prime-pair asymptotic with stronger mean-square and exceptional-set bounds. The formal proof here avoids a Weil reciprocal-root bound. Neither almost-all statement gives a result for a prescribed shift.
- **Part55:** the complete **conditional** `0.5207` fixed-shift true `1+1` theorem. The two analytic conditions are the ordinary `.5207` discrepancy budget and the same-shift signed Liouville bound for the actual Chen sieve weight. [Exact Lean statement](lean/SuperPolyChar2/Part55ThresholdOrdinaryFinal.lean)
- **Part56:** native `2√q` Kloosterman and elementary `30√q` three-pole scalar bounds, including prime quotients. These are local estimates, not a distribution theorem. [Native bound](lean/SuperPolyChar2/Part56NativeHasseSharp.lean) · [Three-pole prime quotient](lean/SuperPolyChar2/Part56StepanovRescale.lean)

Part53 证明了每个固定 `u>1` 的粗糙层带符号比率定理。对二元域几乎所有可容许移位的素数对渐近式，Pollack（2011，定理 1.1–1.2）已给出更强的均方估计和例外集界。本库的形式化证明无需 Weil 倒根界。Part55 给出完整的 `0.5207` 固定移位**条件**真 `1+1`，并未证明无条件固定移位 `1+1`。Part54B 和 Part56 色散预研未纳入本版。

[Release notes](RELEASE-NOTES-v0.8.0.md) · [Visio-Vanitas / Apache-2.0 attribution](THIRD_PARTY_NOTICES.md)

## Earlier results (v0.7.0) / v0.7.0 结果

Frontier 10A adds exact local phase identities and cancellation estimates for quadratic and linearized polynomial families over every fixed finite field of characteristic two, including the field with two elements.

**Exact local phases.** Part 50 identifies the actual Möbius sign of `E² + T D²` with explicit phases at finite prime powers and at infinity. It proves local length-three Witt-vector Hensel and norm identities, treats the even and odd infinity cases separately, and records the logarithmic bounds on the binary algebraic degree of the phase. [Arithmetic phase bridge](lean/SuperPolyChar2/Part50SwanBridge.lean) · [Local Witt norms](lean/SuperPolyChar2/Part50CompanionTrace.lean)

**Cancellation.** Let `G(F) = Q_C Σ_{j=0}^d c_j² F^(2^(j+1)) + AF + B`, where `Q_C` is monic and squarefree, `A ≠ 0`, and `c_d ≠ 0`. The index starts at zero as in [the definition and its expansion](lean/SuperPolyChar2/Part51.lean). The normalized Möbius and Liouville averages over degree-`n` monic polynomials are `O_{G,q}(√(log n/n))` and tend to zero. On the monic multiples of a monic modulus `M`, the corresponding uniform Type I bound is `O_{G,q}((deg M + √(n log n))/n)`. The averages normalized over the rough monics with minimum irreducible-factor degree greater than `n^(1/4)/(log n)^2` tend to zero as well. This includes all quadratic families `CF² + AF + B` with `C,A ≠ 0`. [Main endpoints](lean/SuperPolyChar2/Part51EndToEnd.lean) · [Quadratic endpoints](lean/SuperPolyChar2/Part51Quadratic.lean)

**Scope and verification.** The new endpoints require no Weil Riemann hypothesis or external analytic input. Part 51 also records the exact quadratic Type II kernel criterion and a cubic-fibre obstruction. [Obstructions](lean/SuperPolyChar2/Part51Obstruction.lean) · [Axiom audit](lean/SuperPolyChar2/AxiomsCheck.lean)

本版新增特征二有限域上的局部相位公式，以及二次和线性化多项式族的 Möbius、Liouville 抵消；包括一致 Type I 估计和粗糙多项式上的归一化抵消，不依赖 Weil RH。

## Earlier results (v0.6.0) / v0.6.0 结果

Fix a finite field $K$ of characteristic two, write $q=|K|$, and fix a nonzero $h\in K[T]$. Let $\mathcal I_n$ consist of all monic irreducibles of degree $n$ and let $I_q(n)$ denote its cardinality. For $f=\mu$ and $f=\lambda$, v0.6.0 proves

```math
\left|\frac{1}{I_q(n)}\sum_{P\in\mathcal I_n} f(P+h)\right|
\le C_{q,h}\frac{(\log n)^2}{n\log\log n}
```

for all sufficiently large $n$. Both means tend to zero with $q$ and $h$ fixed, including $q=2$. The Lean theorems require only the finite field of characteristic two and $h\ne0$. [Möbius and Liouville prime-shift theorems](lean/SuperPolyChar2/Part49eElementaryPrimeShifts.lean)

**Averaged Type I.** Put $\Delta=\lceil12\log_q n\rceil$. For sufficiently large $n$, take $D,l$ with $D+l+\Delta+\deg h\le\lfloor n/2\rfloor$ and $200l\le n$. Let $S$ be any set of monic polynomials of degree $l$ and $w$ a real weight with $|w(d)|\le1$. For either arithmetic function, the sum over $P\in\mathcal I_D$ and $d\in S$ of $w(d)$ times the sum of $f(G)$ over monic $G$ of degree $n$ satisfying $G\equiv h\bmod Pd$ has absolute value at most $28n^3q^{n-\Delta}$. The large-prime estimate fixes the cofactor before applying Vaughan's identities and the multiplicative large sieve. Finite character inversion uses explicit complex roots of unity. The small-modulus estimate uses the additive Walsh bounds. The Liouville argument retains the square term in Vaughan's identity and uses the squaring permutation on the local characters. [Weighted progression bound](lean/SuperPolyChar2/Part49d2WeightedTypeI.lean) · [Vaughan estimate at a prime mark](lean/SuperPolyChar2/Part48a4LargePrimeVaughan.lean) · [Character squaring](lean/SuperPolyChar2/Part48c2SquareCharacters.lean)

**Reuse of the one-third band.** The prime sieve uses the Part 45 estimate with $n-3B\ge\lfloor\sqrt n\rfloor$. At this cutoff the normalized three-prime remainder is $O(1/n)$. Fractional weights for repeated minimal degrees separate the long and short variables. Only a repeated minimal prime contributes to their error. [Type II window](lean/SuperPolyChar2/Part49bTypeIIWindow.lean) · [Ties with an outer prime mark](lean/SuperPolyChar2/Part49a2SieveSeparation.lean)

## Earlier results (v0.5.0) / v0.5.0 结果

Write $q$ for the size of a fixed finite field of characteristic two. Each average below uses monic inputs.

**Complex-weight Type II.** Let $a,b$ have degrees $A,B$ and give the pair the weight $\alpha(a)\beta(b)$, where both complex-valued functions have absolute value at most one. For every fixed $\varepsilon>0$ and all sufficiently large $n$, the average of the weighted values of either $\mu(ab+h)$ or $\lambda(ab+h)$ has absolute value at most $q^{-B/2}+q^{-c n}$ for $1\le B\le(1/3-\varepsilon)n$. The threshold and positive constant are uniform in the weights and shifts. For a nonzero shift of degree below $A+B$, use $n=A+B$. For a target of degree $A+B+1$, use $n=A+B+1$ and allow any nonzero leading coefficient. In product-degree notation $N=A+B$, a separate theorem gives $q^{-B/2}+q^{-c(N-3B)}$ uniformly when $N-3B\ge\lfloor\sqrt N\rfloor$. The proof uses the odd-axis and even-axis constructions and the Liouville square-divisor expansion, without a Weil input. The prime-pair corollaries normalize by the number of ordered irreducible pairs. [Global Type II and prime-pair theorems](lean/SuperPolyChar2/Part45ahThirdEndpoints.lean)

**Signs at a fixed prime shift.** Fix $h\ne0$ and let $P$ range over the monic irreducibles of degree $n$. Write $I_q(n)$ for their number and $c(h)$ for the limiting proportion for which $P+h$ is squarefree. The limsup of the absolute mean of $\mu(P+h)$ is at most $c(h)\log 2$. Among the primes $P$ for which $P+h$ is squarefree, the lower relative density of each sign is at least $(1-\log 2)/2$. The proof includes fixed-modulus prime equidistribution and uses no Weil input. For $q=2$ and $h=1$, the squarefree Euler product is approximately $0.21607925088200704846$. [Sign proportions](lean/SuperPolyChar2/Part46qElementarySignBound.lean) · [Fixed-modulus prime distribution](lean/SuperPolyChar2/Part46l4FourierAP.lean) · [Squarefree density](lean/SuperPolyChar2/Part46kSquarefreePrimeDensity.lean)

**Single-prime cancellation.** For every fixed nonzero $h$, the means of $\mu(P+h)$ and $\lambda(P+h)$ over all monic irreducibles of degree $n$ are each $O_{q,h}(\log\log n/\log n)$ and tend to zero. These v0.5.0 theorems take one explicit analytic input, `Weil1948Inputs K`, which states the classical Weil reciprocal-root bound for the $L$ polynomials of nonprincipal Dirichlet characters. It allows reciprocal roots of absolute value at most $\sqrt q$, including trivial factors. The library derives the single-progression Type I estimate from this input and proves the sieve estimates and the cancellation. [Prime-shift theorems from Weil](lean/SuperPolyChar2/Part47oWeilEndpoint.lean) · [Reciprocal-root hypothesis](lean/SuperPolyChar2/Part47cDirichletInput.lean) · [Sieve transfer](lean/SuperPolyChar2/Part47hSinglePrime.lean)

## Earlier results (v0.4.0) / v0.4.0 结果

Fix a finite field $K=\mathbb F_q$ of characteristic two and an integer $k\ge 1$. For sufficiently large $n$, the average of $\prod_{i=1}^k\mu(F+h_i)$ over monic $F\in K[T]$ of degree $n$ has absolute value at most $q^{-\delta_k n}$, uniformly over pairwise distinct shifts of degree less than $n$. The same uniform bound holds after multiplication by any additive Walsh character. For orders one through four, the exponents are $1/80$, $977/10000000$, $872/100000000$, and $848/1000000000$. A second integer schedule gives every exponent $\delta_1<1/74$ and every $\delta_2<1/4114$. At the two endpoints the estimates include a polynomial factor. The Liouville product has a separate positive exponent. [Möbius estimates](lean/SuperPolyChar2/Part41k3MovingExponential.lean) · [Explicit exponents](lean/SuperPolyChar2/Part41m2ConcreteWalsh.lean) · [Optimized schedules](lean/SuperPolyChar2/Part44aWalshScheduleOptima.lean) · [Liouville estimates](lean/SuperPolyChar2/Part41n7LiouvilleReduction.lean)

For each fixed finite field $K$ of characteristic two and each fixed $\varepsilon>0$, the normalized Möbius and Liouville Type II sums with arbitrary complex weights of modulus at most one satisfy $q^{-B/2}+q^{-c_{K,\varepsilon}n}$ as an upper bound for their absolute values. Here $1\le B\le (1/4-\varepsilon)n$. The average runs over all monic pairs of degrees $A,B$. The shift can be any nonzero polynomial below degree $A+B=n$, or any target of degree $A+B+1=n$ with arbitrary nonzero leading coefficient. With prime-count normalization, the signed prime-pair averages decay exponentially in $n$ on each fixed interval $\theta n\le B\le(1/4-\varepsilon)n$ with $\theta>0$. [Type II estimates](lean/SuperPolyChar2/Part44xFieldQuarter.lean) · [Prime-count normalization](lean/SuperPolyChar2/Part44x2PrimeConsequences.lean)

There is also a result in the balanced range after averaging the shift. Fix $\theta>0$ and let $n=A+B$. Among shifts of degree at most $n+1$, outside a proportion at most $q^{-cn}$ the absolute average is at most $q^{-cn}$ simultaneously for every split with $\min(A,B)\ge\theta n$ and for every pair of complex weights of modulus at most one. The weights can be chosen after seeing the shift. The same conclusion holds when the shift is sampled from the degree $n$ layer. [Balanced shift estimates](lean/SuperPolyChar2/Part44u3FullBalancedHeight.lean)

Over the binary field, the integer correlation sum for the shift $1$ is congruent modulo eight to the number of squarefree neighbouring pairs for $n\ge3$. The degrees at which its 2-adic valuation equals two have natural density $3/\pi^2$. [Orbit calculation](lean/SuperPolyChar2/Part43eModEight.lean) · [Density and extracted bit](lean/SuperPolyChar2/Part43bCorrelationBit.lean)

## Earlier results (v0.3.0) / 此前版本结果

### Correlations over monic polynomials

Fix $K=\mathbb F_q$ of characteristic two and $k\ge 1$. For sufficiently large $n$, the normalized average of $\prod_{i=1}^k\mu(F+h_i)$ over all degree $n$ monic $F$ has absolute value at most $\exp(-c_{q,k}\sqrt n)$. The bound is uniform over pairwise distinct shifts of degree less than $n$. Over $\mathbb F_2[T]$ it also holds after multiplication by any additive Walsh character. The proof uses mixed second moments for pairs of prime-divisor counts. [Untwisted theorem](lean/SuperPolyChar2/Part39xOddLeadingRows.lean) · [Walsh theorem](lean/SuperPolyChar2/Part39nUniformWalshSqrt.lean)

Over $\mathbb F_2[T]$, there are related bounds for fixed-order Gowers norms, for the error in the single-Möbius BDH variance formula, and for Walsh coefficients of the Liouville function. See `Part39k.sqrt_gowers`, `Part39k.sqrt_bdh_single`, and `Part38b.sqrt_liouville_walsh`.

### Weighted bilinear sums (Type II)

Let $a,b$ range over monic polynomials of degrees $A,B$, respectively. The weights $\alpha(a),\beta(b)$ may be complex and have absolute value at most one.

- Over $\mathbb F_2[T]$, for each fixed nonzero $h$, sufficiently large $A$, and $B\le A/2000$, the normalized average of $\alpha(a)\beta(b)\mu(ab+h)$ satisfies $|\mathrm{avg}|^2 \le 80\exp(-c_h\sqrt A)+16\cdot 2^{-B}$.
  For $h=1$, the normalized averages tend to zero as $B$ tends to infinity in the ranges $B\le A/1000$ for Möbius and $B\le A/4000$ for Liouville (`Part39s`, `Part39w`). [Fixed-shift theorem](lean/SuperPolyChar2/Part39tFixedShiftTypeII.lean)
- Over each fixed $\mathbb F_q[T]$ of characteristic two, take $f=\mu$ or $\lambda$. For sufficiently large $A$, $B\le A/[80000(3(q+1)+1)]$, and any nonzero $h$ of degree at most $A+B+1$, the absolute normalized average for $f(ab+h)$ is bounded by $C_q\big(q^{-B/2}+\exp(-c_q\sqrt A)\big)$.
  For monic $h$ of degree exactly $A+B+1$, `Part40d` gives coefficient $1$ on $q^{-B/2}$. [General-shift theorems](lean/SuperPolyChar2/Part40fChangeVariable.lean)

### Averages over products of irreducibles

Here $P,Q$ range over monic irreducibles of degrees $A,B$. The sums are divided by the number of ordered pairs.

- Over $\mathbb F_2[T]$, the absolute mean of $\mu(PQ+1)$ is at most $\exp(-v\sqrt A)$ for sufficiently large $A$ and $\sqrt A\le B\le A/1000$ (`Part39r`).
- For monic $N$ of degree $A+B+1$, the corresponding means of $\mu(N+PQ)$ and $\lambda(N+PQ)$ satisfy bounds of this form, uniformly in $N$. At $q=2$ the upper endpoints are $A/100000$ and $A/400000$, respectively (`Part39v`, `Part39x`). These are signed averages over $P,Q$. Counting representations of $N$ as a sum of two irreducibles is a separate problem.
- `Part37f` and `Part37i` treat several shifts over fixed characteristic-two fields. `Part37j` and `Part37m` treat products of a fixed number of irreducible factors. The v0.5.0 fixed-shift single-prime estimates above extend beyond this version.

### Bounds from logarithmic depth

`Part38a` gives upper bounds for Möbius and Liouville correlations and for Walsh twists by choosing the number of differencing steps as a function of $n$. With $L=\log n$, the exponent in these bounds is $-L\log L/\log 2+L\log\log L/\log 2+O(L)$. `Part38c` proves obstructions for sequential axes and completion on a single fibre. [Logarithmic-depth estimates](lean/SuperPolyChar2/Part38aCriticalBoundary.lean) · [Obstruction statements](lean/SuperPolyChar2/Part38cAxisObstructions.lean)

## Related repositories / 相关仓库

- [Part I](https://github.com/CappuChira/fq-char2-full-chowla-collapse) supplies the `Char2Chowla` dependency. Lake pins commit `14025b636c5397ba9719350473e1b0e2361b17de`.
- [Part II](https://github.com/CappuChira/fq-char2-chowla-monodromy) studies monodromy and related estimates in characteristic two.

## Module index and axiom checks / 模块与公理检查

[`AxiomsCheck.lean`](lean/SuperPolyChar2/AxiomsCheck.lean) audits 814 declarations across the 417 proof modules in v0.6.0 (`Part32`–`Part49` and `FrobRankNullityObstruction`, 99,671 lines of Lean 4 across 419 `.lean` files, 2,875 theorems, and 63 Python verification scripts), preserving all 673 declarations from v0.5.0. Each `#print axioms` command reports the dependencies of its declaration. The expected axioms are `propext`, `Classical.choice`, and `Quot.sound`.

| Suite in v0.6.0 | Modules | Declarations checked | Summary |
|---|---|---:|---|
| **Part32** (`Part32a`–`Part32d2`) | 10 | 4 | Arbitrary-poly $O((\ln n)^d/n^d)$ & super-poly $\exp(-c(\ln n)(\ln\ln n))$ ($c < 1/\ln 2$) Möbius Chowla over $\mathbb{F}_2[T]$ & $\mathbb{F}_{2^r}[T]$ |
| **FrobObstruction** (`FrobRankNullityObstruction`) | 1 | 3 | Exact Frobenius rank–nullity degree-gap obstruction & pointwise Chen–Möbius identity over $\mathbb{F}_2[T]$ & $\mathbb{F}_{2^r}[T]$ |
| **Part33** (`Part33a`–`Part33c`) | 4 | 5 | Fixed $q=2$ & general $\mathbb{F}_{2^r}[T]$ shifted-semiprime $\mu$-Chowla, zero-shift stripping & moving-target $\mu(N+PQ)$ |
| **Part34** (`Part34a1`–`Part34c`) | 10 | 10 | Arbitrary-poly & super-poly Liouville $\lambda$-Chowla ($c < 1/\ln 2$), single $\lambda$ Walsh $L^\infty$ ($c < 1/\ln 2$) & $U^2$ ($c < 1/(2\ln 2)$) |
| **Part35** (`Part35a1`–`Part35c`) | 5 | 22 | Moving-shift Walsh estimates, fixed-order Gowers norms, polynomial-phase correlations, a generalized von Neumann bound over $\mathbb F_2$, and BDH variance estimates |
| **Part36** (`Part36a`–`Part36c`) | 8 | 17 | Frobenius-freezing identities, $K[T]/(P^2)$ conductor-squared barrier, $[1/3,1/2]$ subset-sum, composite 1D Selberg sieve, real-weight Type II bounds for $\mu,\lambda$ with uniform shifts (cancellation when $B\to\infty$ and $B=o(A+B)$) & Liouville averages on shifted semiprimes |
| **Part37** (`Part37a`–`Part37m`) | 13 | 9 | Zero-rare-pairs axes, linear-bandwidth multi-point shifted semiprimes ($\mu,\lambda$ over $\mathbb{F}_{2^r}[T]$) & averages over products of a fixed number of irreducibles |
| **Part38** (`Part38a`–`Part38c`) | 3 | 9 | Logarithmic-depth upper bounds at $c = 1/\ln 2$ across $\mu,\lambda$, Walsh families + $\exp(-c\sqrt{n})$ single $\lambda$ Walsh + multi-axis obstruction theorems |
| **Part39** (`Part39a`–`Part39y`) | 34 | 23 | Moving-shift Möbius correlations over fixed characteristic-two fields. Walsh, Gowers and BDH error estimates at $q=2$. Fixed-shift bilinear sums and semiprime averages. |
| **Part40** (`Part40a`–`Part40f`) | 8 | 5 | Moving shifts ($\deg h \le A+B+1$, incl. degree-drop & non-monic) positive linear-bandwidth complex Type II ($\mu,\lambda$) over every $\mathbb{F}_{2^r}[T]$, with diagonal coefficient $1$ for monic $\deg N = A+B+1$ |
| **Part41** (`Part41a`–`Part41p`) | 29 | 49 | Exponential $q^{-\delta_k n}$ moving-shift $\mu$ and $\lambda$ correlations and additive Walsh bounds over every $\mathbb{F}_{2^r}[T]$, explicit exponents for $k = 1,\dots,4$, and exponential Gowers / BDH transfers |
| **Part42** (`Part42aa2`–`Part42z`) | 102 | 77 | Frobenius prime large sieve, wide and narrow signed-witness Gram bounds, quarter-band $B \le (1/4-\varepsilon)n$ Type II bounds and signed prime-pair averages |
| **Part43** (`Part43a`–`Part43g`) | 29 | 22 | Binary correlation congruence modulo $8$ for shift $1$, $2$-adic valuation density $3/\pi^2$, nonrationality of correlation series, almost-prime averages, and full-height prime-shift exponential bounds |
| **Part44** (`Part44a`–`Part44z`) | 45 | 60 | Optimized Walsh schedules ($\delta_1 < 1/74$, $\delta_2 < 1/4114$), general-field $\mathbb{F}_{2^r}[T]$ quarter-band $B \le (1/4-\varepsilon)n$ complex Type II and prime-pair decay, and balanced-range shift-averaged adaptive bounds |
| **Part45** (`Part45a`–`Part45ah`) | 33 | 159 | Zero-Weil-input codimension $r$ decoupling, zero-collision witness Gram, incomplete cubic Weyl bound, and third-band $B \le (1/3-\varepsilon)n$ complex Type II & prime-pair decay for $\mu,\lambda$ over every $\mathbb{F}_{2^r}[T]$ (low nonzero shifts and arbitrary-leading degree $A+B+1$ targets) |
| **Part46** (`Part46a`–`Part46q`) | 28 | 110 | Zero-Weil-input finite Buchstab identities, elementary Kornblum fixed-modulus prime equidistribution, squarefree density $c(h)$, and fixed-shift single-prime Möbius sign proportions $\ge (1-\log 2)/2$ over every $\mathbb{F}_{2^r}[T]$ |
| **Part47** (`Part47a`–`Part47o`) | 20 | 89 | Explicit textbook `Weil1948Inputs K` reciprocal-root hypothesis, in-library derivation of inverse $L$-polynomial and single-progression Type I bounds, and $O_{q,h}(\log\log n/\log n)$ single-prime cancellation for $\mu(P+h)$ and $\lambda(P+h)$ over every $\mathbb{F}_{2^r}[T]$ |
| **Part48** (`Part48a`–`Part48h3`) | 24 | 106 | Zero-Weil-RH Vaughan decomposition, ultrametric multiplicative large sieve, explicit roots-of-unity inversion, character squaring for $\lambda$, Walsh small-modulus engine, and non-coprime reduction |
| **Part49** (`Part49a`–`Part49e`) | 11 | 35 | Weighted averaged Type I bound $28n^3 q^{n-\Delta}$ (`Part49d.averaged_typeI`), one-third Type II window separation, and elementary zero-Weil $O_{q,h}((\log n)^2/(n\log\log n))$ cancellation for $\mu(P+h)$ and $\lambda(P+h)$ over every $\mathbb{F}_{2^r}[T]$ |

---

## Repository Layout in v0.6.0 / v0.6.0 仓库结构

```text
.
├── CITATION.cff
├── LICENSE
├── README.md
├── lean/
│   ├── lean-toolchain                          # leanprover/lean4:v4.36.0
│   ├── lakefile.toml                           # depends on mathlib4 + Char2Chowla (subDir = "lean")
│   ├── lake-manifest.json
│   ├── SuperPolyChar2.lean                     # root aggregator (417 proof modules)
│   └── SuperPolyChar2/
│       ├── Part32a..Part32d2 (10 files)        # d-axis super-polynomial Mobius Chowla
│       ├── FrobRankNullityObstruction.lean     # Frobenius rank-nullity obstruction & Chen-Mobius
│       ├── Part33a..Part33c (4 files)          # shifted-semiprime Chowla & moving-target Mobius averages
│       ├── Part34a1..Part34c (10 files)        # dilated square-reduction & super-poly Liouville lambda
│       ├── Part35a1..Part35c (5 files)         # uniform moving-shift Walsh, Gowers U^s, ANF, GvN & BDH
│       ├── Part36a..Part36c (8 files)          # K[T]/(P^2) barrier, composite Selberg sieve & sublinear Type II
│       ├── Part37a..Part37m (13 files)         # zero-rare-pairs, linear semiprimes & r-almost primes
│       ├── Part38a..Part38c (3 files)          # logarithmic depth at c = 1/ln 2 & multi-axis obstructions
│       ├── Part39a..Part39y (34 files)         # pairwise witness variance exp(-c sqrt(n)) & linear Type II
│       ├── Part40a..Part40f (8 files)          # full moving-shift linear complex Type II over every F_{2^r}[T]
│       ├── Part41a..Part41p (29 files)         # exponential q^{-delta_k n} moving-shift Chowla, Walsh & Liouville
│       ├── Part42aa2..Part42z (102 files)      # Frobenius prime large sieve, witness Gram & quarter-band Type II
│       ├── Part43a..Part43g (29 files)         # mod-8 binary correlation congruence, 2-adic density & prime shifts
│       ├── Part44a..Part44z (45 files)         # optimized Walsh schedules, F_{2^r} quarter-band Type II & balanced range
│       ├── Part45a..Part45ah (33 files)        # third-band B <= (1/3 - eps)n complex Type II (mu, lambda, no Weil)
│       ├── Part46a..Part46q (28 files)         # Buchstab sieve, fixed-modulus primes & sign proportions (no Weil)
│       ├── Part47a..Part47o (20 files)         # explicit Weil reciprocal-root input & O(log log n / log n) prime shifts
│       ├── Part48a..Part48h3 (24 files)        # zero-Weil Vaughan, multiplicative large sieve & small-modulus engine
│       ├── Part49a..Part49e (11 files)         # averaged Type I & O((log n)^2/(n log log n)) prime-shift cancellation
│       └── AxiomsCheck.lean                    # `#print axioms` audit on all 814 listed declarations
├── python/
│   └── verify_*.py (43 files)                  # finite-field verification suites across Part32–Part44
└── scripts/
    └── verify_*.py (20 files)                  # finite-field verification suites across Part45–Part49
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

The finite checks use Python 3.14. Some of the array-based checks require NumPy. From the repository root, run the suites in PowerShell with the following commands.

```powershell
Get-ChildItem -LiteralPath python,scripts -Filter 'verify_*.py' | Sort-Object Name | ForEach-Object {
    py -3.14 -B $_.FullName
    if ($LASTEXITCODE -ne 0) {
        throw "Verification failed in $($_.Name)"
    }
}
```

The scripts test identities, counts, and inequalities on the inputs specified in each file.

---

## License

MIT License — see [`LICENSE`](LICENSE). Copyright (c) 2026 Changlong Du.
Upstream `Char2Chowla` dependency (`CappuChira/fq-char2-full-chowla-collapse`) is MIT-licensed; Mathlib4 is Apache-2.0-licensed.
