# v0.9.0: a single strict wall and elementary binary exception screens

This release concerns the prescribed shift $h=T^2+T$ over $\mathbb F_2[T]$, with the hard cutoff $L=\lfloor9n/20\rfloor$. Lean uses the polynomial variable $X$; it denotes the same shift.

## What Lean proves

### Part58: zero-Weil single-wall reduction

[Part58SingleWallReduction](lean/SuperPolyChar2/Part58SingleWallReduction.lean) reduces the fixed-shift prime-pair statement to **one strict inequality**. Write $T_>(n)$ for the signed monic four-factor sum $ab+h=cd$, with $\deg(ab)=\deg(cd)=n$, $\deg a,\deg c>L$, and $\deg a+\deg c>n$. Its summand is $\mu(a)\mu(c)\deg b\deg d$; in Lean it is [quadrupleWall](lean/SuperPolyChar2/Part58WallQuad.lean). Let $S$ be the actual infinite singular series of $h$. If
```math
  \liminf_{n\to\infty}\frac{T_>(n)}{2^n}>-S,
```
then for every sufficiently large $n$ there exists a monic irreducible $P$ of degree $n$ such that $P+h$ is irreducible. The Lean liminf is taken in the extended reals.

The following inputs are unconditional and do not depend on the strict inequality:

- [Ordinary von Mangoldt progression distribution](lean/SuperPolyChar2/Part58BV.lean), through squarefree moduli of degree at most $L$. The error uses the unit-class main term and a zero main term for nonunit classes. At this cutoff the total absolute error is $o(2^n/n^A)$ for each fixed nonnegative integer $A$.
- The three low-side correlations in `below_wall_limits` each have normalized limit $S$, and the divisor triangle $\deg a+\deg c\le n$ in the remaining correlation contributes $o(2^n)$. [Lean proves $S>0$](lean/SuperPolyChar2/Part58Euler.lean).
- The [proper prime-power error](lean/SuperPolyChar2/Part58WallPowers.lean) is $O(n^2 2^{n/2})$. In particular, if $N_n$ denotes the ordered count of genuine prime pairs, Lean proves $(n^2N_n-T_>(n))/2^n\to S$.

An independent rational calculation of the binary Euler product gives $3.3315135397<S<3.3315135398$. This decimal enclosure is **not** a Lean theorem. One can reproduce it by enclosing the product through degree $80$ with outward rounding, using $e\pi_2(e)=2^e-\sum_{d\mid e,\,d<e}d\pi_2(d)$ for the number of monic irreducibles. The discarded contribution is bounded by $16\cdot 2^{-80}/81$, using $\pi_2(e)\le 2^e/e$. No Weil reciprocal-root bound is an input to the formal reduction.

### Part58B: elementary arithmetic exceptions at $q=2$

[Part58BExceptions](lean/SuperPolyChar2/Part58BExceptions.lean) proves the actual complementary large-prime-square estimates, not merely a bound conditional on those estimates. The proof includes [modulus-averaged collision energy](lean/SuperPolyChar2/Part58BExceptionCollisionRows.lean), the binary differential-kernel estimates, and a [continuous exponent cover](lean/SuperPolyChar2/Part58BExceptionCoverage.lean) with margin $-3n/1000$ on its stated region. `actual_square_all_reductions` restores the common-factor reductions with the original cofactor weights.

For each nonzero reduced shift of degree at most two, `weighted_arithmetic_exception_screens` proves a combined $o(2^n)$ bound for the eight named arithmetic screens: the residual large-square screen; left and right cofactor screens; odd-row loss; second-Wronskian zero and powerful-part screens; the first-Wronskian small repeated-factor screen; and the large-square screen with the prime dividing the left multiplier. This is an upper bound that may count a row more than once, not a partition of every possible exception.

[Fourth-power activity decay](lean/SuperPolyChar2/Part58BExceptionOrbits.lean) is a separate Lean theorem for numerators $F_n+M_n^2 a^4$. It assumes finite sets of monic prime orbits of total degree $O(n)$, $M_n$ a unit at those primes, and $\min(J_n,s_n)\ge\delta n$ eventually for some $\delta>0$. Here $\deg a<J_n$, and failures are counted by orbit degrees totaling at least $s_n$. Under these explicit support and linear-size constraints the inactive fraction is eventually at most $2^{-\delta n/2}$.

### Carried infrastructure

This branch also carries the Part57 joint-debit criterion, the unconditional unsigned Chen transition, the uniform thin-shell bounds under their stated hypotheses, and the finite complement-pairing identities. These are supporting comparisons and bounds. They do not control the actual signed debit or close the Part57 route; the Part58 reduction does not require the older 0.5207 distribution level or a Chen-weight Liouville estimate.

## What Is Not Proved

- This release does **not** prove unconditional fixed-shift $1+1$ in $\mathbb F_2[T]$. Neither the signed cancellation on surviving good fourth-power fibres nor $\liminf T_>(n)/2^n>-S$ has been established. Nonnegativity of the prime-pair count with the normalized identity yields the **non-strict** inequality, which is insufficient.
- The explicit whole-orbit activity theorem has not been connected to Conn’s final pole freezing and cancellation in a single unconditional theorem covering every exception. The named arithmetic screens do not include this missing bridge.
- The [diagnostic notes](docs/V090_DIAGNOSTIC_NOTES.md) are paper derivations, finite computations, and tests of specific approaches. They are not claims about formalized theorems.

## Verification

From the pinned Lean 4.36 project:

~~~sh
cd lean
lake --wfail build SuperPolyChar2 AxiomsCheck
~~~

The [axiom audit](lean/SuperPolyChar2/AxiomsCheck.lean) includes the Part58 reduction and its normalized identity, ordinary progression estimates, Part58B square and eight-screen bounds, and fourth-power activity decay. The audited new endpoints use only `propext`, `Classical.choice`, and `Quot.sound`; the build prints the kernel’s dependency output. The [third-party notices](THIRD_PARTY_NOTICES.md) are unchanged.
