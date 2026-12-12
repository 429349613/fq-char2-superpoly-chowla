# Part 59. Relative sign estimates for a quadratic shift

The Lean endpoint is a **conditional** prime-pair theorem. Its two inputs are an estimate for a single squarefree progression and a bound on two Möbius sums. No geometric cohomology theory is imported. There is no claim for the binary field.

For a finite field $K$ of characteristic two let $q=\#K$. Let $N_n(K,h)$ count monic irreducibles $P$ of degree $n$ such that $P+h$ is also irreducible. The first polynomial distinguishes the ordering. For $q\ge 16384$ and $0\ne h$ of degree at most two, [euler_product_count_of_inputs](../lean/SuperPolyChar2/Part59RelativeSign.lean) proves that, given the two inputs, all sufficiently large $n$ satisfy

$$
 |n^2N_n(K,h)-q^n S|\le 4q^{(1-1/4000)n}.
$$

The same file specializes existence to $h=X^2+X$ in `quadratic_shift_of_inputs`. The constant $S$ is defined by the convergent sum of cumulative degree coefficients in [Part59Euler](../lean/SuperPolyChar2/Part59Euler.lean). Its lower bound $S\ge1/2$ and identification with the limit in [Part59Product](../lean/SuperPolyChar2/Part59Product.lean) need neither external input. In degree order over monic irreducibles the product is

$
 S=\prod_{P\mid h}(1-|P|^{-1})^{-1}\prod_{P\nmid h}\big(1-(|P|-1)^{-2}\big),
 \qquad |P|=q^{\deg P}.
$

## Exact scope of the inputs

[ProgressionBound](../lean/SuperPolyChar2/Part59Progressions.lean) concerns a squarefree monic $C$ of degree $1\le j\le\lfloor18n/25\rfloor$ coprime to $h$. It requires a uniform error

$$
 A q^{n-j}100^{n-j}q^{-(n-j)/2}
$$

for the sum of $\Lambda(F)$ over monic $F$ with $C\mid F+h$ and $(F,h)=1$, with main term $q^n/\varphi(C)$. Here $A$ may depend on the field and shift. The external comparison is [Sawin, Proposition 8.16](https://arxiv.org/pdf/2102.09730#page=69). With $\theta=18/25$ the base $2^{\theta/(1-\theta)}e(1+\theta)/(1-\theta)$ is less than 100. Imposing the unit condition removes contributions only from powers of primes dividing $h$.

[SignProfiles](../lean/SuperPolyChar2/Part59Rows.lean) works with actual signed sums. Set $j>18n/25$, $k\le n/2$, $L=j-k$ and fix monic $Q,B$ of degrees $k,n-j$ with $(Q,B)=(QB,h)=1$. Write $\rho$ for the combined degree of all repeated factors in $Q,B$, with full multiplicities. Require $1000\rho\le n$. The parametrization is

$$
 C=C_0+Qv,\quad Z=Z_0+Bv,\quad BC_0=QZ_0+h,\quad \deg v=L,
$$

where $v$ is monic and the origin satisfies the degree conditions of [Part59Parametrization](../lean/SuperPolyChar2/Part59Parametrization.lean). Sum either $\mu(C)$ or $\mu(C)\mu(Z)$ with $(C,h)=1$. For each sum $x$ the hypothesis asks for a sequence of natural numbers $b_i$ satisfying

$$
 |x|\le\sum_{i=0}^L b_i(\sqrt q)^{2L-i},\quad
 b_i\le [u^i](1+u)^{\nu+1}(1+2u)^{R-\nu},\quad
 b_i=0\ \text{if}\ 4(i+\rho+2)<L.
$$

The parameters $(\nu,R)$ are $(2,j)$ and $(4,n+L)$ respectively. Establishing this interface by a trace formula, geometric vanishing and specialization lies outside the Lean development. It remains a hypothesis even though the resulting numerical majorant is bounded unconditionally.

## Verified steps

* [Switching](../lean/SuperPolyChar2/Part59Switch.lean) uses both orientations of the monic divisors. Only one orientation occurs at a tie. [Parametrization](../lean/SuperPolyChar2/Part59Parametrization.lean) proves existence and uniqueness of the reduced origin, the solution bijection and the unit restriction.
* [Exceptions](../lean/SuperPolyChar2/Part59Exceptions.lean) bounds the number of multiplier pairs with $1000\rho>n$ by joint square divisors. The integer bound includes $\lfloor n/3000\rfloor+1$ in the saving.
* [Coefficients](../lean/SuperPolyChar2/Part59Coefficients.lean) proves the polynomial identities and binomial convolution for two deletions. [Exponent](../lean/SuperPolyChar2/Part59Exponent.lean) checks $42^{27}22^{610}<121^{27}21^{610}$ and $121^{180}<16384^{89}$ with kernel reduction.
* [Trace budget](../lean/SuperPolyChar2/Part59TraceBudget.lean) bounds the fully explicit sum by $(L+1)q^{L+1-3n/10000}$. [Rows](../lean/SuperPolyChar2/Part59Rows.lean) and [Long range](../lean/SuperPolyChar2/Part59Long.lean) apply the two profiles to the fixed multiplier sums and include every exceptional row.
* [Short range](../lean/SuperPolyChar2/Part59Progressions.lean) sums the individual progression errors. [Euler coefficients](../lean/SuperPolyChar2/Part59Euler.lean) bound the cumulative coefficient of degree $i$ by $\frac32q^{-i/4}$ using a finite sum over repeated prime factors. [Tail](../lean/SuperPolyChar2/Part59Tail.lean) retains the finite endpoint term.
* [Prime powers](../lean/SuperPolyChar2/Part59Powers.lean) compares the unit-restricted correlation to $n^2 N_n$ with error at most $2n^2(\sqrt q)^n$. [Quantitative assembly](../lean/SuperPolyChar2/Part59Quantitative.lean) gives the power saving relative to the finite main term.

Run `python -I -B scripts/verify_part59_relative_sign.py` at the repository root for finite consistency checks. From `lean/` run `lake --wfail build SuperPolyChar2 AxiomsCheck` for the kernel build and dependency reports. The finite checks test integer identities, coefficient bounds and Euler recurrences. They do not discharge either external input.
