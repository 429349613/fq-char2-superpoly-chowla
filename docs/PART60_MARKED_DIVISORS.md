# Part 60. Changing the marked divisor

[The quantitative endpoint](../lean/SuperPolyChar2/Part60MarkedDivisors.lean) is conditional on three explicit hypotheses. For a finite field of characteristic two with $q\ge8192$, and a monic squarefree quadratic $h$, it gives a number $S\ge1/2$, identified with the degree-ordered singular product, for which

$$
 |n^2 N_n(q,h)-q^n S|\le4q^{(1-1/4000)n}
$$

in all sufficiently large degrees. Here $N_n$ counts ordered prime pairs. The theorem `fixed_quadratic_of_inputs` specializes the existence assertion to $h=X^2+X$. Neither assertion covers $q=2$.

## Inputs and scope

* [LambdaProgressions](../lean/SuperPolyChar2/Part60Short.lean) asks for an error $Aq^{(n-j)/2}78^{n-j}$ for a single reduced von Mangoldt progression through $j\le7n/10$, with the unit condition at the shift. Compare [Sawin, Proposition 8.16](https://arxiv.org/pdf/2102.09730#page=69).
* [MobiusProgressions](../lean/SuperPolyChar2/Part60Defs.lean) asks for a bound $Aq^{(j-m)/2}81^{j-m}$ for a single unit class modulo a squarefree monic polynomial of degree $m\le187j/200$. Compare [Sawin, Proposition 8.3](https://arxiv.org/pdf/2102.09730#page=57). The constant is uniform in the class and modulus.
* [DeepProfiles](../lean/SuperPolyChar2/Part60Defs.lean) is a double-sign estimate only for $15d>14j$ and $j>7n/10$. It uses the support, coefficient and weight conditions from [Part 59](PART59_RELATIVE_SIGN.md) with $\nu=4$, $R=j+d$ and $L=j+d-n$. The geometric realization of those conditions and the external progression theorems remain outside the Lean proof.

## What changes in the summation

Write $G=BC$, $F=QD$, $F+h=G$, with $\deg C=j$, $\deg D=d$. The marked pair $C,D$ carries the weight $jd\mu(C)\mu(D)$. [Exact finite switching](../lean/SuperPolyChar2/Part60Switch.lean) retains each divisor once.

For $15d\le14j$, fix $B,D$, even when $d>n/2$. [The CRT step](../lean/SuperPolyChar2/Part60CRT.lean) partitions the $C$ sum by the remainder modulo $h$. A nonempty part is one unit class modulo $Dh$. The factor $\mu(D)$ eliminates nonsquarefree $D$. The proof counts at most $q^2$ possible remainders, which is absorbed in the constant. It explicitly pays the two degrees of $h$.

For $15d>14j$, [fix the complementary pair](../lean/SuperPolyChar2/Part60Dual.lean) $B,Q$. The affine parameter has length $L>53n/150$. Neither $B$ nor $Q$ is required to be squarefree. Large repeated parts are covered by the joint square-divisor estimate. On the other rows the allowed indices $i$ satisfy $1500(i+2)\ge131n$ and $2030(i+2)\ge131R$.

[The numerical estimates](../lean/SuperPolyChar2/Part60Exponent.lean) include exact kernel checks of $42^{131}22^{2030}<87^{131}21^{2030}$, $87^{280}<8192^{139}$ and $81^{100}<8192^{49}$. [Summing the two ranges](../lean/SuperPolyChar2/Part60Long.lean) bounds the normalized long contribution by $A n^6 q^{-3n/10000}$. This leaves room to absorb the polynomial factors and include the finite endpoint of the singular series.

The independent integer and finite-field controls run with `python -I -B scripts/verify_part60_marked_divisors.py`. Use `lake --wfail build SuperPolyChar2 AxiomsCheck` in the lean directory for the aggregate build and dependency audit.
