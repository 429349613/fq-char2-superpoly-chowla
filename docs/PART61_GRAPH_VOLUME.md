# Part 61. Exterior powers and the rational phase graph

For the prescribed shift $h=T^2+T$, the [mathematical argument](part61/README.md) includes separate derivations of all three inputs using external results.

[The arithmetic reduction](../lean/SuperPolyChar2/Part61GraphVolume.lean) gives an ordered count conditional on three explicit estimates. For a finite field of characteristic two with $q\ge4096$ and a monic squarefree quadratic $h$, the conclusion of `graph_count_of_inputs` is
$$
 \exists S\ge\tfrac12,\qquad
 \lim_{D\to\infty}\mathfrak S_{\le D}(h)=S,\qquad
 |n^2 N_n(q,h)-q^n S|\le4q^{(1-1/100000)n}
$$
for every sufficiently large degree $n$. Here $N_n$ counts monic irreducibles $P$ of degree $n$ for which $P+h$ is also irreducible. The prefix is the usual singular product in order of increasing degree. The theorem `fixed_quadratic_of_inputs` specializes the existence statement to $h=X^2+X$. No threshold for the first valid $n$ is given. The binary field remains outside this range.

## Hypotheses

All three hypotheses are propositions on the original finite sums. They are arguments to the theorems.

1. [ShortProgressions](../lean/SuperPolyChar2/Part61Branches.lean) bounds a single reduced von Mangoldt progression through $J=\lfloor17n/25\rfloor$, including the unit restriction at $h$. With $w=n-j$, its error is at most $A q^w 63^w q^{-w/2}$.
2. [HookProgressions](../lean/SuperPolyChar2/Part61Hook.lean) concerns a single unit class modulo $Dh$, with $D$ monic squarefree of degree $1\le d\le J$ and coprime to $h$. For $j>J$, the observable is the sum of $\mu(C)$ over monic $C$ of degree $j$ dividing $G$. The absolute estimate uses $w=n-d$ and retains both terms $A q^w(63^w q^{-w/2}+q^{-n/4})$. The second term allows for the nonzero unit average. The relevant representation for the first term is the exterior power of the permutation representation. See [Sawin, Theorem 1.7](https://arxiv.org/pdf/2102.09730#page=6).
3. [RationalProfiles](../lean/SuperPolyChar2/Part61Local.lean) supplies the cohomological estimate on a frozen square-coordinate slice. For dimension $m$ it requires $N\le n+2$ and natural numbers $b_i$ with
$$
 m\le2(i+1)\ \text{ if } b_i\ne0,\qquad
 b_i\le[x^i]\frac1{1-x}\left(\frac{1-x^2}{1-2x}\right)^N,\qquad
 |S_{\rm slice}|\le q^m\sum_{i=0}^m b_i q^{-i/2}.
$$
The hypotheses require no conclusion about the original pair count. The representation-theoretic estimates, the identification with an Artin–Schreier sheaf, its cohomological vanishing, mixed-characteristic specialization and the Euler characteristic computation remain external. Relevant geometric results include [Conn, Proposition 5.1](https://hexagonmath.org/pdf/2612.01091v1#page=13), [Wan–Zhang, Lemma 2.3.3](https://zhangdingxin.gitlab.io/math/pdf/betti.pdf#page=14) and [Khovanskii, Section 3](https://www.math.utoronto.ca/askold/1978-Faa-1-english.pdf#page=7).

## Formalized steps

* [The finite switch](../lean/SuperPolyChar2/Part61Branches.lean) expands one von Mangoldt weight. On $j>J$, the second expansion keeps every original divisor degree $d$. The [opposite short range](../lean/SuperPolyChar2/Part61Hook.lean) uses the actual divisor layer and a CRT partition into at most $q^2$ unit classes, preserving all repeated complementary factors.
* When $j,d>J$, fixing the two complementary factors $B,Q$ leaves a monic parameter of length $L=j+d-n>9n/25$. [The multiplier bound](../lean/SuperPolyChar2/Part61Multipliers.lean) uses the joint repeated-factor degree and one third of it in square witnesses. [Two exact changes of coordinates](../lean/SuperPolyChar2/Part61Split.lean) separate the even and odd coefficients.
* [The derivative identity](../lean/SuperPolyChar2/Part61Critical.lean) on each side produces $W=V+Mu$. A monic square divisor $R^2$ of $W$ also divides $(MW)'$. The [separation criterion](../lean/SuperPolyChar2/Part61Sieve.lean) bounds the number of possible low coefficient vectors for each divisor, including moduli longer than the free vector. The [derivative count](../lean/SuperPolyChar2/Part61LargeU.lean) isolates the single possible zero derivative and applies the [uniform divisor bound](../lean/SuperPolyChar2/Part61Divisors.lean) to each nonzero polynomial, including nonmonic ones.
* [Repeated-factor degree](../lean/SuperPolyChar2/Part61Multiplicity.lean) and [the bad-root modulus](../lean/SuperPolyChar2/Part61BadRoots.lean) give a single explicit monic product $E$ of degree at most $n/2500$. [Node conditions](../lean/SuperPolyChar2/Part61Nodes.lean) require every bad prime power with its full multiplicity. The argument may freeze more than the minimum. The top $2\lfloor n/10000\rfloor$ entries and the residue modulo $E^2$ leave $m=\lceil L/2\rceil-2\deg E-2\lfloor n/10000\rfloor$ coordinates.
* [The coefficient recurrence](../lean/SuperPolyChar2/Part61Capacity.lean) uses $1,2,3,6,12,\ldots$ for each slot. Its finite geometric sums give a majorant $22^i(483/440)^N$. [The length check](../lean/SuperPolyChar2/Part61Freeze.lean) gives $89n\le1000i$ at every supported degree. The integer comparisons $22^{89}483^{1000}<63^{89}440^{1000}$ and $63^{600}<4096^{299}$ are checked by kernel reduction.
* [Reassembling the square boxes](../lean/SuperPolyChar2/Part61Boxes.lean), [the two long divisors](../lean/SuperPolyChar2/Part61Deep.lean) and [the marked blocks](../lean/SuperPolyChar2/Part61Blocks.lean) gives a common saving of $1/80000$ before absorption of fixed polynomial factors. [The endpoint](../lean/SuperPolyChar2/Part61Endpoint.lean) permits $1/100000$ after this absorption. The singular product and the proper-power bound use the shared arithmetic in Part 59.

Run `python -I -B scripts/verify_part61_graph_volume.py` for the finite checks. The independent coefficient expansion, rounding periods and finite-field sums test the arithmetic interfaces. Run `lake --wfail build SuperPolyChar2 AxiomsCheck` from the lean directory to check the library and its listed axiom dependencies.
