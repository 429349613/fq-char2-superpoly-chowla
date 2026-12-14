# Directional dual: a separable subset lock and a vanishing half collar

**Status:** conditional transfer lemma, paper argument, no all-degree or formalization claim. It assumes the **compact** long-axis bilinear estimate below, not a uniform version at the half edge. It also uses the independent corner and mixed estimates in referee.md. It needs no positivity conjecture, no free fixed presieve, and no bound obtained by multiplying the geometric area of an unproved pocket by its weight. The constants may be enormous. The conditional lemma is independent of the proposed cancellation for S67's Case B.

## 1. What to win; why the old nullspace does not decide this

Use the all-monic notation of root_boundary.md. Write x(D)=deg D/n, X monic of degree n, Y=X+h with h=T²+T, J=1_{(X,h)=1}=1_{(Y,h)=1}. Expectations divide by 2^n. Set

    M_j(X)=∑_{D|X,deg D=j} μ(D),   Γ_j(X)=M_{n−j}(X).
    M_w=∑_j w(j/n) M_j,    Γ_w=∑_j w(j/n) Γ_j,
    w(t)=(1/2−t)_+  (0≤t≤1),     Λ/n=M_w−Γ_w.

Here M_w differs from referee.md's integer-weighted A by a factor n. The complement formula has **no** squarefree assumption. S55's checkerboard survives if one removes an interior rectangle of controls and retains only degree moments. A finite profile LP (S58) likewise cannot be used as an exact marginal law for all marked profiles. The new arithmetic information here is: first **delete whole factorization profiles against a shorter smooth signed cofactor using a separable witness**, then bound only the unlocked profiles under the genuine arithmetic measure via an elementary simultaneous sieve. Absolute values are not taken on individual high-frequency boxes. In particular we never bound the L¹ norm of a narrow two-dimensional bump on the full measure (S62).

For fixed 0<δ<10^-4 put b=1/2−δ, w_H(t)=w(t)1_{t≥b}. Target:

    limsup_{n→∞} n² | E[J Γ_{w_H}(X) Γ_w(Y)] | ≪ δ (1+log(1/δ)).        (1)

By symmetry, and a negligible intersection, this removes the **union** of the two half-edge collars in the ultimate signed sum. The implied constant in (1) is independent of δ. Take n→∞ first and δ↓0 second. Nothing here requires long-axis bounds at δ=δ(n).

### Precise input

(LA) For any fixed c>0, ℓ+c n≤d≤(1/2−c)n, suppose

    2^{-n} ∑_{deg L=d,deg R=n−d,deg N=ℓ; N|LR+h}
       β(L) α(R) γ(N) μ((LR+h)/N) = O_{c,B}(n^{-B})  for every B,

for separated coefficients bounded by divisor powers, with all three inputs coprime to h. In fact (1) requires this only at .4995 n≤d≤b n, 0≤ℓ≤.4993 n and γ=1 on units. This is strictly a **compact** statement for each fixed δ. If only bounded coefficients are available, truncate τ_K at n^C using fixed divisor moments and increase B. Do not assume a bound for arbitrary joint β(L,R).

(C) Referee §3.1: E[J M_i(X)M_j(Y)] is exponentially small whenever |i/n−.5|,|j/n−.5|≤.001. CRT and the factored local Euler series also give exponential decay if i+j+2≤n and max(i,j)≥.49n.

(P) The mixed estimate of referee §2 (or root_mixed.md) also holds for the high band alone: E[J M_{w_H}(X)Λ(Y)/n]=o(n^{-2}). Indeed for i≤n/2−10log₂ n one sums the individual Weil progression errors, and the main coefficients near n/2 decay exponentially by the Euler factorization. For the remaining i, the same individual signed second-moment and rare-divisor bound applies; there is no use of unmarked cancellation between low and high i. The weight normalization agrees for odd n as well (one may keep n/2 half-integral throughout).

## 2. Centering without creating a mixed unproved term

Fix a real C∞ compactly supported g equal to .5−t for 0≤t≤.4991, equal to zero on t≥.4993. Extend smoothly to t<0. Its complexity and all Fourier constants are fixed independently of δ. Since w−g on [0,1] is confined to [.4991,.5], (C) gives

    E[J Γ_{w_H} Γ_w']=E[J Γ_{w_H} Γ_g']+O(exp(−c n)),

and likewise for M_{w_H} on the left (prime denotes the shifted argument Y). Moreover

    E[J M_{w_H} Γ_g'] = E[J M_{w_H}(M_w'−Λ'/n−Γ_{w−g}')] = o(n^{-2})

by (C),(P); if CRT just fails on M×M, both indices are within O(1) of n/2, covered by (C). Thus it suffices to control E[J H(X) Γ_g(Y)], where the *centered* high detector is the exact affine sum

    H(X)= M_{w_H}(X)−Γ_{w_H}(X)
        = ∑_{D|X, b≤x(D)≤1−b} (1/2−x(D)) μ(D).                  (2)

In particular there is no kink at 1/2, and the term of exact half degree is zero. This avoids replacing Γ by μ(X)M at nonsquarefree X.

## 3. Separable witness; no conditioning on arbitrary joint weights

Fix a=.4995 and λ=10^-4, so a+λ<b. List the prime factors of X of normalized degree ≥λ **with multiplicity** as the big atoms. There are at most K=1/λ. Let T be the normalized total degree of all smaller (tiny) atoms. Say X is locked if for some subset sum S of the big atoms

    [S,S+T] intersects [a,b].

The empty subset is allowed. This property depends only on the multiset of big degrees. If locked, choose a deterministic first such multiset of degrees. When S≥a, take just those atoms. Otherwise add tiny atoms in increasing degree until crossing a. The resulting L|X has x(L)∈[a,b]. The following details ensure that the marked sum is genuinely a polynomial-length sum of separated coefficients.

* Discard repetitions of any prime of degree ≥B=⌈log₂ n⌉², and X with total degree of primes <B exceeding λn. Their unweighted probability is O_A(n^{-A}) for all A: for the first, sum 2^{-2j} over irreducibles of degree j≥B; for the second use the Euler bound ∏_{deg p<B}(1−|p|^{-1+1/B})^{-1}≪B^{O(1)} and Rankin cost 2^{-λn/B}. All fixed divisor moments are polynomial (τ^m≤τ_{2^m} suffices), also after shift. These tails therefore still cost O∞ with the original weights or any polynomial number of fixed-divisor-power weights. Treat the entire block of degrees <B as **one** atom in the greedy crossing, so repeated small primes are never split. If this block crosses a, its size is ≤λ as needed.
* Record the full big degree multiset, the chosen big submultiset, whether the <B block was used, its total degree, and, if there was a later crossing, its degree j≥B and the number σ of degree-j factors used out of r. Only O(n^{O(K)}) possibilities. The absence of a need for tiny atoms, crossing inside the first block, or first crossing at j is decided by these parameters and the total L degree; in the last case require x(L)−j/n<a≤x(L). Enforce on L that its tiny atoms have degree ≤j and on R=X/L that its tiny atoms have degree ≥j. In the first-block-only case all <B atoms go to L and the rest to R; if no tiny atoms were needed they all go to R. Specify the prescribed big degrees separately on L,R. These are independent tests. On nonexceptional X each such selection occurs with known multiplicity ∏_k binom(r_k,σ_k) (chosen big degrees, and the crossing degree if needed). Divide by this product, **not** by a count depending on the two full polynomials. The <B degree can always be assigned as a condition on the one side owning that block.
* For each summand D in (2), also record the two degrees of D_L|L, D_R|R with D=D_LD_R. Outside the discarded set (L,R)=1. Thus summing the labels contributes exactly M_i(L)M_j(R) with i,j fixed, times the constant from (2). Each is bounded by the corresponding τ. Dropping coprimality between L,R introduces only the discarded large-prime repetition error; the <B primes remain confined to one side. The same argument permits extending the sums back across the other exceptional X by polynomial moment bounds.

Consequently by (LA), with N the short divisor in Γ_g(Y), the entire locked contribution is O∞. This is a degree-ordered witness with tied-degree correction, not the substitution of an arbitrary X-dependent test into (LA).

## 4. The unlocked detector has at most one distinct tiny prime

On unlocked X every [S,S+T] lies either below a or above b. Replacing the big subset by its complement also gives avoidance of [1−b,1−a]. Thus for every fixed big divisor, the center indicator in (2) is constant as the tiny divisor varies. On an active interval the weight is affine. Summing over the squarefree subsets of all distinct tiny primes is exactly an iterated finite difference of that affine function. Therefore:

* ≥2 distinct tiny primes ⇒ H=0;
* exactly one tiny prime p of degree j, with **any** exponent v≥1 ⇒ |H|≤2^K min(2δ,j/n);
* no tiny primes ⇒ |H|≤2^K δ.

There must be at least one big factor on unlocked X (otherwise T=1). This step is exact in the true polynomial ring, no Poisson–Dirichlet approximation. The rare-set cost is linear in δ up to a logarithm, not a function of the nominal area of the unresolved region.

## 5. Uniform joint sieve for the remaining profiles

We prove, uniformly in U monic coprime to h of degree n−k with ≤K+1 distinct prime factors, k≥λ n,

    ∑_{Q irreducible, deg Q=k} |Γ_g(UQ+h)| ≪_{λ,g} 2^k/n².           (3)

Fourier inversion of g(1−x) gives the pointwise absolute bound by the integral of |ĝ(t)| times ∏_{p|Y}2|sin(πt deg p/n)|, over real t, Y=UQ+h; this is exact also for nonsquarefree Y before taking absolute values. We bound that product-sum by C·2^k(1+|t|)^C/n² for some fixed finite C=C(λ). No narrow δ-dependent transform is involved.

Set z=⌊λ n/(100(1+|t|))⌋. Ignore primes of h or U at bounded cost depending on K. For primes p of degrees ≤z use 2|sin|≤w_p=2π|t| deg p/n<1. This weight on p|Y is represented by forbidding the residue Q≡−h/U mod p with independent probability 1−w_p. Always forbid Q≡0 mod p, since Q is prime of degree k>z. The two residues are distinct for p∤Uh.

For primes of degree >z overbound by 2 each. Discard the ≤4/λ factors of degree >λ n/4 at bounded cost. Pack the remaining distinct factors into blocks of degree ≤λ n/4 by next fit; adjacent blocks have combined degree >λ n/4, so there are at most H₀=⌈8/λ⌉+2 blocks. Taking a block with maximal number of factors gives

    2^{ω_{>z}(Y)} ≤ 2^{4/λ} ∑_{D|Y, D squarefree, p⁻(D)>z, deg D≤λ n/4} A^{ω(D)},   A=2^{H₀}.

Here p⁻ is least prime degree. We may use only factors p∤Uh in packing, at the bounded cost already noted. Include D=1. For each D, Q is in one fixed residue class modulo D, with k−deg D≥3λ n/4 free bits. On this class the small-prime upper sieve loses no logarithms:

1. Split degrees ≤z into bands (z/2^{i+1},z/2^i], i≥0. For each realized forbidden-residue set use even Bonferroni order 2(i+2) separately per band and multiply the nonnegative upper polynomials. The sum of maximal degrees is ≤12z, so CRT evaluation is exact even after fixing Q mod D.
2. On each band the sum of local forbidden probabilities is bounded by 4 (π₂(j)≤2^j/j); each is ≤1/2 since linear primes were removed. Its independent avoidance product is ≥e^{-8}. The absolute error of the independent Bonferroni evaluation is ≤4^{2i+5}/(2i+5)!. The product of the relative-error factors over all i is finite. Averaging the realized forbidden-residue sets then bounds the count by
   C·2^{k−deg D}∏_{deg p≤z,p∤Uh}(1−(2−w_p)/|p|) ≪_λ 2^{k−deg D}/(1+z)²,
   since ∑_{deg p≤z}|p|^{-1}=log(1+z)+O(1) from the elementary irreducible count and ∑ w_p/|p|=O(1).
3. Finally ∑_D A^{ω(D)}/|D|≤∏_{z<deg p≤λ n/4}(1+A/|p|)≪_λ(1+|t|)^A. Also (1+z)^{-2}≪_λ(1+|t|)²/n², including z=0. This proves the claimed polynomial bound in t; C∞ Fourier decay gives (3).

## 6. True marginal and conclusion

Pick one big Q in X=UQ, ignoring any overcount for this upper bound. Sum over every remaining big prime degree k_i≥λ n and any possible single tiny p^v. The degree of Q is forced. Dividing (3) by 2^n, each remaining big factor costs at most ∑_{j≥λn}1/j=O_λ(1); at most K such factors occur. The single tiny factor, including its weight in §4, costs

    ∑_{1≤j<λ n} (2^j/j) ∑_{v≥1} 2^{-vj} min(2δ,j/n)
       ≪ δ (1+log(1/δ)).

Together with the no-tiny contribution O(δ), this proves (1). The intersection of the two collars is exponentially small by (C). The argument equally allows changing numeric constants whenever the smooth splice lies strictly inside a known corner and below a fixed subset lock. No lower bound is claimed without the compact long-axis input and the other missing estimates (notably the uniform diagonal or a summable substitute).

## 7. Independent audit of the alternative Case B marked inverse

The strip.md identity survives the algebraic audit on compact interiors. With x,k,u,v as there, 3x−k>1 and u≥1−3k−δ imply k≥2/7−O(δ), u≤1/7+O(δ), 4u<f, t−2u strictly positive on compact interiors; u≤1/11 is not valid in the whole earlier S67 summary. In the two-giant HB term, ordered multiplicity is exactly μ*μ*μ, not a pointwise cube. If w≤u+δ, the marked subdegree j and the remaining w−j meet the HB cutoff for f−j; every subcomposition of W is admissible, and the marked inverse therefore cancels before any absolute value. If common centering is used, its coefficient cancels too. Keeping just B₁ rough (B₂ eliminated) as in strip.md, its center averaged in M is λ_h²·1_{(U,H)=1}φ(H)/(|H||U|) up to O∞, agreeing with the S4 zero frequency. The S43 justification is post-lift (1.4), not the pre-lift theorem with an assumed squarefree M J. This audit does not verify external spectral estimates or extend compact margins to seams.

## 8. Recommended stronger assembly: remove the collar directly in Λ×Λ, no mixed-edge lemma

Define w_L=w−w_H and Λ_L/n=M_{w_L}−Γ_{w_L}, so Λ/n=Λ_L/n+H. In this version the **only** inputs for the collar are (LA) and (C); no use of (P), in particular no use of a mixed second-moment or rare-divisor assertion up to 1/2. In fact (2) and joint CRT give

    E[J H(X) M_g(Y)] = O(exp(−c n)),

since the two M-indices i,j have i≤(.5+δ)n, i≥(.5−δ)n and j≤.4993n, so i+j+2≤n eventually. Terms H×(M_{w−g}−Γ_{w−g}) and H×H are exponentially small by the corner (C). Hence

    n² ( E[J Λ(X)Λ(Y)/n²] − E[J Λ_L(X)Λ_L(Y)/n²] )
      = −2 n² E[J H(X) Γ_g(Y)] + O(exp(−c' n)).

The right-hand limsup in modulus is ≪δ(1+log(1/δ)) by §§3–6. To handle the compact square one needn't rebuild the mixed argument with a sharp Γ cutoff: note

    E[J M_{w_L}(X) Γ_{w_H}(Y)] = O(exp(−c n))

by CRT+(C) (if i+j+2>n both M-indices lie in the linear corner). Then replace Γ_{w_L}(Y) by Γ_w(Y)=M_w(Y)−Λ(Y)/n next to M_{w_L}(X). The compact M-index i<(1/2−δ)n gives a fixed exponential gap in the individual Weil progression bound; CRT on M_{w_L}×M_w is exact. Both main coefficients are S(h)/n² by the elementary Euler factors in referee.md §1 and §2.3. Thus M_{w_L}×Γ_{w_L} is exponentially small and M_{w_L}×M_{w_L} gives S(h)/n². The other mixed term follows by symmetry. Only compact Γ_{w_L}×Γ_{w_L} remains, exactly the target of micro.md §§5–8. This scheme uses the ordinary Dirichlet and Hayes Weil inputs, not a Weil-free claim. The order n→∞ first and then δ→0 is essential.

## 9. Independent finite audit

Run `python3 -I -B dual.py` in `02-odd-and-t0118/` for the finite checks. It sieves all 520,192 monic polynomials of degrees 12 through 18 by exact F₂[T] multiplication. It tests (2) against the complement form on all inputs, then enumerates independent left/right degree conditions over every divisor of every retained locked profile and checks that the exact count is the binomial normalization, including tied degrees and repeated small factors. The cutoffs are toy rescalings listed in the script, not the asymptotic numerical cutoffs. It tests the unlocked affine bound without excluding repeated factors, and separately the dyadic Bonferroni degree budget for z=1,…,4096.

The run obtained 244,210 retained locked rows (259,328 witnesses), 14,700 rows with tie multiplicity, 59,966 with a repeated small prime assigned intact to the selected side, 36,175 unlocked rows with ≥2 distinct tiny primes, and 28,775 unlocked rows with a unique tiny prime repeated. 1,362 unlocked rows had nonzero H; the bound was not vacuous. Zero failed assertions. These checks concern the discrete transfer only, not an empirical verification of (LA), (C) or the analytic limit.

## 10. Sharper bound: the unlocked cost is O(δ²), no logarithm

On an unlocked profile with H≠0 at least one allowed large-factor submultiset has degree sum S with

    b < S ≤ S+T < 1−b.

Indeed a nonzero summand of (2) lies in one such interval, and the **entire** interval avoids both closed lock windows by reflection. In particular T<2δ. With exactly one tiny p^v the sum in §6 now only uses v·deg p<2δ n. Its contribution is at most

    ∑_{1≤j<2δ n} (2^j/j) · (j/n) · 2^{-j}/(1−2^{-j}) ≤ 4δ.

For the large primes, the selected submultiset and its complement among the large atoms are both nonempty. Order all large atoms in each part, allowing any overcount. Mark one R inside that submultiset, one Q outside. Fix the tiny part and all remaining large factors: the degree of R must lie in a translated interval of length ≤2δ n, while k=deg Q is then forced by total degree. Thus the cost of R in the sum of §6 is at most

    ∑_{j admissible} 1/j ≤ (2δ n+1)/(λ n).

For each fixed U including R, forget all other conditions on Q and apply (3), which is uniform even if Q equals a factor already in U. The other degree sums and the number of ordered blocks cost constants depending only on λ. Both the no-tiny case and the one-tiny case therefore cost O(δ(δ+1/n)) at n² normalization. For fixed δ the locked and other errors vanish, so (1) and §8 improve to **O(δ²)** after taking limsup. The script also checks the interval and nonempty-complement claim on all unlocked profiles with H≠0.

If using the additional variable-margin assertion of micro.md §4 after separate verification, one can instead take δ=C/log₂ n for sufficiently large fixed C. The lock and Fourier constants stay fixed. In the low square, if both Γ-indices are ≥.4991n use (C); if their maximum is ≤.4995n use the fixed compact estimates; otherwise the gap is ≥.0004n and §4 (or compact LA along positive-margin subsequences) applies. The locked part also has gap ≥.0002n and the same ≥2δ n half-margin. This would yield an O(1/log² n) relative error. This optional improvement is **not used** in the fixed-δ argument.
