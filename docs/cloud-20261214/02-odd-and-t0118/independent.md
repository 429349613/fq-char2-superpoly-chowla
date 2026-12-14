# Geometry, a nonunit correction, and an actual-support test

The analysis concerns fixed h=T²+T and all sufficiently large n of **both parities**. The normalized areas below are Lebesgue measures. They give no bound on the arithmetic error or the probability of proving a prime-pair theorem.

## Scope and evidence

- The analysis used S52, S55, S58, S62 and S67 with the relevant estimates from S56, S60, S64, T0112, T0116 and T0118. [The verification log](independent_checks.log) records the hashes of the five reports and five scripts. Its link scan also counted mathematical expressions of the form M[d](F) as links.
- Replayed python3 -I -B s67_doorA_d3_variance.py and the analogous s55_4ch_s43_1p1.py with BLAS and OMP limited to one thread. Logs independent_s67.log and independent_s55.log: both exit 0, S67 9,229/9,229 script assertions; S55 four suites, n=14 S60 degree-only LP LB=0 with equation tolerance 3.6e−11, full-channel LB=1; 0/10 positive U=8 heuristic test. The default S55 suite directly tests S60, not S67. Numerical LP tolerances do not constitute exact nonnegative cone membership. S58's finite 1,940×1,940 profiles are not all continuum profiles; S62's samplers do not establish universal impossibility. S52 correctly warns against nonintegrable or truncated sampling being mistaken for lower bounds.
- [The independent verifier](independent_verifier.py) checks exact F₂[T] arithmetic, rational halfspace clipping and Gray-code product enumeration. Run `python3 -I -B independent_verifier.py` in this directory for the finite checks. The optional `--reports DIR` repeats the file and link check with the five supplementary reports and corresponding scripts listed in the log. The finite outputs do not establish the general theorem.

## 1. Geometry and a sharper subset lemma

Write x=d₁, y=d₂ in the orientation x>y. All areas are multiplied by 8 to include reflection and divide by 1/4. Boundaries below are closed for area calculations; to use a strict analytic estimate one must remove its equality loci and control their collars.

Clipping the square by 3x−y≥1, x+2y≥1, 5x+2y≤3 gives T with vertices (3/7,2/7),(1/2,1/4),(5/11,4/11), area 2/77. Write H=5x−4y−1. Then T∩{H≤0} is a micro-triangle of area 8/1155. The K3 balanced exponent over it is −H/4, worst 1/22 at (5/11,4/11); **if** both the old and new estimates are available there, the worst of min(−H/4,(3−5x−2y)/4) is 1/36 at (4/9,1/3), by clipping at y=1/3. S58's original four rectangle corners (x=0.450 or 0.458, y=0.330 or 0.345) are all strictly inside the micro-triangle.

On H>0, S67's proposed paid polygon has two pieces of areas 1/165 and 161/385440. Outside it there remain 72/9709 failing 12x+5y>7 and 47/9120 failing the last alternatives but passing that line. Their sum 3083/245280 plus micro is 52601/2698080 exactly. The printed claim that all this outer residual is “Case-B only” is not proved by its own procedure: that proof used 12x+5y>7 AND x+y>3/4. The grid checks those assumptions inside the paid polygon, not the outer residual. The sup U₁-cofactor bound (2−3x−y)/3 on the full outer wedge is 1/7, not 1/11; at x=.450,y=.300 it is 7/60.

**New elementary lemma, independent of analytic estimates.** Let positive parts sum to Q>L, all parts ≤L, no subset sum in (L,U), and 2U>Q+L. Then two parts are each ≥Q−L. Let S be the largest subset sum ≤L. Every omitted part z has S+z≥U, so z≥U−L>Q−U, while all other omitted parts together sum to ≤Q−U. There can be only one omitted part z, and z≥Q−L. Start from z and add the constituents of S in increasing order. The factor jumping past L is again >Q−U, the remaining total ≤Q−U, so this must be the last and largest factor. It too is ≥Q−L. Zero-degree factors may first be deleted. The verifier tested 7,013 finite partitions/cutoffs including equal parts.

Apply with Q=1−x, L=(3−4x−y)/3, U=(1+y)/3. Then 2U>Q+L iff 7x+3y>4, forced by x+y>3/4 and 3x−y≥1. The extra S67 line 12x+5y>7 is unnecessary. Both forced factors exceed Q/3 and are smooth HB slots as required. There is also a direct Case-B exclusion from D3 of S56 §2.1 / T0116 P2-B: v≥U implies u=Q−v≤(2−3x−y)/3<y; if 8y<1+3x, then u<1−3y, the other D3 condition. On strict compact subregions and **conditional on** all the cited analytic engines, the stronger geometry is
- micro 8/1155;
- H>0, x+y≤3/4: triangle (1/2,1/4),(4/9,11/36),(3/7,2/7), area 1/126;
- H>0, x+y>3/4, 8y≥1+3x, 3x+2y≤2, 24x+26y≤19: quadrilateral (7/15,3/10),(51/113,71/226),(4/9,11/36),(5/11,13/44), area 89/55935.

Total **conditional** residual 859/52206, formal area covered 51347/52206. No endpoint/positive-mass claim is made. On the second triangle taking L=y gives the same subset lemma on its strict interior, but the first Cauchy dimension R can touch y rather than be strictly smaller. A speculative alternative: for two smooth slots r≥a≥Q−y and leftover t=Q−r−a, put the leftover inside both factored moduli of side 1, leaving only the r slot common. Completing r and the second copy of a, with t′ fixed, gives predicted doubled losses 6t+4a+2y+r−2 and (5/2)t+(3/2)a+y+r−1, bounded by x+9y−3 and (7y−2)/2. The corresponding intersection with D3 is 1/224. This is a budget probe only (weights, collisions, and simultaneous main terms NOT proved).

## 2. Repair of S67 (2.3)→(2.4) on the clean layer

There are two distinct omissions. The substitution Y=n₁+O/(u d_M) requires (u d_M,n₂₁)=1, not implied by the five listed tails. Also for nonconstant u, the first argument becomes v h/u, not v h. The original test dM_ok already imposes the extra coprimality; the double-completion loop tests u=1. A direct nonunit example verified here has n=120, R=s=32, y=38 (now integer degrees), C=7584915405, N=4598380253, z=8081624433, O=324980430049, d=18, (d,N)=7 in bit encoding of polynomials. All 16,383 nonzero v in the Poisson dual length 14 satisfy the reduced phase. There are 63 small complete orthogonality checks, 54 with nonzero sum.

### First merge C=u n₁

After the first Cauchy, the variance is nonnegative, and both the incidence condition and the main term depend on u,n₁ only through C. Thus majorize by τ(C)≤2^{o(n)} and sum over all monic C of degree R=U+A₁. Here one must take the plain smooth n₂ sum, and (C n₂,h)=1. Either the Python mean 2^{y−Q}1_{(m,C n₂)=1} or the exact T0116 mean 1_{(m,C n₂)=1}·#{deg M=y:(M,C n₂)=1}/φ(C n₂) works. Their difference is O(2^{−Q+o(n)}) per n₂ by inclusion-exclusion, hence exponentially harmless. This merge removes u from both the phase and the normalized first parameter.

For clarity, the v=0 main term cancels up to a discrepancy in unit counts, NOT through blindly equating every congruence count to its density. Put N=n₂₁,z=n₂₂ of common degree s, Q=R+s, b=(N,z), L=CNz/b, k=y−R>0 and f=n−y>Q. Fix C,N,z. The number of allowed M₁,O monic of degree y, units modulo CN,Cz respectively, satisfying M₁≡O mod Cb is
    2^{2y−R−deg b} ρ(L) + O(2^{y+o(n)}),  ρ(L)=φ(L)/|L|.
Indeed fix unit M₁, count O in its class modulo Cb and avoid primes in z not dividing Cb by inclusion-exclusion. Dividing by |L| gives main 2^{2(y−Q)}ρ(L) and relative-to-scale error O(2^{−k+deg b+o(n)}); the average of 2^{deg b} over N,z is O(s+1). The mixed term follows by counting m in one class mod CN and sieving out primes in z not dividing CN, relative-to-scale error O(2^{Q−f+o(n)}+2^{−y+o(n)}). The product of the two model means costs O(2^{−f+o(n)}) relative by unit counting. This analysis precedes any truncation of the nonzero-frequency strata. It assumes (CNz,h)=1; the h-unit cut on C,N,z must also be kept in Fourier completion, e.g. by fixed divisors of h, not forgotten.

### Extract any size g=(d,N) exactly

In this subsection assume q=O N is squarefree, (q,h)=1, (N,z)=1, (M₁,O)=1, M₁=O+C d, 0≠d∈V_k. In particular (d,O)=1. Put N=g N₀, d=g d₀, q₀=O N₀, γ=deg g<k<s. At every p|g, M₁≡O is a unit; the phase is trivial there. The complete local (C,z) Fourier kernel is |p| 1_{p|ξ₁} (|p|1_{p|ξ₂}−1), since z is still a unit. Equivalently handle all p|g simultaneously by (z,g)=1_{unit}, i.e. ∑_{b|g} μ(b)1_{b|z}. Put z=b z′, φ=deg b. Then on q₀ the substitution Y=C+O/d is legitimate, and exactly
    e_q(v h d / (M₁ z)) = e_{q₀}(v h /(g b Y z′)).
The Y shift contributes e_{N₀}(ξ₁/d). Other fixed residue restrictions at h can be treated before completing by writing C=cC′, z′=e z″ for c,e|h from the unit indicators, replacing d by c d in the shift and multiplying g b by c e in the denominator; this changes lengths by O(1).

Before normalization the completed factor is 2^{R+s−φ}/|q₀|². Taking out |q₀| from the rank-three kernel leaves exponent R−y+γ−φ. The ξ₁ and ξ₂ lengths are y+s−γ−R and y−γ+φ. The product-frequency length drops by 2γ−φ. The d₀ length drops by γ, and d₀'s are injective modulo N₀ since k<s. The ξ₁ length covers the full period N₀. For an extra e|(d,O) inclusion-exclusion with λ=deg e, the d₀ multiplicity drops a further λ; put the fixed e outside the Cauchy. The h masks above only cost O(1).
Relative doubled-exponent bookkeeping, assuming the nondegenerate S64 K3 correlation input and no other bad layers:
- number of fixed (g,b,e) choices and prefactor together: +4γ−2φ+2λ;
- outer squared norm (N₀, product frequency, d₀ norm): −4γ+φ−λ;
- diagonal second factor: −3γ+φ−λ; net −3γ;
- off-diagonal second factor: at most −3γ/2−2λ; net at most −3γ/2−φ−λ.
For the latter conservative λ loss, among O,O′ divisible by e with (O,O′)=G, the pair count is at most 2^{2y−deg G−λ+o(n)} and deg G≥λ. The further completion modulus can only decrease versus its crude y+y size. This covers an isolated exponent accounting, **not** a proof that the simultaneous composite-frequency and repeated-modulus strata, or all other main-term/roughness restrictions, are harmless. S67's δ₀=ε/100 tail bound alone cannot give ε/4 in the final exponent. An unspecified positive loss after all strata would suffice.

## 3. Frozen actual arithmetic discriminator beyond a profile LP

Use the all-polynomial reversal Γᵢ(F)=∑_{deg D=i,D|F} μ(F/D), cᵢ=n/2−i. In this test no unit or squarefree gate is applied to F. For a high-first missing set E take Iⱼ={i:(i,j)∈E}; define, **before** absolute values,
    Zⱼ(B)=∑_{M monic deg j} ∑_{i∈Iⱼ} cᵢ Γᵢ(MB+h),
    Kⱼ=2^{−n−j}∑_{deg B=n−j, B squarefree} |Zⱼ(B)|².
This samples two representation paths through the SAME actual polynomial B, not an arbitrary coupling of degree profiles. Exactly
    2^{-n} ∑_F ∑_{(i,j)∈E} cᵢ cⱼ Γᵢ(F)Γⱼ(F+h) = 2^{-n}∑_j cⱼ∑_B μ(B) Zⱼ(B).
Since the squarefree count at n−j≥2 is 2^{n−j−1}, the two reflected pieces together cost ≤√2∑ cⱼ√Kⱼ. For j/n∈[1/4,4/11] we have ∑ cⱼ≤(85/3872+o(1))n². **If** the other contributions have been paid with their full summation weights, a uniform limsup n⁴ max Kⱼ < S(h)²/[2(85/3872)²] suffices for eventual positivity. A counterfeit zero-twin measure preserving the corresponding main/mixed estimates and realizable as these actual incidences cannot satisfy that strict bound. This stronger arithmetic estimate is unproved; it is not the claim that a finite LP implies all-n positivity.

Test frozen before the data: ratio 2^j Kⱼ/∑_{i∈Iⱼ} cᵢ² ≤ 4; pilot n=14..16; held out n=17..20. The replay enumerated every monic via a polynomial Möbius sieve and independent product Gray codes. All six held-out (n,j) rows passed, ratio 0.299149..0.359171; maximum n⁴Kⱼ=1067.70424 among them. Every row has just one i. Small degrees cannot test coherent accumulation over many i or a limiting exponent. No parameter was fitted. The unit-gated alternative of referee.md would require the additional mask in Zⱼ.
