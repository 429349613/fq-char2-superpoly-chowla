# Endpoint estimates and the full counting problem in S54–S67

This review concerns the analytic argument in S54–S67. It includes no new Lean verification. Shift h=T(T+1), ordered count, all n→∞ (both parities). Log without subscript is natural. Averages are uniform over all monic degree n, with an explicit unit *indicator*, never a conditional average. External classical input below is Weil's RH for polynomial Dirichlet L-functions (including the prime-modulus Kloosterman bound only for the optional corner lemma), not a zero-Weil claim. All constants may depend on a fixed power used to specify a polylogarithmic edge.

## 1. Identity and main term

Put G=F+h; J=1_{(F,h)=1}=1_{(G,h)=1}. In F₂ this is F≡1 mod h. Write

    M_i(F)=∑_{D|F, deg D=i} μ(D),     Γ_j(F)=M_{n−j}(F)=∑_{D|F, deg D=j} μ(F/D).
    t=⌊n/2⌋,   A(F)=∑_{i<t}(t−i)M_i(F),   B(F)=∑_{j<n−t}(n−t−j)Γ_j(F).

For all n>0 and every F, Λ(F)=A(F)−B(F), with Λ(P^k)=deg P. Indeed ∑M_i=0, −∑i M_i=Λ by differentiating ∏_{P|F}(1−z^{deg P}) at 1. For odd n the asymmetric floor ensures i+i'+2≤n in the A×A term and j≤⌊n/2⌋ in B; do not silently discard the last j. If using the symmetric n/2 weights instead, the unnormalized prime identity on *all* F is (μ(F)²−μ(F))∑_{i<n/2}(n/2−i)M_i(F)=n 1_{F prime}. Without μ² gating the palindrome fails: for F=Q²P with Q,P distinct primes deg Q=s, deg P>2s, μ(F)=0 but M_{n−s}(F)=1. This is not a negligible-density assumption at fixed Q.

The Λ version avoids both squarefree gates. Its B×B summand is exactly the smooth D,M/untwisted cofactor μ(A′)μ(m′) problem Q₁=Q₂=1 of S60 (1.1), **with J imposed**; retaining J is harmless for direct-fiber embeddings via the α-side. J is not the same as restricting (DM,h)=1. Prime powers cost O(n²2^{-n/2}) in E[J Λ(F) Λ(G)]: the number of prime powers of exponent ≥2 at degree n is at most ∑_{s≤n/2}2^s.

CRT for A×A is exact. Its generating function before the weights, valid at those indices, is

    (1/4) ∏_{P∤h} (1−(x^r+y^r)/Q) = (1−x)(1−y) H(x,y),   r=deg P, Q=2^r.

The 1/4 comes from J; D,E must be coprime as both divide the corresponding side and are coprime to h. Dividing by the zeta factors leaves an absolutely convergent coefficient series on a slightly larger bidisc, since the local correction starts in degree 2r with O(Q^{-2}). Thus E[J A(F) A(G)]=H(1,1)+O(2^{-c n}) by extracting [x^{t−1}y^{t−1}] after dividing by (1−x)²(1−y)². In particular

    H(1,1) = S = 4 ∏_{deg P≥2}(1−1/(|P|−1)²) >0.

Here the prefactor is (1/4)·(1−1/2)^{-4}=4, not 1, 1/4 or 16.

## 2. A complete half-edge lemma for the two mixed channels

Claim: for every fixed C>0, uniformly for |d−n/2|≤log^C n,

    E[Λ(F) |M_d(G)|] ≤ n^{−δ/2+o(1)},   δ=1−b+b log b≈0.08607, b=1/log 2.

In fact the two estimates below hold uniformly for n/2−o(n)≤d≤n/2+o(n). This is not a BV assertion for arbitrary modulus weights. The method first averages a signed square, then uses a separate rarity estimate. Write z=⌊n/log³ n⌋, I={P:2≤deg P≤z}, K the nearest even integer ≥100 log n. All relevant moduli have degree ≤2Kz=o(n). Define L_K(F)=∑_{s|F, P|s⇒P∈I, ω(s)≤K} μ(s). This is the even Bonferroni upper bound on the indicator of I-roughness, nonnegative. Λ≤n L_K except for proper prime powers, whose contribution to any moment below is exponentially small: τ(F)≤2^{o(n)} uniformly, by splitting primes at (log₂n)/2 and using ≤n/log₂n large factors up to a fixed constant.

### 2.1. Rarity on the shifted-prime layer

Let W(G)=#{P∈I:P|G}, distinct primes, and m=⌊b log n⌋. For W≥m use the nonnegative polynomial ∑_{j≤K}(b−1)^j binom(W,j), at least b^m on that event. Multiply by n L_K(F) and take expectation. CRT is exact for every term. The two events p|F, p|G are disjoint for p∈I, each probability 1/Q. Removing the truncations gives

    E[Λ(F) 1_{W≥m}] ≤ n b^{−m} (∏_{P∈I}(1+(b−2)/Q) + O(n^{-50}))
                      ≤ n^{1−b+b log(1/b)+2(b−1)+o(1)} = n^{−δ+o(1)}.

For W<m and a degree-d divisor, upper-bound by counting every G=UV with deg U=d, deg V=n−d. This is exactly an average over independent U,V because the number of ordered pairs is 2^n. Take x=b/2∈(0,1). Use x^{-m} x^{W(UV)}, and majorize x^W by its even expansion ∑_{j≤K}(x−1)^j binom(W,j), nonnegative by the Taylor remainder at 1 or randomized Bonferroni. Multiply by n L_K(UV+h). The local events are disjoint with probabilities Pr(p|UV)=2/Q−1/Q² and Pr(p|UV+h)=1/Q−1/Q². Hence

    E[Λ(F) 1_{W<m, ∃D|G, deg D=d}]
      ≤ n x^{−m}(∏_{P∈I}(1−(1−x)(2/Q−1/Q²)−(1/Q−1/Q²))+O(n^{-50}))
      ≤ n^{2x−2−b log x+o(1)} = n^{−δ+o(1)}.

Throughout, ∑_{P∈I}1/Q=log z+O(1) follows from the exact prime polynomial formula. The dropped tails in each product are absolutely ≤2 exp(3 log n+O(1))∑_{j>K}(3 log n+O(1))^j/j!≪n^{-50}; even the larger constant 3 works. No distribution hypothesis on actual primes was used in rarity.

### 2.2. Signed second moment with a prime upper sieve

For each squarefree s supported on I with ω(s)≤K, set

    J_s=E[1_{s|F} M_d(G)²].
    J_s^*= |s|^{-1} ∑_{deg D=deg E=d; (DE,s)=1} μ(D)μ(E)/|[D,E]|.

Then J_s=J_s^*+O(2^{-c n}) uniformly, for an absolute c>0 and n sufficiently large (no implicit loss of |s|). Expand G=C U V B, C=(D,E), D=CU, E=CV, C,U,V pairwise coprime on nonzero terms, k=deg C, v=deg V=deg U=d−k, ℓ=deg B=n−2d+k. For ℓ≥deg s the progression in B is exact. In the dangerous range ℓ<deg s, k≤deg s+|2d−n|=o(n), v=n/2+o(n). For fixed C,U and, if ℓ≥0, B with (CUB,s)=1, the true congruence puts V in one unit class modulo s. Expand into multiplicative characters including the principal with total absolute coefficient 1. For every such χ,

    ∑_{deg V=v, (V,CU)=1} μ(V)χ(V)
       = [w^v] L(w,χ)^{-1} ∏_{p|CU}(1−χ(p)w^{deg p})^{-1}
       ≪ 2^{3v/4+o(n)}.

Indeed |w|=2^{-3/4} and the reciprocal roots of nonprincipal Dirichlet L have modulus ≤√2 (imprimitive factors ≤1), number ≤deg s=o(n); principal inverse is (1−2w) times the missing local reciprocals. The additional product costs 2^{o(n)} since ∑_{p|CU}2^{-3deg p/4}=o(n) uniformly by splitting at log₂ n. This proves exponential saving after summing C,U,B and normalizing, since k+2v+ℓ=n. The ideal term in this range has the same gain by the principal character alone with the factor |s|^{-1}2^{−k−2v}, including the fictitious ℓ<0 terms when d>n/2. This proves the claim.

Now sum μ(s)J_s^*. The main term after removing K is the coefficient [X^dY^d] in

    ∏_P (1−(X^r+Y^r−(XY)^r)/Q−1_{P∈I}/Q)
      =∏_{P∈I}(1−1/Q) · (1−X)(1−Y)/(1−XY) · H_I(X,Y).

The local factors of H_I have ℓ¹ norm 1+O(Q^{-2}) by first-order cancellation, uniformly in I. The rational factor has bounded coefficients. Thus this is O(1/z). For absolute tail control truncate the P-product to deg≤n (coefficient unaffected), bound base factors by 1+3/Q in ℓ¹, and the s-tail by ∑_{j>K}(log n+O(1))^j/j!; the cost is ≪n^{-50}. The sum of the exponential errors also remains exponentially small since deg s=o(n). Therefore

    E[Λ(F) M_d(G)²] ≤ n E[L_K(F)M_d(G)²]+2^{-Ω(n)} ≪ log³ n.

Cauchy with §2.1, in the nonnegative measure Λ(F)2^{-n}, proves the claimed bound.

### 2.3. Mixed term and total identity

For d≤n/2−10 log₂ n, the standard prime-polynomial AP estimate from Dirichlet Weil gives, after summation over D coprime to h, an error O(n 2^{d−n/2}) per d. To see the uniformity: logarithmic differentiation bounds each nonprincipal character Λ sum by (deg D)·2^{n/2}; orthogonality cancels the factor φ(D). Removing F sharing h costs only O(n²2^{-n+o(n)}) in the final weighted expression (only powers of two linear primes). The ideal AP coefficient is

    [x^d]∏_{P∤h}(1−x^r/(Q−1))=[x^d](1−x)H₁(x),     H₁(1)=S,

H₁ analytic on |x|≤1+c for some c>0. Its weighted sum to t is S+O(2^{-c'n}). The short remaining edge follows from §2; the ideal terms there are exponentially small. Thus

    E[J Λ(F) A(G)]=S+O(n^{−δ/2+o(1)}),
    E[J A(F) B(G)]=E[J B(F) A(G)]=O(n^{−δ/2+o(1)}).

Consequently, for C_{jk}=E[J Γ_j(F) Γ_k(G)],

    n² 2^{-n} Twin_ordered(n,h)
       = S + ∑_{j,k<n−t}(n−t−j)(n−t−k) C_{jk} + O(n^{−δ/2+o(1)}).

A strict lower bound liminf of that signed weighted sum >−S suffices for eventual positivity at natural order; o(1) suffices for the asymptotic. A liminf equal to −S does *not* settle bare positivity. No other mixed-channel distribution hypothesis remains in this identity. This is a paper proof, not a formalization.

## 3. Independent elementary small *linear* corner, and removal of a sublinear collar on either axis

### 3.1. Reciprocal energy averaged over moduli

Take ρ=1/1000 and |i−n/2|, |j−n/2|≤ρn. Then

    E[J M_i(F)M_j(G)] = O(2^{−c n})

for some absolute c>0. This is for genuine Möbius coefficient slices, not arbitrary joint weights. For i+j+2≤n it follows from §1. Otherwise put w=i+j+2−n∈[1,2ρ n+2]. Fix squarefree E of degree j, (E,h)=1, and D of degree i with (D,Eh)=1. Write F=DA. Then A≡h/D mod E, A≡1 mod h. The second congruence uses the fact that every unit mod h equals 1. Poisson for the exact monic box deg A=n−i modulo Eh is just additive orthogonality: its annihilator consists of η of degree <w (including 0), with a unit phase from the monic top coefficient. The coefficient of each frequency in the solution count is 2^{−w}. η=0 gives the same Euler main coefficient as in §1, exponentially small at these indices. By CRT the D-dependent phase at η≠0 is ψ_E(η/D), where ψ_E(x)=(-1)^{[T^{-1}](x/E)}; the h-component depends only on E,η. After normalizing, the cost for all nonzero frequencies is at most 2^w times a constant times the average over E of

    2^{−i} |∑_{deg D=i, (D,Eh)=1} μ(D) ψ_E(η/D)|.

Write M=μ 1_{deg≤⌊i/2⌋}. The identity μ=2M−M*M*1 at degree i follows by expanding (μ−M)*(μ−M)*1; * is Dirichlet convolution. In a fixed degree triple for the nonvanishing term, if its smooth (constant 1) factor has degree s>3i/4, fix both remaining factors and complete the smooth one modulo Eh. For s≤j+2 the Fourier coefficients of that monic box, normalized as 1/|Eh| times the character sum, have total absolute mass 1. If s>j+2 instead, the box consists of 2^{s−j−2} full residue periods and only the zero dual frequency remains, with that multiplicity. Complete reciprocal sums are bounded by

    2^{j/2 + deg η/2 + o(n)},

uniformly: use the ordinary prime-field-extension Kloosterman estimate, CRT for squarefree E, the trivial factor |p| at p|η, and the fixed modulus h. This includes the zero additive-dual frequency. Dividing by 2^s gives an exponential saving even after 2^w. Otherwise choose a group U of original factors with degree u in [i/4,3i/4] (one of the three factors already has such degree); the complementary V has v=i−u in the same interval. Coefficients on U and V individually cost ≤τ₃=2^{o(n)}. With R=E/(η,E), the phase is a nondegenerate additive pairing of inverse residues modulo R up to a unit multiplier. The V residues are injective since v<deg R. Hölder on V and completion over all residues gives

    |2^{-i}∑_{U,V} α(U)β(V) ψ_E(η/(UV))|⁴
        ≤ 2^{o(n)} |R| · 𝔈_R(u) / 2^{v+4u},

where 𝔈_R counts U₁,…,U₄ of degree u, units modulo R, with ∑1/U_i=0 mod R. The number of identically zero quartets in the rational function field is ≤2^{2u+o(n)}: if 1/U₁+1/U₂=0, then U₁=U₂ and U₃=U₄; otherwise write a/b=1/U₁+1/U₂ and use (aU₃+b)(aU₄+b)=b². For all other quartets, E must divide η times a nonzero numerator of degree O(n); at most 2^{o(n)} choices by the uniform divisor bound. Thus

    2^{-j}∑_E 𝔈_R(u) ≤ 2^{2u+o(n)} + 2^{4u−j+o(n)}.

The fourth power averaged over E is ≪2^{o(n)}(2^{j−i−u}+2^{-v}); using u,v≥i/4, j−i≤2ρn gives a fourth-root saving greater than 2^{−0.029n} in magnitude (i.e. the upper bound is smaller), enough for the 2^w cost. Polynomially many degree triples do not matter. No spectral estimate is required in this corner.

### 3.2. A full-axis collar

For any 0<κ<δ/4 and L=⌊n^κ⌋, discard from the weighted B×B sum the **union** j≥n/2−L or k≥n/2−L at cost O(n^{2κ−δ/2+o(1)}). For a fixed such j,

    E[J Γ_j(F) B(G)] = E[J M_{n−j}(F) A(G)] − E[J M_{n−j}(F) Λ(G)].

The first term is exponentially small since each A index e either satisfies n−j+e+2≤n (CRT and exponential decay of the high Euler coefficient) or both indices lie in §3.1. The second is bounded by §2, whose proof holds for n/2+o(n). The j-weights sum to O(L²). The k edge follows by symmetry; the intersection is exponentially small by §3.1. This is a bound on the **signed** edge with the entire other axis, not a bound on an arbitrary subset of it. In particular it cannot be combined with an overlapping partition without inclusion–exclusion. Choosing L=log^C n for any fixed C costs O(n^{-δ/2+o(1)}).

This does not by itself bridge from a fixed εn to L; one cannot switch the order of ε↓0 and n→∞ without a majorant or additional uniform analytic estimates. A sharp form of the remaining half-edge question, using §3.1 again on the overlapping corners for any 0<ε<ρ, is to control

    ∑_{L<n/2−j≤εn} (n−t−j) E[J M_{n−j}(F) Λ(G)].

The contribution of the union of the two bands to B×B is precisely −2 times this sum plus O(2^{-c'n}). Retaining the sign matters: an upper bound o_{ε↓0}(1) on its limsup suffices for a lower bound, whereas the individual rarity bound in §2 only removes widths < n^{δ/4−o(1)}.

## 4. What the reported 98.0504% does and does not measure

The fraction 75/77+227/35040=2645479/2698080 is a **normalized planar area** of proposed *smooth-slice* domains (not an operator norm, not weighted mass, not a probability of success). In S67 the diagonal condition U+A₁<d₂ at U=0, A₁=A₂=(1−d₁)/2 says d₁+2d₂>1, **not** 5d₁−4d₂>1. It is automatic only strictly inside the relevant triangle; its margin vanishes at one edge. At (d₁,d₂)=(9/20,11/40) the latter test is strict while d₁+2d₂=1. Uniformity up to that edge is not implied.

* S54 (1.1), (2.1) do not by themselves implement the global squarefree gates. Its bonus argument at §1.3(2) cannot replace c₁(D)μ(D)=μ(D)² by μ(D′) under c₁(D)=μ(D). S56 §2 uses the correct μ(DA)μ(D)=μ(A)∑_{s²|DA}μ(s); §1 above dispenses with those corrections entirely. S55's palindrome holds on squarefree profiles only. A signed checkerboard perturbation of formal moments is not automatically a positive measure on actual polynomials. The finite nonnegative LPs and sampled continuum models at S55/S58 warn against naive interpolation, but by themselves prove no universal impossibility.
* S61's O(log^{28}n/n⁴) slice bound is correctly summable over its O(n log⁴ n) **outer diagonal** slices: even multiplied by n² it gives o(1). The same calculation cannot be used on the **internal HB** seam in S60/S67. Their 2^{-n}-normalized S₄ bound O(log^C n/n⁴) times Θ(n²) external degree pairs and Θ(n²) weights yields only O(log^C n), not o(1). S60 (0.2) uses a normalized area average; the prime identity uses an unaveraged sum. If all bounds were o(n^{-4}) uniformly, or O∞ plus n^{-4}polylog on O(n^{2−c}) slices, this objection would vanish. A separate order-of-limits problem remains at fixed-ε inequalities; full Lebesgue area is not sufficient.
* T0118's W(M₁,M₂) is joint **within the marked side**, not an arbitrary common function of D and M after the Cauchy step. Its printed Theorem 2 has n−ℓ̃₁≤4(n−d−ℓ̃₁) and d−ℓ₁≥5r²+b unless ℓ₁=0. A literal substitution at d₁−d₂=2u² as in S54 does not meet the latter condition (r≈u²). S61's 6u⁴ outer seam is the right scale; increasing the fixed Landreau parameter when needed is an extra argument, not a literal substitution.

## 5. Internal seam repair on compact exterior regions, conditional only on stated project engines

The following is an analytic extension using the **specific** spectral operator inequality T0116 (1.7) and the **post-lift** direct-fiber estimate T0118 (1.4) with its proof from that stage onward (as used by S61). This is not an independent verification of those base engines. In particular it uses Tier 3; spectral cancellation is not being called elementary. The post-lift estimate must allow an arbitrary monic M₁, not only squarefree M₁. The injectivity lemma of T0118 is stated for every M₁ coprime to D h; its original pre-lift theorem with μ(DA+h) does not literally have this post-lift input.

Let a=d₁/n, b=d₂/n, L=1−a−b, a≤1/2, a−b≥ε, a+b≥3/4+ε, b≤5/13, L≥ε. Write the first-side HB products as F=Duv, G=Mm with smooth D,M of lengths an,bn and μ(m) intact. Let deg v=bn+Δ, |Δ|≤6l⁴ where l=⌈log₂ n⌉, deg u=Ln−Δ. We allow fixed bounded-order convolutions of 1 and μ at fixed degrees for u,v. Group all HB choices for a given partition by the same inequalities, retaining each choice at most O(1) times. This aggregation matters in the positive remainder, where only the tuple count *for a fixed polynomial* may be used.

Let I consist of primes with degrees between 30l⁴ and n/l⁴, K=2l², λ the even Bonferroni upper indicator of no I-prime (order K). Its divisor expansion has degree ≤2n/l². Expand 1 successively as (1−λ)+λ in the order

    v → m → D → u → M.

Any repetition of an I-prime in F or G has probability ≪2^{-30l⁴}; Cauchy with fixed divisor moments absorbs this. Thus q|m from 1−λ or λ can be separated via μ(qr)=μ(q)μ(r) except for a negligible event. On v,u, assign each prime of q to exactly one HB factor; fix degrees of the assigned portions, leaving products of separate weights on extracted and remaining factors with polynomial divisor moments. The number of degree choices is polynomial; dropping repeated-I-prime constraints again costs O∞. In all steps before the final remainder polynomial factors may be spent against O∞.

1. In 1−λ(v), move a nontrivial divisor q from v to u; the resulting X=u q has degree Ln−Δ+deg q with c=0 in the spectral calculation below. The complementary y=v/q has degree bn+Δ−deg q. D and M remain smooth.
2. In λ(v)(1−λ(m)), extract q|m, c=deg q≥30l⁴, keep X=u, y=v, r=m/q. The previous λ(v) is an allowed arbitrary weight on y. In both steps the η=0 term in the exact dual completion is O∞: for fixed X,y,q use the principal generating function for μ(r) with the coprimality exclusions r⊥Xyh, deg r=(1−b)n−o(n). The rank bound in §2.2 applies.
3. In the D,u,M branches, expand λ(m) into divisors q₄|m but **retain μ(m) unchanged**, putting q₄ into the secondary divisor M₂ of the post-lift direct-fiber bound. For a nontrivial q extracted from D or u take direct factor v q, M₁=M, M₂=q₄. For q extracted from M take direct factor v, M₁=M/q, M₂=q q₄, absorbing μ(q) and replacing μ(m) by μ(q)μ(qm) outside repeated-I-prime rows. In each case d−ℓ₁≥24l⁴, 3d−ℓ₁=2bn+o(n), d+ℓ₁+4ℓ₂=2bn+o(n), and (1−b)/(1−2b)≤8/3<4. The direct-side coefficients are divisor-bounded and can be polynomially truncated as in S61. No joint D,M weight is introduced.
4. On the all-λ positive remainder replace each λ by the actual I-rough indicator with O∞ error. Indeed λ−1_{rough} is at most binom(ω_I,K), whose full-polynomial mean is ≤(log n+O(1))^K/K!=O∞; all accompanying factors are bounded by a fixed τ_C(F)τ_C(G) so Cauchy and higher moments suffice. For degree ≥εn the mean of τ_C(V)1_{V rough} is ≪log^{O_C(1)} n/n: count C ordered factors, one of length ≫n (Brun gives this bound for the long factor), and sum the others with normalized mass at most ∏_{p∉I, deg p≤n}(1−1/|p|)^{-1}≪log^{O(1)} n. Fix u,v,M with the three rough savings. For (uv,M)=1, D and m run over an affine line of free length (a−b)n in degrees, leading slopes M and uv, determinant h. At each p∈I there are two distinct excluded residues except p|Muv, where one is missing. The local product correction from those primes is ≤exp(O(n 2^{-30l⁴})). Even Brun of order K on the union of these two exclusions is exact by CRT through K·maxdeg I<(a−b)n, giving two further roughness factors ≪log^{O(1)}n/n². This yields O(log^C n/n⁵) **per outer slice**, including the O(l⁴) choices of Δ. It sums against the true weights. This uses the convolution bound on all u,v degree allocations at once, not a separate n^{O(1)} multiplication after the rough estimate.

### 5.1. The spectral near-lower-end calculation needed in steps 1–2

Write X,y,q,r of degrees x,Y,c,R, x+c≥Ln+24l⁴, x=Ln+o(n), Y=bn+o(n), R=(1−b)n+o(n), c=o(n). Let D,M be the two smooth variables. On the unit layer the congruence for D is D≡h/(Xy) mod qr, D≡1 mod h. Its completion gives the phase ψ_{qr}(η/(Xy)) times factors dependent only on η (all units mod h equal 1), deg η<Ln+2, with normalization O(2^{-n−Ln}). Insert the elementary random prime 2-coloring on (X,q)=1 of T0116 Lemma 1.4 before Cauchy on (y,r), so all doubled X's are coprime to all doubled q's; the weights pay only fixed divisor functions. Extend the outer nonnegative sum to all y,r, keeping the conditions (y,qr)=1 and (X,r)=1 inside. Cauchy costs n^{O(1)}2^{-2n−2Ln+Y+R}.

On doubling let W_i=X_i q_i. Zero numerator is η₁/W₁=η₂/W₂. For given W_i the number of pairs is ≤4·2^{Ln−x−c}|(W₁,W₂)|. Summing this with divisor weights costs n^{O(1)}2^{Ln+x+c}, since ∑_{W_i} τ_C(W₁)τ_C(W₂)|(W₁,W₂)|≪n^{O(1)}2^{2(x+c)} by summing over common divisors. Including the y,r counts the contribution to the squared bound is ≪n^{O(1)}2^{Ln−x−c}=O∞. This is where replacing divisor moments by a 2^{o(n)} maximum would fail.

For nonzero numerator write g=deg gcd(X₁,X₂)/n, s=lcm(X₁,X₂), q₀=lcm(q₁,q₂), K′=r q₀. The phase is ψ_{K′}(A/(s y)) with
A=η₁(s/X₁)(q₀/q₁)+η₂(s/X₂)(q₀/q₂).
The two coefficient polynomials are coprime. Complete y modulo K′. The ξ=0 Ramanujan contribution after normalization is ≪2^{(L−(1−b))n+o(n)}: for fixed nonzero A, ∑_{deg r=R}|(A,r q₀)|≤|q₀|2^R τ(A). For ξ≠0 use T0116 (1.7) with r₀=q₀, s₀=s and summation variable r. In normalized degrees up to o(1), set D=2L−g, H=1−2b. Then d_R=0, d_S=D, d₀=1−b, D₁≤D, D₂≤H. The two strict admissibility surpluses are at least 1 and b, respectively. At maximal D₁,D₂ the spectral exponent is max(D,H)/2, d_min=H, and BDY−spec=1/2−2b<0; smaller shells only improve the two upper bounds separately. For each fixed X_i,q_i, the η-pair fiber is at most 2^{gn+o(n)}, so its coefficient ℓ² norm is ≤2^{(L+g/2)n+o(n)}. The ξ norm is ≤2^{Hn/2+o(n)}. Summing X_i,q_i costs ≤2^{(2L−g)n+o(n)}. Completion gives 2^Y after applying the normalized spectral operator. Thus the exponent of the squared bound is

    −1−2L + b + (2L−g) + (L+g/2) + H/2 + max(2L−g,H)/2
       ≤ 2L−1/2 ≤ −2ε,

since H≤2L by a≤1/2. In particular c=o(n) is harmless to the off-diagonal even though a fixed linear lower margin is unavailable on the diagonal. The argument treats this specific internal seam only; it is not a proof of the other S60/S67 branches or of either residual polygon.

## 6. Current assembly audit: the long-axis path replaces S54–S67's internal seam

This section concerns the **new** micro.md §§1–3,6–8 plus dual.md §§1–6. Sections 4 and 5 above refer only to the old area path, which is not used here. The following deductions were checked on paper only.

Use t=n/2 as a real number in §1, including odd n. Then Γ has exactly the same weights as M. The only additional Ch1 CRT edge for odd n is i=j=(n−1)/2 because of J; the actual and ideal Euler coefficients there are exponentially small by §3.1 and §1, respectively. Applying a half-integral linear weight to (1−z)H(z) simply puts weight 1 on each H coefficient below t−1, 1/2 on the final one in the odd case, and 0 above; the terminal H coefficients are exponentially small in both Ch1 and §2.3. Keep J in **all** averages. In particular the ungated A×A estimate without J, while correct at its own normalization, is not a replacement for the preceding sentence when the B×B argument retains J. In E[JΛA] dropping J costs only the powers of T or T+1; D with (D,h)>1 in A are removed on J. With c_i=(n/2−i)_+, the precise remaining target is

    R= Σ_{i,j<n/2} c_i c_j E[J Γ_i(X) Γ_j(Y)],   Y=X+h.

For a fixed 0<δ<10^{-4}, write L=⌈log₂n⌉. On i,j<(1/2−δ)n:
1. When |i−j|≥6L⁴ use the longer side as direct β(D)α(A), with β=1 on units, α=μ on units, and the shorter M as a unit label. On these triples the opposite full product Y is automatically a unit mod h, hence so is Y/M. No μ² factors, no exclusions between D and A, and no S54 lift correction are to be inserted.
2. When min(i,j)<.1n and |i−j|≤6L⁴, both are ≤.11n for large n. Use the direct double-conductor construction in root_low.md or micro §8. In particular D=M=1 is allowed: A₀=0, B₀=h. For the affine rows A=A₀+MZ, B=B₀+DZ, C_A=s_M q_M U+v_A, C_B=s_D q_D U+v_B, one has

       (s_D q_D v_A+s_M q_M v_B)²=(π q_D q_M h)′≠0.

   Here D=s_D²q_D, M=s_M²q_M. This formula follows by differentiating after substituting DA₀+MB₀=h, not by replacing q_D with D in a residue class. Coprimality of π to DMh and its multiplicity 1 give nonvanishing. Each witness prime in the first row has a linear degree, is absent from the slopes if so required, and intersects the second conductor on a set of exponentially small U-mass by this determinant. The total witness degree for both rows in root_low is ≤.24n+o(n)<.39n−o(n)≤m. Distinct axes give CRT on each label because the determinant degree is <r≪ each witness degree in that version. J locks x mod h; it need not be placed in the weight's second moment. The proof of constant-density insertion is with respect to *all* Z. Multiplying a uniform L² error by the unit indicator is legitimate afterward.
3. For min(i,j)≥.1n and |i−j|≤6L⁴, use the short-mask variant below. This leaves only a positive remainder with a thin-diagonal summation. There is no positive-measure internal HB gap in these three steps because no HB conversion is made in the long-axis proof.

### 6.1. Short mask and diagonal cost, checked before expanding any tag

In the lifted long-axis sum put F=(DA+h)/M and multiply μ(F) by K(M,F)=Σ_{E|F} c(M,E), supported on squarefree E of degree ≤z'=o(n). For the needed applications |c|≤τ(M)^C τ(E)^C; in particular |K|≤τ(M)^C τ(F)^{C+1}. The full-layer measure μ₀ assigns each permissible triple mass 2^{-n}. All fixed moments of τ(D)τ(A)τ(M)τ(F) are polynomial under μ₀ by recombining DA and DA+h. This also controls tails after truncating α(A) at n^{K₀} and deg s at log² n in D=s²q.

With b=deg s, group q by a fixed unit residue mod M and let Q=2^{d−2b−ℓ}. Each class, squarefree or not, contains ≤Q admissible q. The Cauchy measure over s,M,class,X,π has masses 2^{-d−ℓ}Q times the normalized averages over X,π, total ≤Σ_b2^{-b}≤2. The weight α(a*+MX) is independent of q; Z/p is polynomially bounded for a fixed δ. In the second factor of Cauchy the diagonal q=q′ leaves one *uncancelled* factor Q^{-1} multiplying the normalized sum over q; using injectivity of (s,q)→D the diagonal contribution is therefore

    ≤ n^{Oδ(1)} max_b Q^{-1} ∫ (τ(D)τ(M)τ(F))^{O(1)} dμ₀ = O∞.

This is where counting all short masks by 2^{o(n)} **before** the diagonal split would be insufficient. On the off-diagonal, after fixing U and π, the conditions E_i|F_i each prescribe one residue of x modulo E_i, or are impossible: D_i is coprime to F_i, π is too large to divide the label and E_i is squarefree. Combined exclusions or overlaps are solved by CRT using an lcm. The cost of expanding all tags is 2^{o(n)}, harmless against the fixed exponential gain at this stage. Allow T² in the freeze for literal compatibility with the supplied Part41e lemma:

    R₀=lcm(T² ∏_i sqfull(C_i)², h, E₀,E₁),    deg R₀≤4H+4+2z'≤5H eventually.

A target degree ρ>8H exceeds z' and is not shared or repeated. No target is frozen, each invariant bin has degree ≤m−8H and the remaining x-box dimension m₀≥m−5H. Polynomially many mask degree slices are allowed. There is no assumption that c(M,E) factors as c₁(M)c₂(E).

### 6.2. Four-variable seam and its positive remainder

Let I, y=24L⁴, z=⌊n/L³⌋, K=2⌈12L⌉, z'=Kz and U(V)=Σ_{E|V, p|E⇒p∈I, ω(E)≤K}μ(E) be as in micro §7. U≥0 and |U|≤τ. First reject repetitions p²|X or p²|Y with p∈I; the unconditional probability is O(2^{-y}) and fixed divisor moments allow O∞ weighted errors. Restore all transformed sums across this exceptional set by the same bound. For X=DA, Y=MB the original coefficient is μ(A)μ(B). Multiply by the telescoping expansion

    1=(1−U(D))+U(D)(1−U(M))+U(D)U(M)(1−U(A))
       +U(D)U(M)U(A)(1−U(B))+U(D)U(M)U(A)U(B).

In each nontrivial extraction fix the extracted degree e first. If E is the extracted squarefree divisor, its coefficient is −μ(E). In the first two terms reassign it from D or M to the corresponding cofactor, keeping the cofactor Möbius with the new argument. For example D=D₀E, A′=EA gives −μ(E)μ(A)=−μ(A′). The short mask now records the admissible E|A′; free side is MB. For the third term take D′=DE, A=EA₀ and direct α(A₀)=μ(A₀), β(D′)=−Σ_{E|D′} U(D′/E) with the recorded degree and support. For the fourth term take M′=ME, B=EB₀, direct α(B₀)=μ(B₀), β(M′)=−Σ_{E|M′} U(M′/E), and lifted K(D,A)=U(D)U(A) on μ(A). This last step avoids the S61 T4-C case entirely; every coefficient is on the permitted side. All four gaps are ≥18L⁴ and all larger degrees are ≤(1/2−δ/2)n for n sufficiently large at fixed δ. Zeros of μ(A) or μ(B) caused by repeated small factors off I do not interfere with the reindexing.

For the terminal positive term bound |μ(A)μ(B)| by 1 and drop J for an upper bound, retaining unit and mutual coprimality of D,M as an outer restriction. CRT is exact through i+j+2z'≤n. Conditionally on D|X, M|Y, the two events p|A and p|B each have probability 1/|p| and are mutually exclusive if p∤DM, for p∈I. At p|D, only p|A is possible, with probability 1/|p| even at higher multiplicity in D, and conversely for p|M. The independent local product differs from ∏_{p∈I}(1−2/|p|) by a factor ≤exp(O(n2^{-y})). Let L_I=Σ_{p∈I}1/|p|≤log n+O(1). The sum of the two discarded tails is ≤2 exp(L_I)Σ_{k>K}L_I^k/k!=O(n^{-50}), since K/log n≥24/log 2>34.6. Each remaining outer average of U is O(y/z) by one-variable CRT (z'<min(i,j)), and outer coprimality may now be dropped by positivity. The total per cell is O(L^{28}/n⁴); there are O(n L⁴) cells and the weights are ≤n², giving O(L^{32}/n). This bound is genuinely summable, unlike its use across a positive-area family.

### 6.3. Half-band collider and completion

Fix 0<δ<10^{-4}. Write w(x)=(1/2−x)_+, b=1/2−δ and w_H=w 1_{[b,1]}. The mixed estimate in §2.3 applies to the band alone: ideal coefficients here decay exponentially and each actual near-half slice was controlled before summing; below it use ordinary Weil with log margin. Insert a fixed smooth g as in dual §2, supported to the right only up to .4993, coinciding with w on [0,.4991]. Terms with w−g on the other side are a corner by §3.1. Hence the one-edge term is the negative of

    n² E[J H(X) Γ_g(Y)]+o(1),   H(X)=Σ_{D|X,b≤deg D/n≤1−b} (1/2−deg D/n) μ(D).

There is no kink at the middle and no restriction to squarefree X. The locked/unlocked decomposition of dual §§3–6 is separable: λ=10^{-4} fixed, at most 1/λ big prime factors **with multiplicity**, and the whole block of degrees <L² assigned to the same side. Its total degree is ≤λn outside a superpolynomial tail, so the deterministic greedy witness overshoots .4995 by at most λ<b−.4995. On tied blocks of degree ≥L² divide by the corresponding binomial number; discard actual repeated primes of those degrees first, then restore them by full-layer moments. The assignment and the two degrees of D∩witness and D∩complement are testable separately on each factor, with no X-wide joint cutoff needed. This is a polynomial number of tests for fixed λ; compact LA with ℓ≤.4993n and d≥.4995n applies at a fixed δ-dependent margin.

On unlocked X, complementary big subsets show avoidance of both boundary bands. Each affine interval survives or vanishes for a whole tiny subset cube, not for arbitrary prefixes. Two distinct tiny primes force zero; p^v alone yields a bound Oλ(min(2δ,deg p/n)), and none gives Oλ(δ). In dual §5 the Fourier variable t is integrated against a **fixed** C∞ transform independent of δ. Bounding large-prime factors by next-fit blocks, deg D≤λ n/4, leaves length ≥3λn/4 in a big prime Q with k≥λn. The dyadic Bonferroni total degree ≤Σ_{i≥0}2(i+2)z/2^i=12z for z=⌊λ n/(100(1+|t|))⌋ fits this length. The per-band local probability sums ≤4 and individual probabilities ≤1/2 give a product of relative errors uniformly bounded in the number of bands. The very large Fourier-loss exponent 2^{⌈8/λ⌉+2}+2 is a fixed finite number, absorbed by that transform. This gives O_{λ,g}(2^k/n²) for the sum of |Γ_g(UQ+h)| over Q of degree k, uniformly in U with ≤1/λ+1 distinct prime factors. The subsequent sum over possible tiny p^v costs O(δ(1+log(1/δ))). The big-factor degrees other than k cost O_λ(1), not powers of n, since Σ_{j≥λn}1/j is bounded. This produces the same O(δ(1+log(1/δ))) for the normalized one-edge contribution. The intersection is exponentially small by §3.1, and reflection gives the other edge.

Accordingly, **if** the long-axis analytic and local lemmas in micro §§1–3,6 hold, all inputs above imply

    limsup_{n→∞}|R| ≤ C δ(1+log(1/δ))

for every fixed δ in that range with C independent of δ. Letting δ↓0 gives R=o(1). The result is then the ordered asymptotic Twin(n,h)=(S+o(1))2^n/n² for all degrees, not only an infinite sequence. No uniformity as δ varies with n, no spectral claim and no geometric percentage are needed. This is an assembly implication and referee check, not a publication or a claim that the new analytic step has already been independently formalized.
