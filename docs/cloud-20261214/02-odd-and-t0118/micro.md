# Δ_micro — long-axis triangular Bessel (candidate estimate)

This is a direct attack on the actual signed cofactor μ, NOT a claim for arbitrary γ and NOT an automated proof of twins. It bypasses S67 dispersion, returning to T0118 **before** freezing the pair of axes. Units below are actual integer degrees; put ε>0 fixed. Results contingent on the local sign/Weyl lemma used in T0112 §5 and the ray-character RH input of T0118 §1.

## Precise new claim

Take d and ℓ, with ℓ+εn ≤ d ≤ (1/2−ε)n, a=n−d−ℓ. Let D,A,M be monic of degrees d,n−d,ℓ, h=T²+T, (D M,h)=1. For separate coefficients β(D), α(A), c(M) bounded by fixed divisor powers the target is

    2^(-n) Σ_{M | D A + h} β(D) α(A) c(M) μ((DA+h)/M) = O_B(n^{-B})   for every fixed B.

NB: the initial μ×μ target takes α=μ; no HB expansion is required. Fixed extra factors of total o(n) in the divisibility condition are discussed below. The arithmetic content beyond T0118 is a **simultaneous** Bessel inequality over (π,τ,g,M), not Hölder over multiplicative characters. In particular it cannot apply to an arbitrary cofactor γ.

## 0. Numerical target and falsifier

Put G=3d−ℓ−n, and take an integer r of parity a+r odd, satisfying

    max(0,G)+c n < r < d−ℓ−c n,     a−r>c n.                (A)

Such a fixed c>0 exists on every compact subregion above: (d−ℓ)−G=n−2d, a−(d−ℓ)=n−2d. For Δ_micro, choose r=G+n/100+O(1), so even at P*=(7/15,1/3) the limiting r/n is 23/300 and m/n=37/600. At V_C=(5/11,4/11), r/n=1/100, m/n=189/2200; at V_A=(3/7,2/7), r/n=1/100, m/n=193/1400. The intended Bessel exponent is (G−r−1)/2 = −n/200+O(1) uniformly when G≥0 as in this tiny region. Previously the S67 balanced variance excess was +1/22 at V_C. A repeat ray class within a fixed (D,Δ,g₁), unremovable π dependence of the witness Fourier transform, or a long-axis obstruction in the Weyl transfer would falsify this argument.

## 1. Setup and long-axis conditioning

Truncate D=s²q, q squarefree, deg s=b≤log² n, at superpolynomial tail by counting square divisors and divisor moments on the full (D,A) layer (or use the pointwise τ≤2^{o(n)} with a linear cutoff b≤c₀n chosen below slack). Since (D,h)=1 and M|DA+h, (D,M)=1. For each D,M write A=a*+M X, a*≡h/D mod M of degree <ℓ, X monic degree a. Then F=(DA+h)/M=D X+h₂ with h₂=(D a*+h)/M, deg h₂<d, (h₂,D)=1. Normalization is E_D E_M E_X, dropping inadmissible inputs. No weight on X is discarded except by Cauchy in the usual main/error steps. For polynomial moment bounds after M is fixed one may use Landreau (T0118 Lemma 2.2), with any fixed κ≥n/a; globally the lifting map itself gives polynomial moments since #M|DA+h≤τ(DA+h), and DA has ≤τ(DA) representations. Elect b≤c₀ n instead if relying only on pointwise τ; the proof below can and does use b≤log²n with polynomial moment bounds.

Let k=(a+r−1)/2 and m=(a−r+1)/2=k−r+1. For an irreducible π of degree r coprime to D, let Uπ(X)=√((π X)′), monic degree k. It is uniform on monics of degree k: its homogeneous kernel is precisely π V_m² (V_j={deg<j}), since π is squarefree. The conductor

    Cπ(U)=s q U + vπ,    vπ=√((π q h₂)′),   deg C=d−b+k=:L,
    Cπ(U)² ≡ q′ π h / M (mod q)                              (B)

is a unit mod q. Choose t=d+r+⌊ηn⌋, with fixed η>0 much smaller than m/n. Pick a constant number J of distinct degrees ρ₁<…<ρ_J, all ≍n, sum t, all <m/3 and *none equal to r* (take all <min(m/3,r/2), increasing J if necessary). This is possible by choosing J sufficiently large first, then consecutive integers about t/J and distributing the remainder from the top. The residual polynomial has degree w₀=L−t=m−1−b−⌊ηn⌋, separated from m by a linear margin. The witness Z(C) counts tuples of primes of those degrees dividing C; its value is uniformly bounded by ∏⌊L/ρ_j⌋. Its reference density p(D)=∏ 2^{-ρ_j} #{P of degree ρ_j:P∤ D} ≍ n^{-J} is independent of π,τ,M. Insert

    W(X,D,M)=p(D)^{-1} E_π 1_{π∤D F} Z(Cπ(Uπ(X)))

before the X Cauchy, exactly as in T0118, but r is a genuine linear degree, **independent** of every logarithmic truncation parameter. The π|D or π|F losses and π=τ diagonal are ≪poly(n)2^{-r}: use bounded Z, prime counts, and r<a.

## 2. New simultaneous Bessel inequality

For π≠τ monic irreducibles of degree r set Δ=√((πτ)′), j=deg Δ≤r−1, δ=r−1−j. This is nonzero. For fixed π and Δ there is **at most one** monic τ of degree r: equality implies π(τ+τ′) is a square, forcing π|τ+τ′ and hence τ=τ′. Equivalently the determinant map is bijective from monic τ of degree r to V_r before irreducibility restrictions.

On conditioning Uτ, variation of Uπ is Δ V_m, since X→X+τ y² shifts Uπ by Δ y. Thus labels are the 2^{r−1} cosets g of monics of degree k modulo Δ V_m; these are uniform and the two conductors are conditionally independent given the matched label. This also follows by counting: the joint map is injective (ker intersection is 0) with 2^{r−1}·2^{2m}=2^a. Pick one U₀ per label, and C₀=s q U₀+vπ. The off-diagonal variance of W is bounded via |xy|≤(x²+y²)/2 by the average over ordered π≠τ, labels g and M of the squared coset error

    E = 2^{-m} Σ_{z∈V_m} Z(C₀+s q Δ z) − p(D).

No signed lateral cancellation is assumed here. Conditional labels require no measure correction. Use full monic M, after Cauchy, always with (M,Dh)=1. Remove π|M (density ≤2^{-r}). Put g₁=gcd(C₀,s q Δ)=gcd(C₀,sΔ), b₁=deg g₁ and R=s q Δ/g₁. Drop b₁>m/4 at exponentially small cost: for a fixed divisor g₁|sΔ, g₁ coprime q, divisibility of Cπ(U) fixes U mod g₁/gcd(g₁,s); U is uniform after averaging labels and z, so costs ≤2^{-min(k,b₁−b)}, with τ(sΔ)=2^{o(n)}. The event is constant within a label.

Because ρ_j may be smaller than r, remove all tuples containing P|Δ **before** Bessel. With fixed D,M,π,τ the averaged squared error of this change is ≪ Σ_{P|Δ, deg P∈{ρ_j}} Pr_U[P|Cπ(U)] ≪ n 2^{-ρ₁}: Z is bounded, use Jensen on each label and then the uniform U. Such P cannot divide s since ρ₁>b, and if P|q it never divides C by (B). The change in p(D) is ≪n 2^{-ρ₁}. This fixes the old ρ₁>3r requirement without changing S_main.

For fixed D,Δ,g₁, let

    H=(F₂[T]/R)^× × (1+T F₂[T]/T^{δ+1}),
    γ=(C₀/g₁ mod R, (C₀/g₁)^rev mod T^{δ+1}).

Here rev is reciprocal for monics; C₀/g₁ has degree L−b₁. Its coset is precisely all monics of that degree with this ray class, since deg R+δ+m=L−b₁. This holds also for (Δ,q)>1. **The map (π,τ,g,M)→γ is injective in this bucket.** Indeed q|R, so (B) forces π M′≡π′ M mod q. Both products have degree r+ℓ<d−2b by (A), hence equality of polynomials. As π∤M, π′∤M′, irreducibility forces π=π′ and M=M′. This recovers τ from Δ. The equality modulo R then means Δ|(U₀−U₀′); the equal top δ coefficients imply deg(U₀−U₀′)<k−δ=j+m, hence both representatives belonged to the same label g. This uses no CRT splitting of q and Δ, and no assumption on gcd(s,q).

Let A(χ)=∏Σ_{deg P=ρ_i}χ(P) (characters extended by zero at nonunits of R), B(χ)=Σ_{deg W=w}χ(W), w=L−t−b₁. Every excluded witness prime dividing s q Δ is either still in R or divides g₁ only. To avoid the latter mismatch use explicitly P∤s q Δ in A(χ) and p; removing these boundedly many primes preserves the RH upper bound and is independent of π,τ,g,M. For fixed D,Δ,g₁, A and B are now common across the whole simultaneous family. By character orthogonality the nonprincipal part of E is the single function

    E_np(γ)=(2^m |H|)^{-1} Σ_{χ≠1} χ̄(γ) A(χ) B(χ).

The principal error is ≪2^{-w+o(n)} since #W coprime R = 2^w φ(R)/|R|+O(τ(R)); w≥3m/4−ηn−o(n). For each nonprincipal character, Hayes RH gives |A|²≤O(1)2^t (fixed J and ρ_i≍n), and monics W of degree w<deg R+δ are injective into H when units (or just note w<deg q). Hence

    Σ_{π,τ,g,M in bucket} |E_np(γ)|² ≤ Σ_{γ∈H}|E_np(γ)|²
        ≤ O(1) 2^{t+w−2m} = O(1) 2^{d−b+r−1−b₁−m}.

Finally there are ≤2^r possible Δ, ≤2^{o(n)} buckets per Δ, and the original normalization is (#P_r)^{-2}·2^{−(r−1)}·2^{−ℓ}. Therefore the joint contribution to variance is at most

    2^{d−b−ℓ−m−r+o(n)} ≤ 2^{(3d−ℓ−n−r−1)/2+o(n)}.              (C)

This is the new strict saving by (A), before any main-term transfer. It combines BOTH gains omitted if one freezes the axes before applying Bessel. It is not a claim about arbitrary coefficient cancellation after taking absolute values.

**Correction for smaller d.** The preceding parenthesis “or just note w<deg q” only applies in the micro region. If w≥deg R+δ, then every prescribed finite/infinite ray has equally many degree-w monics by ordinary division with prescribed top bits; B(χ)=0 for χ≠1, and the principal computation is exact. The error estimate in (C) remains valid.

## 3. Long-axis transfer for the main term

For the fixed-margin result one can take b≤c₀n, with c₀ chosen much smaller than H/n below. For the variable-margin version (§4) first truncate all three external coefficients at n^K with K large depending on B, **before** inserting W. The lost unweighted mean is O(n^{-B}) using the polynomial divisor moments on actual F=DA and F+h. This keeps the coefficients separated and cannot introduce a cutoff depending on the other side. Discard b>log² n by the usual square-divisor count and Cauchy. The variable-margin argument below assumes this truncation; constants n^K will be swallowed **after**, not inside, the bin estimate.

For fixed s,M fix a unit residue class of q (or D) modulo M; a* is then fixed. Let 𝒬 denote the permitted squarefree q in that class, and let Q=2^{d−2b−ℓ}, the number of monic q in the unfiltered class. Since d−2b>ℓ, there are at most 2^ℓ such classes and |𝒬|≤Q. For fixed π apply Cauchy in X to
     
    E_X α(a*+MX) Q^{-1} Σ_{q∈𝒬,π∤D} β(D) p(D)^{-1} 1_{π∤F} Z(C) μ(F).
     
Diagonal pairs cost ≤Q^{-1} times the square of the pointwise bound for the summands. For two distinct q₀,q₁, all witness factors are constant on the same Uπ-fibre X=X₀+πx², x∈V_m. The condition π∤F_i is constant there too. Put N_i=π q_i. When both conditions hold, (N_i,F_i)=1 and N_i is squarefree. Thus μ(F_i)=μ(N_i)μ(N_i F_i), and

    N_i F_i=(E_i+πs q_i x)²+T C_i²,   C_i=s q_i Uπ+v_i,   deg C_i=L.

The even coordinate has degree ≤L since the left side has odd degree 2L+1. In particular no upper bound for the degree of π is required by the local odd-row formula. Write ρ=ρ₁ and choose a positive integer H≪min(ρ,⌊ηn⌋,m), b<H/100. Ignore U where some Z(C_i)=0. On the remainder, C_i has a selected prime tuple, residual degree w₀=m−1−b−⌊ηn⌋; hence every irreducible factor has degree ≤max(w₀,ρ_J)≤m−8H. The following exceptional probabilities use U uniform on **all** monics, without conditioning on Z.

* If a square factor P²|C_i has deg P>H/4, then P∤s and P∤q_i by (B). The probability is ≤2^{-min(k,2deg P)}. Summing over P first for deg P≤k/2 and then k/2<deg P≤m−8H costs O(2^{-H/4}+2^{m−8H−k}). If all repeated primes are smaller but the full repeated part has degree >H, group each P^e as P² and P³ factors. Greedy multiplication gives a squarefull divisor of degree H through 2H≤k. For a prescribed such divisor B′ coprime to q_i, the probability is ≤2^{b−deg B′}. There are O((u+1)2^{u/2}) squarefull monics of degree u (write A²B³), so this costs O(n² 2^{b−H/2}).
* The selected degree-ρ prime P of row 0 must not also divide C₁. For any such common P, P|q₁v₀+q₀v₁. The latter polynomial is nonzero: its square divided by (q₀q₁)² equals the derivative of π h(q₀+q₁)/(M q₀q₁). This fraction has a simple pole at any prime dividing exactly one q_i, since both are squarefree of the same degree, coprime to πhM. There are O(n) candidate primes, each occurring in row 0 with probability ≤2^{-ρ}. This bound excludes **all** such collisions simultaneously, with no charge per witness tuple.

Away from the exceptional sets, P divides C₀ simply and is coprime to πs q₀. Freeze x modulo Z₀=T²·∏_i sqfull(C_i)², deg Z₀≤4H+2, and put x=x₀+Z₀ y with y∈V_{m₀}, m₀=m−deg Z₀. The odd-row identity (Part41eFrozenRows, odd_row_on_class) absorbs exactly the repeated factors into a bounded constant; P∤Z₀. The non-target simple-prime factors split into ≤2J+1 bins, one per other selected prime and one residual product per row. Repeated primes are already frozen. Each bin polynomial has degree ≤m₀−H and is coprime to P. The invariant-mask quadratic-phase bin inequality (Part41aInvariant, bins_bound, polynomialBin and polynomialBin_factorization) applies to these arbitrary slopes πs q_i Z₀. It strips each bin by three shifts uniformly over the multiples of its polynomial in V_{m₀}. There are S≤6J+3 directions in all.

At the target the pole increment is the extraction of a nonzero slope times the shift modulo P, followed by the invertible square-root map; since each shift space has dimension ≥H, each atom has mass ≤2^{-H}. Independence of the shifts gives probability ≤2^{S−H} that the resulting pole increments are linearly dependent over F₂. Otherwise partition y mod P, writing y=y₀+P z. The leaf slope M'=πs q₀ Z₀ P has P∥M', and P∥C₀. The local cubic lemma (Part41cTargetCubic, deltaList_chiMultiPK_singleton_box_sq_le) applies with box dimension m₀−ρ≥ρ and gives normalized absolute value ≤2·2^{-ρ/2}. Thus the fibre mean of the actual paired signs is bounded by

    (2^{S−H}+2^{1−ρ/2})^{1/2^S}.

There is no sum over y₀ or x₀ losses: both are partitions of a normalized mean. Nor is a selection of a tuple needed in the outer summation: each eligible fibre admits such a bound; Z(C_i) itself is bounded by ∏⌊L/ρ_j⌋. It follows after Cauchy that the main term has fixed exponential saving on compact regions before the coefficient truncation loss, and has arbitrary inverse-polynomial saving with that loss. Recombining s and residue classes costs ≤Σ_b 2^b·2^ℓ Q/2^d≤2. This closes the compact new claim conditional only on the stated existing local sign identities and ray RH, not a new open sign estimate.

## 4. Quantifiers near one half

For the off-diagonal half-edge let σ=n−2d, d−ℓ≥c n with c>0 fixed, and σ=o(n). Choose r=d−ℓ−σ/2+O(1) with the required parity. Then G=d−ℓ−σ, m=3σ/4+O(1), (C) has uninflated exponent −σ/4+O(1), d−2b−ℓ−r=σ/2−2b+O(1). Replace ⌊ηn⌋ by ⌊σ/100⌋, take J=⌈8n/σ⌉, choose ρ_j≈t/J with distinct integer degrees as above, take H=⌊σ/10⁵⌋ and b≤log² n. Here d/n→1/2, so σ/20<ρ_j<σ/6<m/3 holds eventually when σ≫√n. The factors Z, p^{-1} and the products of individual RH-loss constants are all ≤2^{O(J log n)}. The uniform divisor bound is ≤2^{O(n/log n)} for all degrees O(n), by splitting at log₂ n/2. It is needed in §2 only, where it is additive in the exponent. After truncation the main term in §3 pays only 2^{O_K(J log n)} times the square root of the diagonal, exceptional, and fibre estimates. Thus a sufficient range for this proof is

    n/log n=o(σ),   2^{6J+3} J log n=o(σ).

For example σ≥n/√(log₂ n) suffices, as does σ≥C n/log₂ n for a sufficiently large absolute C (C larger than all implicit constants and 96). Below that scale the number of bins itself cannot stay constant: t≈d+r, and each bin may hold at most m−O(H) degrees except for a target and bounded freeze. At σ=n^κ, κ<1, the present Weyl bound alone loses too much. This is a limitation of the proof, not a counterexample to the target. No extrapolation to the remaining band is justified by this section.

## 5. Strengthening on a compact degree window: true exponential, no profile losses

**Claim.** For each fixed 0<ε<1/4 and fixed divisor exponent C, for all sufficiently large n there is an absolute c(ε)>0, independent of the weights and of n,d,ℓ, such that the absolute mean in the new claim is ≤2^{−c(ε)n}. In fact the same holds uniformly for arbitrary separated weights of pointwise size 2^{o(n)} with a common o(n) rate. No l¹ bound on a sum of exponentially many profiles is asserted, but 2^{O(√n)} profiles are harmless. This is the fixed-linear option of §§1–3, *not* the polynomial truncation option.

Here are explicit parameters to check the order of limits. Choose r=max(0,G)+εn/3+O(1) with the parity in §1. Then d−ℓ−r≥2εn/3−O(1), m≥εn−O(1), k≥m for n sufficiently large. Take η=ε/100, J=⌈64/ε⌉, H=⌊ε²n/100000⌋, b≤H/200. Since εn≤t≤n, distinct ρ_j near t/J with sum t satisfy ε²n/128≤ρ₁≤ρ_J≤εn/32 eventually. In particular ρ_J<min(m/3,r/2), w₀≤m−8H and b≪H hold. Every occurrence of Z and p^{-1} costs just a fixed power of n. For any polynomial of degree O(n), τ≤2^{O(n/log n)}: at most O(√n) primes of degree ≤(log₂ n)/2 each contribute O(log n) bits, all larger degrees together contribute O(n/log n) bits. Thus polynomial factors, fixed divisor powers, and all external 2^{o(n)} factors are subexponential *before* any Cauchy or Weyl step.

In the original mean the discarded D have normalized counting mass at most
     
    Σ_{b>H/200} Σ_{deg s=b} Pr_D(s²|D) ≤ 2^{1−H/200}.
     
Each (D,A) has at most τ(DA+h) possible M, so this tail is genuinely 2^{−H/200+o(n)}. In §2 removing b₁>m/4 costs ≤2^{−m/4+b+o(n)}; the principal error costs ≤2^{−3m/4+ηn+b+o(n)}; the axis diagonal and excluded primes cost ≤2^{−min(ρ₁,r)+o(n)}. Formula (C) gives exponent ≤−εn/6+o(n), since the degree b only improves it. The remaining Cauchy square root is still exponential, uniformly even at the largest admitted b. In §3 the diagonal costs Q^{-1}≤2^{−εn+2b}, exceptional fibres ≤2^{−H/4+o(n)}, and good fibres ≤2^{−(H−S−2)/2^S}, with S≤6J+3 fixed. After the final square root and summation over b, classes and π, all losses total 2^{o(n)} times at most a fixed geometric constant. For instance c(ε)=ε²/(10^9·2^{6J+3}) is conservative for all sufficiently large n.

A common subexponential allowance for the coefficients is essential to the uniform wording; an implicit cutoff depending on both D and A would not be a separated coefficient and has not been introduced. Conversely, if a joint coefficient is a sum of ≤2^{O(√n)} separated products with the preceding common bound, the whole estimate survives by the triangle inequality *after* this proof.

## 6. Ratio multiplicity, and the semi-diagonal range

When r+ℓ≥deg q the injection into a ray bucket can be weakened without introducing an arbitrary multiplicity. For each fixed ratio class π/M mod q, choose one admissible pair (π₀,M₀). Send other pairs to

    B=(π M₀−π₀ M)/q,   deg B<r+ℓ−deg q

(top degree terms cancel, zero is allowed). Two pairs with the same B satisfy π−π′=π₀H since (π₀,M₀)=1, and hence H=0 by monicity. The injection bounds the multiplicity by **2^{max(0,r+ℓ−deg q)}**, not a loss of 2^r. For a fixed Δ and g₁ each pair still determines τ and its unique possible label g as in §2. Thus (C) now has exponent at most

    max((3d−ℓ−n−r−1)/2−b, −m+b) + o(n).

This remains exponentially negative when d≤(1/2−ε)n, d−ℓ≥6(log₂ n)^4, and r=max(0,G)+εn/3+O(1), with b≤log² n. Indeed m=(d−ℓ+n−2d−r+1)/2≥5εn/6−O(1). A uniform choice of parameters is η=ε/100, J=⌈64/ε⌉, H=⌊ε²n/100000⌋ as before. Here t may be only εn/3+O(1), so use ρ₁≥ε²n/256, still >8H. Nothing in §2 needs ℓ bounded below or q to have degree comparable to n: if d is small, use the w≥deg R+δ observation rather than the parenthesis after (B). In particular (D,h)=1 and d>2 ensure the actual h₂ in (B) has degree <d even for ℓ=0.

The only nonexponential part is Q^{-1} from the §3 Cauchy diagonal and the original b-tail. For separated τ^C-bounded coefficients, truncate at n^K *before* insertion as specified in §3. To justify both this and the b-tail, write μ₀ for the measure giving mass 2^{-n} to each triple (D,A,M) in the claim. Then for every fixed k≥0,

    ∫(τ(D)τ(A)τ(M))^k dμ₀ ≤ E_{deg F=n} τ(F)^{2k+1} τ(F+h)^{k+1} ≤ n^{O_k(1)}

by full-layer divisor moments and Cauchy. Also μ₀{b>log² n}≤2^{-log²(n)/2+O(log n)} by Cauchy on (D,A) and the bound #M≤τ(DA+h). So the tails are O_B(n^{-B}) independently by Markov and Cauchy, and the surviving n^{O_B(1)} multipliers are harmless compared with 2^{−(d−ℓ−2b)/2}. Consequently the claimed inverse powers hold throughout this semi-diagonal range, but the §5 exponential profile summation is asserted only where the class size Q is exponentially large with a fixed margin.

## 7. Short divisor masks on the bare cofactor; four-way diagonal telescope

Throughout this section and §8 let X,Y=X+h be monic of degree n, J_h=1_{(X,h)=1}. All cell sums are normalized by 2^n. This section concerns the actual ungated Γ_i(X)Γ_j(Y) on J_h, where Γ_i(X)=∑_{D|X,deg D=i}μ(X/D). This is **not** the symmetric product μ(X)μ(Y) with divisibility restrictions.

**Short mask extension of §6.** Allow the multiplier on μ(F), F=(DA+h)/M, to be

    K(M,F)=Σ_{E|F, E squarefree, deg E≤z'} c(M,E),  |c(M,E)|≤τ(M)^C τ(E)^C,

for z'=o(n), with ε fixed. No assumption whatsoever that c(M,E) factors. The pointwise loss 2^{o(n)} is harmless for §2. In §3 truncate α at n^K as before (the omitted weighted mean is O_B(n^{-B}) because |K|≤τ(M)^C τ(F)^{C+1} and full-layer moments are polynomial). For W-main use one joint Cauchy over b,s,M,D-class,π,X with mass 2^{−d−ℓ}Q per s,M,D-class and normalized π,X, total mass ≤2, leaving the inner q average with denominator Q. The diagonal costs at most

    n^{O_{ε,K}(1)} max_b Q^{-1} · 2^{-n} Σ_{M|DA+h} τ(D)^{O(1)} τ(M)^{O(1)} τ((DA+h)/M)^{O(1)},

which is O∞ by §6. The factor Q^{-1} is obtained by retaining one q average over permitted q and replacing the other diagonal copy by its mass Q^{-1}; recombination of s,q is unique. For the off-diagonal pairs expand both masks. The number of (E₀,E₁) and all coefficients are 2^{o(n)}. The two divisibility conditions on a common π-axis are

    E_i | D_i (X₀+πx²)+h_{2,i}.

If E_i shares a factor with D_i this is impossible. Otherwise π is automatically coprime to E_i and each condition fixes x to a single residue modulo E_i because E_i is squarefree. Combine those classes with the freeze in §3 by the lcm of Z₀,E₀,E₁. Its degree ≤4H+2+2z'≤5H, and it remains coprime to P, since z'<ρ₁. In the exponent estimates of §3 every bin has degree ≤m−8H, so all margins and the terminal cubic bound survive unchanged. The combined term is exponentially small before the coefficient truncation. This proves the extension at every compact distance from 1/2 with d−ℓ≥6L⁴, L=⌈log₂ n⌉.

**Diagonal telescope for i,j≥n/10**, i,j≤(1/2−ε)n and |i−j|≤6L⁴. Write X=DA, Y=MB, deg D=i, deg M=j. Let I be the primes of degrees y=30L⁴ through z=⌊n/L³⌋, R₀=2⌈12L⌉, z'=R₀ z. Write
     
    U(V)=Σ_{E|V, E squarefree, P|E ⇒ P∈I, ω(E)≤R₀} μ(E).

This is nonnegative (even Bonferroni) and |U|≤τ. Discard the event p²|X or p²|Y for some p∈I at cost O∞ for any fixed divisor-power weights by full-layer Cauchy. This deletion is used **only** to compare identities: all transformed sums are then restored to unrestricted X,Y, including that event, at the same negligible cost. Telescope 1−U(D)U(M)U(A)U(B) in the indicated order, multiplying throughout by μ(A)μ(B)J_h. Each 1−U(V) is a sum of −μ(E) over its nontrivial E, of degree e∈[y,z']; split e first. Every following positive degree gap is at least y−6L⁴ and each enlarged free side remains below (1/2−ε/2)n. Impose J_h exactly by requiring all three slots of the LA estimate to be units mod h; the remaining cofactor is then automatically a unit.

* (1−U(D)): write D=D₀E and A'=EA. Replace μ(A) by μ(E)μ(A'). The free side is MB, lifting modulus D₀ of degree i−e. The mask on μ(A') is the negative sum over these E|A'. This is precisely the extension just proved, with β(M)=1 and α(B)=μ(B).
* U(D)(1−U(M)): reflect the preceding step. The factor U(D) is now on the free short variable, so no coupling is introduced.
* U(D)U(M)(1−U(A)): write A=EA₀ and D'=DE. Replace μ(A) by μ(E)μ(A₀). Use free D'A₀ and lifting modulus M. The coefficient on D' is −Σ_{E|D'} U(D'/E) over the allowed E; that on M is U(M). The other cofactor is μ(B).
* U(D)U(M)U(A)(1−U(B)): reflect the third step. The extra U(A) is now kept intact as the mask K(D,A)=U(D)U(A) on μ(A). This eliminates any need to compare the two degrees inside U(A) and 1−U(B) or to impose a joint cutoff on the free variables.

Any associated count on the exceptional repeated-prime layer after these reindexings is bounded by a fixed product of divisor powers of X,Y. Thus every line gives O∞ after all degree sums for fixed i,j. The surviving term is bounded by the nonnegative sum of U(D)U(M)U(A)U(B) on J_h. For fixed D,M coprime to each other and h, the CRT for A,B is exact since i+j+2z'≤n. Dropping J_h in this nonnegative estimate, expanding U(A),U(B), a local prime p∈I forbids two disjoint classes if p∤DM, and one if p|DM. Indeed p|A gives X≡0 mod pD, p|B gives X≡h mod pM. Thus the normalized count for fixed D,M is bounded by

    (|D||M|)^{-1} [ ∏_{p∈I}(1−2/|p|) · ∏_{p|DM,p∈I} (1−1/|p|)/(1−2/|p|) + O(n^{−50}) ]
     ≪ (|D||M|)^{-1}(y/z)².

The second product is ≤exp(O(n2^{-y})), the truncation error is bounded by 2 exp(L_I) Σ_{k>R₀} L_I^k/k! with L_I=Σ_{p∈I}|p|^{-1}≤log n+O(1). Since U(D),U(M)≥0, now drop coprimality on the two outer sums. Each average over monics of its degree is ≪ y/z by the same one-dimensional expansion (z'<min(i,j)). The result per cell is O_ε(L^{28}/n⁴), and summing with coefficients ≤n² over O(n L⁴) cells gives O_ε(L^{32}/n)=o(1).

## 8. Small diagonal independently, by a simultaneous single-axis witness

Assume 0≤i,j≤.11n, without requiring a gap or i,j→∞. For D,M coprime to each other and h of degrees i,j solve X=DA, X+h=MB, writing A=MY+h₀, B=DY+h₁ with Y monic of degree a=n−i−j; here Y is **a free parameter, not X+h as in §7**. Choose h₀ of degree <j satisfying D h₀≡h mod M (zero for M=1), h₁=(Dh₀+h)/M. Both constants have degree ≤max(i,j,2); each is coprime to its respective slope, and D h₀+M h₁=h. The normalization is E_D E_M E_Y, skipping forbidden pairs. Denote the slopes by L₀=M,L₁=D, degrees d₀=j,d₁=i, and write L_i=s_i² q_i with q_i squarefree. Discard deg s_i>H/200 at exponential cost, where H=⌊n/10⁶⌋.

Take r=n/100+O(1) with a+r odd, k,m as in §1, so m≥.385n−O(1). For a degree-r prime π not dividing DM, U=√((πY)′), put

    C_i=s_i q_i U+v_i,  v_i=√((π q_i h_i)′),   deg C_i=k+d_i−deg s_i.

Then C_i is a unit modulo q_i, uniformly even if q_i=1. Choose six distinct witness degrees per row (all twelve pairwise distinct), each between .002n and .024n, sum t_i=d_i+r+⌊n/100⌋ per row. This is possible since t_i/6 lies in [.0033n−O(1),.0217n+O(1)]; take integer perturbations of bounded size with zero total for each row, avoiding the finitely many forbidden equalities, including degree r. Write Z_i for the corresponding prime-tuple counts (not the freeze modulus of §3) and p_i for their reference densities as in §1. Both Z_i and p_i omit primes dividing L_i; for Z_i this is automatic since deg s_i is smaller than any selected degree and C_i is coprime to q_i. Insert
     
    W=(p₀p₁)^{-1} E_π 1_{π∤DMAB} Z₀(C₀) Z₁(C₁).

As before π|DM, π|AB, axis equality and any witness prime dividing Δ cost exponentially little in the second moment: for π|AB the slopes are units mod π and Y has a full period; for P|Δ use uniform U on each separate row before conditioning, as in §2. For distinct axes π,τ remove such P from the respective tuple sums; densities change by exponentially little. Given Uτ, Uπ ranges uniformly over an affine coset modulo the direction Δ V_m. Every surviving prime tuple in the product for π now gives a single compatible system of independent congruences on z∈V_m, or is excluded because a nonunit slope has no solutions (all such primes are omitted by the p_i restriction). The twelve primes are distinct and

    t₀+t₁ ≤ .26n+O(1) < m.

Consequently the conditional mean of the π product is exactly its reference density after these deletions. The opposite product is constant given Uτ, proving E_Y|1−W|²≤2^{−c n} uniformly. This includes the case D=M=1 and uses neither a small-diagonal transfer nor a new RH estimate.

For the W-main each fibre Y=Y₀+πx² keeps both witnesses constant. The same §3 sign transfer holds on A,B directly, with factors N_i=π q_i (coprime to their respective rows on the surviving fibres). Every selected prime in a row is separated from the residual degree m−1−deg s_i−⌊n/100⌋ by the needed margins in §3 (i.e. each selected degree and each residual degree is ≤m−8H). The exceptional squarefull count is unchanged, and
     
    ((s₁q₁v₀+s₀q₀v₁)/(s₀q₀s₁q₁))² = (π h/(DM))′ ≠ 0

by the simple linear factors of h, since (πDM,h)=1. Hence shared target primes have exponentially small probability as well. J_h is fixed by imposing x mod h along with the freeze, i.e. by taking lcm(h,T²·∏ sqfull(C_i)²) of degree ≤4H+4, coprime to the target. There are at most 13 invariant bins; the same cubic leaf gives fixed exponential saving. This supplies the small diagonal on actual Γ_iΓ_j and, together with §§6–7, the whole compact interior sum o(1) at integer Von Mangoldt normalization.

## 9. Reproduction and scope

In `02-odd-and-t0118/`, `python3 -I -B micro_check.py` tests the original micro-triangle rational budgets, finite-axis coset matching and simultaneous ray injection for 10,368 rays, including g₁>1, δ>0 and (q,Δ)>1. `python3 -I -B micro_extra_check.py` covers §§6–8: 14,016 semi-diagonal rays with 2,264 genuine collision classes, 28,498 four-branch input splittings on the unrepeated medium-prime layer, and 196,608 simultaneous-axis parameters giving 6,144 exact conditional CRT checks. These are finite checks of algebraic identities only. They do not certify asymptotic estimates or the final prime result. Analytic inputs include the classical RH bound for nonprincipal Hayes ray characters, and the indicated characteristic-two local Möbius, invariant-bin and terminal cubic formulas. The half-collar and endpoint are separate arguments in dual.md and CHAIN.md.

**Exact external input for §2 and the prime progression estimate.** [O. Gorodetsky, *Mean values of arithmetic functions in short intervals and in arithmetic progressions in the large-degree limit*, §3.1.2, (3.5)–(3.8) and Lemma 3.1](https://arxiv.org/pdf/1810.00483#page=8) gives for every nonzero finite modulus R (no squarefreeness assumption), δ≥0, and nonprincipal Hayes character χ of the simultaneous residue/top-δ-coefficient group,
    
    |Σ_{deg P=j} χ(P)| ≤ (δ+deg R+1)·2^{j/2}/j
    |Σ_{deg F=j} Λ(F)χ(F)| ≤ (δ+deg R−1)·2^{j/2} .

The second bound at δ=0 is the needed Dirichlet estimate in CHAIN.md. The first at j=ρ_i and δ+deg R=O(n) yields the §2 estimate; any removed primes not already killed by the modulus number at most O(n/ρ_i) per index, also harmless. This is the Weil–Rhin theorem for function fields, not an unproved number-field hypothesis.
