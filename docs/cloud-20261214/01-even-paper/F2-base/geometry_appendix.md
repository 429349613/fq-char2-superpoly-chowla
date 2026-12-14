# Channel 4: independent audit, mask bridge and the two-witness low diagonal

**Status.** This internal review covers the analytic argument and two written lemmas. It did not include a Lean build or external peer review. The compact estimate is the proposal in micro.md. The review distinguishes this estimate from the extra arguments for the diagonal of the actual unrestricted all-monic cofactor product. The low square (§3) uses the simultaneous idea of S8 §1.2, but handles nonsquarefree slopes, the unit gate and both witnesses explicitly. Throughout h=T²+T; X and Y=X+h are monic of the same degree n, J=1_{(X,h)=1}; μ is the true polynomial Möbius function and Γ_d(X)=Σ_{D|X,deg D=d}μ(X/D). A mean is normalized by 2^n, **not** the number of units. Write O∞ for O_B(n^-B) for each fixed B.

## 1. Ray labels / local sign: independent tests of the point at which the gain could fail

Write U_π(X)=√((πX)′), π of degree r, irreducible (r need not be a prime number). For X monic of degree a and a+r odd, k=(a+r−1)/2, m=(a−r+1)/2. The homogeneous kernel is π V_m², where V_m={degree<m}; no boundary factor 2 is lost. On a second axis τ≠π the difference space of U_π conditioned on U_τ is ΔV_m with Δ=√((πτ)′)≠0. Reversing π,τ gives the same difference space for the other coordinate. The two uniform marginals thus have 2^{k−m}=2^{r−1} **matched**, not freely paired, labels. The joint map has trivial kernel: a common kernel element would have two distinct squareclasses. Its image has cardinality 2^a=2^{r−1+2m}; on a matched pair of labels this is the full product. Consequently conditioning does not cost an extra power of 2^r in the variance.

In the D=s²q, b=deg s, (DM,h)=(D,M)=1 setup of micro.md write F=(DA+h)/M=DX+h₂ and C=sqU_π+v, v=√((πq h₂)′). As C²≡q′πh/M mod q, C is a unit mod q on π∤D. For fixed D,Δ,g₁=(C,sΔ), set R=sqΔ/g₁ and δ=r−1−deg Δ. Even when (q,sΔ)≠1 one has q|R and (g₁,q)=1. Equality of ray data of C/g₁ implies πM′≡π′M mod q. If r+ℓ≤deg q the products agree (equal top terms cancel). Excluding π|M this fixes π and M. At fixed π, Δ determines τ: π(τ+τ′) square implies π|τ+τ′ of degree <r. Equality of finite ray data now implies Δ|(U−U′); the top δ equal bits force deg(U−U′)<k−δ=m+deg Δ. This recovers the original full label. For r+ℓ>deg q the multiplicity is at most 2^{r+ℓ−deg q}: fixing a ratio representative (π₀,M₀) maps each solution injectively to (πM₀−π₀M)/q, since equal images force π₀|π−π′. No dependence of the Fourier coefficients on an unrecorded axis is allowed.

The witness prime degrees are **distinct**, below both m/3 and r/2. This does not require Δ to avoid those primes: just in the variance, for each fixed Δ exclude primes dividing sqΔ from the Fourier polynomial, including primes removed completely by g₁. The cost in label-mean square is O(n 2^{-ρ₁}) by Jensen followed by uniform U_π, not a worst-coset bound. For b₁=deg g₁>m/4 the label probability is ≤τ(sΔ)2^{-min(k,b₁−b)} when summed over possible g₁, using the smallest such b₁. At fixed bucket the nonprincipal ray energy by Parseval and the prime character bound is ≤2^{d−b+r−1−b₁−m+o(n)} (if the residual degree is ≥deg R+δ the nonprincipal cofactor sum vanishes identically). Multiply by ≤2^r choices of Δ, the multiplicity just found, 2^{o(n)} divisors and the axis/label/M normalizer 2^{-2r−r+1−ℓ+o(n)}. The exponent is bounded by

    max((3d−ℓ−n−r−1)/2−b, −m+b) + o(n).

This checks the proposed gain. The external input here is the RH upper bound for nonprincipal Hayes ray characters, including prescribed top coefficients. It is not a zero-Weil assertion.

### Leaf signs and the freeze correction

The review checked the public Lean **statements** of Part41eFrozenRows.odd_row_on_class, Part41aInvariant.bins_bound and polynomialBin_factorization, and Part41cTargetCubic.deltaList_chiMultiPK_singleton_box_sq_le. In particular the common freeze modulus in the first of these is

    Z = T² ∏ᵢ sqfull(Cᵢ)²,

not just the product. Multiplying by h or other mask moduli is harmless if the target is a unit there. The degree allowance becomes 2+4H (plus extra masks) when each squarefull part has degree ≤H. The target leaf requires P∥C₀ and P∥(π s q Z P), not a bound r<m. For F_i=D_iX+h_i the multiplier N_i=πq_i is squarefree and coprime to F_i once π∤F_i, (D_i,h_i)=1. The product N_i F_i has odd degree 2L_i+1 and even coordinate E_i of degree ≤L_i. Thus μ(F_i)=μ(N_i)μ(N_iF_i) holds also for nonsquarefree F_i, and upon X→X+πx² the even coordinate moves by πs_i q_i x. These are precisely the arbitrary polynomial slopes in the bin/leaf lemmas, not a use of a short π hypothesis.

At a simple P, put d=split_odd(C) mod P and e=E mod P. The sign is zero when e=0; otherwise it is
(-1)^Tr[(T^{1/4} d + split_odd(E))³/(d²√e)] in the residue field. The exponent involves the **fourth** root of T, not the square root (Part27a3A:69). My initial square-root version fails for C=T³+T+1 and E=3,7 in binary polynomial notation; the corrected formula was rerun exhaustively. geometry_check.py uses fixed-space rank of Frobenius to determine μ independently. For 43,680 (C,E) rows: 13,328 simple poles, 16,796 class collisions including 3,440 squarefull-class collisions, no mismatch. For 5,960 actual long-axis rows r≥m including a cubic repeated factor in D: 1,761 poles, 343 collisions, no mismatch. The checks are not a proof of the analytic savings.

Read-only text snapshots in geometry-src, SHA-256 in geometry_check.log: [Part41e](https://github.com/429349613/fq-char2-superpoly-chowla/blob/b043e1bbab75e5b879cc5148f8a2e52795516a6a/lean/SuperPolyChar2/Part41eFrozenRows.lean), [Part41a](https://github.com/429349613/fq-char2-superpoly-chowla/blob/b043e1bbab75e5b879cc5148f8a2e52795516a6a/lean/SuperPolyChar2/Part41aInvariant.lean), [Part41c](https://github.com/429349613/fq-char2-superpoly-chowla/blob/b043e1bbab75e5b879cc5148f8a2e52795516a6a/lean/SuperPolyChar2/Part41cTargetCubic.lean), [upstream Part27a3A](https://github.com/CappuChira/fq-char2-full-chowla-collapse/blob/14025b636c5397ba9719350473e1b0e2361b17de/lean/Char2Chowla/Part27a3ALocalPhaseAnd3StepFq.lean). These references establish which interfaces were inspected; the new all-degree argument has not been verified by Lean.

## 2. Post-lift mask lemma for the semi-diagonal

For u=⌈log₂ n⌉ and fixed ε>0, assume d≤(.5−ε)n and d−ℓ≥6u⁴. In the sum of micro.md §6 allow **arbitrary monic** M of degree ℓ and the integrand

    β(D) α(A) μ(F) B(M,F),   F=(DA+h)/M,
    B(M,F)=∑_{P|F, deg P≤v} c(M,P),     v=o(n).

Here P need not be irreducible, (DM,h)=1, and β,α,c are bounded by fixed powers of the divisor functions on their respective inputs. The coefficients c(M,P) may be joint. The result remains O∞. It is critical to keep μ(F), not μ(F/P), and **not** to force M squarefree. This direct version avoids an assumption that T0118's pre-lift theorem states the post-lift result verbatim.

Proof supplement to micro.md §§1–3,6. Take b≤u², r=max(0,3d−ℓ−n)+ε n/3+O(1) with the required parity, and fixed J,H/n,ρ_i/n as there. The discarded b-tail has cost O∞ by square-divisor rarity and full-layer Cauchy. All moments of the separated factors and B are polynomial under the original normalized triple measure: each input divides X=DA or X+h, and they give at most τ(X)τ(X+h) choices. Use Cauchy and E τ(X)^j≤E τ_{2^j}(X)≤n^{O_j(1)}. In S_err the witness variance is exponentially small by §1; Cauchy against the full B costs only polynomial moments.

In S_main, perform the usual Cauchy in the X-variable of micro.md (denoted by X₀ in this paragraph to avoid confusion with DA). For each s,M and residue class of q mod M the unfiltered class size is Q=2^{d−2b−ℓ}. The outer measure over these cells, π and X₀ is weighted by 2^{-d−ℓ}Q and has total mass ≤∑_b 2^{-b}≤2. By Cauchy across these cells as well as X₀, the α-factor has polynomial second moment if truncated in advance at n^{O_B(1)} by the preceding ordinary-moment bound. Alternatively bound α in the cells by the same truncation. On the q=q′ diagonal **do not expand B**. The q-diagonal in the square has coefficient Q^{-2} per q; after applying the cell weight this is Q^{-1} times the original triple measure, so the contribution is ≤2^{-6u⁴+2u²} n^{O(1)} by the same moments and bounded polynomial witness normalization. This stays O∞ after square roots.

Only for q≠q′ expand P,P′. The number of pairs is ≤2^{2v+2}=2^{o(n)}. At each U_π-fibre freeze x modulo ZPP′; both divisibility tests are then constant, since F_i changes by a multiple of πx². The added degree is o(n) and neither mask contains the target of linear degree ρ₁. All bin lengths still have fixed linear slack; exceptional-fibre and good-fibre estimates are exponentially small **before** summing the P,P′ pairs. In detail, cost 2^{o(n)}2^{-c(ε)n} suffices even after 2^{6J+3} fixed Weyl loss. This proves the extension using the local and ray inputs of §1. Applying the 2^{o(n)} expansion cost on the q-diagonal would be unjustified.

## 3. Low diagonal without Hayes RH or nonzero dual terms

For d,e≤.11 n I obtain

    E_X J Γ_d(X) Γ_e(X+h) = O∞.

The proof also accepts bounded separate coefficients on the short factors. Fix D|X,M|Y of degrees d,e. Under J all D,M are coprime to h and to one another. Use the exact parametrization

    X=D A, Y=M B, A=M W+a*, B=D W+b*,
    a*=h/D mod M, b*=(Da*+h)/M, W monic degree a=n−d−e.

For M=1 set a*=0. The weight per fixed D,M is 2^{-d−e} times the uniform W mean. Write each slope L_i∈{M,D} as s_i²q_i and the corresponding shift as e_i∈{a*,b*}. The aggregate cost of b_i=deg s_i>u² is O∞ by counting square divisors in D,M. In the remaining sum F_i=L_i W+e_i, (F_i,L_i)=1. Choose r=u² or u²+1 so a+r odd and average over all irreducible π of degree r avoiding hDM. The exclusions remove only O(n) axes out of ≫2^r/r. The event π|F_i costs 2^{-r} because r≤a and π∤L_i.

Let k=(a+r−1)/2, m=(a−r+1)/2≥.39n−o(n), U=√((πW)′). Then

    C_i=s_i q_i U+v_i,   v_i=√((πq_i e_i)′),
    deg C_i=k+deg L_i−b_i,    (C_i,q_i)=1.

Insert **two** witnesses, one in each C_i. Put ρ_i=deg L_i+⌊.02n⌋+O(1), choosing distinct integers. Let Z_i count primes of degree ρ_i dividing C_i and coprime to DM. Its reference density p_i is the number of eligible primes times 2^{-ρ_i}, asymptotic to 1/ρ_i. Both counts are uniformly bounded. For π≠τ, condition on the matched labels of §1. For each row at π the variable U is uniform on U₀+ΔV_m. No eligible witness prime can divide Δ because deg Δ<r<ρ_i. Since ρ₁+ρ₂≤.26n+O(1)<m, CRT gives **exact** mean p₁p₂ of Z₁Z₂ on every label, without assuming independence between arbitrary row signs. The same holds at τ and the two label-conditioned variables are independent. Hence the variance of E_π(Z₁Z₂/(p₁p₂)) around one comes only from the diagonal, O(n^4 r 2^{-r}). The initial insertion is legal by Cauchy against |J μ(A)μ(B)|≤1; π|F_i is then removed for O(n²2^{-r}).

For the main term W=W₀+πx², x∈V_m. On a contributing fibre both conductors have all factors of degree ≤m−.019n for sufficiently large n, since removing the respective witness leaves degree k−b_i−.02n+O(1), while the witness itself has degree ≤.13n+O(1). With H=⌊.001n⌋ the large squarefull exceptions are exponentially rare: for deg P>H/4, P²|C_i has probability ≤2^{-min(k,2deg P)} (P∤s_i, and P|q_i is impossible), summed up to m−8H; for smaller repeated primes select a squarefull divisor of degree between H and 2H using factors P² and P³. Its probability is ≤2^{b_i−deg divisor} and the number of squarefull polynomials of degree j is O((j+1)2^{j/2}). These probabilities are unconditioned over uniform U. The common-prime obstruction is also rare. The determinant

    R=s₂q₂ v₁+s₁q₁ v₂,    R²/(s₁q₁ s₂q₂)² = (πh/(DM))′

is nonzero, because π has valuation one on the function inside the derivative. Thus a target P of degree ρ₁ in C₁ also dividing C₂ must divide this fixed R; its union probability is O(n 2^{-ρ₁}).

Outside these exceptions, freeze x modulo h T²∏ sqfull(C_i)², of degree ≤4H+4. The h gate is then constant. The selected P∥C₁ is a unit on the freeze modulus and on πs₁q₁. At most three non-target bins remain: the residual first row, the second witness, and the residual second row (simple primes only). For each bin the dimension of shifts divisible by its polynomial is at least H. Reducing at P has rank at least H because the bin is coprime to P and deg P>H. The three differences per bin give at most nine independent random draws, with probability ≤2^{9−H} of a linear dependence of their pole increments. After splitting the final variable modulo P, the remaining dimension ≥m−4H−4−ρ₁ exceeds ρ₁. The cubic leaf bound in §1 and the bin inequality thus give normalized saving at most (2^{9−H}+2^{1−ρ₁/2})^{1/512}. Constants from p_i^{-1} are polynomial. Summing the fixed D,M estimates under 2^{-d−e} proves the asserted low square including d=e=0. A *single* inserted witness would have left the other row's oversized factor untreated.

## 4. Bare diagonal, S61 §§2.7–2.17 and the h-gate

For .10n≤d,e≤(.5−ε)n and |d−e|≤6u⁴ use S61 with Q₁=Q₂=1, no μ² lift. Write X=DA,Y=Mm and retain J (units D,A on the external side, or M,m on the swapped side). In F₂[T] every such product automatically has the other product a unit too, and (D,M)=1. Let L be the nonnegative even Bonferroni truncation of order 2⌈10log₂n⌉ on primes of degrees [30u⁴,⌊n/u³⌋]. The five telescoping terms of 1 are (1−L(D)), L(D)(1−L(M)), L(D)L(M)(1−L(A)), L(D)L(M)L(A)(1−L(m)), L(D)L(M)L(A)L(m).

After multiplying by μ(A)μ(m), all substitutions below are exact outside a repeated prime of the designated interval in X or Y. By a direct square sieve the latter costs O∞ even with fixed divisor moments. The tuple listed is (external divisor, external cofactor; M₁, mask P; sign after substitution), with the indicated unexpanded L weights left on their own factors.

* T1, q|D nontrivial: (M,m; D/q,q; −). T2, q|M nontrivial: (D,A; M/q,q; −).
* T3, q|A nontrivial: (Dq,A/q; M,1; −).
* T4: q₃|A, q₄|m, q₄≠1; A′=A/q₃,m′=m/q₄. If k₃−k₄≥12u⁴ use (Dq₃,A′; Mq₄,1; −); reverse if k₄−k₃≥12u⁴, including q₃=1. Otherwise extract p maximal by (degree,lex) from q₄, and use (Dq₃,A′; M(q₄/p),p; +). The sign flips because μ(pm′)=−μ(m′). Maximality is a condition on M₁ and p after summing possible factorizations; no dependence on the external cofactor is created. Each branch has external-short degree minus deg M₁ at least 6u⁴, masks of degree o(n), fixed divisor-power weights and only polynomially many degree slices. Hence §2 pays all four terms. In particular no squarefree requirement on M₁ is imposed.
* T5: take absolute values, drop J but keep (D,M)=1. At fixed D,M, CRT evaluates the inner average of L(A)L(m) as 2^{-d−e} times the truncated sum over q₃,q₄ with (q₃,M)=(q₄,D)=(q₃,q₄)=1 and weights μ(q₃)μ(q₄)/|q₃ q₄|. The total CRT degree d+e+O(n/u²) is <n. The independent Euler product is ≪(u⁴/(n/u³))²; omitted order tails are O(n^-60) by Σ_{j>K}(log n+O(1))^j/j! times O(n), K=2⌈10log₂n⌉. The O(n) primes of DM affect this product by 1+o(1) since the least possible affected degree is 30u⁴. Only after this bound use positivity to drop (D,M)=1 and sum the outer L(D)L(M) independently. Their truncations fit since d,e≥.1n, and each gives O(u⁷/n). Thus T5 is O(u^{28}/n⁴) per pair. With §3 this covers the complete O(n u⁴) diagonal for fixed ε, with total O(u^{32}/n³)+O∞=o(n^{-2}).

geometry_bridges.py independently checked the exact matched-label two-witness means for 32 cases (including cubic D and square M), and all post-lift substitutions on 15,120 genuine h-gated rows at n=9…15 with finite rescaled widths. There were 702 equal-length T4-C cases; the sign check was not vacuous. No asymptotic conclusion is drawn from these finite tests.

## 5. Half-edge audit of dual.md

The review found no counterexample in §§1–6 under the stated (LA),(C),(P) inputs. The following safeguards are important.

* For a greedy tiny crossing at degree j, prescribe σ≥1 on L and the complementary count on R, enforce x(L)−j/n<a≤x(L) and separate the degree restrictions on both sides. The first block of degrees <B travels wholly to one side or wholly to the other. Equal-degree splitting now has exactly the claimed binomial multiplicity. The only extra cross-coprimality errors are repeated primes ≥B. Full factor moments absorb n^{O(K)} labels since K=1/λ is fixed independently of δ.
* Complementary subsets force both closed lock windows to be avoided. Then a big-subset interval stays entirely inside the affine central band or entirely outside; even multiplicity v of a tiny p does not make v choices in the Möbius sum. The two choices are 1 and p, with affine step deg p/n. Two distinct tiny primes annihilate the sum by finite differences, with no squarefree gate.
* In the bound for Γ_g(UQ+h), the packed large divisor costs ≤λ n/4; twice the sum of (i+2)z/2^i is 12z. Thus every Bonferroni monomial fits after conditioning on the packed divisor. Each band has independent forbidden-density sum ≤4, local probabilities ≤1/2 and hence avoidance ≥e^{-8}. The relative-error product converges. If z=0 then (1+z)^{-2}≪_λ(1+|t|)^2/n² still holds; the large fixed power from packing is absorbed by the Fourier decay of g. The splice g, λ, K and all sieve constants must be fixed **before** δ→0. The compact LA constants may depend on δ since n→∞ is taken first. This gives the advertised O(δ(1+log(1/δ))) without a joint-weight assumption. This audit does not replace independent verification of (C),(P).

## 6. Orthogonality check on the old geometry (not used in §§1–5)

For the convention K₃(t)=Q^{-1}Σ_{u,v≠0}ψ(u+v+t/(uv)), the additive Fourier transform is K₂(1/ξ) at ξ≠0 and zero at ξ=0. The **ambient-field** inner product of K₃(ax),K₃(bx), a,b nonzero, is Q·1_{a=b}−1−1/Q: the missing term −1/Q is the removed zero argument in the transformed K₂ product. Restricting the original x sum to units removes another 1/Q². This was checked in F₄,F₈,F₁₆,F₃₂ by geometry_bridges.py. It only evaluates the zero-frequency interaction, not a new twisted high-rank bound. At the balanced (5/11,4/11) locus, elementary completion of the fixed unequal coprime t,t′ kernel at a smooth complementary factor gives reciprocal K₂ sums modulo a t t′, not a uniform square-root estimate for their joint sum. No such saving is used: the simultaneous ray method acts on the signed cofactor before these transformations.
