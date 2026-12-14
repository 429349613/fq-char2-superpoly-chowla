# S67 Case B: deleting the two-giant shell before the second Heath–Brown expansion

**Status.** Paper-level transfer lemma on compact interiors, using the prior S43/T0118 post-lift estimate, T0116 Patch A of S39, and T0115 T1 as inputs. The new cancellation is exact, not a numerical saving on one tested distribution. It works for a bare Möbius cofactor and not an arbitrary weight there. It neither proves S67 Thm 1 nor uses its problematic non-unit step (2.3)–(2.4). No Lean verification, no statement on seams of shrinking width, no all-n theorem. All identities below are in the monic Dirichlet convolution algebra of F₂[T]. Frequencies are base 2, degrees normalized by n apart from explicitly named integer cutoffs. All O∞ are smaller than every negative power of n in the **normalized** sum.

## 1. Precisely targeted sum, budget and first failed old step

Take x=d₁≥k=d₂ in Δ_tiny, g=3x−k−1>0, x<1/2 with fixed margins. Let f=1−k, v≥(1+k)/3, v≤1/2, u=1−x−v, U of degree u with divisor-bounded weight β(U), a=min(x,v), b=max(x,v). The task is
\[
  2^{-n}\!\sum_{U B_1 B_2+h=M H}\beta(U)\,\mu(H)=O_\infty,
 \qquad(\deg B_1,\deg B_2,\deg M,\deg H)=(a,b,k,f).
\]
Impose the unit gate (both degree-n products coprime to h=T²+T), valid at a Λ×Λ endpoint up to the negligible prime-power exceptions; no silent dropping of local factors. B₁,B₂,M carry constant weight 1 on their degree layers (the HB “smooth slot”, not a restriction on factor sizes). This is the actual HB giant on side 1 against **bare** side 2, not a post-HB statement with arbitrary γ(H).

For u<1−3k−ε, the fixed-U T0116 1B-ii with M as inside variable applies (u<k on this triangle, use Patch B below). Thus consider u≥1−3k−δ. Choose δ>0 small compared with g, 1/2−x and 1/100, say δ<min(g/100,(1/2−x)/100,1/1100). Set
\[
    t=(1-u)/3,\quad l=k-2u,\quad
    J=[l-4δ,u+δ].
\]
Possibly J is empty. Since 3u≤1−2k−g and u≥1−3k−δ,
\[
 7k≥2+g−3δ,\quad 1−7u≥3g−2δ,\quad l≥g−δ,
 \quad 4u<f,\quad f-u≥6/11,\quad k+u≤5/11 .
\]
In particular t−2u≥g−2δ/3; the actual bound on u is **1/7**, not 1/11 as in the S67 summary. The old S4 spectral exponent for two balanced giant variables s₁,s₂ and cofactor W of degree w is u+(f−s_max)−1/2=(2u+w−k)/2. At (x,k,u,v,w)=(.45,.30,.104,.446,.10) it is +.004; at the limiting vertex (3/7,2/7,1/7,3/7,1/7) it is +1/14. Therefore adding a small constant or ignoring outer weights will not work.

## 2. Exact marked inverse

Let C=μ*μ*μ (ordered multiplicities, **not** μ³ pointwise), E=1*1*1. Define
\[
  A = \big[(C\,1_{\deg\in J}) * E\big]_{\deg\le u+δ}.
\]
Then |A|≤τ₆; on all monics W of degree w≤u+δ one has
\[
       (A*C)(W) = C(W)1_{w\in J},
\]
because E*C is the convolution unit and the truncation above w cannot affect W. Before any HB expansion of side 2 write
\[
        \mu = (A*\mu) + R .
\]
For the first term H=P H₀, j=deg P∈J. Group M₁=MP, coefficient c(M₁)=Σ_{MP=M₁} A(P), bounded by τ₇. The other side is D=B₁ of degree a, complementary variable U B₂ with a pure divisor-bounded weight. S43/T0118 applies directly to μ(H₀), with ℓ₁=k+j, ℓ₂=0, since
\[
  a-k-j≥g/3−δ,\qquad 1−3a+k+j≥g−5δ,\qquad a+k+j<1-\Omega(1).
\]
Indeed v−k−u≥g/3, x−k−u≥2g/3, and 1−3v+k+l=3x+2k+u−2≥g−δ. This is the **post-lift** kernel T0118 attack (1.4) with s_F=e₁=1. Directly lift M₁∣D·(U B₂)+h; do not replace μ(H₀) by μ(M₁H₀), and do not demand M₁ be squarefree. The weights here satisfy (1.2). The unit gates need no modification of the conductor: impose (D,h)=1 on D, (UB₂,h)=1 on the separated weight of UB₂, (M₁,h)=1 on M₁. On support, gcd(D·UB₂+h,h)=gcd(D·UB₂,h)=1, so (H₀,h)=1 follows automatically. In particular there is no newly assumed cancellation for R.

## 3. Common center for different factorizations

This step is necessary: the uncentered fixed-D statement in T0116's role draft is not valid for arbitrary γ; use the MERGE patches P2–P4 and S39 instead. Put B=(ceil log₂n)² in **integer degrees**, ρ_h=φ(h)/|h|=1/4 and
\[
   c_B=\prod_{\deg p<B}(1-|p|^{-1}),\qquad
   L_U(G)=c_B\sum_{\substack{e\ B\text{-smooth}\\(e,h)=1\\\deg e\le B^3}}
         1_{Ue\mid G+h}.
\]
Here B-smooth means all prime degrees <B. The density c_B includes the h-primes. We center the left divisor count by L_U(G) for G=M H, always restricting (G,h)=1. This has no dependence on which factor of G is used in a later DK step.

* To see this is the Patch A center, absorb just the B-smooth part e of the **first** smooth B₁ into U; leave B₂ unrestricted (since (G,h)=1, B₂ is automatically a unit). Tail e>B³ in degree is O∞ by Rankin, Σ |e|^{−1+1/B}≪B^{O(1)}, and divisor moments. For each e, the remaining B₁/e is B-rough. The T0116 Patch A proof needs only this one rough variable, the one **retained** on squaring: the other one is eliminated as a quotient in step 2 of T0116 attack §1.2. In particular the common factor of two rough variables in the ξ=0 term has degree ≥B or is 1. That proof permits arbitrary inside factor X of G and outside G/X with separated divisor-bounded weights, u+δ<deg X<t−δ, since the degree perturbation deg e/n=o(1). Its factor Σ_{deg r=a n−deg e,(r,UeX)=1} U_B(r)/|r| equals c_B+O∞ uniformly: coprime exclusions at p≥B cost O(n2^{-B}), the rest follows by Euler product or smooth-divisor truncation. This gives the displayed center; it does not insert φ(Ue)/|Ue| a second time. With δ margins the raw DK squared terms d−deg X and (3deg X+d−1)/2 are ≤−δ+o(1), ≤−3δ/2+o(1) respectively (d=u+o(1)). Brun truncation costs an arbitrarily small fixed fraction of these margins, with O∞ tails.
* For μ and A*μ before the HB split, the total centered-off L_U contribution is O∞. One justification without interpreting the quotient in T0116 1A(a): fix U,e,M₁ (M₁=M or MP), require H₀≡h/M₁ mod Ue, and (H₀,h)=1. Orthogonality costs no extra weight for a single reduced class. The full monic μχ sum of degree N₀=(1−k−j)n satisfies 2^{N₀/2+o(n)} uniformly for conductors of degree O(n), by the finite-field RH for Dirichlet L-polynomials. Indeed on |z|=2^{−1/2−ε} the log of the inverse L-series is bounded by Σ_{r≥1} min(2^r,O(n) 2^{r/2})|z|^r/r=o(n) for each fixed ε>0, then use Cauchy and let ε decrease after the estimate. Principal characters use 1−2z times omitted Euler factors; restrictions at h remove finitely many factors. Thus normalized total exponent is ≤u−(1−k−j)/2+o(1)≤1/7−3/11+O(δ)<0. Here Σ_e 1≤2^{o(n)} for the stated cutoff. Alternatively T0116 1A's large-sieve proof with separated μ(H₀) needs no gcd(M₁,H₀) restriction. The RH route is not a zero-Weil claim.

## 4. HB expansion and exact removal of every residual double giant

Apply HB order 3 to the bare μ in R=μ−A*μ **after** centering; for the marked terms use the actual degree f−j, not f. On a positive degree F this is
\[
       \mu=3\nu -3\nu^{*2}*1+\nu^{*3}*1*1,\qquad \nu=\mu_{\le F/3}.
\]
It follows from (1−ν*1)^{*3} having no term of degree ≤F (here first 1 in parentheses is the unit). The h-gate is completely multiplicative. Treat the extra factor P of A as one small slot. For any subset of the HB slots, **excluding the original M**, of total in (u+δ,t−δ), group its product as X and apply the previous centered DK estimate. No use of the bare μ is made after this point.

Otherwise the small slots (≤u+δ) have total ≤u+δ by first crossing, because 2(u+δ)<t−δ. Remaining slots are ≥t−δ>f/3 and hence forced smooth 1. There are one or two since f>u+δ and HB has at most two smooth slots. With two giants s₁,s₂, put w=f−s₁−s₂. For w∈J their entire contribution vanishes identically, before taking absolute values in U,M,B₁,B₂ or the two giants. In fact, keep the ordered pair of giants and W fixed. All factorizations of W into the other three μ slots, and all marked P∣W with A(P)≠0, satisfy the respective HB bounds: w≤u+δ implies w≤f/3 and w−j≤(f−j)/3. No such factorization is lost to a previously used DK cut (small sums ≤u+δ; a giant alone ≥t−δ). Therefore their coefficient is C(W)−(A*C)(W)=0. The common center cancels identically too. This is **not** a claim of improved S4 for arbitrary weights.

## 5. Remaining S4 calculation, including the s>1/2 boundary

Let s be the largest smooth surviving slot, write H=R₀ C with deg C=s, deg R₀=r=f−s. With one giant s≥f−u−δ>1/2. With two and w<l−4δ, s≥(f−w)/2>1/2−k+u+2δ. In both cases only S4 is needed.

For fixed H, U, sum the common center over smooth M with (M,h)=1. Exact CRT, u+o(1)<k, gives
\[
  \sum_M L_U(MH)
  = 2^{(k-u)n}\rho_h^2\,1_{(U,H)=1}\phi(H)/|H| + O_\infty(2^{(k-u)n}).
\]
Indeed after counting M there is one ρ_h; c_B Σ_{(e,Hh)=1}1/|e| contributes the second ρ_h and the primes of H below B; missing larger primes cost O(n2^{-B}). This coincides with zero frequency when completing M modulo U B₁ and summing B₁ coprime to Hh. Thus the center does not change between S4 and DK.

For nonzero M frequency η, apply reciprocity and complete B₁ modulo H, including unit exclusions: insert δ_h|h into M first, so modulus becomes δ_h H after reciprocity and (B₁,δ_h H)=1; sieve the remaining primes of h/δ_h from B₁ by ρ|h/δ_h, setting B₁=ρ B′. Then X=Uρ and R′=δ_h R₀ are coprime, as required in T0115 T1. The η and new ξ lengths, up to O(1) degrees, are
\[
 L=u+a-k,\qquad J'=f-a,\qquad L+J'=1+u-2k .
\]
The phase before completion is e_{δ_h H}(η h/(Uρ B′)), and after completion the per-(U,R₀) kernel is
\[
  2^{(k-u)n+O(1)}
   \sum_{\eta,\xi}\epsilon(\eta)\epsilon(\xi)
   \sum_{\deg C=s n,\,(C,X)=1}
     \frac{S(\eta h\overline X,\xi;R'C)}{|R'C|}.
\]
Sieve (C,h)=1 by the same fixed divisors if needed, retaining (C,X)=1; this only changes degrees by O(1). The ξ=0 term has normalized exponent ≤k+L−1=−b by Ramanujan and the divisor-summed gcd bound. Applying T0115 T1 to the rest with M,N frequencies of degrees at most L,J′, d_C=f, d_R=r,d_S=u yields normalized spectral exponent
\[
 E=r+u-\tfrac12+\tfrac12(L-r-u)_+ +\tfrac12(J'-r-u)_+
   \le r+u-\tfrac12+(s-\tfrac12)_+
\]
since a,b≤1/2. Hence E<−2δ for s≤1/2, and E≤u−k for s>1/2. For T1 applicability f+r+u−L−J′=k+r>0 and 2f+u−L−J′=1. The boundary exponent for d*=max(r,1/2−k,1−2k−r) is ≤
\[
    -2f+d_*+\tfrac12\{\max(d_*,L)+\max(d_*,J')\}
       \le -f+\tfrac12=k-\tfrac12<0
\]
since d*≤1/2, L,J′≤f. This accounts for all remaining shells and for the original outer multiplicities. Allowing v≤1/2+O((log n)^4/n) changes only o(1) in the S4 exponents.

## 6. Geometry of Case A, and what remains open here

The S67 argument outside its pentagon cannot assume L₁<d₂ or 3L₁/2<U₁. A shorter subset lemma uses only the S43 cut (k,(1+k)/3) with arbitrarily small fixed buffers. Let Q=1−x, H₁=(1+k)/3. We have (Q+k)/2=H₁−g/6. With no giant ≥H₁, a maximal sum Z≤k omitting ≥2 slots could be enlarged by the smallest omitted slot to a sum ≤(Q+Z)/2<H₁, impossible. If Z omits one slot, that slot is ≤k; restart there, adding remaining slots in increasing order. Whenever at least two are left the new sum is ≤(Q+k)/2, hence stays ≤k. The two distinguished omitted slots are each ≥Q−k>Q/3 and so forced smooth. This proves the classification only: equality against k still needs a margin treatment; and an S67 variance estimate must independently address omitted gcd and center terms. No claim on the 3x−k=1 line, x=1/2 collar, or completed Channel 4 follows from this file alone.

## 7. Reproduction

The following results come from `python3 -I -B strip_check.py` in this directory.

    F2 monics HB 8190 ordered residual deletion 20960 including nonsquarefree 10478 nonzero 18346
    degree triples 10163 filter-band rows 18446 S4 including BDY tests 570556 HB surviving tuples 124103
    PASS (algebra and shell checks only)

These are audits of the finite algebra and degree inequalities, not an experimental substitute for the analytic inputs.

## 8. A separate simplification of the outer diagonal seam, using micro.md

This section does **not** require §§1–7 or S67/T0116/Kuznetsov. It is stated as a transfer lemma conditional only on the long-axis argument in micro.md §§1–3,6, including its stated local sign identities and Hayes RH input. It is independent of the marked HB method above. Take integer degrees and write L=⌈log₂ n⌉. In the sum of micro.md, put H=(DA+h)/M, restrict D,A,M to units at h, d≤(1/2−ε)n and d−ℓ≥6L⁴. We may **replace** c(M) by
     
    C(M,H)= ∑_{P|H, deg P ≤κ(n)} c(M,P),     κ(n)=o(n),

where |c(M,P)|≤τ(M)^C τ(P)^C with arbitrary joint dependence on M,P only. The estimate remains O_B(n^{-B}) for arbitrary B. Here is the proof with costs, as merely applying the unextended result termwise in P would be invalid:

* The error of replacing 1 by the witness W in micro.md is unchanged up to polynomial factors. Indeed |C|≤τ(M)^C τ(H)^{C+1} and the lift measure on (D,A,M) has all such moments n^{O_C(1)} by the divisor-count argument in micro §6. Cauchy pairs this L² norm with the variance bound, which concerns the unweighted variables and does not see P. The same moment argument cuts off the square part D=s²q at b=deg s≤L².
* In the main term apply the X-Cauchy of micro §3 using the full weighted class measure. Namely let Q=2^{d−2b−ℓ}; at fixed s,M and residue class of q mod M the outer measure is Q·2^{-d−ℓ} times the uniform law of X, and π has its independent uniform law. The total mass over b,s,M,classes is ≤∑_b 2^{-b}≤2. Split off α(A) before Cauchy (a* and therefore A are independent of q within this class). If necessary truncate α at n^K **in the original sum**, losing O_B(n^{-B}) by moments. The q=q′ diagonal of the inner second moment, with C(M,H) still **unexpanded**, is then bounded by
     
      max_b Q^{-1} · n^{O(1)} · 2^{-n} ∑_{D,A,M | DA+h} τ(D)^{2C} τ(M)^{2C} τ(H)^{2C+2}
          ≤ n^{O_C(1)}2^{-d+ℓ+2L²}.
     
  Here the notation means D,A free of the prescribed degrees, M of degree ℓ dividing DA+h. It follows by restoring the original lift on multiplying the class measure by Q^{-1}∑_q. The constants from the witness and its reciprocal density are polynomial. This step cannot pay 2^{o(n)} when d−ℓ is only polylogarithmic.
* For q≠q′ only, now expand both divisor sums defining C. The number of pairs of P,P′ is ≤2^{2κ+2}=2^{o(n)}, and individual divisor weights are 2^{o(n)} uniformly. In the paired-sign argument of micro §3 additionally freeze the fibre variable x modulo PP′, making both new divisibility tests constant. This costs ≤2κ=o(n) degrees, less than any fixed positive linear bin slack. The target prime has degree ≫_ε n>κ, so remains coprime to the augmented freezing modulus and its local slope is unaffected up to a unit. Shrinking the fixed linear slack H₀ in the shift-space lower bound by a factor of two suffices: for large n, 2κ≤H₀. Exceptional fibres and good paired means have exponential savings at fixed ε; both absorb the entire 2^{o(n)} loss. This treatment needs no coprimality of P,P′ with each other and no division by either in the underlying ring.

### Application to the bare diagonal

Write F=D A, G=F+h=M m with Γ-type weights μ(A)μ(m), D,M unlabeled, both products coprime to h, d,e∈[.1n,(.5−2ε)n], |d−e|≤6L⁴. Let I contain the primes of degree [30L⁴,⌊n/L⁴⌋], K=2L². Use the upper Bonferroni polynomial λ(Z)=∑_{q|Z} μ(q), the sum restricted to squarefree q entirely supported on I and with ω(q)≤K. Thus deg q≤2n/L²=o(n), λ≥0. Expand 1=(1−λ)+λ in order D,M,A,m, stopping a branch at the first 1−λ. A repeated I-prime in F or G costs O∞ by full-layer Cauchy and moments. Consequently μ(qA)=μ(q)μ(A) etc. can be used whenever extracting one of these squarefree q, reinstating the dropped exceptional configurations by the same moment estimate. There are just four signed branches:
     
1. For nontrivial q|D use LHS direct factor M with smooth coefficient 1, α(m)=μ(m); the other side has marker D/q and bare μ(qA) times μ(q). The q divisor of qA is the extra P in the extension above, summed with the coefficient of 1−λ.
2. For nontrivial q|M use direct factor D with β(D)=λ(D), α(A)=μ(A); other marker M/q, bare μ(qm), extra P=q as in (1).
3. For nontrivial q|A use direct factor Dq, with β obtained by summing λ(D)μ(q) times the 1−λ coefficient over Dq factorizations. Take α(A/q)=μ(A/q); other marker M has λ(M), bare μ(m). This needs no auxiliary P.
4. For nontrivial q|m use direct factor Mq analogously and α(m/q)=μ(m/q); other marker D has λ(D), bare μ(A). **Expand λ(A) only as the auxiliary divisor sum in C(D,A)**. There is no comparison between deg q and the degrees occurring in λ(A), and no way to lose the gap by a near tie.

In every case the gap is ≥24L⁴, the direct degree is ≤(.5−ε)n for n large, and only polynomially many degree choices precede the extended estimate. The coefficients are separated on the required variables and bounded by fixed powers of τ. For example in branch 1, for each fixed deg q one recovers each original D via D=(D/q)P, with P|qA and P squarefree; μ(A)=μ(P)μ(qA) outside repetitions. There is no summation over exponentially many fixed auxiliary polynomials outside the lemma.

The final all-λ contribution is bounded by the positive four-way rough count. One can replace every λ by 1_{no I prime} in this positive majorant at O∞ cost: λ−1_{rough}≤binom(ω_I,K), with full-polynomial expectation ≤(log n+O(1))^K/K!=O∞, and fixed divisor moments pay for all other factors. For fixed D,M satisfying (D,M)=(DM,h)=1 the free polynomial X in A=A₀+MX, m=m₀+DX has length n−d−e≥4εn. At each I-prime there are two distinct forbidden classes for A,m, except one if the prime divides DM. Even Bonferroni order K on the joint exclusions is exact in X by CRT since K·maxdeg I=o(n); its tail is O∞ by the same factorial estimate using twice the harmonic sum. Compared with ∏_{p∈I}(1−2/|p|) the missing local factors cost ≤exp(O(n2^{-30L⁴})). This gives O(L^{16}/n²) for the two inner factors. Each of D,M, now independent after dropping coprimalities for an upper bound, costs O(L⁸/n) by the one-variable version. Thus the total is O(L^{32}/n⁴) per slice and O(L^{36}/n) after the true O(n²) weights and O(nL⁴) diagonal degree pairs. The lower (.1n) cutoff just lets the one-variable sieves run; the low corner is a distinct matter (see root_low.md).
