# Reciprocal-energy corner, and exact remaining one-sided average

Use F,G=F+h, h=T(T+1); insert J(F)=1_{(F,h)=1}. This only removes prime powers based at primes of h from Λ correlations. On this support all divisors are units mod h; every such unit equals 1 mod h. Define c_d=(n/2−d)_+, M_d(F)=∑_{D|F,deg D=d}μ(D), Γ_d=M_{n−d}, A=∑c_d M_d, B=∑c_d Γ_d. Then Λ=A−B.

## A fixed linear corner estimate (independent recheck of referee strategy)
For |i−n/2|,|j−n/2|≤n/1000,
 E[J M_i(F) M_j(G)] = K_{ij}+O(2^{-c n}),
where K_{ij} is the ideal CRT coefficient and K_{ij} is itself exponentially small in this range. In fact, K(z,w)=(1−z)(1−w)H with local factors before factoring: 1−(z^k+w^k)/Q if P∤h, 1−1/Q if P|h. H analytic in a closed polydisc of radius >1 by absolutely convergent Euler correction; H(1,1)=S(h). If i+j+2≤n, the coefficient identity holds exactly by CRT including h; only the other case needs the following proof.

Fix squarefree E (deg j) and D (deg i), both coprime to h. The congruences D V≡1 mod h and D V≡h mod E (V monic degree n−i) have no solution unless (D,E)=1. In the unit case solve mod hE and use exact additive completion. Since D≡1 mod h, the h component is constant in D; the E component is e_E(η/D) (the h in the residue cancels the h from CRT additive-character splitting). The dual frequencies deg η<i+j+2−n have cardinal ≤2^{.002n+2}. The zero frequency is exactly the CRT model; each nonzero η has deg gcd(η,E)≤.002n+2.

For the sum in D of μ(D)e_E(η/D), put m=μ 1_{deg≤i/2}. At degree i, the exact convolution identity μ=2m−m*m*1 follows from μ*(δ−1*m)^2 and the fact that δ−1*m is supported in degrees >i/2. Each triple either has a single smooth factor of degree v≥3i/4 or splits into blocks U,V with u,v∈[i/4,3i/4] (greedily group small terms; the only factor able to exceed 3i/4 is the smooth one). All coefficients of products are bounded by divisor powers and hence 2^{o(n)} uniformly; there are O(n²) degree tuples. Retain both local coprimalities in the outer/inner weights.

In the long smooth case complete V modulo hE. The CRT product of one-dimensional Kloosterman sums is bounded by 2^{j/2+deg gcd(η,E)/2+o(n)} uniformly in the dual frequency, even when it vanishes at some primes: at p∤η this is the usual Weil bound, while primes dividing η are bounded trivially. Since v≥3i/4, after completion this saves a fixed exponential factor versus 2^v. If V already spans a full hE period, the same bound after multiplying by the period count gives at least the same saving.

In the balanced case use Hölder in V and extend the fourth moment over V^{-1} to all residues mod E₀=E/gcd(E,η), because V injects into units modulo E₀ (v≤3i/4<deg E₀). For weights bounded by 2^{o(n)},
 (|S_E|/2^{u+v})^4 ≤ 2^{j−v−4u+o(n)} · # {(U1,U2,U3,U4): U1^{-1}+U2^{-1}=U3^{-1}+U4^{-1} mod E₀}.
The zero rational numerator solutions number ≤2^{2u+o(n)}. Indeed, if 1/U1+1/U2=a/b≠0, then (aU3+b)(aU4+b)=b², allowing at most divisor-bounded choices after fixing U1,U2. If a=0 then U1=U2 and U3=U4. For any nonzero rational numerator, E₀ must divide a nonzero polynomial of degree O(n); it has 2^{o(n)} possible values. The removed factor divides η and has 2^{o(n)} options. Thus averaged over all degree-j E this part contributes at most 2^{4u−j+o(n)}. Hölder gives exponential saving with fourth-power exponent at most max(j−v−2u, −v)+o(n)≤−.12n+o(n). It remains exponential after summing at most 2^{.002n+2} η values. This proves the corner estimate. With any polynomial weights in i,j, its contribution to the original paired mean is exponentially small.

## Identity reducing one half-edge to a single true-prime average
Fix 0<δ≤.001. Let B_hi(F)=∑_{n/2−δn≤d<n/2}c_d Γ_d(F), B_lo=B−B_hi. Reflection (characteristic 2) preserves J and swaps F,G. Hence
 E[J B(F) B(G)] − E[J B_lo(F)B_lo(G)]
 = 2 E[J B_hi(F) A(G)] − 2 E[J B_hi(F) Λ(G)] − E[J B_hi(F) B_hi(G)].
Both terms not involving Λ are exponentially small: in B_hi A, use exact joint CRT if the shorter-side degree lies below n/2−δn−2, and use the proved linear corner otherwise; for B_hi B_hi both degrees are in that corner. H analytic implies exponential decay of all corresponding ideal coefficients as one index is ≍n.
Consequently only the following one-sided quantity remains at the outer edge, assuming compact ΓΓ is established:
 H_δ(n) = E[J Λ(G) ∑_{n/2 < i ≤ n/2+δn}(i−n/2) M_i(F)].
It suffices for true 1+1 to prove limsup H_δ < S(h)/2 for any fixed δ>0 in range. Target is a genuinely signed long-divisor average with true primes on the other side. It is not a free consequence of 2-WF BV or the compact long-axis method. By the mixed-channel rarity argument (with moment extended to i>n/2 as in referee.md) the first n^κ band above n/2 is o(1) for κ<δ_rare/4, δ_rare=0.08607133…; a fixed-width linear band remains.
