# Part 62. Binary prime shifts below the scale of the prime density

Let $\mathcal M_n$ be the monic polynomials of degree $n$ in $\mathbf F_2[T]$, let $\mathcal P_n$ be their irreducible subset, and set $h=T^2+T$. Write $\mu$ for the polynomial Möbius function and $\lambda=(-1)^\Omega$ for the Liouville function, with factors counted with multiplicity. For $f=\mu,\lambda$ put

$$
 A_f(n)=\frac{1}{\#\mathcal P_n}\sum_{P\in\mathcal P_n} f(P+h).
$$

The [prime-shift estimates](../lean/SuperPolyChar2/Part62BinaryPrimeShift.lean) give

$$
 |A_\mu(n)|+|A_\lambda(n)|\ll\frac{(\log n)^{15}}{n^2},\qquad
 n\left(|A_\mu(n)|+|A_\lambda(n)|\right)\longrightarrow 0.
$$

The public declarations `mobius_liouville_binary_prime_shift` and `binary_signed_below_prime_scale` in `SuperPolyChar2.Part62` take no arithmetic or geometric hypotheses. The result concerns one prescribed binary shift. The [earlier estimate](../lean/SuperPolyChar2/Part49eElementaryPrimeShifts.lean) applies to every fixed nonzero shift over every fixed field of characteristic two.

## What remains for prime pairs

Let $N_n$ be the ordered count of $P\in\mathcal P_n$ for which $P+h$ is irreducible. For $n>2$ define

$$
 C_f(n)=\sum_{\substack{P\in\mathcal P_n\\P+h\ {\rm composite}}} f(P+h).
$$

The [comparison with the actual count](../lean/SuperPolyChar2/Part62Composite.lean) starts from $C_f(n)-N_n=(\#\mathcal P_n)A_f(n)$, since either sign is $-1$ on an irreducible polynomial. Hence

$$
 \frac{n^2(C_f(n)-N_n)}{2^n}\longrightarrow0,\qquad
 \frac{n^2 C_f(n)-T_>(n)}{2^n}\longrightarrow\mathfrak S_2(h).
$$

The second limit uses [Part 58](../lean/SuperPolyChar2/Part58SingleWallReduction.lean). A strictly positive lower limit for $n^2 C_f(n)/2^n$ would give prime pairs in every sufficiently large degree. This lower bound remains open. Products of three or more primes with odd total multiplicity can still contribute a negative Liouville sign.

## How the estimates fit together

The proof uses the following [common schedule](../lean/SuperPolyChar2/Part62Schedule.lean) for sufficiently large $n$,

$$
 \begin{aligned}
 u&=\lceil\log_2 n\rceil,\quad b=u^2,\quad S=\lfloor n/u^3\rfloor,\quad H=\lfloor n/10\rfloor,\\
 z&=\lfloor(n-b)/3\rfloor,\qquad y=\lfloor n/2\rfloor-4u^4 .
 \end{aligned}
$$

The [definitions](../lean/SuperPolyChar2/Part62Base.lean) use the strict truncation depth $2u^2+1$, so admissible supports have at most $2u^2$ primes. Estimates on the complete monic layer below are normalized by $2^n$.

### 1. Isolating the central products

Write $R_s(F)$ for the indicator that no prime factor of $F$ has degree below $s$. The [outer decomposition](../lean/SuperPolyChar2/Part62OuterTriples.lean) starts with $R_z$ and removes one marked prime of degree in $[z,y]$ with a complementary $R_z$ factor. There are at most three factors in an $R_z$ polynomial, since $4z>n$. The three-prime terms have only $O(u^4)$ choices of degrees and contribute $O(u^4/n^3)$. The remaining two-prime products have a factor of degree $y<m\le\lfloor n/2\rfloor$. At $2m=n$ the [ordered sum](../lean/SuperPolyChar2/Part62OuterStrip.lean) requires half weight and a correction for equal factors.

For the fixed shift, [Part62Gap](../lean/SuperPolyChar2/Part62Gap.lean) proves the arbitrary-power Type II saving on $b\le d$ and $3d+b\le n$. The [primitive estimate](../lean/SuperPolyChar2/Part62GapPrimitive.lean) uses the marker inequality $t2^D\le 2^t$, since $t-D\ge\lfloor 3b/20\rfloor$ and $t\le n$. The [assembly of the classes](../lean/SuperPolyChar2/Part62GapWide.lean) uses $\deg\gcd(B,h)\le2$ and a separate square-divisor tail.

These estimates allow the [least-factor replacement](../lean/SuperPolyChar2/Part62Mark.lean) of $R_z$ by $R_b$ in the outer sums. The [unmarked sum](../lean/SuperPolyChar2/Part62OuterUnmarked.lean) uses individual progressions. The [marked sum](../lean/SuperPolyChar2/Part62OuterMarked.lean) uses the averaged Type I estimate of Part 49 before taking absolute values over the degree indices. The gap $4u^4$ at the upper end pays for the small sieve moduli and the Type I margin.

### 2. A signed difference of two divisor layers

For $G$ monic of degree $n$, set

$$
 T_j(G)=\sum_{\substack{BC=G\\\deg B=j}}R_S(B)R_S(C),\qquad W(G)=T_m(G)-T_H(G).
$$

Use the same finite Bonferroni weights in both layers to define $\widetilde W$. The [truncation estimate](../lean/SuperPolyChar2/Part62Trunc.lean) controls the absolute first moment of the error on each layer. For distinct $D,E\in\mathcal P_d$, $b\le d<S$, the [cross estimate](../lean/SuperPolyChar2/Part62Screen.lean) gives

$$
 \left|\sum_{A\in\mathcal M_{n-d}}\widetilde W(DA+h)\widetilde W(EA+h)\right|
 \le 2^{n-d-\lfloor n/2000\rfloor}.
$$

Fix two sieve factors $U,V$ on the first layer. Each term now asks for divisibility by $P=UVB$ with $\deg B=j-\deg U$. The second layer similarly gives a modulus $Q$. Shared sieve factors enter with their full multiplicities. The [two congruences](../lean/SuperPolyChar2/Part62CRTClass.lean) for $A$ require $D\nmid P$, $E\nmid Q$ and $g=\gcd(P,Q)\mid h(D+E)$. Put $P=gX$, $Q=gY$, $L=gXY$. A compatible pair selects one class modulo $L$.

The [zero frequency](../lean/SuperPolyChar2/Part62Zero.lean) uses the exact common-divisor expansion of $|g|1_{g\mid h(D+E)}$. For small divisors the congruence probabilities are independent of the degree layer and cancel in the four-term difference. The remaining divisor tail is exponentially small.

The [nonzero frequencies](../lean/SuperPolyChar2/Part62CRT.lean) have numerators $W_0$ of degree $<\deg L-(n-d)$. The monic leading coefficient gives a minus sign at the top allowed degree. For $s=h/E\bmod Q$ and $t=(h+sD)/g$, [reciprocity](../lean/SuperPolyChar2/Part62CRTReciprocity.lean) turns the variable part of the phase into

$$
 e_{YD}(W_0t\,\overline X),\qquad e_M(a)=(-1)^{\left[T^{-1}\right]\left(a/M\right)} .
$$

The bar denotes the inverse modulo $YD$. The condition $UV\mid gX$ becomes $(UV)/\gcd(UV,g)\mid X$. The [forced-divisor calculation](../lean/SuperPolyChar2/Part62InvForced.lean) allows the resulting monic layer to be empty. The [complete-sum bound](../lean/SuperPolyChar2/Part62InvComplete.lean) uses the library's binary Hasse estimate and CRT on the squarefree part, and a trivial bound on the repeated part. [Completion on a monic layer](../lean/SuperPolyChar2/Part62Inv.lean) gives $2^{\lfloor n/3\rfloor}$ on the regular rows. The [exceptional denominators](../lean/SuperPolyChar2/Part62BadY.lean) have an exponential density bound. The [sum over the common divisor and the second quotient](../lean/SuperPolyChar2/Part62Rows.lean) yields a saving of $\lfloor n/1000\rfloor$ bits for fixed sieve factors. The four finite supports fit into the remaining margin.

### 3. Returning to the signs

Distribute $f(F)$ equally among all distinct prime divisors of $F$ of degrees in $[b,S)$ whenever there is at least one. For $F=DA$ with $D\nmid A$, multiplicativity gives $f(F)=-f(A)$. The long weight is therefore common to every fresh prime of that degree. The [repeated-prime error](../lean/SuperPolyChar2/Part62MidSigns.lean) retains the original share when $D\mid A$. The [diagonal estimate](../lean/SuperPolyChar2/Part62MidDiagonal.lean) uses the entire truncated contrast, with its sieve weights already summed. This order allows a [polynomial moment loss](../lean/SuperPolyChar2/Part62Moments.lean) against $2^{-d}$. The resulting [marked contribution](../lean/SuperPolyChar2/Part62Mid.lean) is $O(n^{-5})$.

For inputs with no such prime divisor, first fix $B$ with $R_S(B)=1$ and sieve $C$. Below degree $b$ there is one forbidden class. From $b$ through $S-1$ the additional class is $h/B$ modulo the prime. [Finite-order CRT and Bonferroni](../lean/SuperPolyChar2/Part62LocalEvents.lean) suffice here. The [Euler products](../lean/SuperPolyChar2/Part62LocalProducts.lean) give a bound $O(b/S^2)$ for the inner density and $O(1/S)$ for the outer one. Together the remaining contribution is $O(u^{11}/n^3)$.

The $H$ layer is in the Type II range. The [central estimate](../lean/SuperPolyChar2/Part62MarkCenter.lean) then controls the $m$ layer. To replace its two rough factors by primes, a composite factor is marked at its globally least prime degree. This mark differs from the distribution among all medium primes on the sign side. Summing over the $4u^4$ central layers and [normalizing by the prime count](../lean/SuperPolyChar2/Part62OuterPrime.lean) proves the displayed rate.

## Verification

From the repository root run the following commands.

```text
python -I -B scripts/verify_part62_binary_prime_shift.py
cd lean
lake --wfail build SuperPolyChar2 AxiomsCheck
```

The script tests exact congruence counts, overlaps of repeated factors, monic leading signs, the two signed sums and their composite corrections. Its small examples use reduced cutoffs to expose the identities. The asymptotic assertion is proved in Lean.
