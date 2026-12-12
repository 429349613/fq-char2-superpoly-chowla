# Prime pairs at the fixed shift $T^2+T$ in characteristic two

Let $q$ be a fixed power of two with $q\ge4096$. Set $h=T^2+T$ and write $\mathcal M_n$ for the monic polynomials of degree $n$ in $\mathbb F_q[T]$. Count the ordered pairs by their first member,

$$
N_n=\#\{P\in\mathcal M_n:P,\ P+h\text{ are irreducible}\}.
$$

The estimate obtained below, for all sufficiently large $n$ depending on $q$, is

$$
\left|n^2N_n-q^n\mathfrak S_q(h)\right|
\le 4q^{(1-1/100000)n}.
$$

Here $\pi$ ranges over monic irreducibles, $|\pi|=q^{\deg\pi}$, and

$$
\mathfrak S_q(h)=
\prod_{\pi\mid h}(1-|\pi|^{-1})^{-1}
\prod_{\pi\nmid h}\left(1-(|\pi|-1)^{-2}\right).
$$

Every factor is positive and the deviations of the second product from 1 are absolutely summable. In particular, every sufficiently large degree has a pair. No effective starting degree is specified. The binary field $q=2$ remains open.

**Scope of verification.** This is a mathematical derivation using external results. The [Lean reduction](../../lean/SuperPolyChar2/Part61GraphVolume.lean) retains three explicit hypotheses. The links below give the arguments for those hypotheses at the indicated shift. The [implementation guide](../PART61_GRAPH_VOLUME.md) distinguishes the kernel-checked steps from the external arguments.

| Input | Role | Derivation |
|---|---|---|
| `ShortProgressions` | A von Mangoldt progression in the first short range | [Progression estimates](PROGRESSIONS.md) |
| `HookProgressions` | An individual exterior power on each unit class of the opposite modulus | [Progression estimates](PROGRESSIONS.md) |
| `RationalProfiles` | The two signs on each frozen affine slice, with support and coefficient bounds | [Phase and support](PHASE_SUPPORT.md) and [graph bound](GRAPH_BOUND.md) |

The [estimate of Conn for general nonzero shifts](https://hexagonmath.org/pdf/2612.01091v1#page=2) applies for $q\ge 2^{19}$. Here the shift is fixed throughout.

The key point in the first switch is that an individual exterior power can be estimated before summing the other marked degree. This leaves a longer affine parameter for the two remaining Möbius factors. On that family the derivative of a polynomial is a linear function of its coefficients. Keeping this relation in the phase graph gives a bound with at most $n+2$ denominator slots.

## 1. Exact division into three regions

Take $F\in\mathcal M_n$, $G=F+h$, and assume $n>2$. Put $\Lambda(\pi^a)=\deg\pi$ for positive $a$ and let $\Lambda$ vanish otherwise. Write

$$
 U_n=\sum_{\substack{F\in\mathcal M_n\\(F,h)=1}}\Lambda(F)\Lambda(G),
 \qquad S_j(G)=\sum_{\substack{C\mid G\\C\in\mathcal M_j}}\mu(C).
$$

The unit condition is symmetric. All genuine prime pairs satisfy it. There are at most $\sum_{i\le n/2}q^i$ proper prime powers of degree $n$ on either side, so

$$
 |U_n-n^2N_n|\le 4n^2q^{n/2}.
$$

The identity $\Lambda(G)=-\sum_{j=1}^n jS_j(G)$ follows by differentiating $\prod_{\pi\mid G}(1-z^{\deg\pi})$ at 1. Thus

$$
 U_n=\sum_{j,d=1}^n jd
 \sum_{\substack{F\in\mathcal M_n\\(F,h)=1}}S_j(G)S_d(F).
$$

All divisors and complementary factors are monic. Put $J=\lfloor17n/25\rfloor$.

**First range, $j\le J$.** Sum the full $d$ index back to $\Lambda(F)$ before estimating. Each contributing $C$ is squarefree and coprime to $h$. The progression $F\equiv h\bmod C$ has main term $q^n/\varphi(C)$, with the extra unit condition included in the error. The [progression bound](PROGRESSIONS.md) gives total error $O_q(n^2q^{n-n/1875})$.

For the resulting main term let $a_j=\sum_{C\in\mathcal M_j,(C,h)=1}\mu(C)/\varphi(C)$. Initially for $|z|<1$,

$$
 \sum_{j\ge0}a_jz^j=
 \prod_{\pi\nmid h}\left(1-\frac{z^{\deg\pi}}{|\pi|-1}\right)
 =(1-z)H(z).
$$

Indeed $1-z=\prod_\pi(1-z^{\deg\pi}/|\pi|)$. On $|z|\le R<q$ the quotient factor for $\pi\nmid h$ differs from 1 by $O_{q,R}((R/q^2)^{\deg\pi})$. Since there are at most $q^e$ primes of degree $e$, $H$ is analytic in $|z|<q$ and $H(1)=\mathfrak S_q(h)$. Cauchy's estimate on the circle of radius $\sqrt q$ yields

$$
 -q^n\sum_{j=1}^J j a_j=q^n\mathfrak S_q(h)+O_q(nq^{n-J/2}).
$$

**Opposite short range, $j>J$, $d\le J$.** Fix $D\mid F$ of degree $d$. Its weight kills nonsquarefree $D$. The unit restriction forces $(D,h)=1$. For $G$ the congruence is $G\equiv h\bmod D$ and the class modulo $h$ can be any unit. This gives exactly $(q-1)^2$ unit classes modulo $Dh$. Apply the [single exterior-power bound](PROGRESSIONS.md) to $S_j(G)$ on each. It includes the generally nonzero class average. With $w=n-d\ge8n/25$, the bound per class is

$$
 O_q\!\left(q^w\left((63/\sqrt q)^w+q^{-n/4}\right)\right).
$$

There are at most $q^d$ choices of $D$. Since $63^{600}<4096^{299}$, $63/\sqrt q\le q^{-1/600}$. The sum of the errors and the class averages, with weights, is $O_q(n^4q^{n-n/1875})$.

## 2. Both marked degrees exceed the cutoff

Write $G=BC$, $F=QD$, with $\deg C=j,\deg D=d$. Now $j,d>J$. Fix $B,Q$, and let

$$
 L=j+d-n>9n/25.
$$

The unit condition forces $(BQ,h)=1$ and any common factor of $B,Q$ divides $h$. Thus $(B,Q)=1$. Conversely, once $(BQ,h)=1$, the condition on $C$ below is equivalent to the original unit condition on $F$ and $G$. Choose $C_0=h/B\bmod Q$ with $\deg C_0<\deg Q$, using 0 for $Q=1$, and put $D_0=(BC_0+h)/Q$. The solutions are precisely

$$
 C=C_0+Qv,\qquad D=D_0+Bv,\qquad v\in\mathcal M_L,\qquad C(0)C(1)\ne0.
$$

The inverse takes the quotient of $C$ by $Q$. The degree of $D_0$ is at most $\max(\deg B-1,2-\deg Q)$. The relation $BC+QD=h$ is used here in characteristic two. The actual inner weight is $\mu(C)\mu(D)$. The two complementary factors need not be squarefree.

For a nonzero polynomial $M$ put $\rho(M)=\sum_{\pi^2\mid M}\nu_\pi(M)\deg\pi$. If $\rho(B)+\rho(Q)>n/10000$, choose $R_1^2\mid B,R_2^2\mid Q$ by taking the floor of half of each multiplicity. Then $u=\deg R_1+\deg R_2>n/30000$, since $3\lfloor a/2\rfloor\ge a$ for $a\ge2$. With these degrees fixed, counting both square roots and the two quotients gives at most $q^{n-L-u}$ pairs of multipliers. Even allowing all $q^L$ choices of $v$, this part costs $O(\operatorname{poly}(n)q^{n-n/30000})$.

## 3. Actual counts for the derivative exceptions

Set $s=\lfloor L/2\rfloor$, $H=\lceil L/2\rceil$, $g_0=\lfloor n/10000\rfloor$. Uniquely write

$$
 v=T^L+Tu^2+w^2,\qquad \deg u<s,\quad\deg w<H .
$$

This uses the bijectivity of squaring on the coefficient field. Equivalently $v=TU^2+\mathbf 1_{2\mid L}T^L+w^2$ with $U=u+\mathbf 1_{2\nmid L}T^s$. Remove $\deg u<s-g_0$, of proportion $q^{-g_0}$. This also makes the cut when $L$ is odd, although in that case $U$ already has degree $s$.

On each side write $f=A+Mv$ for $(A,M)=(C_0,Q)$ or $(D_0,B)$. Define

$$
 V=\sqrt{(M(A+MT^L))'},\qquad W=V+Mu=\sqrt{(Mf)'}.
$$

The derivative contains only even powers, so the polynomial square roots exist uniquely. Here $(A,M)=1$ by $BC_0+QD_0=h$ and the restrictions on $B,Q$. We have $\deg V\le2n$. Indeed $W=\sqrt{(MA)^\prime}+MU$ and $\deg\sqrt{(MA)^\prime}\le \deg M+1$. For the retained $u$ this gives $\deg W=\deg M+\deg U$ and $\deg M+s-g_0\le\deg W\le\deg M+s$. A simple root of $M$ cannot be a root of $W$, by evaluation of $(MA)'$.

Choose $k=\lfloor n/60000\rfloor+1$. Call $W$ exceptional if there exists a monic $R$ with $R^2\mid W$ such that

$$
 \deg Y<k,\quad R^2\mid MY^2\quad\Longrightarrow\quad Y=0 .
$$

This includes $W=0$ by taking $R$ of sufficiently large degree. Here and below use $n\ge20000$ for the elementary length comparisons.

**Counting the exceptional set.** Split $u=a^2+Tb^2$ with $\deg a<s_0=\lceil s/2\rceil$ and $\deg b<s_1=\lfloor s/2\rfloor$. Then

$$
 J_b=(MW)'=(MV)'+M^2 b^2
$$

is independent of $a$ and has degree at most $5n$. At most one $b$ gives $J_b=0$. Otherwise every witness $R$ divides $J_b$, since $R^2\mid W$ and $(R^2)'=0$. Uniformly in nonzero $J_b$ the number of monic divisors is $q^{o(n)}$. To see this, separate primes of degree at most $\lfloor(\log_q n)/2\rfloor$. They have $O_q(\sqrt n)$ possible types and at most $5n+1$ exponent choices each. The remaining primes have total multiplicity $O_q(n/\log n)$, giving at most $2^{O_q(n/\log n)}$ exponent choices.

For a fixed witness, two solutions $a,\widehat a$ satisfy $R^2\mid M(a-\widehat a)^2$. If they agree on the coefficients of degrees $k,\ldots,s_0-1$, then $a=\widehat a$. There are at most $q^{s_0-k}$ solutions, as $k\le s_0$. In particular this argument uses no inverse of Frobenius on a nonreduced residue ring. Each side costs at most

$$
 q^{-s_1}+q^{-k+o(n)}\le 2q^{-n/80000}
$$

of the entire $u$ box, for sufficiently large $n$. The last step uses a divisor bound of $q^{n/240000}$.

**The retained modulus.** Let $M_{\rm rep}$ denote the monic product of the factors of $M$ of multiplicity at least two, with full multiplicity. For nonexceptional $W$, take $R=\prod_\pi\pi^{\lfloor\nu_\pi(W)/2\rfloor}$. There exists a nonzero $Y$ of degree below $k$ with $R^2\mid MY^2$. At every prime appearing just once in $M$, evenness of $2\nu_\pi(R)$ forces $\nu_\pi(R)\le\nu_\pi(Y)$. Thus $R^2\mid M_{\rm rep}Y^2$, and

$$
 2\rho(W)\le6(k-1)+3\rho(M).
$$

Use the product $E$ of $W_{\rm rep} M_{\rm rep}$ over the two sides. It covers every repeated critical root and every critical root lying on the corresponding multiplier, with at least its full multiplicity in $W$. Its degree $r$ satisfies

$$
 2r\le12\lfloor n/60000\rfloor+5(\rho(B)+\rho(Q))\le 2n/2500.
$$

The product is convenient even when the two sides share factors.

## 4. One graph for all free square coordinates

Freeze $w\bmod E^2$ and the top $2g_0$ coefficients of $w$. Since the lowest $2r$ coefficients can adjust an arbitrary remainder, the two restrictions are independent. Any representative $w_0$ of degree below $H$ gives a slice

$$
 w=w_0+E^2x,\qquad \deg x<m=H-2g_0-2r .
$$

There are $q^{H-m}$ slices. The [phase and support calculation](PHASE_SUPPORT.md) applies directly to each such slice. It identifies the product of the two root-ordering signs, on its actual open set, with an Artin–Schreier phase whose numerators have degree at most three in the coefficients of $x$. It uses at most $N\le n+2$ affine denominator slots, counting the extra unit conditions. If $b_i$ is the dimension of the compactly supported cohomology in degree $2m-i$ of this sign sheaf, then

$$
 b_i\ne0\quad\Longrightarrow\quad
 i\ge\lceil m/2\rceil-1=\lceil L/4\rceil-g_0-r-1\ge89n/1000 .
$$

The [graph estimate](GRAPH_BOUND.md) bounds the same $b_i$ by

$$
 B(i,N)=[t^i]\frac{1}{1-t}\left(\frac{1-t^2}{1-2t}\right)^N .
$$

For the Lean predicate `SliceProfile`, take $b_i=0$ for $i>m$. For an empty open set take $N=0$ and every $b_i=0$. Both claims refer to the same $m$ free coordinates. The vanishing argument subdivides those coordinates only to locate the cohomological support.

## 5. Summation and exponent

Put $c=483/440$. The coefficients of $(1-t^2)/(1-2t)$ are $1,2,3,6,12,\ldots$. Their generating function has value $c$ at $t=1/22$. Starting with $B(i,0)=1$ and convolving once for each slot proves $B(i,N)\le22^ic^N$ by induction. The integer comparisons

$$
 22^{89}483^{1000}<63^{89}440^{1000},\qquad
 63^{600}<4096^{299}
$$

give $b_i\le2\cdot63^i$ for every supported $i$, using $c^2<2$. On the original open set the signs have finite monodromy. The [trace formula](https://stacks.math.columbia.edu/tag/03V2) and [Deligne's weight bound](https://www.numdam.org/item/PMIHES_1980__52__137_0/) give an absolute bound on the sum over a slice of

$$
 q^m\sum_{i=0}^m b_i q^{-i/2}\le 2(m+1)q^{m-89n/600000}.
$$

The two signs differ from the two Möbius functions by fixed degree signs on the squarefree locus. Elsewhere the summand is zero. Multiplying by the number of slices, the $q^s$ derivative choices and at most $q^{n-L}$ pairs of multipliers restores exactly the power $q^n$, since $H+s=L$.

All estimates together, before absorbing the polynomial factors, give a saving of at least $1/80000$ in the exponent. The fixed powers of $n$, the constant depending on the field and the proper prime powers are absorbed for all sufficiently large $n$, since $1/80000-1/100000=1/400000$. This proves the stated inequality.

## Verification

Run the following commands from the repository root. The first three check the finite arithmetic examples. The last checks the Lean reduction and the declarations listed in its axiom audit.

~~~text
python -I -B scripts/verify_part59_relative_sign.py
python -I -B scripts/verify_part60_marked_divisors.py
python -I -B scripts/verify_part61_graph_volume.py
cd lean
lake --wfail build SuperPolyChar2 AxiomsCheck
~~~
