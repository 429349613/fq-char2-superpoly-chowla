# Sharp multiplicative correlations in characteristic two

**Written proof · partial Lean verification · 13 December 2026.** Theorem 1 gives the sharp order for shifted Möbius and Liouville products. Theorem 2 allows more general multiplicative factors. The proof uses an existing uniform estimate for square slopes and additive characters. [Section 11](#11-verification-and-scope) identifies the formal statements and the parts established here by mathematical argument.

## 1. The extremal problem

Let $q$ be a power of two and write $\mathcal{A}=\mathbb{F}_q[T]$. All factors and divisors are monic unless otherwise indicated. Write $\mathcal{M}_n$ for the monic polynomials of degree $n$ and $\mathcal{P}_n$ for the irreducibles in $\mathcal{M}_n$. We use $\lvert R\rvert=q^{\deg R}$ for nonzero polynomials. Set $\lambda(F)=(-1)^{\Omega(F)}$, counting prime factors with multiplicity, and $\mu(F)=\lambda(F)\mathbf{1}_{F\ \text{squarefree}}$.

Fix $k\ge1$. Choose distinct $h_1,\ldots,h_k\ne0$ of degree below $n$, and an additive character $\psi$ of $\mathcal{A}$. A character specified only on the relevant coefficient space extends to the additive group of $\mathcal{A}$ by linearity over $\mathbb{F}_2$. For multiplicative functions on the monics put

$$
C_n(g)=q^{-n}\sum_{F\in\mathcal{M}_n}g(F)\psi(F)\prod_{i=1}^k f_i(F+h_i).
\tag{1}
$$

Multiplicativity only requires the product rule on coprime arguments. All functions $g,f_i$ have modulus at most one. Unless separately fixed, the data may depend on $n$. The additive characters take values in $\{1,-1\}$.

### Theorem 1 · Sharp estimate

Suppose each $f_i$ is $\mu$ or $\lambda$ and put $\mathcal{I}=\{i:f_i=\mu\}$. For each prime $R$ set

$$
b_R=\#\{-h_i\bmod R^2:i\in\mathcal{I}\}.
$$

If $b_R=\lvert R\rvert^2$ for some $R$, then $C_n(g)=0$ for every $g$. Otherwise, for $n\ge n_0(k)$,

$$
\frac{c_k}{n}\le
\max_{g\ \text{completely multiplicative},\ g=\pm1}|C_n(g)|
\le \sup_{g\ \mathrm{multiplicative},\ |g|\le1}|C_n(g)|\le\frac{C_k}{n}
\tag{2}
$$

with $c_k>0$. Both constants and the threshold are independent of $q$, the shifts, the choice of signs $\mu,\lambda$ and the character.

For $k=1$ there is no local obstruction. At $h_1=0$ the choice $g=f_1=\lambda$, $\psi=1$ gives average one. If $k=2$ and $h_1=h_2$, taking $f_1=f_2=\lambda$ and $g=\psi=1$ again gives one.

## 2. The scope of the upper bound

### Theorem 2 · Prescribing large primes

There is a constant $a_k>0$ with the following property. Suppose $1\le b\le a_k n\log\log(2n)/\log(2n)$ and

$$
f_i(R)=-1\qquad (\deg R>b,\ R\text{ prime},\ 1\le i\le k).
$$

Then $|C_n(g)|\ll_k 1/n$. Values at smaller primes and at prime powers of exponent at least two are unrestricted within the unit disc.

In particular one can take $b=\lfloor n^{1-\eta}\rfloor$ for any fixed $0<\eta<1$ once $n$ is large enough. Since both $\mu$ and $\lambda$ satisfy the hypothesis at $b=1$, Theorem 2 implies the upper bound in Theorem 1.

### Comparison

Klurman, Mangerel and Teräväinen in [Theorem 1.4](https://arxiv.org/pdf/2009.13497v4#page=4) treat a general nonpretentious factor in a logarithmically averaged two-point correlation. That average combines many degrees. Here we restrict the shifted factors and obtain a bound at an individual degree, even for moving shifts. Over the integers, Hughes in [Theorem 1](https://arxiv.org/html/2612.15815v1) prescribes values at large primes in a correlation of fixed affine forms. The degree cutoff above plays a similar role. The additive twists in Du's [work on characteristic-two correlations](https://hexagonmath.org/2612.01386v1) motivate the use of a square-slope estimate for Möbius products. Our extra factor $g$ may follow the shifted signs on an entire prime layer.

### Proof strategy

A factorization $F=PA$ separates the weight $g$ away from $P\mid A$. Discarding all small primes up to logarithmic degree before applying a bilinear estimate can cost a logarithm. Instead we mark a prime of largest degree at most a small fraction of $n$. Each degree imposes a sieve on $A$. We use its density in *both* factors of Cauchy–Schwarz. A positive square permits this in the second moment without destroying the additive character estimate.

The off-diagonal terms involve two primes $P,Q$. Dividing out squares preserves distinct rational intercepts. A coincidence between rows with different shifts forces $P/Q=h_i/h_j$ and thus costs only a bounded number of terms. For the lower bound the prime layer alone can fail. We instead use numbers $AP$ with a bounded cofactor and recover their contribution by averaging completely multiplicative signs.

### Two examples

Over $\mathbb{F}_2$ take the two Möbius shifts $1,T+1$. They cover the two units modulo $T^2$. Every prime $P$ of degree greater than one therefore gives zero, although the hypothesis of (2) holds. Small degrees also explain the threshold in the theorem. At $n=2$ the shifts $1,T$ have no local cover, yet for each of the four monic quadratics at least one translate is $T^2$ or $(T+1)^2$.

## 3. A positive square with controlled characters

We say that a function has character cost at most $V$ if it is a finite linear combination of additive characters with coefficient absolute sum at most $V$. The cost of a product is at most the product of the two bounds. Pullback under an affine additive map does not increase the cost. A residue class modulo a monic polynomial has cost at most one by the finite character orthogonality formula.

For a finite set of primes $\mathcal S$ and an integer $D\ge1$, let $\mathcal L$ contain all squarefree products of these primes of degree at most $D$, including $1$. For $\ell\in\mathcal L$ write $\phi(\ell)=\prod_{R\mid\ell}(\lvert R\rvert-1)$, where such products run over primes. Set

$$
G=\sum_{\ell\in\mathcal L}\frac1{\phi(\ell)},\qquad
W(A)=\left(\frac1G\sum_{\ell\in\mathcal L}
\frac1{\phi(\ell)}\prod_{R\mid\ell}(1-\lvert R\rvert\mathbf{1}_{R\mid A})\right)^2 .
$$

### Lemma 3

We have $W\ge0$ and $W(A)=1$ when $A$ avoids $\mathcal S$. The character cost is at most $q^{2D}$, and $W(A)\le\tau(A)^2$, where $\tau$ counts monic divisors. On $\mathcal{M}_m$, $m\ge2D$, the mean of $W$ is $1/G$. The same mean holds in a prescribed class modulo $V$ if $V$ avoids $\mathcal S$ and $2D+\deg V\le m$.

*Proof.* Each local factor is minus the sum of the nontrivial characters modulo $R$. Thus each product costs at most $\phi(\ell)\le q^D$, and the expression before squaring is a convex combination. For the pointwise bound, the absolute product is at most $\sum_{M\mid(\ell,A)}\phi(M)$. For each such $M$,

$$
\sum_{\ell\in\mathcal L,\ M\mid\ell}\frac1{\phi(\ell)}
\le \frac{G}{\phi(M)}.
$$

Hence the square root is bounded by $\tau(A)$. To compute the mean, a pair $\ell_1,\ell_2$ uses a modulus of degree at most $2D$. Its prime residues are independent and uniform by the Chinese remainder theorem, also after prescribing the class modulo $V$. Each local factor has mean zero and second moment $\lvert R\rvert-1$. Only equal pairs remain, giving $G/G^2$.

∎

We will use the elementary identity

$$
\sum_{\operatorname{rad} F=\ell}\lvert F\rvert^{-1}=\frac1{\phi(\ell)}
\tag{3}
$$

for squarefree $\ell$, obtained by summing one geometric series per prime. Also, for $I_q(j)=\#\mathcal{P}_j$, the factorization of $X^{q^j}-X$ into the distinct monic primes of degrees dividing $j$ gives

$$
\sum_{e\mid j}eI_q(e)=q^j
$$

as in [Lidl and Niederreiter, *Finite Fields*, Theorems 3.20 and 3.25](https://doi.org/10.1017/CBO9780511525926). In particular $jI_q(j)\le q^j$, and $I_q(j)\ge q^j/(2j)$ for all sufficiently large $j$ uniformly in $q$, by subtracting $\sum_{e\le j/2}q^e$.

## 4. Selecting a short prime factor

For $0\le d\le D$ use the sieve of Section 3 with $\mathcal S=\{R:d<\deg R\le D\}$. Let $H_d$ be the indicator of avoiding these primes and write $W_d,G_d$ for the corresponding weights and normalizer.

### Lemma 4

For $m\ge2D$, with $A$ uniform on $\mathcal{M}_m$,

$$
\mathbb{E} H_d(A)\le\mathbb{E} W_d(A)=G_d^{-1}
\le\frac{8d+2}{D+1}.
$$

*Proof.* Let $S$ be the sum of $\lvert F\rvert^{-1}$ over monics of degree at most $D$ with all prime factors of degree at most $d$. Their degree-weighted sum is at most

$$
S\sum_{\deg R\le d,\ R\ {\mathrm{prime}}}\frac{\deg R}{\lvert R\rvert-1}
\le 2dS,
$$

since a factor $R^e$ imposes a factor $\lvert R\rvert^{-e}$ in the weight. For $d>0$, at most half the mass lies above degree $4d$. Hence $S\le2(4d+1)$, also true at $d=0$. The complementary sum over polynomials with all prime factors of degree greater than $d$ and total degree at most $D$ is at most $G_d$ by (3). Splitting each monic into these two parts gives $D+1\le S G_d$.

∎

Write $r=2k$ and fix parameters

$$
\sigma=\frac1{8000(r+1)^2 8^{r+1}},\qquad
\delta=\frac{\sigma}{256(k+1)^2},\qquad
D=\lfloor\delta n\rfloor,\qquad B=8(k+1)D .
\tag{4}
$$

All subsequent estimates concern sufficiently large $n$ in terms of $k$. Put $\rho_d=(d+1)/D$ and $K(F)=\psi(F)\prod_i f_i(F+h_i)$.

By Lemma 4 the polynomials with no prime factor of degree at most $D$ contribute $O(1/D)$ to (1). For every remaining $F$ select the largest prime degree $d\le D$ occurring in it. Divide the weight equally among its *distinct* divisors $P\in\mathcal{P}_d$. Writing $F=PA$, let $v_d(A)$ count such divisors of $A$. If $P\nmid A$, the marked weight from $g$ is exactly $g(P)g(A)/(1+v_d(A))$.

For $P\mid A$ the cost of using this same formula is at most two per mark. The quotient $F/P^2$ still avoids the forbidden degrees. Applying Lemma 4 at degree $n-2d$ bounds the total normalized error by

$$
2\sum_{d=1}^D I_q(d)q^{-2d}\mathbb{E}_{\mathcal{M}_{n-2d}}H_d
\ll \sum_{d=1}^D \rho_d q^{-d}\ll D^{-1}.
$$

## 5. The second moment and its distinct rows

For $m=n-d$ we have obtained $C_n(g)=\sum_{d=1}^D S_d+O(1/D)$, where

$$
S_d=\mathbb{E}_{A\in\mathcal{M}_m}H_d(A)\frac{g(A)}{1+v_d(A)}
\left(q^{-d}\sum_{P\in\mathcal{P}_d}g(P)K(PA)\right).
$$

Apply Cauchy–Schwarz on the support of $H_d$. In the second factor replace $H_d$ by $W_d$ while the integrand is still nonnegative. This gives

$$
|S_d|^2\ll\rho_d q^{-2d}\sum_{P,Q\in\mathcal{P}_d}g(P)\overline{g(Q)}
\mathbb{E}_A W_d(A)K(PA)\overline{K(QA)} .
\tag{5}
$$

Call a pair exceptional if $P=Q$ or if $h_i/P=h_j/Q$ for some $i,j$. Apart from the diagonal there are at most $k(k-1)$ exceptional ordered pairs, even across all $d$. Indeed the reduced ratio $P/Q=h_i/h_j$ determines distinct monic primes $P,Q$ uniquely, and then $i\ne j$. Their contribution, including the diagonal, to the right side of (5) is

$$
\ll \rho_d^2 q^{-2d}\big(I_q(d)+k(k-1)\big)\ll_k \rho_d^2 q^{-d}.
\tag{6}
$$

Here the second density factor comes from the mean of $W_d$.

### The analytic input

We use the following uniform estimate from the characteristic-two Chowla development associated with [Du’s estimates](https://hexagonmath.org/2612.01386v1). Section 11 specifies the exact theorem used. For $s$ sufficiently large in terms of $r$, let $c_j$ be monic and suppose

$$
\deg c_j\le\frac{s}{1000(r+1)^2},\qquad
\deg z_j<s+2\deg c_j,\qquad
z_j/c_j^2\ \text{pairwise distinct}\quad(1\le j\le r).
$$

Then for any additive character $\chi$,

$$
\left|\mathbb{E}_{Y\in\mathcal{M}_s}\chi(Y)\prod_{j=1}^r\mu(c_j^2Y+z_j)\right|
\le q^{-\sigma s}.
\tag{7}
$$

We set $\deg0=-\infty$. The rational intercepts lie in $\mathbb{F}_q(T)$. The estimate is uniform in the field as well as the rows and the character.

For a nonexceptional pair, index $r$ rows by $j=(U,i)$ with $U=P,Q$ and $1\le i\le k$. Set $Y_j=UA+h_i$. On the $Q$ side complex conjugation acts on the weights, while $\mu,\lambda$ are real. We first treat the product of Liouville signs on all rows, then restore the general weights.

## 6. From square slopes to Liouville signs

### Lemma 5

For each nonexceptional pair and each additive character $\chi$,

$$
\left|\mathbb{E}_{A\in\mathcal{M}_m}\chi(A)\prod_{j=1}^r\lambda(Y_j)\right|
\ll_k q^{-B}.
$$

*Proof.* For $j=(U,i)$ choose $(c_j,z_j)=(U,Uh_i)$ if $U\nmid h_i$, and $(1,h_i/U)$ otherwise. Thus $L_j=c_j^2 A+z_j$ is either $UY_j$ or $Y_j/U$. In either case $\lambda(Y_j)=-\lambda(L_j)$ and $z_j/c_j^2=h_i/U$. Also $\deg z_j<m+2\deg c_j$. In the first case $U$ divides $L_j$ exactly once. In particular every $E$ with $E^2\mid L_j$ is coprime to $c_j$.

The identity

$$
\lambda(L)=\sum_{E^2\mid L}\mu(L/E^2)
$$

has exactly one nonzero term, since each prime exponent in $E$ must be half the corresponding exponent in $L$ rounded down. Truncating at $\deg E\le B$ leaves a function bounded by one. For $\deg E=t$, the divisibility condition prescribes at most one class of $A$ modulo $E^2$. If $2t>m$ there is at most one such monic $A$. The total mean error over the $r$ rows is therefore at most

$$
r\sum_{B<t\le m/2+d}q^t q^{-\min(2t,m)}
\ll_k q^{-B}+q^{-m/2+d}.
$$

For each surviving tuple let $M=\operatorname{lcm}_j E_j$. Compatible conditions give one class $A=a+M^2 Z$ with $\deg a<2\deg M$ and $Z\in\mathcal{M}_s$, $s=m-2\deg M$. This remains true when the $E_j$ share prime factors. If $M=1$, take $a=0$. The quotients have the form $\widetilde c_j^2Z+\widetilde z_j$, with

$$
\widetilde c_j=c_j M/E_j,\qquad
\widetilde z_j=(c_j^2a+z_j)/E_j^2,\qquad
\frac{\widetilde z_j}{\widetilde c_j^2}
=\frac{a+h_i/U}{M^2}.
$$

Thus the intercepts stay distinct under a common injective affine map. Also $\deg\widetilde z_j<s+2\deg\widetilde c_j$ by the bounds on $a,z_j$. The character pulls back to a character times a constant of modulus one.

By (4), $s\ge n-D-2rB\ge n/2$ and $\deg\widetilde c_j\le D+rB\le s/(1000(r+1)^2)$. Indeed $D+rB\le17(k+1)^2D\le17\sigma n/256$. We can now apply (7) to each of at most $(2q^B)^r$ short tuples, bounding the class density $q^{-2\deg M}$ by one. Their total contribution is $O_k(q^{rB-\sigma n/2})$, which is $O_k(q^{-B})$ since $(r+1)B\le\sigma n/2$. This also absorbs the second tail bound above.

∎

## 7. Changing the values at small primes

For each shifted function put $u_i=\lambda f_i$ and $w_i=\mu*u_i$ with Dirichlet convolution on the monics. Thus $u_i(Y)=\sum_{E\mid Y}w_i(E)$. We can assume $f_i(1)=1$, since an identically zero factor settles the upper bound. We have

$$
w_i(R)=0\quad(\deg R>b),\qquad
|w_i(R^a)|\le2\quad(a\ge1).
$$

Write $U_i(Y)=\sum_{E\mid Y,\ \deg E\le D}w_i(E)$. If $U_i(Y)\ne u_i(Y)$ call $Y$ bad for row $i$. On substituting $Y=UA+h_i$, this truncated weight has character cost at most

$$
\sum_{j=0}^{D}q^j 2^j\le 2q^{2D}.
\tag{8}
$$

Indeed each divisibility indicator has cost at most one and $|w_i(E)|\le2^{\deg E}$. Also $|U_i(Y)|\le \tau(Y)^2$ by summing $2^{\omega(E)}$ over divisors, with $\omega$ counting distinct prime factors.

### Lemma 6

Set $\theta=\min\{b(\log 2)/4,\log\log(2n)\}$. For uniform $Y\in\mathcal{M}_n$ and $n\ge2$, the probability of being bad for row $i$ is

$$
\ll bn\exp(-D\theta/b)
$$

with an absolute constant.

*Proof.* Some divisor $E$ of degree greater than $D$ must have $w_i(E)\ne0$. Use $x=\exp(\theta/b)$ and bound the probability by

$$
x^{-D}\prod_R\left(1+
\sum_{\substack{a\ge1\\ w_i(R^a)\ne0}}
(x/q)^{a\deg R}\right).
$$

This follows by including the factor $x^{\deg E-D}\ge1$ and counting multiples of $E$. In the logarithm of the product the contribution of $a=1$ is, by convexity, at most

$$
\sum_{j\le b}\frac{\exp(\theta j/b)}{j}
\le \sum_{j\le b}\frac1j+\exp(\theta)-1
\le\log b+\log(2n).
$$

Higher powers contribute at most

$$
\frac{1}{1-2^{-3/4}}\sum_{j\ge1}\frac{2^{-j/2}}{j},
$$

using $I_q(j)\le q^j/j$ and $x^2/q\le2^{-1/2}$. This proves the claim.

∎

For later use, if $t$ is a positive integer, then

$$
\mathbb{E}_{\mathcal{M}_n}\tau(Y)^t\le {n+2^t-1\choose 2^t-1}.
\tag{9}
$$

Indeed $\tau^t\le\tau_{2^t}$, where $\tau_j$ counts ordered factorizations into $j$ monics. At prime exponent $a$, encode a tuple of $t$ divisors by the subsets of indices whose exponents reach each level $1,\ldots,a$. The multiplicities of the $2^t$ subsets determine the tuple. Averaging $\tau_j$ counts weak compositions of $n$ into $j$ parts.

## 8. Completion of the upper bound

*Proof of Theorem 2.* Work in the nonexceptional part of (5). Write
$f_i(Y)=\lambda(Y)u_i(Y)$, and use the conjugate identity on the $Q$ side. First we bound the error of replacing every $u_i$ by $U_i$. We do this before expanding into characters.

Use the positive measure

$$
\int X\,\mathrm{d}\omega_d
=q^{-2d}\sum_{P,Q\in\mathcal{P}_d}\mathbb{E}_{A\in\mathcal{M}_m} X(P,Q,A)
$$

of total mass at most one. For any nonnegative function $V$ on $\mathcal{M}_n$, each row satisfies

$$
\begin{aligned}
\int V(Y_j)\,\mathrm{d}\omega_d
&\le q^{-d}\sum_{U\in\mathcal{P}_d}\mathbb{E}_A V(UA+h_i)\\
&=\mathbb{E}_{F\in\mathcal{M}_n}v_d(F)V(F+h_i)
\le n\mathbb{E}_{Y\in\mathcal{M}_n}V(Y).
\end{aligned}\tag{10}
$$

The equality counts each distinct mark once. Translation by $h_i$ permutes $\mathcal{M}_n$. No uniformity in a single prime progression is needed here.

By Lemma 6, the union of all bad row events has measure $\ll_k bn^2\exp(-D\theta/b)$. Off that union the replacement is exact. Everywhere, the absolute difference of the weighted products is at most

$$
2\tau(A)^2\prod_{j=1}^r\tau(Y_j)^2,
$$

by Lemma 3 and the divisor bound on $U_i$. Its $L^2(\omega_d)$ norm is $O_k(n^{J_k})$ with $J_k=2^{4(r+1)-1}$. Indeed apply Hölder to its square with $r+1$ equal exponents, then use (9) with $t=4(r+1)$ and (10). Since $b\le n$, Cauchy–Schwarz bounds the replacement error inside the normalized pair sum by

$$
\ll_k n^{J_k+2}\exp(-D\theta/(2b))\ll_k n^{-6}.
$$

Indeed take $a_k=\delta/(4(J_k+10))$ and use $D\ge\delta n/2$. If $\theta=\log\log(2n)$, then $D\theta/(2b)\ge(J_k+10)\log(2n)$. In the other case the exponent is proportional to $n$.

For each remaining pair the weight outside the Liouville product has character cost at most $q^{2D}(2q^{2D})^r$ by (8) and Lemma 3. This includes $W_d$ and the two twists, whose product is a single character. Lemma 5 therefore bounds the normalized nonexceptional contribution after truncation by

$$
\ll_k q^{(2+2r)D-B}\ll_k q^{-2D}.
$$

Combining this with (6) gives

$$
|S_d|\ll_k\rho_d q^{-d/2}+q^{-D}+n^{-3}.
$$

The sum over $1\le d\le D$ is $O_k(1/D)$ since $q\ge2$. Adding the two errors from Section 4 proves the upper bound.

∎

## 9. Finding many surviving translates

We now take $f_i\in\{\mu,\lambda\}$. Call $F$ good when every $F+h_i$ with $i\in\mathcal{I}$ is squarefree. If some $b_R=\lvert R\rvert^2$, there are no good polynomials. Suppose henceforth that $b_R<\lvert R\rvert^2$ for all $R$.

### Lemma 7

For $m$ sufficiently large, $d=\deg R\le m/4$, $e=1,2$, and any residue class $a$,

$$
\mathbb{P}_{P\in\mathcal{P}_m}(P\equiv a\bmod R^e)\le16\lvert R\rvert^{-e}.
$$

*Proof.* Set $D_0=\lfloor(m-ed)/2\rfloor$. Use Lemma 3 with $D_0$ in place of $D$ and all primes of degree at most $D_0$ except $R$. By (3), $G$ is at least the reciprocal weight of all monics of degree at most $D_0$ coprime to $R$. Hence $G\ge (D_0+1)(1-\lvert R\rvert^{-1})\ge m/8$. Every degree-$m$ prime has weight one, so the count is at most $q^{m-ed}/G$. Divide by $I_q(m)\ge q^m/(2m)$.

∎

We need a squarefree cofactor to extract a coefficient using only signs. If the only allowed class modulo $R^2$ is zero, every good $F$ must contain $R^2$. First set aside these forced squares.

For the following construction fix

$$
K_0=k+1,\qquad
\beta=(2K_0)^{-2\sqrt{2K_0}}2^{-2K_0},\qquad
X=512K_0/\beta,\qquad J=\lfloor\log_q X\rfloor .
$$

Put $Q_0=\prod_{\deg R\le J}R^2$, $L=\deg Q_0$, and let $H$ be the product of the primes for which zero is the only allowed class. They all occur in $Q_0$ since $\lvert R\rvert^2-1\le k$ for such primes. Then

$$
L\le 2\sum_{j=1}^J q^j\le4X,\qquad 2\deg H\le L.
$$

Take $m=n-L-2\deg H$. We may assume $m>n/2$, $m>4J$ and $m>L$. All three conditions hold uniformly for sufficiently large $n$ in terms of $k$.

### Proposition 8

Some squarefree $A_0\in\mathcal{M}_L$ has the property that $H^2A_0P$ is good for at least $(\beta/2) I_q(m)$ primes $P\in\mathcal{P}_m$.

*Proof.* Choose $A\in\mathcal{M}_L$ and $P\in\mathcal{P}_m$ independently and uniformly. For fixed $P$, $A$ is uniform modulo $Q_0$ since $A-Q_0$ runs through the polynomials of degree below $L$. If $L=0$, the sole choice is $A=1$.

For $R\mid H$ the good condition at $R$ is automatic, and we exclude only $R^2\mid A$. For the other primes of degree at most $J$, $H^2P$ is a unit modulo $R^2$. Excluding $R^2\mid A$ and the forbidden classes of $H^2AP$ leaves at least one class, by the definition of $H$. In each case at most $K_0$ classes are lost.

The Chinese remainder theorem now gives a simultaneous survival probability at least $\beta$. Indeed there are at most $2\sqrt{2K_0}$ primes with $\lvert R\rvert^2\le2K_0$, by summing $q^j$ over $q^j\le\sqrt{2K_0}$. Each contributes at least $(2K_0)^{-1}$. For the rest use $\log(1-x)\ge-2x$ on $[0,1/2]$ and

$$
\sum_R\lvert R\rvert^{-2}\le\sum_{j\ge1}\frac{q^{-j}}{j}\le\log 2.
$$

Now let $J<d=\deg R\le m/4$. The event $R^2\mid A$ costs at most $\lvert R\rvert^{-2}$. For each $i\in\mathcal{I}$ consider

$$
R^2\mid H^2 A P+h_i.
$$

When $R\nmid A$ this prescribes one class for $P$ modulo $R^2$. By Lemma 7 the probability is at most $16\lvert R\rvert^{-2}$. When $R$ divides $A$ exactly once, this is either impossible or prescribes one class modulo $R$. The probability of $R\mid A$ is at most $\lvert R\rvert^{-1}$, so this case costs at most another $16\lvert R\rvert^{-2}$. We have already excluded $R^2\mid A$.

For $d>m/4$ the map $(A,P)\mapsto H^2AP$ is injective because $m>L$. If $2d\le n$, at most $q^{n-2d}$ monics of degree $n$ lie in a given class modulo $R^2$. When $2d>n$, divisibility of the nonzero degree-$n$ translate is impossible. To avoid a factor depending on $H$, count first among $AP$ of degree $m+L$. Since $H$ is a unit modulo $R^2$, at most $q^{\max(m+L-2d,0)}$ such products lie in the prescribed class.

Dividing by $q^L I_q(m)$ and summing over $m/4<d\le(m+L)/2$ gives at most $8k\sum_{d>m/4}q^{-d}$, using $I_q(d)\le q^d/d$. For $(m+L)/2<d\le n/2$, the bound of one product per class gives at most

$$
2km\,q^{-m-L}\sum_{d\le n/2} q^d
\le 4km\,q^{-n/2+2\deg H}=o_k(1).
$$

The bound $\mathbb{P}(R^2\mid A)\le\lvert R\rvert^{-2}$ continues to hold.

By the union bound, all losses for $d>J$ total at most

$$
(1+40k)\sum_{d>J}q^{-d}+o_k(1)
\le 2(1+40k)/X+o_k(1)<\beta/2.
$$

Here $q^{J+1}>X$. Thus the joint success probability is at least $\beta/2$. Averaging over $A$ proves the proposition.

∎

## 10. Extracting a coefficient with real signs

*Proof of the lower bound in Theorem 1.* Write $K(F)=\psi(F)\prod_i f_i(F+h_i)$ as before. Its values are $0,1,-1$, and $K(F)$ is nonzero exactly when $F$ is good. Take $H,A_0,m$ from Proposition 8. For each $P\in\mathcal{P}_m$ put

$$
s_P=K(H^2 A_0 P)\ \text{if this is nonzero},\qquad s_P=1\ \text{otherwise}.
$$

Choose one random sign $\epsilon$ and independent signs for all primes of degrees at most $n$ other than $m$, all uniform. Set $g(P)=\epsilon s_P$ at degree $m$ and extend by complete multiplicativity. Values on primes of degree above $n$ can be arbitrary signs.

Consider $\mathbb{E}[\epsilon g(A_0)C_n(g)]$. A contributing polynomial must be good, hence divisible by $H^2$. It must contain a prime of degree $m$ to survive the average over $\epsilon$, and it contains exactly one such prime $P$ since $2m>n$. Write $F=H^2 A' P$ with $\deg A'=L$. Averages over the other signs force

$$
v_R(A')\equiv v_R(A_0)\pmod 2\qquad(R\text{ prime}).
$$

Here $v_R$ is the exponent of $R$. Squarefreeness gives $A_0\mid A'$, and equality of degrees gives $A'=A_0$. Hence

$$
\max_g |C_n(g)|\ \ge\
\mathbb{E}[\epsilon g(A_0)C_n(g)]
\ge \frac{\beta I_q(m)}{2q^n}
\ge \frac{\beta}{4n}q^{-L-2\deg H}.
$$

When $J=0$ the last power of $q$ is one. Otherwise $q\le X$ and $L+2\deg H\le8X$, so one may use $c_k=\beta X^{-8X}/4$. This finishes the proof.

∎

### Corollary 9

Fix $q,k$. For any sequence of admissible data in Theorem 1, with no local cover at any sufficiently large degree, a single completely multiplicative sign function $g$ has $n|C_n(g)|\ge c_k$ on a set of degrees of positive upper density.

*Proof.* Keep $J,L$ fixed. In the preceding average, first retain only the part containing a degree-$m$ prime, and set $\epsilon=1$. Every surviving term in this part has the form $H^2A'P$. Thus for each $n$ some assignment of signs at degrees at most $L$ makes this part have modulus at least $c_k/n$. Restrict to one progression of common difference $2L+1$. Since $q$ and $L$ are fixed, there are only finitely many assignments on the small primes. Their success sets cover the progression from some point on. At least one has positive upper density.

Freeze that assignment. At each selected degree, $m\ge n-2L$ exceeds the preceding selected degree. Assign all remaining undetermined signs through degree $n$ except those at degree $m$. The two choices of $\epsilon$ give $x+y$ and $x-y$ with $|y|\ge c_k/n$, so one choice suffices. Later choices leave earlier sums unchanged.

∎

## 11. Verification and scope

The input (7) is [ExtensionThreshold.uniform_dilated_walsh](../../lean/SuperPolyChar2/ExtensionThreshold.lean#L165-L171). This module is reproduced from [revision 21f9b7e](https://github.com/429349613/fq-char2-superpoly-chowla/blob/21f9b7e827229ff938414662d97f7f09ed7caec0/lean/SuperPolyChar2/ExtensionThreshold.lean#L165-L171). In its statement the degree threshold precedes the quantifier over fields. The average is over all monic polynomials with the counting measure divided by their number. The [noncollision condition](../../lean/SuperPolyChar2/Part37fSemiprimeConductors.lean#L150) tests whether $c_j^2z_i+c_i^2z_j$ is nonzero. This is precisely the distinctness of the rational intercepts in characteristic two. The degree cutoff and the exponent in (7) use [unitWidth](../../lean/SuperPolyChar2/Part41iLinearSchedule.lean#L7) and half of [rate](../../lean/SuperPolyChar2/Part41n6DilatedSchedule.lean#L18).

The companion Lean module gives a direct estimate for the Möbius case. For $t$ rows $P_j A+h_j$ with monic prime slopes, distinct rational intercepts $h_j/P_j$, $\deg P_j\le m/(1000(t+1)^2)$ and $\deg h_j<m+\deg P_j$, [prime_rows_walsh](../../lean/SuperPolyChar2/ElliottRowTransfer.lean#L157) gives a factor $2^t$ times the corresponding exponential bound in (7). This allows $P_j\mid h_j$. In particular, for distinct monic primes of equal degree at most $m/9000$ and a common nonzero shift $h$ of degree below $m+\deg P$, [pair_walsh](../../lean/SuperPolyChar2/ElliottRowTransfer.lean#L180) gives

$$
\left|\mathbb{E}_{A\in\mathcal{M}_m}
  \chi(A)\mu(PA+h)\mu(QA+h)\right|
\le 4q^{-m/36864000}
$$

for all sufficiently large $m$, uniformly over the fields and the allowed data. The two Lean declarations address the Möbius rows. The proof above uses (7) directly for the more general estimates. The sieve, Liouville truncation, perturbation estimates, lower bound and extraction of a single sign function are written arguments. Theorems 1 and 2 and Corollary 9 have no end-to-end Lean verification.

The extremal lower bound does not imply a lower bound for a prescribed weight such as $g=1$. Theorem 2 restricts the values of the shifted factors on large primes. A general nonpretentious shifted factor and the question of simultaneous primality lie outside this result.

### Reproduction

The build includes the two modules via [SuperPolyChar2](../../lean/SuperPolyChar2.lean). [AxiomsCheck](../../lean/SuperPolyChar2/AxiomsCheck.lean) prints the statements and axiom dependencies. Use the toolchain and manifest in this branch. From the repository root, with Lean 4.36.0 and Python 3.14 available, run

~~~sh
(cd lean && lake --wfail build SuperPolyChar2 AxiomsCheck)
python -I -B scripts/verify_extension_threshold.py
python -I -B scripts/elliott/verify_sieve.py
python -I -B scripts/elliott/verify_mixed.py
python -I -B scripts/elliott/verify_perturbation.py
python -I -B scripts/elliott/verify_lower.py
~~~

The [sieve checks](../../scripts/elliott/verify_sieve.py) cover square weights, character expansions and phase extraction. The [mixed checks](../../scripts/elliott/verify_mixed.py) use actual polynomials over the fields of orders two and four, including collisions and repeated factors. The [perturbation checks](../../scripts/elliott/verify_perturbation.py) cover convolution, moments, a fixed-parameter Rankin example and the two cutoff budgets. The variable choice of $\theta$ in Lemma 6 is justified by its proof. The [sign checks](../../scripts/elliott/verify_lower.py) include forced squares and a sign choice shared by two degrees. These tests check finite examples and identities. They do not test asymptotic cancellation.

### Attribution

Changlong Du, Independent Researcher, [ORCID](https://orcid.org/0000-0002-2506-2270). This branch uses the characteristic-two correlation library and the sources linked above. AI assistants contributed to the derivation, code, mathematical review and exposition. Cite this research result by its Git revision. The repository’s software DOI refers to archived releases.
