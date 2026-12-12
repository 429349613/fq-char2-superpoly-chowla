# A Betti bound for Artin–Schreier sheaves on rational graphs

## Statement

Let $k$ be an algebraically closed field of characteristic two and let $\ell$ be an odd prime. Fix integers $m,N\ge 0$. On $\mathbf A^m_k$ take affine linear forms $L_1,\ldots,L_N$ and polynomials $P_0,\ldots,P_N$ with $\deg P_0\le 2$ and $\deg P_j\le 3$ for $j\ge 1$. Put

$$
U=D\left(\prod_{j=1}^N L_j\right),\qquad
g=P_0+\sum_{j=1}^N\frac{P_j}{L_j}.
$$

Here $D(a)$ denotes the open set where $a$ is nonzero. Let $\mathcal L_g$ be the $(-1)$-eigensheaf in the finite pushforward of $\mathbf Q_\ell$ under the cover $y^2-y=g$ of $U$, for the involution $y\mapsto 1-y$. This is the Artin–Schreier sheaf for the nontrivial character of $\mathbf F_2$. Multiplying $g$ by a scalar accommodates additive characters obtained by taking a scaled absolute trace.

**Theorem.** For $0\le i\le m$,

$$
\dim H_c^{2m-i}(U,\mathcal L_g)\le B(i,N),\qquad
B(i,N)=[x^i]\frac{1}{1-x}\left(\frac{1-x^2}{1-2x}\right)^N.
$$

The groups outside degrees $m$ through $2m$ vanish. The comparison uses a general complex double cover in $i$ variables. Its anti-invariant middle dimension is exactly $B(i,N)$.

The parameter $N$ counts the entries in the displayed presentation of $g$ and $U$. The following conventions apply.

- The forms can be parallel, proportional or concurrent. A zero numerator still permits a prescribed deletion. Proportional denominators may be combined by rescaling and adding their numerators, retaining the common deletion even if the sum vanishes.
- A nonzero constant denominator may carry a cubic term. Retain that entry, or combine all constant denominators into one entry with denominator $1$. A polynomial of degree at most two can go into $P_0$. For example, the cubic $w^3/1$ on the line has $\dim H_c^1=2$, exceeding $B(1,0)=1$. Indeed, the projective closure of $y^2-y=w^3$ is a smooth plane cubic with one point at infinity, so its affine part has two-dimensional $H_c^1$. The invariant part is the $H_c^1$ of the affine line, hence zero.
- An identically zero denominator gives the empty open set. For $N=0$ the empty product is $1$ and the empty sum is zero. A geometrically split cover still has a rank-one anti-invariant summand.

The proof first cuts down the parameter space until the desired group is a quotient of a middle group. An equivariant specialization then bounds that middle group by one in characteristic zero. This order matters. For example, in the family $y^2-y=2w$ over a mixed-characteristic discrete valuation ring with residue characteristic two, the special fiber is two exchanged lines and the geometric generic fiber is one line. The anti-invariant $H_c^2$ has dimension one on the special fiber and zero on the generic fiber.

## 1. Cutting down to the middle degree

Assume $U$ is nonempty. Its cover is smooth affine of dimension $m$, since the derivative in $y$ is a unit in characteristic two. Artin affine vanishing and duality on the cover give vanishing below $m$, and the dimension bound gives vanishing above $2m$. These statements pass to the anti-invariant summand.

We use [Wan and Zhang, Lemma 2.3.3](https://zhangdingxin.gitlab.io/math/pdf/betti.pdf#page=14), with the proof in [their Gysin lemma, Lemmas 3.2 and 3.8](https://zhangdingxin.gitlab.io/math/pdf/improved-ew.pdf#page=13). For a quasi-finite map $X\to\mathbf P^a$ and a constructible complex $K$ satisfying $\dim\operatorname{Supp}\mathcal H^u(K)\le -u$, let $H$ be the inverse image of a general hyperplane. The map

$$
H_c^{v-2}(H,K|_H)(-1)\longrightarrow H_c^v(X,K)
$$

is surjective for $v=1$ and an isomorphism for $v\ge2$.

Fix $i$. Write $U_d$ for the intersection of $U$ with the current affine $d$-plane, starting with $d=m$. For $d>i$ use the immersion $U_d\to\mathbf P^d$, the complex $\mathcal L_g|_{U_d}[d]$, and $v=d-i$. The support condition follows from the single sheaf in degree $-d$. This gives

$$
H_c^{2(d-1)-i}(U_{d-1},\mathcal L_g)(-1)
\twoheadrightarrow H_c^{2d-i}(U_d,\mathcal L_g).
$$

Choose the hyperplanes successively. At the end, the dimension in the theorem is bounded by $\dim H_c^i(U_i,\mathcal L_g)$. The restrictions of the original data keep their degree bounds and all $N$ entries, including any forms that become constant. For $i=m$ no cut is needed. For $i=0$ the comparison is with the stalk at a general point.

## 2. Equivariant specialization on the affine open set

Let $S=\operatorname{Spec} W(k)$ for the ring of Witt vectors. This is an excellent regular strictly henselian trait. Write $s$ for the closed point and its inclusion, $j:\eta\hookrightarrow S$ for the generic point, and $\bar\eta$ for a geometric generic point.

Lift the coefficients on the $i$-plane independently to $W(k)$, including all zero coefficients within the allowed degrees and all repeated entries. They can be chosen algebraically independent over $\mathbf Q$. Each residue class is uncountable, while the algebraic closure of a field finitely generated over $\mathbf Q$ is countable. Invariance under extension of algebraically closed fields and the étale comparison theorem allow us to compute the geometric generic groups over $\mathbf C$ by embedding the finitely generated field of lifted coefficients in $\mathbf C$. The coefficients then represent the geometric generic data for the degree bounds.

On the principal open set $W=D(\prod_j\widetilde L_j)\subset\mathbf A^{i+1}_S$ with coordinates $(w,y)$, let $\pi:V\to S$ be the structure map of the hypersurface

$$
y^2-y=\widetilde P_0+\sum_{j=1}^N\frac{\widetilde P_j}{\widetilde L_j}.
$$

The cover is finite free of degree two over the open set in the $w$ variables. The involution $\iota(y)=1-y$ is defined over $S$. It acts as translation by one on the special fiber. We prove an injection on middle cohomology compatible with this involution, including possible contributions at infinity.

First work with $\Lambda=\mathbf F_\ell$. Both $W$ and $W\setminus V$ are principal opens in $\mathbf A^{i+1}_S$. For either of these opens $W'$ let $p:W'\to S$ be the structure map. There is a costalk identity

$$
H^a(s^!Rp_!\Lambda)
\simeq H^{2i+4-a}(W',\Lambda(i+2))^\vee.
$$

Indeed, normalize the dualizing complex on $S$ as $\Lambda(1)[2]$. Its exceptional pullback at the closed point is $\Lambda$ by purity. See [Gabber's duality theorem in Illusie, Laszlo and Orgogozo, XVII, Theorem 0.9](https://arxiv.org/pdf/1207.3648#page=263) and [XVII, Proposition 2.4.1.1](https://arxiv.org/pdf/1207.3648#page=271). By [smooth duality, SGA 4, XVIII, §3](https://grothendiecksga.com/read/sga4/en/XVIII-3.html), the dualizing complex on $W'$ is $\Lambda(i+2)[2i+4]$. Biduality, $D_S Rp_!=Rp_*D_{W'}$ and $s^!D_S=D_s s^*$ reduce the formula to the stalk of an ordinary pushforward at $s$. This stalk computes the cohomology over all of $W'$ because $S$ is strictly local.

The map $p$ is affine. The dimension function with values $0,1$ on $s,\eta$ induces a function bounded by $i+2$ on $W'$. Thus [Gabber's affine Lefschetz theorem, XV, Theorem 1.1.2 and Corollary 1.2.2](https://arxiv.org/pdf/1207.3648#page=225) gives vanishing of the costalk group for $a<i+2$. Localization for $W\setminus V$ and $V$ in $W$ now gives

$$
H^a(s^!R\pi_!\Lambda)=0\qquad(a<i+1).
$$

On the geometric generic fiber, affine vanishing and duality give $H_c^b(W'_{\bar\eta},\Lambda)=0$ for $b<i+1$. The same localization gives $H_c^b(V_{\bar\eta},\Lambda)=0$ for $b<i$.

Both vanishing statements extend to $\Lambda_h=\mathbf Z/\ell^h\mathbf Z$ by the coefficient short exact sequences. Set $K_h=R\pi_!\Lambda_h$. Apply $H^i$ to the localization triangle on the trait

$$
s^!K_h\longrightarrow s^*K_h\longrightarrow s^*Rj_*j^*K_h\longrightarrow s^!K_h[1].
$$

The left group vanishes. The middle group is given by base change for compact supports. In the Galois cohomology spectral sequence for the third term, $H^a(I,H_c^b(V_{\bar\eta},\Lambda_h))$ has $a\ge0$ and $b\ge i$, where $I=\operatorname{Gal}(\bar\eta/\eta)$. Only $(0,i)$ contributes in total degree $i$, and no higher differential enters or leaves it. We obtain natural injections

$$
H_c^i(V_s,\Lambda_h)\hookrightarrow
H_c^i(V_{\bar\eta},\Lambda_h)^I\hookrightarrow
H_c^i(V_{\bar\eta},\Lambda_h).
$$

These maps commute with $\iota$ and reduction of coefficients. Inverse limits preserve the injections, and the finite cohomology groups on the geometric fibers satisfy the Mittag–Leffler condition. Tensor with $\mathbf Q_\ell$ and apply $(1-\iota)/2$. Since the cover on the special fiber is finite, this proves

$$
\dim H_c^i(U_i,\mathcal L_g)\le\dim H_c^i(V_{\bar\eta},\mathbf Q_\ell)^-.
$$

Here and below the superscript $-$ denotes the anti-invariant part. The argument compares geometric dimensions only.

## 3. Concentration of the complex anti-invariant part

Over $\mathbf C$ write $U^*$ and $g^*$ for the general lifted data in $i$ variables. The invertible change $z=2y-1$ gives $z^2=1+4g^*$ and $\iota(z)=-z$. We make this change only in characteristic zero.

Fix the general denominators $L_j^*$. On $Y=U^*\times\mathbf A^1_t$ let $\mathcal F$ be the anti-invariant direct summand of the pushforward under the finite map

$$
U^*\times\mathbf A^1_z\longrightarrow Y,\qquad (w,z)\longmapsto(w,z^2).
$$

Then $H_c^a(Y,\mathcal F)=0$ for every $a$. By Künneth this follows from the trivial action of $z\mapsto-z$ on the only nonzero compactly supported group of the affine line, its degree-two group.

Map $Y$ into projective space with coordinates

$$
\left[(w^\alpha)_{|\alpha|\le2},\quad
 (w^\beta/L_j^*)_{|\beta|\le3,\ 1\le j\le N},\quad t\right].
$$

The first group includes $1$. The functions $w_a,t,1/L_j^*$ generate the coordinate ring, so this map is a closed immersion in the indicated affine chart and is quasi-finite. Linear dependencies among the coordinates cause no problem. On the open set of hyperplanes where the coefficient of $t$ is nonzero we can normalize the equation to

$$
t=A_0+\sum_{j=1}^N A_j/L_j^*,\qquad \deg A_0\le2,\quad\deg A_j\le3.
$$

The choice $A_0=1+4P_0^*$ and $A_j=4P_j^*$ gives a general hyperplane. For the fixed general denominators this is an invertible affine change in the remaining independent coefficients. Thus the Gysin lemma applies at the geometric generic point of these coefficients. The equation $t=z^2$ has already been incorporated in $\mathcal F$.

Write $H$ for this section of $Y$. Finite base change identifies $H_c^a(H,\mathcal F|_H)$ with $H_c^a(V_{\bar\eta},\mathbf Q_\ell)^-$. For $a>i$, apply the Gysin lemma to $\mathcal F[i+1]$ with $v=a+2-(i+1)\ge2$. It gives

$$
H_c^a(H,\mathcal F|_H)(-1)\simeq H_c^{a+2}(Y,\mathcal F)=0.
$$

The groups below $i$ already vanished in Section 2. Hence the anti-invariant dimension in degree $i$ is its Euler characteristic times $(-1)^i$. The stalk on the branch locus is zero because the fiber consists of a single geometric point. Away from the branch locus the stalk has rank one. A finite triangulation adapted to the complex strata computes the compactly supported Euler characteristic by stalk ranks. Consequently,

$$
\dim H_c^i(V_{\bar\eta},\mathbf Q_\ell)^-
=(-1)^i\chi_c\{w\in U^*:1+4g^*(w)\ne0\}.
$$

The use of stalk ranks here is confined to the complex variety. In what follows we write $L_j,P_j$ for the general complex denominators and the transformed numerators $A_j$, respectively.

## 4. The Euler characteristic on each coordinate torus

Stratify the $i$ original coordinates by their nonzero index set. Fix such a set of size $r$, and restrict all polynomials by putting the other coordinates equal to zero. In the torus $(\mathbf C^\times)^{r+N}$ introduce coordinates $y_1,\ldots,y_N$ and write

$$
F_j=y_jL_j(w)-1,\qquad G=P_0(w)+\sum_{j=1}^N y_jP_j(w).
$$

The graph $Z=\{F_1=\cdots=F_N=0\}$ projects isomorphically onto this stratum of $U^*$. The required open part is $Z\setminus\{G=0\}$. Every $y_j$ is forced to be nonzero. Let $\Delta_r$ be the standard simplex in the $w$ directions, with $\Delta_0=\{0\}$, and let $e_j$ be the $j$th coordinate vector in the $y$ directions. The Newton polytopes are

$$
A_j=\operatorname{conv}(0,\Delta_r+e_j),\qquad
C=\operatorname{conv}\left(2\Delta_r,\ (3\Delta_r+e_j)_{1\le j\le N}\right).
$$

**Nondegeneracy.** Restriction to any coordinate subspace is surjective on the coefficient spaces of the prescribed degrees. First allow independent coefficients on all the indicated supports, including the constants of the $F_j$. For a fixed common weight and any subsystem, consider its initial forms on the torus. Each equation contains a monomial that is a unit there and has its own free coefficient. Solving for one such coefficient per equation exhibits the incidence variety over the torus as a vector bundle, smooth of the expected codimension. If its projection to the coefficient space is nondominant, the general fiber is empty. Otherwise generic smoothness in characteristic zero gives smooth fibers of the expected dimension over a dense open set. This is precisely the full-rank condition on the differentials of these face equations at common zeros.

There are only finitely many face tuples, subsystems and coordinate strata. For each graph equation with nonzero constant, multiplication by a nonzero scalar normalizes that constant to $-1$ without changing the condition or the coefficients of $G$. The unnormalized parameter space with those constants nonzero is the product of the normalized one and a scaling torus. Projection from that product is open. The conditions therefore hold simultaneously for general normalized data, together with the hyperplane condition in Section 3.

**Mixed intersection numbers.** Put $D=r+N$. Give the lattice fundamental parallelepiped volume one. Write $\mathcal V$ for $D!$ times the ordinary mixed volume, so $\mathcal V(P,\ldots,P)=D!\operatorname{vol}_D(P)$. The notation $A[q]$ means $q$ repeated copies. By [Khovanskii, §3, Theorem 2 and the normalization immediately preceding it](https://www.math.utoronto.ca/askold/1978-Faa-1-english.pdf#page=7), the Euler characteristic of a nondegenerate torus complete intersection is the degree-$D$ part of the product of $P/(1+P)$ over its Newton polytopes, evaluated by $\mathcal V$. Ordinary and compactly supported Euler characteristics agree for these smooth complex varieties by duality.

For $Z$ the sign in degree $D$ is $(-1)^r$, and for the additional equation it is $(-1)^{r-1}$. Subtracting the latter Euler characteristic and using additivity gives

$$
\begin{aligned}
T_{r,N}
&=(-1)^r\chi_c(Z\setminus\{G=0\})\\
&=\sum_{\substack{k_1,\ldots,k_N,p\ge0\\p+\sum_j k_j=r}}
  \mathcal V(A_1[1+k_1],\ldots,A_N[1+k_N],C[p]).
\end{aligned}
$$

The terms with $p=0$ come from the graph itself. For $r=0$ the graph is a point and the general extra equation misses it, giving $T_{0,N}=1$. For $N=0$ and $r>0$ the torus itself has Euler characteristic zero and the only contribution is from $2\Delta_r$, giving $T_{r,0}=2^r$. Use the zero-dimensional volume convention $1$ at $r=N=0$.

## 5. Evaluating the mixed volumes by factorial integrals

For real $a_j,b\ge0$ set

$$
V_r(a,b)=\operatorname{vol}_{r+N}\left(\sum_j a_j A_j+bC\right).
$$

For $\alpha_j=1+k_j$ and $|\alpha|+p=D$, the mixed intersection number above is

$$
p!\left(\prod_j\alpha_j!\right)[a^\alpha b^p]V_r(a,b).
$$

Indeed, the volume polynomial coefficient already contains $D!/(p!\prod_j\alpha_j!)$ permutations of the ordinary mixed volume. To sum the normalized terms, let $E_j$ substitute $a_j=0$ in a polynomial, and define

$$
\mathcal M V=
\int_{[0,\infty)^{N+1}}
e^{-b-\sum_j a_j}
\left(\prod_{j=1}^N(1-E_j)\right)V(a,b)\,da\,db.
$$

The differences retain exactly the monomials with every $a_j$ present. We keep the constant power of $b$. By $\int_0^\infty u^d e^{-u}\,du=d!$, we obtain $T_{r,N}=\mathcal M V_r$.

For nonnegative coordinates write $|y|=\sum_j y_j$ and $[0,a]=\prod_j[0,a_j]$. Over $u\in[0,a]$ the fiber of $\sum_j a_jA_j$ in the $w$ directions is $|u|\Delta_r$. Over $v\in b\Delta_N$ the fiber of $bC$ is $(2b+|v|)\Delta_r$, since its simplex radius is $2(b-|v|)+3|v|$. Thus the fiber of the sum over $y=u+v$ is $(2b+|y|)\Delta_r$, independent of the choice of decomposition. The allowed $y$ satisfy $y\ge0$ and $\sum_j(y_j-a_j)_+\le b$, where $u_+=\max(u,0)$. Integrating the simplex volume gives

$$
\begin{aligned}
V_r(a,b)&=\frac1{r!}\int_{[0,a]+b\Delta_N}(2b+|y|)^r\,dy,\\
\sum_{r\ge0}V_r(a,b)z^r
&=e^{2bz}\int_{[0,a]+b\Delta_N}e^{z|y|}\,dy.
\end{aligned}
$$

For $0\le z<1/3$, expand the finite differences first. In every resulting integral, the sum and integrals have nonnegative terms before applying the overall sign. Integrating $b$ first gives $(1-2z)^{-1}$ times $\exp(-(1-2z)\sum_j(y_j-a_j)_+)$, with the appropriate $a_j$ set to zero for each substitution. The remaining integrals factor by coordinate. The two terms in each one-coordinate difference are finite in the specified range, as the next calculation shows. Hence all the exchanges are justified, and

$$
\begin{aligned}
J(z)&=\int_{a,y\ge0} e^{-a+zy}
 \left(e^{-(1-2z)(y-a)_+}-e^{-(1-2z)y}\right)\,da\,dy\\
&=\frac1{1-z}+\frac1{(1-z)(1-3z)}-\frac1{1-3z}\\
&=\frac{1-2z}{(1-z)(1-3z)}.
\end{aligned}
$$

The first two terms split the first integral at $y=a$. On $y\le a$ integrate $a$ from $y$ to infinity. On $y>a$ put $y=a+v$ and integrate $a,v$ separately. The last term is the substitution $a=0$ in the volume polynomial, leaving the integration weight $e^{-a}$ unchanged. We conclude that

$$
T_N(z)=\sum_{r\ge0}T_{r,N}z^r
=\frac{J(z)^N}{1-2z}
=\frac{(1-2z)^{N-1}}{(1-z)^N(1-3z)^N}.
$$

## 6. Restoring all affine coordinates

There are $\binom{i}{r}$ strata with $r$ nonzero original coordinates. Their disjoint union and the change from sign $(-1)^r$ to $(-1)^i$ give the general complex anti-invariant middle dimension

$$
B(i,N)=\sum_{r=0}^i(-1)^{i-r}\binom{i}{r}T_{r,N}.
$$

The signed binomial transform therefore yields

$$
\sum_{i\ge0} B(i,N)x^i
=\frac{1}{1+x}T_N\left(\frac{x}{1+x}\right)
=\frac{(1-x^2)^N}{(1-x)(1-2x)^N}.
$$

Combining the dimension comparisons with this exact computation proves the bound for every allowed presentation in characteristic two,

$$
\boxed{\displaystyle
\dim H_c^{2m-i}(U,\mathcal L_g)\le B(i,N)
=[x^i]\frac{1}{1-x}\left(\frac{1-x^2}{1-2x}\right)^N
\qquad (0\le i\le m).}
$$
