# The two sign sheaves on a square coefficient space

Let $K=\mathbb F_q$ have characteristic two and put $h=T^2+T$. We describe the tensor product of the two root-ordering sign sheaves on each of the affine spaces below. The phase has at most $n+2$ affine denominators and numerators of degree at most three. We also prove the vanishing

$$
H_c^{2m-i}(\mathcal O_{\overline K},\mathscr S)=0
\qquad\text{for }i<\lceil m/2\rceil-1,
$$

where $m$ is the dimension of the free coefficient space. All cohomology has coefficients in $\mathbb Q_3$ unless specified otherwise.

## 1. Parameters and critical roots

Take $n\ge 20000$ and $17n/25<j,d\le n$. Fix monic $B,Q$ of degrees $n-j,n-d$ with $\gcd(B,Q)=\gcd(BQ,h)=1$. Set

$$
L=j+d-n,\qquad M_0=\lfloor L/2\rfloor,\qquad H=\lceil L/2\rceil,\qquad
\delta=L-2M_0,\qquad g_0=\lfloor n/10000\rfloor .
$$

Let $C_0$ be the representative of $h/B\bmod Q$ of degree less than $\deg Q$, taking $C_0=0$ when $Q=1$. Put $D_0=(h+BC_0)/Q$. Then

$$
C=C_0+Qv,\qquad D=D_0+Bv,\qquad BC+QD=h .
$$

Write the monic polynomial $v$ of degree $L$ as

$$
v=v_*+w^2,\qquad v_*=TU^2+\mathbf 1_{2\mid L}T^L,\qquad \deg w<H .
$$

For odd $L$ take $U=T^{M_0}+u$, and for even $L$ take $U=u$, with $\deg u<M_0$ in both cases. This gives $v=T^L+Tu^2+w^2$. The parametrization is bijective over $K$ by perfection.

For either $(A,M)=(C_0,Q)$ or $(D_0,B)$ put

$$
f=A+Mv,\qquad f_*=A+Mv_*,\qquad
W=\sqrt{(Mf)'}=\sqrt{(MA)'}+MU .
$$

Here the prime denotes differentiation in $T$. The square root exists because the derivative has only even powers. We have $\gcd(A,M)=1$ and $\deg A\le\max(\deg M-1,2)$. Thus $\deg\sqrt{(MA)'}\le\deg M+1$.

Require on both sides that $W\ne0$ and

$$
\deg M+M_0-g_0\le\deg W\le\deg M+M_0 .
$$

Since $M_0-g_0\ge2$, this forces $U\ne0$ and

$$
0\le e=M_0-\deg U\le g_0,\qquad \deg W=\deg M+M_0-e .
$$

In particular $e=0$ for odd $L$, even if $u=0$. For even $L$ we have $e\ge1$, and the leading coefficient of $W$ can be arbitrary and nonzero. We use the actual $W$ in the derivative identity.

Take **any** monic $E$ with $r=\deg E\le n/2500$ satisfying the following condition for both sides. For each monic irreducible $\pi\mid W$ with $\pi^2\mid W$ or $\pi\mid M$, require $\pi^{\nu_\pi(W)}\mid E$. By separability this retains the full multiplicity of every repeated geometric root of $W$ and every root shared with $M$. Additional factors and higher powers are allowed.

Choose an integer $\tau$ with $e\le\tau\le g_0$. Fix the highest $2\tau$ coefficients of $w$ and its residue modulo $E^2$. The uniform choice $\tau=g_0$ freezes exactly $2\lfloor n/10000\rfloor$ coefficients at the top. The lowest $2r$ coefficients can adjust the residue independently. Each class has the form

$$
w=w_0+E^2x,\qquad \deg x<m=H-2\tau-2r,\qquad w'=w_0'+E^2x' .
$$

Indeed $m>0$ by $L>9n/25$. The difference of two members is divisible by $E^2$ and has degree less than $H-2\tau$. Any $w_0$ of degree less than $H$ may serve as the origin of its class.

Let $\mathcal O\subset\mathbb A^m$ be the open set where $C,D$ are squarefree and $C(0)C(1)\ne0$. The equation $BC+QD=h$ gives the same unit condition on $D$. Write $\mathscr S$ for the tensor product of the two sign lines on $\mathcal O$. The assertions are immediate for an empty open set.

## 2. Sign and phase

Since $\gcd(M,f)=1$, a repeated root of $f$ is precisely a common root of $f,W$. At a simple root of $M$ we have $W^2=M'A\ne0$, and every multiple root of $M$ lies on $W$. At roots of $E$ the values of $w,w'$ are fixed, so failure of a squarefreeness or unit condition there excludes the entire class.

Work over $\overline K$. For a polynomial $P$, write $P_a(T)=[z^a]P(T+z)$ for its Hasse derivatives. Put

$$
P=fM^3=P^*+M^4w^2,\qquad P^*=f_*M^3 .
$$

The product rule gives

$$
P_1=M^2W^2,\qquad P_2=P^*_2+M^4(w')^2,\qquad P_3=P^*_3 .
$$

Each root $t$ of $W$ outside $E$ is simple and $M(t)\ne0$. Define

$$
u_t^2=f_*(t)/M(t),\qquad H_t^2=P^*_2(t),\qquad V_t=P^*_3(t).
$$

Then $V_t\ne0$ because $P_1$ has order exactly two at $t$ and $[z^2]P_1(t+z)=P_3(t)$. We have $f(t)=M(t)(w(t)+u_t)^2$, so the hyperplane $w(t)+u_t=0$ must be removed.

We claim that the sign line of $f$ on this open set is geometrically the Artin–Schreier line of

$$
\phi_f(w)=
\sum_{\substack{W(t)=0\\ E(t)\ne0}}
\frac{(H_t+M(t)^2w'(t))^3}{V_t M(t)^2(w(t)+u_t)} .
$$

All square roots in this formula are of constants. Both $x(t)$ and $x'(t)$ are linear in the same $m$ coefficients.

Write $\wp(y)=y^2+y$ and let $\mathcal A$ be the ring of regular functions on $\mathcal O_{\overline K}$. If $\xi_i$ are the ordered roots of $f$, then

$$
\wp\left(\sum_{i<j}\frac{\xi_i}{\xi_i+\xi_j}\right)
=\sum_{i<j}\frac{\xi_i\xi_j}{(\xi_i+\xi_j)^2}=:\Delta_f .
$$

An adjacent transposition adds one to the argument of $\wp$. The associated character of the ordering cover is therefore the sign character. It suffices to prove

$$
\Delta_f-\phi_f(w)\in\wp(\mathcal A)+\overline K .
$$

Over $\overline K$ every constant lies in the image of $\wp$.

## 3. Residues with variable second Hasse derivative

We use the rational function from [Conn, Proposition 4.5](https://hexagonmath.org/pdf/2612.01091v1#page=12). On a fourth-power fiber the first three Hasse derivatives are fixed. On the full square coefficient space $P_2$ varies, so we compute the effect of that variation at every pole. Set

$$
J=P_2^3+P_1P_2P_3,\qquad
\mathcal R=\frac{T^3J}{P P_1^2}+\frac{T^3P_4}{P}.
$$

Partial fractions over a splitting field give the sum of all finite residues as the coefficient of $T^{-1}$ at infinity. For two parameters in the class, write $\Delta$ for their difference and a tilde for the second value. Then

$$
\Delta J=\Delta P_2
  (P_2^2+P_2\widetilde P_2+\widetilde P_2^2+P_1P_3).
$$

### Infinity

Put $c=\deg M$, $p=L+4c=\deg P$ and $p_1=\deg P_1=p-\delta-2e$. The coefficient of $T^{-1}$ in $T^3P_4/P$ is $\binom p4$. The fixed leading coefficients give

$$
\deg\Delta P\le A_0=4c+2(H-2\tau-1)=p+\delta-4\tau-2,\qquad
\deg\Delta P_2\le A_0-2 .
$$

Since $p_1\le p-1$, we have $\deg J\le3p-6$ and $\deg\Delta J\le A_0+2p-6$. In each term of

$$
\frac{T^3\Delta J}{P P_1^2}
+\frac{T^3\widetilde J\Delta P}{P\widetilde P P_1^2}
$$

the denominator degree exceeds the numerator degree by at least

$$
3+2p_1-p-A_0=5-3\delta+4(\tau-e).
$$

This is at least two for odd $L$ and five for even $L$. Thus the residue at infinity is constant throughout the class.

### Frozen critical roots and repeated multiplier roots

At a root $t$ of both $W$ and $E$, put $s=\operatorname{ord}_t M$ and $b_0=\operatorname{ord}_t W^2\ge2$. Either $s=0$ or $s\ge2$. The polynomial $f$ is a unit at $t$ on the open set. Thus $P,P_1$ have orders $3s,2s+b_0$. Since $(E^2)'=0$,

$$
\Delta P=M^4E^4(\Delta x)^2,\qquad
\Delta P_2=M^4E^4(\Delta x')^2 .
$$

Both have order at least $4s+2b_0$. This also holds for a simple root of $W$ included in $E$ for any other reason.

The inequality $\operatorname{ord}_t P_j\ge\max(0,3s-j)$ gives $\operatorname{ord}_t J\ge6s$. The parenthesis in $\Delta J$ has nonnegative order for $s=0$ and order at least $\min(6s-4,5s+b_0-3)\ge3s$ otherwise. Hence

$$
\operatorname{ord}_t\Delta J\ge7s+2b_0=\operatorname{ord}_t(PP_1^2).
$$

Both terms of the preceding difference of fractions are regular, since the second has order at least $6s+4s+2b_0-6s-2(2s+b_0)=0$. For the difference of $P_4/P$, the terms $\Delta P_4/P$ and $\widetilde P_4\Delta P/(P\widetilde P)$ each have order at least $s+2b_0-4\ge0$. The whole principal part is fixed.

### Unfrozen critical roots

At a remaining root $t$ of $W$ put $z=T-t$, $A_2=P_2(t)$, $V=V_t$ and $p_0=P(t)\ne0$. The identity

$$
[z^j]P_a(t+z)=\binom{a+j}{a}P_{a+j}(t)
$$

gives $P_2(t+z)\equiv A_2+Vz$ and $P_3(t+z)\equiv V$ modulo $z^4$. The terms of degrees two and three in $P_2^3$ cancel those in $P_1P_2P_3$. Thus, modulo $z^4$,

$$
P_1^2/z^4\equiv V^2,\qquad J\equiv A_2^3+A_2^2Vz,\qquad
P\equiv p_0+A_2z^2+Vz^3.
$$

The term $T^3P_4/P$ is regular. The residue of the other term is

$$
[z^3]\frac{(t+z)^3(A_2^3+A_2^2Vz)}{V^2(p_0+A_2z^2+Vz^3)}
=\frac{A_2^3}{V^2p_0}+\wp\left(\frac{tA_2^2}{Vp_0}\right).
$$

Here $A_2=(H_t+M(t)^2w'(t))^2$ and $p_0=M(t)^4(w(t)+u_t)^2$. The first summand is the square of the corresponding term of $\phi_f$. It agrees with that term modulo $\wp(\mathcal A)$.

### Roots of the moving polynomial and simple multiplier roots

For $J_0(\xi)\ne0$ put $a_i=(J_0)_i(\xi)/J_0(\xi)$. Newton's identities give

$$
p_3(J_0,\xi)=\sum_{J_0(\eta)=0}(\xi+\eta)^{-3}
=a_1^3+a_1a_2+a_3
$$

with roots counted with multiplicity. At a root $\xi$ of $f$, write $P=(T-\xi)J_0$. Direct substitution gives residue $\xi^3p_3(J_0,\xi)$.

At a simple root $\xi$ of $M$, write $P=z^3J_0$, $z=T-\xi$, $J_0(\xi+z)=\sum h_jz^j$. Here $h_0\ne0$. The first four Hasse derivatives start with

$$
\begin{aligned}
P_1&=h_0z^2+h_2z^4+O(z^6), & P_2&=h_0z+h_3z^4+O(z^5),\\
P_3&=h_0+O(z^4), & P_4&=h_1+h_2z+h_3z^2+O(z^3).
\end{aligned}
$$

Consequently

$$
\begin{aligned}
J+P_1^2P_4 &\equiv h_0^2h_1z^4+h_0^2h_3z^6 \pmod{z^7},\\
PP_1^2/z^7 &\equiv h_0^2(h_0+h_1z+h_2z^2) \pmod{z^3}.
\end{aligned}
$$

Dividing and multiplying by $(\xi+z)^3$ gives $\xi^3p_3(J_0,\xi)+\wp(\xi h_1/h_0)$.

Each pair of roots $\xi,\eta$ of $f$ contributes

$$
\frac{\xi^3+\eta^3}{(\xi+\eta)^3}
=1+\frac{\xi\eta}{(\xi+\eta)^2}.
$$

Together these terms give $\Delta_f$ plus a constant. For a root of $f$ paired with a simple root of $M$, the second term is $\wp(\xi/(\xi+\eta))$. Roots of even multiplicity in $M$ disappear from the power sums. If $\eta$ has odd multiplicity at least three in $M$, only the direction from the root of $f$ to $\eta$ occurs. The missing reverse terms sum to $\eta^3p_3(f,\eta)$, a constant because $\Delta f=ME^4(\Delta x)^2$ fixes $f$ modulo $(T-\eta)^4$. We may therefore complete these pairs as well. Contributions involving only roots of $M$ are constant.

This exhausts the poles. All the $\wp$-preimages used in removing cross terms are symmetric in the moving roots after summation. Their denominators are units by squarefreeness, coprimality and the deleted hyperplanes. They descend from the finite étale ordering cover to $\mathcal A$. The ordered sum defining the sign torsor was used only to identify that torsor. The residue identity now gives the claimed congruence in $\mathcal A$.

## 4. Denominators and vanishing

The tensor product has geometric phase $\phi_C+\phi_D$. Retain each deleted hyperplane even when its numerator vanishes. The unit conditions at $0,1$ contribute at most two further affine denominators with zero numerator, since $Q$ is a unit at both points. A frozen unit condition either holds identically or makes the open set empty. Thus the phase has the form

$$
\sum_{\nu=1}^N P_\nu(x)/L_\nu(x),\qquad
\deg P_\nu\le3,\qquad \deg L_\nu=1,\qquad
N\le\deg W_C+\deg W_D+2=n-\delta-2e+2 .
$$

This count allows repeated denominators. The residue calculation left only a constant geometric twist.

Write $x=a(T^2)+Tb(T^2)$ with $\deg a<k=\lceil m/2\rceil$ and $\deg b<\ell=\lfloor m/2\rfloor$. For fixed $b$,

$$
w'(t)=w_0'(t)+E(t)^2b(t^2),\qquad
\frac{w(t)+u_t}{E(t)^2}
=a(t^2)+tb(t^2)+\frac{w_0(t)+u_t}{E(t)^2}.
$$

Rescale the numerator by the same denominator factor. Each numerator is now constant on the $a$-fiber. Group the forms by $t^2$. Within each group sum the numerators separately at each intercept. A group is active if some such sum is nonzero.

By the Vandermonde determinant, every set of at most $k$ distinct evaluation vectors is linearly independent. For $k=1$ the claimed vanishing follows from dimension, so assume $k\ge2$. The two sides can have the same direction only at the same $t$. Equal intercepts would then give $u_{C,t}=u_{D,t}$ and hence $h(t)=0$. But

$$
B^2W_C^2+Q^2W_D^2=(B^2QC+Q^2BD)'=(BQh)'
$$

is nonzero at either root of $h$. Thus the two critical terms cannot cancel at a common intercept. Unit deletions have zero numerator.

On the $C$ side, the roots removed by $E$ account for at most $r$ in multiplicity. At least

$$
\deg Q+M_0-e-r\ge m+2\tau-e+r-\delta\ge m-1
$$

distinct simple roots remain. If fewer than $k-1$ groups are active, at least $(m-1)-(k-2)=\ell+1$ of these numerators vanish. Each vanishing fixes one value of $b(t^2)$, since the coefficient of that evaluation inside the cube is nonzero. Any $\ell$ such values determine $b$. The possible evaluation points form a fixed finite set, so the exceptional $b$ have finite support.

Apply the first assertion of [Conn, Proposition 5.1](https://hexagonmath.org/pdf/2612.01091v1#page=13) with $\mathbb F_3$ coefficients. On each nonexceptional fiber, the independence condition above and the presence of at least $k-1$ active groups give vanishing outside degrees $k,k+1$. This assertion allows repetitions and zero numerators and requires no general affine position. On exceptional fibers, including any with all numerators zero, use the dimension bound $2k$.

For the projection to the $b$-space, [compactly supported base change](https://stacks.math.columbia.edu/tag/0F7L) and [constructibility](https://stacks.math.columbia.edu/tag/0GL0) show that rows above $k+1$ have finite support. They have no positive-degree cohomology on the base. Compactly supported Leray therefore gives the upper degree bound

$$
\max(2\ell+k+1,2k)=2m-k+1 .
$$

The sign lines have $\mathbb Z_3$ lattices. The reduction sequence and Nakayama's lemma for the finitely generated compactly supported cohomology groups lift this vanishing to $\mathbb Q_3$.

## 5. The arithmetic trace

The open set is smooth affine of dimension $m$ when nonempty. Affine vanishing and duality give $H_c^a=0$ for $a<m$. Thus for $b_i=\dim H_c^{2m-i}(\mathcal O_{\overline K},\mathscr S)$ only the indices

$$
\lceil m/2\rceil-1=\lceil L/4\rceil-\tau-r-1\le i\le m
$$

can contribute. The lower endpoint exceeds $89n/1000$ since $L>9n/25$ and $\tau+r\le n/2000$.

At a rational point the sign of Frobenius on the roots of a squarefree monic polynomial $f$ is $(-1)^{\deg f}\mu(f)$, by counting permutation cycles. Hence the original tensor product gives the arithmetic sign up to $(-1)^{j+d}$. Its monodromy is finite and its weight is zero. The trace formula and [Deligne's weight bound](https://www.numdam.org/item/PMIHES_1980__52__137_0/) give

$$
\left|\sum_{\substack{x\in K[T],\,\deg x<m\\ \gcd(C,h)=1}}\mu(C)\mu(D)\right|
\le q^m\sum_{i=0}^m b_i q^{-i/2}.
$$

Only the geometric identification of the phase enters the cohomology calculation. The trace uses the original sign lines, so individual critical roots need not be rational over $K$.
