# Progression estimates for a quadratic shift

Fix a finite field $K$ of characteristic two with $q=|K|\ge4096$, and put $h=T^2+T$. Write $\mathcal M_r$ for the monic polynomials of degree $r$ in $K[T]$, including $\mathcal M_0=\{1\}$. Write $\varphi(g)$ for the number of units modulo $g$. All divisors are monic, and $P$ runs over monic irreducibles. For $G$ with $k$ distinct prime factors, $\mu(G)=(-1)^k$ if $G$ is squarefree and $\mu(G)=0$ otherwise. The von Mangoldt function $\Lambda$ takes the value $\deg P$ on positive powers of $P$ and vanishes elsewhere.

## The two inputs

The two external estimates used in Lean hold for every $n\ge N=7$. Let $J=\lfloor17n/25\rfloor$. The constants are uniform in all the degrees, moduli and residue classes below.

**`ShortProgressions h`.** For $1\le j\le J$, let $C\in\mathcal M_j$ be squarefree with $(C,h)=1$. Put $w=n-j$. Then

$$
\left|
\sum_{\substack{F\in\mathcal M_n\\ C\mid F+h,\ (F,h)=1}}\Lambda(F)
-\frac{q^n}{\varphi(C)}
\right|
\le \left(4+\frac{17\sqrt q}{8}\right)q^w\,63^w q^{-w/2}.
$$

**`HookProgressions h`.** For $J<j\le n$ and $1\le d\le J$, let $D\in\mathcal M_d$ be squarefree with $(D,h)=1$. Put $g=Dh$ and $w=n-d$. The function `hookLayer K j G` is

$$
S_j(G)=\sum_{\substack{C\in\mathcal M_j\\C\mid G}}\mu(C).
$$

For every $a\in K[T]$ with $(a,g)=1$, regardless of the degree or leading coefficient of the representative,

$$
\left|\sum_{\substack{G\in\mathcal M_n\\G\equiv a\pmod{g}}} S_j(G)\right|
\le q^w\left(63^w q^{-w/2}+q^{-n/4}\right).
$$

In particular, the second input holds with constant $1$. Its two terms bound the deviation from the unit average and the average itself.

## The representation estimate

We use [Sawin’s factorization functions, Definition 1.6](https://arxiv.org/pdf/2102.09730#page=5). For $G\in\mathcal M_n$, let $V_G$ be the complex permutation space on distinct ordered tuples of roots of $G$ over $\overline K$, with multiplicities included. The symmetric group $\mathfrak S_n$ permutes positions, and Frobenius raises roots to the $q$th power. For a finite-dimensional complex representation $\rho$ of $\mathfrak S_n$ with trivial Frobenius action, set

$$
F_\rho(G)=\operatorname{tr}\left(\operatorname{Frob}_q\mid(V_G\otimes\rho)^{\mathfrak S_n}\right).
$$

For a squarefree modulus $g$ of degree $2\le m\le n$ and any unit class $a$, [Theorem 1.7](https://arxiv.org/pdf/2102.09730#page=6) gives

$$
\left|
\sum_{\substack{G\in\mathcal M_n\\G\equiv a\pmod{g}}}F_\rho(G)
-\frac{1}{\varphi(g)}\sum_{\substack{G\in\mathcal M_n\\(G,g)=1}}F_\rho(G)
\right|
\le 2\big(C_1(\rho)+\sqrt q\,C_2(\rho)\big)q^{(n-m)/2}.
$$

Let $H_r=\bigwedge^r\mathrm{std}$ for the standard representation of dimension $n-1$, with $H_r=0$ outside $0\le r<n$. The permutation representation gives

$$
R_j=\bigwedge^j\mathbf C^n
=\operatorname{Ind}_{\mathfrak S_j\times\mathfrak S_{n-j}}^{\mathfrak S_n}
(\operatorname{sgn}_j\boxtimes\mathbf{1})
=H_j\oplus H_{j-1}.
$$

The wedge basis gives the induced representation, and the decomposition into hooks follows from $\mathbf C^n=\mathbf{1}\oplus\mathrm{std}$. Frobenius reciprocity reduces the trace to orbits under $\mathfrak S_j\times\mathfrak S_{n-j}$, indexed by the multiset in the first $j$ positions. Each orbit corresponds to a geometric factorization $G=CB$. A repeated root in $C$ gives a transposition in the stabilizer and kills the sign component. Otherwise the orbit gives a line, even if $B$ has repeated roots or shares roots with $C$. Only factorizations defined over $K$ contribute to the trace. The sign of Frobenius on the roots of $C$ is $(-1)^j\mu(C)$. Thus $F_{R_j}(G)=(-1)^j S_j(G)$, including $j=n$. Moreover,

$$
(1-x)\sum_{r=0}^{n-1}(-x)^rF_{H_r}(G)
=\sum_{j=0}^n(-x)^jF_{R_j}(G)
=\prod_{P\mid G}(1-x^{\deg P}).
$$

Dividing by $1-x$ and evaluating at $x=1$ gives $\Lambda(G)=\sum_r(-1)^r F_{H_r}(G)$.

## Computing the hook constants

We keep the exterior degree $j$ in the [character calculation of Sawin, §8.4](https://arxiv.org/pdf/2102.09730#page=66). In the definitions of $C_1,C_2$, the two auxiliary representations are

$$
\begin{aligned}
V_\rho&=\left((\mathbf C^{m-1})^{\otimes n}\otimes\rho\otimes\operatorname{sgn}_n\right)^{\mathfrak S_n},\\
V_\rho^b&=\left((\mathbf C^m)^{\otimes(n-b)}\otimes\rho\otimes\operatorname{sgn}_{n-b}\right)^{\mathfrak S_{n-b}\times\mathfrak S_b}.
\end{aligned}
$$

In the second line $0\le b\le n$, and $\rho$ is restricted to $\mathfrak S_{n-b}\times\mathfrak S_b$. For a representation $V$ of $\mathrm{GL}_k$, write $\chi_V(\lambda)$ for its diagonal character and $\partial_k\chi_V$ for the derivative once in each variable evaluated at $\lambda_1=\cdots=\lambda_k=1$. Then

$$
\begin{aligned}
C_2(\rho)&=\partial_{m-1}\chi_{V_\rho},\\
C_1(\rho)&=\sum_{b=0}^n(-1)^b\partial_m\chi_{V_\rho^b}
-\sum_{b=m}^n(-1)^{b-m}\binom{b}{m}\dim V_\rho^b.
\end{aligned}
$$

Put $A_k=\prod_{i=1}^k(1+u\lambda_i)/(1-ux\lambda_i)$. The sign twist gives $V_{R_j}=\operatorname{Sym}^j\mathbf C^{m-1}\otimes\bigwedge^{n-j}\mathbf C^{m-1}$. For $V_{R_j}^b$, the last $b$ positions contribute invariants only in exterior degrees $e=0,1$ with $e\le b$. Each contributes $\operatorname{Sym}^{j-e}\mathbf C^m\otimes\bigwedge^{n-b-j+e}\mathbf C^m$, with out-of-range powers zero. Consequently

$$
\chi_{V_{R_j}}=[u^nx^j]A_{m-1},\qquad
\chi_{V_{R_j}^b}=[u^nx^jv^b]A_m\frac{1+uvx}{1-uv}.
$$

Here $u,x,v$ mark $n,j,b$, respectively. Each differentiated factor of $A_k$ gives $u(1+x)/(1-ux)^2$. For $C_1$ the first sum evaluates at $v=-1$. The second applies $\frac{1}{m!}\frac{\partial^m}{\partial v^m}$ at $v=-1$ with all $\lambda_i=1$. Writing $s=n-m$, we get

$$
\begin{aligned}
\sum_{j=0}^n C_2(R_j)x^j
 &=x^{s+1}(1+x)^{m-1}\binom{n+m-2}{s+1},\\
\sum_{j=0}^n C_1(R_j)x^j
 &=[u^s]\frac{(1+x)\big((1+x)^{m-1}-(1-ux)^{m-1}\big)}
 {(1+u)(1-ux)^{2m-1}}\\
 &=x^{s+1}\sum_{\ell=0}^{m-2}(1+x)^{m-1-\ell}\binom{n+m-2-\ell}{s}.
\end{aligned}
$$

The last step factors the difference of powers using $(1+x)-(1-ux)=x(1+u)$. Dividing each polynomial by $1+x$ gives the corresponding polynomial for the $H_r$, with nonnegative coefficients. Evaluating these quotients at $x=1$ gives the sums over all hooks,

$$
C_1^*=\sum_{\ell=0}^{m-2}2^{m-2-\ell}\binom{n+m-2-\ell}{s},
\qquad
C_2^*=2^{m-2}\binom{n+m-2}{s+1}.
$$

Each $R_j$ contains at most two distinct hooks. Thus $C_i(R_j)\le C_i^*$ for $i=1,2$. Applying the theorem to each $H_r$ and taking the triangle inequality gives the same bounds for the deviation of $\Lambda$.

## Short moduli

For either input let $t$ be $j$ in the short range or $d$ in the hook range, so $w=n-t$. Then $t/w\le17/8$, $(n+t)/w\le21/4$ and

$$
\binom{n+t}{k}\le\left(\frac{e(n+t)}k\right)^k
\le(21e/4)^w\qquad(0\le k\le w).
$$

Indeed $y\log(e(n+t)/y)$ increases up to $n+t$, with limiting value zero at $y=0$. We use $\beta=2^{17/8}(21e/4)<63$, as follows by taking eighth powers and using $e<2.719$.

For $g=C$ with $m=j\ge2$, the desired class $-h\bmod C$ is a unit. The binomials in $C_1^*$ have lower index $w$. For $C_2^*$ use

$$
\binom{n+m-2}{w+1}\le\binom{n+m}{w+1}
=\frac{2m}{w+1}\binom{n+m}{w}
\le\frac{17}{4}\binom{n+m}{w}.
$$

Summing the powers of two gives $2(C_1^*+\sqrt q\,C_2^*)\le(1+17\sqrt q/8)\beta^w$. The identity $\sum_{F\in\mathcal M_n}\Lambda(F)=q^n$ follows by logarithmic differentiation of $\prod_P(1-z^{\deg P})^{-1}=(1-qz)^{-1}$. Each $P\mid C$ removes at most one prime power of weight $\deg P$, so replacing the unit average by $q^n/\varphi(C)$ costs at most $m/\varphi(C)\le m/(q-1)^m\le1$.

For $m=1$, every nontrivial character modulo $C$ sums to zero on each monic layer of positive degree, since the residues occur equally often. Its $L$-series is therefore $1$. The logarithmic derivative and character orthogonality give the exact sum $(q^n-1)/(q-1)$ in each unit class, as the principal character omits only $C^n$ from the weighted sum.

Finally, imposing $(F,h)=1$ removes at most two nonzero terms, $T^n$ and $(T+1)^n$, each of weight one. This proves the short estimate.

## One unit class modulo the product

Here $g=Dh$ is squarefree, $m=d+2\le n$ and $s=w-2$. Even at $d=1$ the modulus has degree three. Both binomial upper indices are at most $n+d$, and the lower indices are $w-2,w-1$. Thus $C_i^*\le2^{d+1}(21e/4)^w$. For every unit class the deviation of the $S_j$ sum from its average is at most

$$
2(1+\sqrt q)\,2^{d+1}(21e/4)^w q^{(w-2)/2}
\le\frac{4(1+\sqrt q)}q \beta^wq^{w/2}
\le63^w q^{w/2}.
$$

Here $d/w\le17/8$ and $4(1+\sqrt q)\le q$. The exponent $(w-2)/2$ accounts for both degrees of $h$.

Let $U_r(g)$ count the elements of $\mathcal M_r$ coprime to $g$. Summing over all $G=CB$ with both factors coprime to $g$ gives the common average for **one** unit class,

$$
M_{j,g}=\frac{1}{\varphi(g)}
\sum_{\substack{G\in\mathcal M_n\\(G,g)=1}}S_j(G)
=\frac{U_{n-j}(g)}{\varphi(g)}
[z^j]\left((1-qz)\prod_{P\mid g}(1-z^{\deg P})^{-1}\right).
$$

The coefficient comes from deleting the local factors at $P\mid g$ in the Möbius series. This includes $j=n$ since $U_0(g)=1$. Using $U_{n-j}(g)\le q^{n-j}$, $\varphi(g)\ge q^m(1-q^{-1})^m$ and Cauchy's estimate on $|z|=q^{-1/2}$ gives

$$
\begin{aligned}
|M_{j,g}|&\le (1+\sqrt q)\,q^{n-m-j/2}
\big((1-q^{-1/2})(1-q^{-1})\big)^{-m}\\
&\le\frac{1+\sqrt q}{q^2}\,q^{w-j/2}2^m
\le q^{w-n/4}.
\end{aligned}
$$

Indeed $(1-q^{-1/2})(1-q^{-1})>1/2$, $2^m\le q^{n/12}$ and $j/2>17n/50$, with $17/50-1/12>1/4$. Adding the two bounds proves `HookProgressions h` for each $a$ separately.

In the shifted sum, $G\equiv h\pmod{D}$ and $(G,h)=1$ select $(q-1)^2$ of these classes by the Chinese remainder theorem. Only after summing over them does the factor $1/\varphi(Dh)$ become $1/\varphi(D)$.
