# Global Notation Map (One Letter, One Meaning)

This symbol map enforces strict non-clashing notation across Sections 1--8 of *Uniform twin primes over $\mathbb{F}_q[T]$ in characteristic two*. Local variables reused inside a single proof are listed separately and never collide with global symbols.

## 1. Global Ring, Arithmetic, and Prime-Counting Symbols

| Symbol | Meaning | First Defined | Notes / Restrictions |
|---|---|---|---|
| $\Fq = \mathbb{F}_q$ | Fixed finite field of order $q = p^a \ge 2$ ($q = 2^a$ in §§5--8) | §1 | $p = \operatorname{char}(\Fq)$ in §§1--4; $p = 2$ in §§5--8 |
| $T$ | Indeterminate of the polynomial ring $\Fq[T]$ | §1 | Never reused as a real parameter or degree cutoff |
| $\M_n$ | Set of monic polynomials of degree $n$ in $\Fq[T]$ | §1 | $|\M_n| = q^n$ |
| $\mathcal{P}_n$, $\mathcal{P}$ | Monic irreducibles of degree $n$; all monic irreducibles in $\Fq[T]$ | §1, §2.1 | $\pi_q(k) := |\mathcal{P}_k|$ |
| $V_k$ | $\Fq$-vector space of polynomials in $\Fq[T]$ of degree $< k$ (including $0$) | §2.1 | $|V_k| = q^k$ |
| $\E_{F \in \M_n}[\cdot]$ | Uniform expectation $q^{-n} \sum_{F \in \M_n} (\cdot)$ | §1 | Abbreviated $\E[\cdot]$ when the variable $F \in \M_n$ is clear |
| $|F|$ | Norm $q^{\deg F}$ for nonzero $F \in \Fq[T]$ (and $|0| = 0$) | §2.1 | Standard function-field norm |
| $F'$ | Formal polynomial derivative $\frac{d}{dT} F$ | §2.1, §5 | **Prime `'` is reserved strictly for derivatives**; never used for shifted polynomials |
| $\partial_1$ | Characteristic-$2$ half-derivative $\partial_1(P) = \sqrt{P'}$ | §5.1 | Satisfies $(\partial_1 P)^2 = P'$ |
| $\mu(F)$ | Polynomial Möbius function on monic polynomials | §2.1 | $(-1)^{\omega(F)}$ if $F$ squarefree, $0$ otherwise |
| $\Lambda(F)$, $L(F)$ | Polynomial von Mangoldt function ($\deg P$ on $P^k$); normalized $L(F) := \Lambda(F)/n$ | §2.1 | $0 \le L(F) \le 1$ on $\M_n$ |
| $\phi(D)$ | Polynomial Euler totient $|(\Fq[T]/(D))^\times|$ | §2.1 | $\phi(D) = |D| \prod_{P \mid D} (1 - |P|^{-1})$ |
| $\tau(F)$, $\omega(F)$ | Number of monic divisors; number of distinct monic irreducible divisors | §2.1 | $\tau(F) \le q^{O_q(n/\log n)}$ |
| $\operatorname{rad}(F)$, $\operatorname{sfh}(F)$ | Monic radical $\prod_{P \mid F} P$; squarefull part $\prod_{P^e \parallel F,\, e \ge 2} P^e$ | §2.1, §5 | $\operatorname{sqfull}(F)$ in §3.3 denotes the same squarefull part |

## 2. Shifts, Singular Series, and Reflected Divisor Sums

| Symbol | Meaning | First Defined | Notes / Restrictions |
|---|---|---|---|
| $h$ | Nonzero shift polynomial in $\Fq[T]$ with $\deg h < n$ | §1 | May be non-monic, non-squarefree, or constant ($q \ge 4$) |
| $H$ | Monic radical $\operatorname{rad}(h)$ ($H = 1$ if $h \in \Fq^\times$) | §2.2 | In §5.3, $H$ is locally redefined as $\lfloor \delta^2 n / 10^5 \rfloor$ (distinct scope; note for notation audit) |
| $\mathcal{J}_n(q)$ | Set of admissible shifts: $\{h \in \Fq[T] \setminus \{0\} : \deg h < n\}$ ($q \ge 3$), intersected with $T(T+1) \mid h$ ($q = 2$) | §1 | Preserved by $h \mapsto -h$ |
| $J_h(F)$ | Coprimality gate $\mathbf{1}_{\gcd(F, h) = 1}$ | §1 | Equals $\mathbf{1}_{\gcd(F+h, h) = 1}$ |
| $N_n(q; h)$ | Ordered twin-prime count $\#\{P \in \mathcal{P}_n : P + h \in \mathcal{P}_n\}$ | §1 | In char $2$, equals $\#\{(P, Q) \in \mathcal{P}_n^2 : P + Q = h\}$ |
| $\mathfrak{S}_q(h)$, $\sigma_h(P)$ | Twin-prime singular series $\prod_{P \in \mathcal{P}} \sigma_h(P)$ | §1 | $\sigma_h(P) = (1 - |P|^{-1})^{-1}$ ($P \mid h$), $1 - (|P|-1)^{-2}$ ($P \nmid h$) |
| $c_q$ | Uniform positive constant $\prod_{|P| > 2} (1 - (|P|-1)^{-2}) > 0$ | §2.2 | Gives $\mathfrak{S}_q(h) \ge c_q$ and $\prod_{P \in I} \sigma_h(P) \le \mathfrak{S}_q(h)/c_q$ |
| $M_d(F)$, $\Gamma_e(F)$ | Divisor sums $\sum_{D \mid F,\, \deg D = d} \mu(D)$ and $\sum_{E \mid F,\, \deg E = e} \mu(F/E)$ | §2.1 | Weighted versions $M_v(F)$, $\Gamma_v(F)$ for $v : [0,1] \to \mathbb{R}$ |
| $w(t)$ | Reflected linear weight $(\frac{1}{2} - t)\mathbf{1}_{t \le 1/2}$ | §2.1 | Gives exact identity $L(F) = M_w(F) - \Gamma_w(F)$ on $\M_n$ |

## 3. Smooth Collar, Euler Series, Corner, and Compact Box Symbols

| Symbol | Meaning | First Defined | Notes / Restrictions |
|---|---|---|---|
| $\delta$ | Fixed smooth-collar width in $(0, 5 \cdot 10^{-5})$ | §1 | Taken to $0$ after $n \to \infty$ |
| $s(x)$, $\psi(u)$ | Gevrey-$G^2$ transition on $[0,1]$; odd bump $\psi(u) = -u\,s(2 - |u|)$ | §3.1 | $\operatorname{supp}(\psi) = [-2, 2]$ |
| $h_\delta(t)$, $w_{\mathrm{lo}}^{\mathrm{sm}}(t)$ | Smooth collar bump $\delta\psi((t-\frac{1}{2})/\delta)$; compact weight $((1/2-t)-h_\delta(t))\mathbf{1}_{t\le 1/2}$ | §1, §3.1 | $\operatorname{supp}(w_{\mathrm{lo}}^{\mathrm{sm}}) \subseteq [0, \frac{1}{2}-\delta]$; $0 \le n\Delta w_{\mathrm{lo}}^{\mathrm{sm}} < 4$ |
| $M_{\mathrm{lo}}^{\mathrm{sm}}$, $\Gamma_{\mathrm{lo}}^{\mathrm{sm}}$, $H_\delta^{\mathrm{sm}}$, $L_{\mathrm{lo}}^{\mathrm{sm}}$ | Weighted divisor sums attached to $w_{\mathrm{lo}}^{\mathrm{sm}}$ and $h_\delta$ | §1, §3.1 | $L = M_{\mathrm{lo}}^{\mathrm{sm}} - \Gamma_{\mathrm{lo}}^{\mathrm{sm}} + H_\delta^{\mathrm{sm}} = L_{\mathrm{lo}}^{\mathrm{sm}} + H_\delta^{\mathrm{sm}}$ |
| $K_h(w_{\mathrm{lo}}^{\mathrm{sm}})$ | Compact signed box $\E_{F \in \M_n}[J_h(F)\,\Gamma_{\mathrm{lo}}^{\mathrm{sm}}(F)\,\Gamma_{\mathrm{lo}}^{\mathrm{sm}}(F+h)]$ | §1 | Never overloaded with the bivariate Euler series |
| $A_h(z, v)$, $B_h(z)$ | Holomorphic Euler factors on $|z|, |v| \le q^{1/4}$ | §2.2 | Ideal bivariate series is written $(1-z)(1-v)A_h(z,v)$ directly |
| $D_0$ | Euler degree split $\lfloor \log_q n \rfloor$ | §2.2 | Yields $\sup |A_h|, |B_h| \le \exp(O_q(n^{1/4}))$ |
| $t_0$ | Uniform CRT truncation degree $\lfloor 0.0004 n \rfloor$ | §2.3 | Yields CRT and corner error $O_q(q^{-0.00035 n})$ |
| $e_E(x)$, $\operatorname{Kl}_P(\alpha, \beta)$ | Additive character $\zeta_p^{\operatorname{Tr}_{\Fq/\mathbb{F}_p}([T^{-1}](x/E))}$; 1D Kloosterman sum mod $P$ | §2.3 | $\operatorname{Kl}_P$ avoids clashing with $K_h$ |
| $g(t)$, $f(u)$ | Fixed smooth splice $g \in C_c^\infty((-1, 0.4993))$; reflected $f(u) = g(1-u)$ | §3.2 | Strictly independent of $\delta, h, n$ |
| $y$, $U_{\mathrm{sm}}$, $U_{\mathrm{rg}}$ | Smoothness cutoff $y = \delta n$; smooth-rough factorization $F = U_{\mathrm{sm}} U_{\mathrm{rg}}$ | §3.3 | Used in §§3.3--4 |
| $T_d$, $K(\theta; a, b)$, $E(\xi; Y)$ | Forward difference operator; discrete cosine kernel; smooth Euler sum | §4.2 | Local to §4 |
| $u$ | Logarithmic parameter $\lceil \log_2 n \rceil$ in §§5--8 | §5 | Local to §§5--8 (distinct from real variable $u$ in §§3--4) |

## 4. Conventions Verified Against Anti-Pattern E1

- **Zero non-derivative primes:** Shifted polynomials are always written explicitly as $F + h$ or $G = F + h$; never $M'$, $\Gamma'$, or $L'$.
- **Zero clash on $K_h$:** The bivariate ideal series in §2 is written $(1-z)(1-v)A_h(z,v)$ rather than $K_h(z,v)$, reserving $K_h(w_{\mathrm{lo}}^{\mathrm{sm}})$ exclusively for the compact signed box.
- **Zero clash on local proof variables in §2.3:** Inside the proof of Proposition~\ref{prop:crt-corner}, divisors of $H$ in Case 1 use $S$ (writing $Z = S W$) and reduced rational fractions in Case 2 use $r_0 / s_0$, avoiding clashes with $A_h, B_h$, the field degree $a$, and the dual-frequency degree $b = i + j + t - n$.
