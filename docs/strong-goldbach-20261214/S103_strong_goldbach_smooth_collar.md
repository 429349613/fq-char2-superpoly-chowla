# S103: Characteristic-Independent $\sigma = 1$ Short-Interval Smooth-Collar Reduction & Strong Binary Goldbach Singular Series

**Scout:** Trident Wingman `S103`
**Target Problem:** Unequal-degree Strong Binary Goldbach over $\mathbb{F}_q[T]$ for **every** fixed prime power $q = p^a \ge 2$ (both even and odd characteristic):
$$G_n(q; H) \;:=\; \#\bigl\{(P, Q) \in \mathcal{P}_n \times \mathcal{P}_{n-1} : P + Q = H\bigr\} \qquad \bigl(H \in \mathcal{H}_n(q)\bigr).$$
**Alignment Reference:** Sections 2–4 of `E:\AI\Char2-Even-1plus1-Paper-20261214\main.tex` (G8-audited manuscript; Lemmas 2.1, 3.1, 4.2–4.4; Propositions 2.2, 2.3, 3.3, 3.4, 4.1; Theorems 4.5 and 1.2).
**Verification Script:** `E:\AI\research-char2-wall-20261212\theory\scouts\s103_strong_goldbach_smooth_collar.py` (`py -3.14 -I -B`, zero external imports, **390/390 non-vacuous checks PASSED** in 5.63s).

---

## Executive Verdict: **PASS**

Every analytic, algebraic, and spectral step of the characteristic-independent smooth-collar reduction (`Thm 1.2` of `main.tex`) transfers **rigorously and verbatim in asymptotic strength** to unequal-degree Strong Binary Goldbach $(P, Q) \in \mathcal{P}_n \times \mathcal{P}_{n-1}$, $P + Q = H \in \mathcal{H}_n(q)$, for **every fixed prime power $q \ge 2$ (even AND odd)**:

$$\limsup_{n\to\infty} \sup_{H \in \mathcal{H}_n(q)} \left|\frac{n(n-1)\, G_n(q; H)}{q^{n-1}\, \mathfrak{S}_q(H)} - 1\right| \;\le\; C_0^{\mathrm{GB}}(q)\Bigl(\delta^{\frac{3}{2}-\sqrt{2}}\log(1/\delta) + e^{-0.03/\delta}\Bigr) + \limsup_{n\to\infty} \sup_{H \in \mathcal{H}_n(q)} \frac{n(n-1)\, \bigl|K_H^{\mathrm{GB}}(w_{\mathrm{lo}}^{\mathrm{sm}})\bigr|}{\mathfrak{S}_q(H)}.$$

Five genuine structural nuances distinguish Strong Binary Goldbach from twin primes and have been explicitly audited and resolved with zero handwaving:
1. **Admissibility & Finite-$n$ Poisson Zeros (no local obstruction for $q \ge 3$):** For $q = 2$, admissibility is $T(T+1) \mid H$, with **zero** missing admissible targets for every $3 \le n \le 13$. For $q \ge 3$, **every** $H \in \mathcal{M}_n$ is locally admissible (since $|R| - 2 \ge q - 2 \ge 1$ for all $R \in \mathcal{P}$). At tiny degrees ($n \in \{3, 4, 5, 6\}$ in $\mathbb{F}_3[T]$ and $n \in \{3, 4\}$ in $\mathbb{F}_4[T]$), small-mean Poisson fluctuations (and pigeonhole $|\mathcal{P}_3||\mathcal{P}_2| = 24 < 27 = |\mathcal{M}_3|$ at $q=3, n=3$) produce isolated zeros, which disappear completely for $n \ge 7$ in $\mathbb{F}_3[T]$, $n \ge 5$ in $\mathbb{F}_4[T]$, and $n \ge 3$ in $\mathbb{F}_2[T], \mathbb{F}_5[T]$.
2. **Degree-Saturation Edge Case $\deg \operatorname{rad}(H) = n$ on $\mathcal{M}_{n-1}$:** Unlike twin primes ($\deg h < n$), here $\deg H = n$ while $F \in \mathcal{M}_{n-1}$, so squarefree $H$ has divisor $C = H$ of degree $n > n - 1$. We prove that the Möbius identity $J_H(F) = \sum_{C \mid \operatorname{rad}(H)} \mu(C) \mathbf{1}_{C \mid F}$ remains exact on $\mathcal{M}_{n-1}$, and $\Pr_{F \in \mathcal{M}_{n-1}}[C \mid F] = 0 \le |C|^{-1}$ for $\deg C = n$, so the $C$-truncation tail bound $q^{-0.0004 n + o_q(n)} \ll_q q^{-0.00035 n}$ holds unconditionally. Moreover, $\gcd(P, H) = \gcd(Q, H) = 1$ holds automatically for every $(P, Q) \in \mathcal{P}_n \times \mathcal{P}_{n-1}$ with $P + Q = H$.
3. **Reciprocal-Energy Corner Shift ($s = n - 1 - i - t$):** Working on $F \in \mathcal{M}_{n-1}$ shifts $b := i + j + t - (n - 1) \le \frac{3}{1250}n + 1$ by $+1$. Every asymptotic decay rate in `Prop 2.3` is **strictly preserved**: Type I net exponent $= -\frac{2403}{20000}n + \frac{3}{2} < -0.12 n$; Type II injectivity margin $= \frac{2417}{20000}n - 1 > 0$ ($n \ge 9$); Type II net exponent $= -\frac{2263}{80000}n + 1 < -0.028 n$; smooth-splice CRT margin $= \frac{1}{5000}n - 1 > 0$ ($n \ge 5000$).
4. **Depth-1 Hayes $L$-Functions & Pure Short-Interval Cancellation:** For $\psi_\infty(A) := \psi_0([T^{\deg A - 1}] A)$, complete multiplicativity yields $L(u, \psi_\infty) \equiv 1$ identically whenever $\psi_\infty \neq 1$, giving $\sum_{G \in \mathcal{I}_1(H)} \Lambda(G) = q^{n-1}$ **exactly** (explaining why $\mathfrak{S}_q^{\mathrm{GB}}(H) = \mathfrak{S}_q(H)$ has **no** $\infty$-factor). For every primitive $\chi^* \bmod M_1$ ($\deg M_1 \ge 1$) and $\psi_\infty \neq 1$, $L(u, \chi^* \psi_\infty)$ is a polynomial of degree $\deg M_1$ with all inverse roots $|\alpha| = q^{1/2}$ (no trivial root $\alpha_0 = 1$). Hence $|\sum_{G \in \mathcal{M}_d} \chi(G)\psi_\infty(G)\Lambda(G)| \le (\deg M) q^{d/2} + 1$ uniformly across **all** $q\phi(M) - 1$ non-principal pairs $(\chi \bmod M, \psi_\infty) \neq (\chi_0, 1)$, including $(\chi_0, \psi_\infty)$ with $M = 1$ or $M \neq 1$.
5. **Asymmetric Smooth-Collar Terms A & B:** Term A ($F \in \mathcal{M}_{n-1}$) uses standard Dirichlet Weil RH; Term B ($G \in \mathcal{I}_1(H)$) uses exact CRT on $\mathcal{I}_1(H)$ in Case 2 ($\deg M_{\mathrm{tot}} \le \frac{11}{250}n = 0.044 n < n - 1$) and the full product-character Hayes expansion over $(\chi \bmod M, \psi_\infty)$ in Case 1, achieving the identical non-principal saving $O_{q,g,\delta}(q^{-0.27 n})$ (exponent $-\frac{139}{500}n = -0.278 n$) and exact principal normalization $\frac{1}{q^{n-1}}\cdot\frac{1}{q\phi(M)}\cdot q^N = \frac{1}{|U_{\mathrm{sm}}|\phi(M)}$.

---

## 1. Admissibility, Exact Singular Series $\mathfrak{S}_q^{\mathrm{GB}}(H) = \mathfrak{S}_q(H)$, and Exhaustive Prime Counts

### 1.1 Bijection to the Depth-1 Short Interval $\mathcal{I}_1(H)$ and Automatic Coprimality

Fix a prime power $q = p^a \ge 2$ and an integer $n \ge 3$. For any $H \in \mathcal{M}_n$, put $F := Q \in \mathcal{M}_{n-1}$ and $G := H - F \in \mathcal{M}_n$. Since $\operatorname{lc}(H) = \operatorname{lc}(F) = 1$, writing $c_H := [T^{n-1}] H - 1 \in \mathbb{F}_q$, the involution $F \mapsto H - F$ is a bijection between $\mathcal{M}_{n-1}$ and the depth-$\sigma = 1$ short interval
$$\mathcal{I}_1(H) \;:=\; \bigl\{G \in \mathcal{M}_n : [T^{n-1}] G = c_H\bigr\}, \qquad |\mathcal{I}_1(H)| = q^{n-1}.$$

**Lemma 1.1 (Automatic coprimality and local admissibility).**
1. For every $(P, Q) \in \mathcal{P}_n \times \mathcal{P}_{n-1}$ with $P + Q = H \in \mathcal{M}_n$, we have $\gcd(P, H) = \gcd(Q, H) = 1$.
2. For any irreducible $R \in \mathcal{P}$ and $H \in \mathcal{M}_n$, the number of pairs $(a, b) \in (\mathbb{F}_q[T]/(R))^\times \times (\mathbb{F}_q[T]/(R))^\times$ with $a + b \equiv H \pmod R$ is $|R| - 1$ if $R \mid H$ and $|R| - 2$ if $R \nmid H$. Consequently, a local obstruction occurs if and only if $|R| = 2$ and $R \nmid H$, which happens solely for $q = 2$ and $R \in \{T, T+1\}$.

*Proof.*
(1) Both $P$ and $H$ are monic of degree $n$, so $P \mid H \implies P = H \implies Q = 0$, impossible. If $Q \mid H$, then $Q \mid (H - Q) = P$; since $P \in \mathcal{P}_n$ is irreducible of degree $n > n - 1 = \deg Q$, this is impossible.
(2) For each $a \in (\mathbb{F}_q[T]/(R))^\times$, the residue $b \equiv H - a \pmod R$ is nonzero iff $a \not\equiv H \pmod R$. This forbids $0$ values of $a$ when $R \mid H$ (leaving $|R| - 1$) and $1$ value of $a$ when $R \nmid H$ (leaving $|R| - 2$). Since $|R| \ge q$, $|R| - 2 = 0 \iff q = 2$ and $\deg R = 1$. $\square$

Thus the admissible target set is:
$$\mathcal{H}_n(q) \;:=\; \begin{cases} \{H \in \mathcal{M}_n : T(T+1) \mid H\}, & q = 2, \\ \mathcal{M}_n, & q \ge 3. \end{cases}$$

### 1.2 Proof that $\mathfrak{S}_q^{\mathrm{GB}}(H) = \mathfrak{S}_q(H)$ (No $\infty$-Factor)

Define the finite-place singular series identically to `Prop 2.2` of `main.tex`:
$$\mathfrak{S}_q(H) \;:=\; \prod_{P \in \mathcal{P}} \sigma_H(P), \qquad \sigma_H(P) \;:=\; \begin{cases} \bigl(1 - |P|^{-1}\bigr)^{-1}, & P \mid H, \\ 1 - (|P| - 1)^{-2}, & P \nmid H. \end{cases}$$
Why is there **no** extra factor at $\infty$ in $G_n(q; H) \sim \mathfrak{S}_q(H) \frac{q^{n-1}}{n(n-1)}$?
- By Lemma 3.1 below, every nontrivial depth-1 Hayes character $\psi_\infty(A) = \psi_0([T^{\deg A - 1}] A)$ satisfies $L(u, \psi_\infty) \equiv 1$ identically, so
$$\sum_{G \in \mathcal{I}_1(H)} \Lambda(G) \;=\; \frac{1}{q} \sum_{\psi_\infty} \overline{\psi_0(c_H)} \sum_{G \in \mathcal{M}_n} \psi_\infty(G)\Lambda(G) \;=\; \frac{q^n}{q} \;=\; q^{n-1}$$
**identically** for every $n \ge 1$ and every $c_H \in \mathbb{F}_q$. Removing proper prime powers $P^k \in \mathcal{M}_n$ ($k \ge 2$, at most $O_q(q^{n/2})$) gives $\#(\mathcal{P}_n \cap \mathcal{I}_1(H)) = \frac{q^{n-1}}{n} + O_q(q^{n/2}/n)$.
- Thus the density of irreducibles inside the depth-1 interval $\mathcal{I}_1(H)$ is $\frac{1}{n} + O_q(q^{1-n/2}/n)$, identical to all of $\mathcal{M}_n$. The depth-1 constraint reduces the ambient count from $|\mathcal{M}_n| = q^n$ to $|\mathcal{I}_1(H)| = |\mathcal{M}_{n-1}| = q^{n-1}$ without shifting the prime density at $\infty$.
- At every finite prime $P \in \mathcal{P}$, the conditional probability ratio $\frac{\Pr[P \nmid F \text{ and } P \nmid (H - F)]}{\Pr[P \nmid F]\,\Pr[P \nmid G]}$ equals $\frac{1 - |P|^{-1}}{(1 - |P|^{-1})^2} = (1 - |P|^{-1})^{-1}$ when $P \mid H$ and $\frac{1 - 2|P|^{-1}}{(1 - |P|^{-1})^2} = 1 - (|P| - 1)^{-2}$ when $P \nmid H$, identically matching $\sigma_H(P)$.
- Moreover, Proposition 2.2 (`prop:uniform-euler`) transfers verbatim for $\deg H = n$ (line 394 of `main.tex` uses $\#\{P \mid H : \deg P > D_0\} \le \deg H = n$, giving the exact same bound $\sum_{P \mid H} (R/q)^{\deg P} \ll_q n^{1/4}$, $A_H(1,1) = B_H(1) = \mathfrak{S}_q(H)$, $c_q \le \mathfrak{S}_q(H) \ll_q 1 + \log n$, $\mathfrak{S}_2(H) \ge 20/9$, $c_3 > 1/3$, $c_q > 1/2$ for $q \ge 4$, and $\prod_{P \in I} \sigma_H(P) \le \mathfrak{S}_q(H)/c_q$).

### 1.3 Exact Enumeration Results (Suite 1 of `s103_strong_goldbach_smooth_collar.py`)

Verified exact Euler constants: $c_2 \approx 0.832885$ ($\min \mathfrak{S}_2(H) \ge 4 c_2 \approx 3.331541 > 20/9$), $c_3 \approx 0.396107 > 1/3$, $c_4 \approx 0.604076 > 1/2$, $c_5 \approx 0.709553 > 1/2$. Ratio defined as $r(H) := \frac{n(n-1) G_n(q; H)}{q^{n-1} \mathfrak{S}_q(H)}$.

#### $\mathbb{F}_2[T]$ ($3 \le n \le 13$, admissible $H$: $T(T+1) \mid H$; all inadmissible $H$ verified $G_n = 0$)
| $n$ | $|\mathcal{H}_n(2)|$ | Zeros | $\min r$ | $\operatorname{mean} r$ | $\max r$ | $\max |r - 1|$ |
|---:|---:|---:|---:|---:|---:|---:|
| 3 | 2 | 0 | 0.45024 | 0.45024 | 0.45024 | 0.54976 |
| 4 | 4 | 0 | 0.45024 | 0.60032 | 0.90048 | 0.54976 |
| 5 | 8 | 0 | 0.64320 | 0.72360 | 0.75040 | 0.35680 |
| 6 | 16 | 0 | 0.52528 | 0.79965 | 0.96480 | 0.47472 |
| 7 | 32 | 0 | 0.57188 | 0.83576 | 1.18189 | 0.42812 |
| 8 | 64 | 0 | 0.63542 | 0.92507 | 1.10309 | 0.36458 |
| 9 | 128 | 0 | 0.74772 | 0.92393 | 1.06206 | 0.25228 |
| 10 | 256 | 0 | 0.77385 | 0.95230 | 1.17440 | 0.22615 |
| 11 | 512 | 0 | 0.81255 | 0.96616 | 1.15851 | 0.18745 |
| 12 | 1024 | 0 | 0.81175 | 0.98060 | 1.12099 | 0.18825 |
| 13 | 2048 | 0 | 0.80035 | 0.98125 | 1.12505 | 0.19965 |

*Note:* At $n = 13$, $\frac{\pi_2(13)\pi_2(12)}{(2^{13}/13)(2^{12}/12)} = 0.99975 \times 0.98145 = 0.98120$, matching $\operatorname{mean} r = 0.98125$ to $5 \times 10^{-5}$.

#### $\mathbb{F}_3[T]$ ($3 \le n \le 8$, ALL $H \in \mathcal{M}_n$ admissible)
| $n$ | $|\mathcal{H}_n(3)|$ | Zeros | $\min r$ | $\operatorname{mean} r$ | $\max r$ | $\max |r - 1|$ |
|---:|---:|---:|---:|---:|---:|---:|
| 3 | 27 | 8 | 0.00000 | 0.60057 | 1.61831 | 1.00000 |
| 4 | 81 | 6 | 0.00000 | 0.78975 | 1.12203 | 1.00000 |
| 5 | 243 | 12 | 0.00000 | 0.87724 | 1.86232 | 1.00000 |
| 6 | 729 | 1 | 0.00000 | 0.94290 | 1.55623 | 1.00000 |
| 7 | 2187 | 0 | 0.43454 | 0.95341 | 1.59920 | 0.59920 |
| 8 | 6561 | 0 | 0.56486 | 0.98627 | 1.48561 | 0.48561 |

*Honest note on small-$n$ zeros in $\mathbb{F}_3[T]$:* At $n=3$, $|\mathcal{P}_3||\mathcal{P}_2| = 8 \times 3 = 24 < 27 = |\mathcal{M}_3|$ forces $\ge 3$ zeros by pigeonhole; for $n=4, 5, 6$, minimum expected counts for linear-root-free $H$ are only $0.89, 1.60, 3.21$, explaining the $6, 12, 1$ Poisson zeros. For $n \ge 7$, **zero** targets are missing and $\operatorname{mean} r \to 0.98627$.

#### $\mathbb{F}_4[T]$ ($3 \le n \le 6$) & Bonus $\mathbb{F}_5[T]$ ($3 \le n \le 5$), ALL $H \in \mathcal{M}_n$ admissible
| Field | $n$ | $|\mathcal{H}_n(q)|$ | Zeros | $\min r$ | $\operatorname{mean} r$ | $\max r$ | $\max |r - 1|$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| $\mathbb{F}_4[T]$ | 3 | 64 | 4 | 0.00000 | 0.70618 | 1.22186 | 1.00000 |
| $\mathbb{F}_4[T]$ | 4 | 256 | 2 | 0.00000 | 0.87893 | 2.16308 | 1.16308 |
| $\mathbb{F}_4[T]$ | 5 | 1024 | 0 | 0.51681 | 0.93377 | 1.55044 | 0.55044 |
| $\mathbb{F}_4[T]$ | 6 | 4096 | 0 | 0.33798 | 0.97758 | 1.35264 | 0.66202 |
| $\mathbb{F}_5[T]$ | 3 | 125 | 0 | 0.33551 | 0.76933 | 1.34205 | 0.66449 |
| $\mathbb{F}_5[T]$ | 4 | 625 | 0 | 0.50327 | 0.92165 | 1.30850 | 0.49673 |
| $\mathbb{F}_5[T]$ | 5 | 3125 | 0 | 0.60020 | 0.95845 | 1.24326 | 0.39980 |

---

## 2. Uniform CRT on $\mathcal{M}_{n-1}$ & $\mathcal{I}_1(H)$, and the Reciprocal-Energy Corner (`Prop 2.3` Analogue)

### 2.1 Exact CRT on $\mathcal{I}_1(H)$ and the $\deg \operatorname{rad}(H) = n$ Edge Case

**Lemma 2.1 (Exact CRT on $\mathcal{I}_1(H)$).**
For every $H \in \mathcal{M}_n$, every monic $M \in \mathbb{F}_q[T]^+$ with $\deg M \le n - 1$, and every residue class $R \in \mathbb{F}_q[T]/(M)$,
$$\Pr_{G \in \mathcal{I}_1(H)}\bigl[G \equiv R \pmod M\bigr] \;=\; \frac{1}{|M|}.$$

*Proof.* Elements of $\mathcal{I}_1(H)$ have the unique form $G = T^n + c_H T^{n-1} + W$ with $W \in V_{n-1}$. Thus $G \equiv R \pmod M \iff W \equiv R - T^n - c_H T^{n-1} \pmod M$. Because $\deg M \le n - 1$, the $\mathbb{F}_q$-linear reduction map $V_{n-1} \to \mathbb{F}_q[T]/(M)$ is surjective with kernel of dimension $(n - 1) - \deg M$, giving exactly $q^{n - 1 - \deg M}$ solutions out of $q^{n-1}$. (Conversely, at $\deg M = n$, equidistribution fails sharply: a monic $M \in \mathcal{M}_n$ has $1$ multiple in $\mathcal{I}_1(H)$ if $[T^{n-1}] M = c_H$ and $0$ otherwise.) $\square$

### 2.2 Reciprocal-Energy Corner Proposition (`Prop 2.3` Analogue)

**Proposition 2.2 (Uniform CRT & reciprocal-energy corner for Strong Goldbach).**
Fix a prime power $q \ge 2$ and set $t_0 := \lfloor 0.0004 n \rfloor$. For all sufficiently large $n$, every $H \in \mathcal{H}_n(q)$, and every pair $(i, j) \in \mathbb{Z}_{\ge 0}^2$ satisfying either
$$i + j + t_0 \;\le\; n - 1 \qquad\text{or}\qquad \left|i - \frac{n}{2}\right| \;\le\; 0.001 n \quad\text{and}\quad \left|j - \frac{n}{2}\right| \;\le\; 0.001 n,$$
we have
$$\E_{F \in \mathcal{M}_{n-1}}\!\bigl[J_H(F)\, M_i(F)\, M_j(H - F)\bigr] \;=\; [z^i v^j]\bigl((1 - z)(1 - v) A_H(z, v)\bigr) + O_q\!\left(q^{-0.00035 n}\right).$$

*Proof (complete check of every difference from `main.tex` Prop 2.3).*
1. **Coprimality & $C$-truncation (including $\deg \operatorname{rad}(H) = n$):** On $J_H(F) = 1$, $\gcd(F, H - F) = \gcd(F, H) = 1$, so any $D \mid F$ and $E \mid (H - F)$ automatically satisfy $\gcd(DE, H) = \gcd(D, E) = 1$. Expanding $J_H(F) = \sum_{C \mid \operatorname{rad}(H)} \mu(C) \mathbf{1}_{C \mid F}$ is exact on every nonzero $F \in \mathcal{M}_{n-1}$. For every $C \mid \operatorname{rad}(H)$,
$$\Pr_{F \in \mathcal{M}_{n-1}}[C \mid F] \;=\; \begin{cases} |C|^{-1}, & \deg C \le n - 1, \\ 0 \le |C|^{-1}, & \deg C = n. \end{cases}$$
Hence truncating at $\deg C \le t_0$ discards a tail of modulus at most $\tau_{\max}^2 \tau(\operatorname{rad}(H)) q^{-t_0} = q^{-0.0004 n + o_q(n)} \ll_q q^{-0.00035 n}$, matching the ideal-side truncation tail.
2. **Exact CRT range ($i + j + t_0 \le n - 1$):** For $C \mid \operatorname{rad}(H)$ with $\deg C = t \le t_0$, $D \in \mathcal{M}_i$, $E \in \mathcal{M}_j$ with $\gcd(DE, H) = \gcd(D, E) = 1$, we write $F = D C V$ with $V \in \mathcal{M}_s$, where $s := (n - 1) - i - t$. Then $E \mid (H - D C V)$ is equivalent to
$$V \;\equiv\; \frac{H}{C}\, D^{-1} \pmod E.$$
(Sign is $+H/C$, invertible mod $E$ in every characteristic.) When $i + j + t \le n - 1$, $s \ge j$, so CRT gives exactly $q^{s - j}$ solutions $V \in \mathcal{M}_s$. Normalizing by $|\mathcal{M}_{n-1}|^{-1} = q^{-(n-1)}$ yields $q^{s - j - (n - 1)} = q^{-t - i - j} = |C|^{-1} q^{-i - j}$, reproducing the truncated ideal coefficient identically.
3. **Corner regime ($|i - n/2|, |j - n/2| \le 0.001 n$, $i + j + t > n - 1$):** Set
$$b \;:=\; i + j + t - (n - 1) \;=\; j - s \;>\; 0, \qquad 1 \;\le\; b \;\le\; \frac{3}{1250} n + 1 \;=\; 0.0024 n + 1.$$
By additive character orthogonality modulo $E$ with $e_E(x) := \zeta_p^{\operatorname{Tr}_{\mathbb{F}_q/\mathbb{F}_p}([T^{-1}](x/E))}$ (non-degenerate even when $p \mid a$, e.g. $\mathbb{F}_4$ where $\operatorname{Tr}(1) = 0$),
$$\#\bigl\{V \in \mathcal{M}_s : V \equiv (H/C) D^{-1} \pmod E\bigr\} \;=\; q^{-b} \sum_{\eta \in V_b} e_E(\eta T^s)\, e_E\!\left(-\frac{\eta(H/C)}{D}\right).$$
The $\eta = 0$ term gives $q^{-b} / q^{n-1} = q^{-i-j-t} = |C|^{-1} q^{-i-j}$, matching the ideal main term. For $\eta \neq 0$, normalizing by $q^{-(n-1)} q^{-b} = q^{-i - j - t}$ gives the exact same bilinear sum $\mathcal{S}(C, \eta)$ as `main.tex` (523) (with $H/C$ in place of $h/C$). Heath-Brown order-2 decomposition of $\mu(D)$ yields exact `Fraction` exponents:
   - **Type I ($v \ge \frac{3}{4}i \ge \frac{1497}{4000}n = 0.37425 n < j$):** Per-$\eta$ Weil Kloosterman bound has exponent $\frac{j}{2} + \frac{b}{2} - \min(v, j) \le \frac{501}{2000}n + \frac{3}{2500}n + \frac{1}{2} - \frac{1497}{4000}n = -\frac{2451}{20000}n + \frac{1}{2} = -0.12255 n + 0.5$. Summing over $q^b \le q \cdot q^{\frac{3}{1250}n}$ frequencies gives net exponent $-\frac{2403}{20000}n + \frac{3}{2} = -0.12015 n + 1.5 < -0.12 n$.
   - **Type II ($u, v \in [\frac{1}{4}i, \frac{3}{4}i]$):** Setting $R := E / \gcd(E, \eta)$,
     $$\deg R - v \;\ge\; (j - b) - \frac{3}{4} i \;\ge\; \left(\frac{499}{1000} - \frac{3}{1250} - \frac{1503}{4000}\right) n - 1 \;=\; \frac{2417}{20000} n - 1 \;=\; 0.12085 n - 1 \;>\; 0 \quad (n \ge 9),$$
     so $V \mapsto V^{-1} \bmod R$ is injective. The fourth-moment rational-diagonal + off-diagonal bound gives $\max(j - i - u, -v) \le (\frac{1}{500} - \frac{499}{4000}) n = -\frac{491}{4000} n = -0.12275 n$, fourth root $-\frac{491}{16000}n = -0.0306875 n$. Summing over $q^b \le q \cdot q^{\frac{3}{1250}n}$ frequencies gives net exponent $-\frac{2263}{80000}n + 1 = -0.0282875 n + 1 < -0.028 n$.

Both nonzero-frequency errors are $O_q(q^{-0.028 n})$, absorbed into the $C$-truncation tail $O_q(q^{-0.00035 n})$. $\square$

---

## 3. Depth-1 Hayes Characters, Channel 2A/2B, and Smooth Outer-Shell Reduction

### 3.1 Complete Multiplicativity & Exact Weil–Rhin Bounds for $(\chi \bmod M, \psi_\infty)$

For any additive character $\psi_0 \in \widehat{\mathbb{F}_q}$, define $\psi_\infty : \mathbb{F}_q[T]^+ \to \mathbb{C}^\times$ by $\psi_\infty(A) := \psi_0(t_1(A))$, where $t_1(1) := 0$ and $t_1(A) := [T^{\deg A - 1}] A$ for $\deg A \ge 1$. Since $t_1(AB) = t_1(A) + t_1(B)$ for all monic $A, B$, $\psi_\infty$ is **completely multiplicative** on $\mathbb{F}_q[T]^+$.

**Lemma 3.1 (Depth-1 Hayes Weil–Rhin bounds across all four character regimes).**
Fix a prime power $q \ge 2$, a monic modulus $M \in \mathcal{M}_m$ ($m \ge 0$), a Dirichlet character $\chi \bmod M$, and a depth-1 Hayes character $\psi_\infty = \psi_0 \circ t_1$.
- **(Case A: $\chi = \chi_0, \psi_\infty = 1$)** $\sum_{G \in \mathcal{M}_d} \chi_0(G) \Lambda(G) = q^d - O(m)$.
- **(Case B: $\chi \neq \chi_0, \psi_\infty = 1$)** Induced by primitive $\chi^* \bmod M_1$ ($1 \le m_1 \le m$): $L(u, \chi^*)$ is a polynomial of degree $\le m_1 - 1$ with inverse roots $|\alpha| = q^{1/2}$ (plus at most one $\alpha_0 = 1$), giving
  $$\left|\sum_{G \in \mathcal{M}_d} \chi(G)\Lambda(G)\right| \;\le\; (m_1 - 1) q^{d/2} + 1 + (m - m_1) \;\le\; (m - 1) q^{d/2} + 1.$$
- **(Case C: $\chi = \chi_0, \psi_\infty \neq 1$, including $M = 1$)** For every $k \ge 1$, $\sum_{A \in \mathcal{M}_k} \psi_\infty(A) = q^{k-1} \sum_{a \in \mathbb{F}_q} \psi_0(a) = 0$. Therefore $L(u, \psi_\infty) \equiv 1$ identically, $\sum_{G \in \mathcal{M}_d} \psi_\infty(G)\Lambda(G) = 0$ identically, and $L(u, \chi_0 \psi_\infty) = \prod_{P \mid M} (1 - \psi_\infty(P) u^{\deg P})$, whence
  $$\left|\sum_{G \in \mathcal{M}_d} \chi_0(G)\psi_\infty(G)\Lambda(G)\right| \;\le\; \sum_{\substack{P \mid M \\ \deg P \mid d}} \deg P \;\le\; m.$$
- **(Case D: $\chi \neq \chi_0, \psi_\infty \neq 1$)** Induced by primitive $\chi^* \bmod M_1$ ($1 \le m_1 \le m$): for every $k \ge m_1 + 1$, writing $A = T^k + a_{k-1} T^{k-1} + R$ ($R \in V_{k-1}$) equidistributes $A \bmod M_1$ at fixed $a_{k-1}$, so $\sum_{A \in \mathcal{M}_k} \chi^*(A)\psi_\infty(A) = 0$. By Weil's RH for curves (Hayes 1965 / Rhin 1972), the global Artin conductor is $M_1 \cdot \infty^2$ of degree $m_1 + 2$, so $L(u, \chi^* \psi_\infty)$ is a polynomial of degree $m_1$ with **all** $m_1$ inverse roots satisfying $|\alpha_j| = q^{1/2}$ (no trivial root at $\infty$). Removing primes $P \mid M, P \nmid M_1$ yields
  $$\left|\sum_{G \in \mathcal{M}_d} \chi(G)\psi_\infty(G)\Lambda(G)\right| \;\le\; m_1 q^{d/2} + (m - m_1) \;\le\; m\, q^{d/2}.$$

In particular, for **every** non-principal pair $(\chi \bmod M, \psi_\infty) \neq (\chi_0, 1)$ (including $M = 1, \psi_\infty \neq 1$),
$$\left|\sum_{G \in \mathcal{M}_d} \chi(G)\,\psi_\infty(G)\,\Lambda(G)\right| \;\le\; (\deg M)\, q^{d/2} + 1.$$

*(Verified numerically in Suite 3 across $\mathbb{F}_2, \mathbb{F}_3, \mathbb{F}_4, \mathbb{F}_5$, including exact $|\tau(\chi^*, \psi_0)| = \sqrt{q}$ for $m_1 = 1$, exact quadratic root moduli $|\alpha_1| = |\alpha_2| = \sqrt{q}$ for $m_1 = 2$, and all Cases B, C, D bounds.)*

### 3.2 Both Channel 2 Estimates (`Lem 2.1` Analogue)

**Lemma 3.2 (Asymmetric Channel 2 per-modulus bounds).**
Fix $q \ge 2$, $n \ge 3$, $H \in \mathcal{H}_n(q)$, and monic $D \in \mathcal{M}_d$, $E \in \mathcal{M}_e$ with $\gcd(DE, H) = 1$, $0 \le d < n - 1$, $0 \le e < n - 1$.
1. **(Channel 2A, depth-1 Hayes Weil–Rhin on $G \in \mathcal{I}_1(H)$):**
   $$\E_{F \in \mathcal{M}_{n-1}}\!\bigl[J_H(F)\,\mathbf{1}_{D \mid F}\, L_n(H - F)\bigr] \;=\; \frac{1}{n\,\phi(D)} + O_q\!\left(\frac{d + 1}{n}\, q^{-n/2} + q^{-n}\right).$$
2. **(Channel 2B, standard Dirichlet Weil RH on $F \in \mathcal{M}_{n-1}$):**
   $$\E_{F \in \mathcal{M}_{n-1}}\!\bigl[J_H(F)\,\mathbf{1}_{E \mid (H - F)}\, L_{n-1}(F)\bigr] \;=\; \frac{1}{(n - 1)\,\phi(E)} + O_q\!\left(\frac{e + 1}{n}\, q^{-(n-1)/2} + q^{-n}\right).$$

*Proof.*
(1) Substituting $G = H - F \in \mathcal{I}_1(H)$ maps $D \mid F$ to $G \equiv H \pmod D$ and $J_H(F)$ to $J_H(G)$. Removing $J_H(G)$ alters $\sum \Lambda(G)$ by at most $\sum_{P \mid H} \deg P \le \deg H = n$, error $\le q^{-(n-1)}$ after dividing by $n q^{n-1}$. Expanding $\mathbf{1}_{G \in \mathcal{I}_1(H)} \mathbf{1}_{G \equiv H \pmod D}$ over all $q \phi(D)$ pairs $(\chi \bmod D, \psi_\infty)$ gives main term $\frac{q^n - O(d)}{q\phi(D) \cdot n q^{n-1}} = \frac{1}{n\phi(D)} + O_q(q^{-n})$ from $(\chi_0, 1)$, and non-principal error $\le \frac{d q^{n/2} + 1}{n q^{n-1}} = O_q(\frac{d+1}{n} q^{-n/2})$ from Lemma 3.1.
(2) Here $E \mid (H - F) \iff F \equiv H \pmod E$ on full $\mathcal{M}_{n-1}$. Removing $J_H(F)$ alters $\sum \Lambda(F)$ by at most $\sum_{P \mid H} \deg P \le n$, error $\le \frac{n}{(n-1)q^{n-1}} \le 2 q^{-(n-1)}$. Orthogonality mod $E$ and Case B of Lemma 3.1 give main term $\frac{1}{(n-1)\phi(E)}$ and error $O_q(\frac{e+1}{n} q^{-(n-1)/2} + q^{-n})$. $\square$

Summing Channel 2A over $d < (\frac{1}{2} - \delta)(n - 1)$ incurs total error $\ll_q q^{(\frac{1}{2}-\delta)(n-1) - n/2} \ll_q q^{-\delta n}$, and summing Channel 2B over $e < (\frac{1}{2} - \delta)n$ incurs total error $\ll_q q^{(\frac{1}{2}-\delta)n - (n-1)/2} = q^{1/2} q^{-\delta n} \ll_q q^{-\delta n}$. One-dimensional summation by parts against $\Delta_{n-1} w_{\mathrm{lo}}^{\mathrm{sm}}(d)$ (in 2A) and $\Delta_n w_{\mathrm{lo}}^{\mathrm{sm}}(e)$ (in 2B) gives:
$$\E_{F \in \mathcal{M}_{n-1}}\!\bigl[J_H(F)\, M_{\mathrm{lo}}^{\mathrm{sm}, n-1}(F)\, L_n(H - F)\bigr] \;=\; \frac{\mathfrak{S}_q(H)}{n(n-1)} + O_q(q^{-\delta n}),$$
$$\E_{F \in \mathcal{M}_{n-1}}\!\bigl[J_H(F)\, L_{n-1}(F)\, M_{\mathrm{lo}}^{\mathrm{sm}, n}(H - F)\bigr] \;=\; \frac{\mathfrak{S}_q(H)}{n(n-1)} + O_q(q^{-\delta n}).$$

### 3.3 Smooth Outer-Shell Reduction at Scales $(n - 1, n)$ (`Prop 3.3` Analogue)

Using $L_k = M_{\mathrm{lo}}^{\mathrm{sm}, k} - \Gamma_{\mathrm{lo}}^{\mathrm{sm}, k} + H_\delta^{\mathrm{sm}, k}$ at $k = n - 1$ (for $F$) and $k = n$ (for $G = H - F$), Channel 1 evaluates by 2D summation by parts and Proposition 2.2 to
$$\E_{F \in \mathcal{M}_{n-1}}\!\bigl[J_H(F)\, M_{\mathrm{lo}}^{\mathrm{sm}, n-1}(F)\, M_{\mathrm{lo}}^{\mathrm{sm}, n}(H - F)\bigr] \;=\; \frac{A_H(1, 1)}{n(n-1)} + O_q(n^2 q^{-0.00035 n}) \;=\; \frac{\mathfrak{S}_q(H)}{n(n-1)} + O_q(q^{-\delta n}).$$
Both mixed terms $\E[J_H M_{\mathrm{lo}}^{\mathrm{sm}, n-1}(F) \Gamma_{\mathrm{lo}}^{\mathrm{sm}, n}(G)]$ and $\E[J_H \Gamma_{\mathrm{lo}}^{\mathrm{sm}, n-1}(F) M_{\mathrm{lo}}^{\mathrm{sm}, n}(G)]$ cancel Channel 1 against Channels 2A/2B up to $O_{q,\psi}(q^{-\delta n})$. Inserting $L_k = M_g^k - \Gamma_g^k + M_{w-g}^k - \Gamma_{w-g}^k$ into the two collar cross-terms places:
- $H_\delta^{\mathrm{sm}, n-1}(F) M_g^n(G)$ and $M_g^{n-1}(F) H_\delta^{\mathrm{sm}, n}(G)$ strictly inside exact CRT: $i + j + t_0 < (0.5001 + 0.4993 + 0.0004)n = \frac{4999}{5000}n \le n - 1$ for $n \ge 5000$ (margin $\frac{1}{5000}n - 1 > 0$), giving $O_{q,g,\psi}(n^2 q^{-0.00035 n})$;
- $H_\delta^{\mathrm{sm}, n-1} H_\delta^{\mathrm{sm}, n}$, $H_\delta^{\mathrm{sm}, n-1} M_{w-g}^n$, $H_\delta^{\mathrm{sm}, n-1} \Gamma_{w-g}^n$, $M_{w-g}^{n-1} H_\delta^{\mathrm{sm}, n}$, and $\Gamma_{w-g}^{n-1} H_\delta^{\mathrm{sm}, n}$ strictly inside the corner $[0.499 n, 0.501 n]^2$ (for $n \ge 500$), giving $O_{q,g,\psi}(n^2 q^{-0.00035 n})$.

**Proposition 3.3 (Smooth outer-shell reduction for Strong Binary Goldbach).**
For fixed $q \ge 2$, $\delta \in (0, 5 \cdot 10^{-5})$, $n \ge n_0(q, \delta)$, and all $H \in \mathcal{H}_n(q)$,
\begin{align*}
\E_{F \in \mathcal{M}_{n-1}}\!\bigl[J_H(F)\, L_{n-1}(F)\, L_n(H - F)\bigr] \;=\;& \frac{\mathfrak{S}_q(H)}{n(n-1)} + K_H^{\mathrm{GB}}(w_{\mathrm{lo}}^{\mathrm{sm}}) \\
&- \E_{F \in \mathcal{M}_{n-1}}\!\bigl[J_H(F)\, H_\delta^{\mathrm{sm}, n-1}(F)\, \Gamma_g^n(H - F)\bigr] \\
&- \E_{G \in \mathcal{I}_1(H)}\!\bigl[J_H(G)\, H_\delta^{\mathrm{sm}, n}(G)\, \Gamma_g^{n-1}(H - G)\bigr] + O_{q, g, \psi}\!\left(q^{-\delta n}\right),
\end{align*}
where $K_H^{\mathrm{GB}}(w_{\mathrm{lo}}^{\mathrm{sm}}) := \E_{F \in \mathcal{M}_{n-1}}[J_H(F)\, \Gamma_{\mathrm{lo}}^{\mathrm{sm}, n-1}(F)\, \Gamma_{\mathrm{lo}}^{\mathrm{sm}, n}(H - F)]$.

---

## 4. Stratified $L^2$ Smooth-Collar Bounds on Both Asymmetric Terms A & B

Define the two asymmetric collar absolute moments:
$$\mathcal{C}_A(n, H; \delta) \;:=\; \E_{F \in \mathcal{M}_{n-1}}\!\Bigl[J_H(F)\,\bigl|H_\delta^{\mathrm{sm}, n-1}(F)\bigr|\,\bigl|\Gamma_g^n(H - F)\bigr|\Bigr],$$
$$\mathcal{C}_B(n, H; \delta) \;:=\; \E_{G \in \mathcal{I}_1(H)}\!\Bigl[J_H(G)\,\bigl|H_\delta^{\mathrm{sm}, n}(G)\bigr|\,\bigl|\Gamma_g^{n-1}(H - G)\bigr|\Bigr].$$

### 4.1 Exceptional Sets & Fourth-Moment Divisor Bounds

By nonnegativity of $\tau^4$ and $\mathbf{1}_{\mathcal{E}_{\mathrm{exc}}}$ on $\mathcal{I}_1(H) \subset \mathcal{M}_n$ (density $q^{-1}$):
$$\E_{G \in \mathcal{I}_1(H)}[\tau(G)^4] \;\le\; q\,\E_{G \in \mathcal{M}_n}[\tau(G)^4] \;\ll_q\; n^{15}, \qquad \Pr_{G \in \mathcal{I}_1(H)}[G \in \mathcal{E}_{\mathrm{exc}, B}] \;\le\; q\,\Pr_{G \in \mathcal{M}_n}[G \in \mathcal{E}_{\mathrm{exc}, B}] \;\ll_q\; q^{-\delta n / 2}.$$
The corresponding bounds on $\mathcal{M}_{n-1}$ hold directly. By Cauchy–Schwarz, both exceptional sets contribute $O_{q,\delta}(q^{-0.2 \delta n})$.

### 4.2 Term A ($\mathcal{C}_A$: $F \in \mathcal{M}_{n-1}$, $Y = H - F \in \mathcal{M}_n$)

Put $m := n - 1$ and $y_A := \delta m$.
- **Case 2 ($\deg U_{\mathrm{sm}} > 0.40 m$):** Next-fit packing ($D_F \mid F$ with $\deg D_F \le 0.01 m$; $D_Y \mid Y$ with $\deg D_Y \le 0.01 n$) and merged + upper dyadic Bonferroni sieves ($\deg E_{\min}, \deg E_Y \le 0.012 n$) produce pairwise coprime moduli of total degree
  $$\deg(D_F D_Y E_{\min} E_Y) \;\le\; 0.01(n-1) + 0.01 n + 0.012 n + 0.012 n \;<\; 0.044 n \;<\; n - 1.$$
  Exact CRT on $\mathcal{M}_{n-1}$ yields $\mathcal{C}_{A, 2}(n, H; \delta) \ll_{q,g,\psi} \frac{\mathfrak{S}_q(H)}{n(n-1)} e^{-0.03/\delta}$.
- **Case 1 ($\deg U_{\mathrm{sm}} \le 0.40 m$, $M_A := m - \deg U_{\mathrm{sm}} \ge 0.60 m$):** Standard Dirichlet character orthogonality mod $M = D E$ ($\deg M \le 0.022 n$, $(M, U_{\mathrm{sm}} H) = 1$) gives non-principal saving $O_{q,g,\delta}(q^{(0.022 n - 0.30(n-1) + o_q(n))}) = O_{q,g,\delta}(q^{-0.27 n})$. The principal character $\chi_0 \bmod M$ yields Mertens factor $\frac{1+|t|}{n}\mathfrak{S}_q(H)$ from $z_Y = \lfloor \frac{n}{1000(1+|t|)} \rfloor$, while the stratified $L^2$ sum at degree $m = n - 1$ (`Lem 4.2`–`Thm 4.5`) yields $\frac{1}{n-1}\delta^{\frac{3}{2}-\sqrt{2}}\log(1/\delta)$, combining to
  $$\mathcal{C}_{A, 1}(n, H; \delta) \;\ll_{q, g, \psi}\; \frac{\mathfrak{S}_q(H)}{n(n-1)}\,\delta^{\frac{3}{2}-\sqrt{2}}\log(1/\delta) + O_{q,g,\delta}\!\left(\frac{\mathfrak{S}_q(H)}{n(n-1)}\,q^{-0.2 \delta n}\right).$$

### 4.3 Term B ($\mathcal{C}_B$: Depth-1 Short Interval $G \in \mathcal{I}_1(H) \subset \mathcal{M}_n$, $Y = H - G \in \mathcal{M}_{n-1}$)

Put $y_B := \delta n$.
- **Case 2 ($\deg U_{\mathrm{sm}} > 0.40 n$) — Exact CRT on $\mathcal{I}_1(H)$:** Next-fit packing ($D_G \mid G$ with $\deg D_G \le 0.01 n$; $D_Y \mid Y$ with $\deg D_Y \le 0.01(n-1)$) and merged + upper dyadic Bonferroni sieves ($z_G := \lfloor \frac{\delta n}{1000(1+|\xi|)} \rfloor$, $z_Y := \lfloor \frac{n-1}{1000(1+|t|)} \rfloor$, $\deg E_{\min}, \deg E_Y \le 0.012 n$) yield pairwise coprime moduli of total degree
  $$\deg(D_G D_Y E_{\min} E_Y) \;\le\; 0.01 n + 0.01(n-1) + 0.012 n + 0.012 n \;<\; \frac{11}{250} n \;=\; 0.044 n \;\le\; n - 1 \quad (n \ge 2).$$
  By **Lemma 2.1**, CRT on $\mathcal{I}_1(H)$ is **exact** on every term of the fourfold expansion! Every local expectation $p_P = \E_{G \in \mathcal{I}_1(H)}[X_P(G)]$ and Bonferroni bound is identical to `Prop 3.4`, yielding
  $$\mathcal{C}_{B, 2}(n, H; \delta) \;\ll_{q,g,\psi}\; \frac{\mathfrak{S}_q(H)}{n(n-1)}\, e^{-0.03/\delta}.$$

- **Case 1 ($\deg U_{\mathrm{sm}} \le 0.40 n$, $N := n - \deg U_{\mathrm{sm}} \ge 0.60 n$) — Product-Character Hayes Expansion:**
  1. As in `Prop 4.1`, $r = 1$ vanishes identically since $\operatorname{supp}(\Phi_{\mathrm{sm}}(n\,\cdot)) \subseteq [0.0999, 0.5001]$ whereas $d_1 = N \ge 0.60 n$.
  2. For $Y = H - G \in \mathcal{M}_{n-1}$, on $J_H(G) = 1$ every prime $P \mid U_{\mathrm{sm}} H$ fails to divide $Y$. Next-fit packing + dyadic Bonferroni yields a nonnegative upper sieve $\mathcal{U}_{U_{\mathrm{sm}}, t}(Y)$ supported on $M = D E$ with $(M, U_{\mathrm{sm}} H) = 1$ and $\deg M \le 0.022(n-1) < 0.022 n$.
  3. For each $r \ge 2$, $\mathbf{d} = (d_1, \dots, d_r)$ with $\sum d_i = N$, $d_i \ge \delta n$, and $(M, U_{\mathrm{sm}} H) = 1$, simultaneously expanding $\mathbf{1}_{G \in \mathcal{I}_1(H)} = q^{-1} \sum_{\psi_\infty} \overline{\psi_0(c_H)} \psi_\infty(G)$ and $\mathbf{1}_{M \mid (H - G)} = \phi(M)^{-1} \sum_{\chi \bmod M} \overline{\chi(H)} \chi(G)$, and using complete multiplicativity of both $\chi$ and $\psi_\infty$, gives
     $$\sum_{P_1 \in \mathcal{P}_{d_1}^{(H)}} \cdots \sum_{P_r \in \mathcal{P}_{d_r}^{(H)}} \mathbf{1}_{U_{\mathrm{sm}} P_1 \cdots P_r \in \mathcal{I}_1(H)}\,\mathbf{1}_{M \mid H - U_{\mathrm{sm}} P_1 \cdots P_r} = \frac{1}{q\,\phi(M)} \sum_{\psi_\infty} \sum_{\chi \bmod M} \overline{\psi_0(c_H)}\,\overline{\chi(H)}\,\chi(U_{\mathrm{sm}})\,\psi_\infty(U_{\mathrm{sm}}) \prod_{i=1}^r \left(\sum_{P_i \in \mathcal{P}_{d_i}^{(H)}} \chi(P_i)\,\psi_\infty(P_i)\right).$$
  4. **All $q \phi(M) - 1$ non-principal pairs $(\chi \bmod M, \psi_\infty) \neq (\chi_0, 1)$** (explicitly including $\chi = \chi_0, \psi_\infty \neq 1$, even when $M = 1$!): by Lemma 3.1, subtracting prime powers $k \ge 2$ ($\le 2 q^{d_i/2}$) and primes $P \mid M H$ ($\le (\deg M + n)/d_i$) gives, for all large $n$,
     $$\left|\sum_{P_i \in \mathcal{P}_{d_i}^{(H)}} \chi(P_i)\,\psi_\infty(P_i)\right| \;\le\; \frac{\deg M + 2}{d_i}\, q^{d_i/2} + \frac{1 + \deg M + n}{d_i} \;\le\; \frac{2}{\delta}\, q^{d_i/2}.$$
     Multiplying over $i = 1, \dots, r$ yields $(2/\delta)^r q^{N/2}$. Averaging over $(\chi, \psi_\infty)$ with $(q\phi(M))^{-1}$, summing over $\deg M \le 0.022 n$, $\deg U_{\mathrm{sm}} = n - N \le 0.40 n$, and $\le n^{1/\delta}$ tuples $\mathbf{d}$, and dividing by $|\mathcal{I}_1(H)| = q^{n-1} = q^{-1} q^{\deg U_{\mathrm{sm}}} q^N$ cancels $q^{\deg U_{\mathrm{sm}}}$ and leaves total non-principal error
     $$O_{q, g, \delta}\!\left(q \cdot q^{\left(\frac{11}{500} - \frac{3}{10} + o_q(1)\right)n}\right) \;=\; O_{q, g, \delta}\!\left(q^{-\frac{139}{500} n + o_q(n)}\right) \;=\; O_{q, g, \delta}\!\left(q^{-0.27 n}\right).$$
  5. **The unique principal pair $(\chi_0 \bmod M, \psi_\infty = 1)$:** Dividing the prefactor $\frac{1}{q\phi(M)}$ by $|\mathcal{I}_1(H)| = q^{n-1}$ gives $\frac{1}{q^n \phi(M)}$, so $\frac{q^N}{q^n \phi(M)} = \frac{1}{|U_{\mathrm{sm}}|\,\phi(M)}$ with **zero** extra factor of $q$. Cross-terms with $\omega_{d_i}(M)$ are $O_{q,g,\delta}(q^{-0.2 \delta n})$ in $L^1$. The leading $M = DE$ sieve sum yields $\ll_q (|U_{\mathrm{sm}}|/\phi(U_{\mathrm{sm}}))^2 \frac{1+|t|}{n-1}\mathfrak{S}_q(H)$ (from $z_Y$ at scale $n-1$), and the stratified $L^2$ sum at scale $n$ (`Thm 4.5`) yields $\ll_{q,\psi} \frac{1}{n}\delta^{\frac{3}{2}-\sqrt{2}}\log(1/\delta)$, giving
     $$\mathcal{C}_{B, 1}(n, H; \delta) \;\ll_{q, g, \psi}\; \frac{\mathfrak{S}_q(H)}{n(n-1)}\,\delta^{\frac{3}{2}-\sqrt{2}}\log(1/\delta) + O_{q,g,\delta}\!\left(\frac{\mathfrak{S}_q(H)}{n(n-1)}\,q^{-0.2 \delta n}\right).$$

### 4.4 Final Main Theorem (`Thm 1.2` Analogue for Strong Binary Goldbach)

Passing from $G_n(q; H)/q^{n-1}$ to $\E_{F \in \mathcal{M}_{n-1}}[J_H(F) L_{n-1}(F) L_n(H - F)]$ incurs only proper prime-power errors $\ll_q q^{n/2} / q^{n-1} = O_q(q^{-n/2})$ (using Lemma 1.1(1) for automatic coprimality). Combining Proposition 3.3 with the bounds on $\mathcal{C}_A$ and $\mathcal{C}_B$ and taking $\limsup_{n\to\infty} \sup_{H \in \mathcal{H}_n(q)}$ proves:

**Theorem 4.1 (Characteristic-Independent Smooth-Collar Reduction for Unequal-Degree Strong Binary Goldbach).**
*For every fixed prime power $q = p^a \ge 2$ (even or odd), there exists a constant $C_0^{\mathrm{GB}}(q) > 0$ depending only on $q$ such that for every fixed $\delta \in (0, 5 \cdot 10^{-5})$,*
$$\limsup_{n\to\infty} \sup_{H \in \mathcal{H}_n(q)} \left|\frac{n(n-1)\, G_n(q; H)}{q^{n-1}\, \mathfrak{S}_q(H)} - 1\right| \;\le\; C_0^{\mathrm{GB}}(q)\Bigl(\delta^{\frac{3}{2}-\sqrt{2}}\log(1/\delta) + e^{-0.03/\delta}\Bigr) + \limsup_{n\to\infty} \sup_{H \in \mathcal{H}_n(q)} \frac{n(n-1)\,\bigl|K_H^{\mathrm{GB}}(w_{\mathrm{lo}}^{\mathrm{sm}})\bigr|}{\mathfrak{S}_q(H)}.$$
*In particular, whenever $\lim_{n\to\infty} \sup_{H \in \mathcal{H}_n(q)} \frac{n(n-1)}{\mathfrak{S}_q(H)} |K_H^{\mathrm{GB}}(w_{\mathrm{lo}}^{\mathrm{sm}})| = 0$ holds for every fixed $\delta \in (0, 5 \cdot 10^{-5})$, unequal-degree Strong Binary Goldbach holds asymptotically and uniformly across all $H \in \mathcal{H}_n(q)$.*

---

## 5. Audit Summary of Python 3.14 Verification (`s103_strong_goldbach_smooth_collar.py`)

| Suite | Scope Verified | Non-Vacuous Checks | Status |
|---|---|---:|---|
| **Suite 1** | Local obstructions ($q \in \{2,3,4,5\}$, $\deg R \in \{1,2\}$), Prop 2.2 bounds on $c_q$, exact $G_n(q; H)$ vs $\mathfrak{S}_q(H) q^{n-1}/(n(n-1))$ over $\mathbb{F}_2[T]$ ($3 \le n \le 13$), $\mathbb{F}_3[T]$ ($3 \le n \le 8$), $\mathbb{F}_4[T]$ ($3 \le n \le 6$), $\mathbb{F}_5[T]$ ($3 \le n \le 5$) | 152 | **PASS** |
| **Suite 2** | Exact CRT on $\mathcal{I}_1(H)$ ($\deg M \le n-1$) & sharp failure at $\deg M = n$, exact $J_H$ Möbius expansion & $\Pr[C \mid F] \le |C|^{-1}$ for $\deg \operatorname{rad}(H) = n$, exact Kloosterman character orthogonality over $\mathbb{F}_2, \mathbb{F}_3, \mathbb{F}_4$, exact `Fraction` corner exponent audit | 155 | **PASS** |
| **Suite 3** | Exhaustive $\psi_\infty$ complete multiplicativity ($11{,}406$ monic pairs across $q=2,3,4,5$), exact $\sum_{G \in \mathcal{I}_1(H)} \Lambda(G) = q^{n-1}$, exact $L(u, \chi^* \psi_\infty)$ degrees & $|\alpha| = \sqrt{q}$ roots (deg 1 & 2), Cases B/C/D Weil–Rhin bounds, exact Channel 2A/2B spectral identities, exact asymmetric outer-shell algebraic identity | 64 | **PASS** |
| **Suite 4** | Exact product-character Hayes expansion on $\mathcal{I}_1(H)$ across $\mathbb{F}_2, \mathbb{F}_3, \mathbb{F}_4, \mathbb{F}_5$ (err $< 2 \times 10^{-15}$), exact `Fraction` Case 2 ($0.044 n < n-1$) & Case 1 ($-0.278 n < -0.27 n$) bounds, Bonferroni tail convergence, Lemma 4.2 linear-factor identity, $\frac{3}{2} - \sqrt{2} = 0.085786\dots > 0$ | 19 | **PASS** |
| **TOTAL** | Zero external imports, zero vacuous checks, runtime 5.63s | **390** | **PASS** |
