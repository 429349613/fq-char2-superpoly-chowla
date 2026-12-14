# A small-odd-field construction independent of the long axis

Paper proof and finite tests only. No Lean, no claim of priority. This route
uses the classical finite-field Riemann hypothesis for Dirichlet characters,
not Pellet, shifted Möbius estimates, or large-q asymptotics. The integer
half-sieve in §4 is applied to an explicitly encoded ordinary finite set.
All degree conclusions below concern **subsequences**, not every large n.

## Frozen theorem (internally checked paper argument)

For every sufficiently large **integer** $r$, there exist
$\gg 5^r/(r^{3/2}\log^2 r)$ monic irreducible pairs of degree $5^r-1$
over $\mathbb F_5$ with prescribed difference $T^2+T$.
No large-$q$ limit. No claim for all degrees, $\mathbb F_3$ at this
shift, or all moving targets. Main non-elementary inputs:
[Perret-Gentil, §4, equation (20)](https://arxiv.org/pdf/1903.05491#page=20)
(Weil's Dirichlet RH, used only for the first coefficient over
$\mathbb F_{q^r}$; added imprimitive factors have unit inverse roots),
[Iwaniec, *Acta Arith.* 29 (1976), §2, Theorem 1, pp. 71–72](https://matwbn.icm.edu.pl/ksiazki/aa/aa29/aa2914.pdf)
(lower half-sieve including its explicit $s\downarrow1$ error), and
ordinary PNT and Mertens. The exceptional two-prime tail uses only CRT
and a finite Selberg square. In $\mathbb F_3$ both common and distinct
quadratic reflection centers fail for this shift (§§0,7). The odd
anti-reflection gate in §8 removes even factor counts, not triprimes.

## 0. Frozen tests and results

Write $q=3,5$, $r$ a sufficiently large **integer**, and
$N_r=2(q^r-1)/(q-1)$. For a fixed nonzero polynomial $h$, count monic
irreducible $P$ for which $P+h$ is monic irreducible of the same degree.
The proposed change in coverage is:

* For either field and $h=\lambda(T-u)^{2^j}$, $\lambda\ne0$, $u\in\mathbb F_q$,
  $j\ge0$, there are $\gg q^r/(r^{3/2}\log^2 r)$ pairs at degree
  $n=2^j N_r$. The choice $j=0$ gives all nonconstant linear shifts.
* In $\mathbb F_5$, for $h=aT^2+bT+d$ with $a\ne0$,
  $\Delta=b^2-4ad\ne0$ and $a\Delta$ a square, the same lower bound holds
  at $n=2N_r=5^r-1$. In particular **$h=T^2+T$** is included.
* For constants, a separate elementary construction gives every nonzero
  constant shift at each $n=3\cdot13^j$ over $\mathbb F_3$, respectively
  $n=5\cdot11^j71^k$ over $\mathbb F_5$, $j,k\ge0$.

The two essential falsifiable checks are (i) *one and the same* primitive
determinant must govern both irreducible factors and (ii) the inert-prime
remainder must be smaller than the positive sieve mass on that very
determinant progression. The latter comparison, with $\delta=\log^{-2}r$,
is $\delta^{3/2}=o(\sqrt\delta/\log r)$. Neither criterion is assumed.
The size lower bound stated above is very small relative to $q^n/n^2$.

### Countermodels before construction

1. A necessary condition for $P(T+1)-P(T)=h$ is
   $\sum_{j\in\mathbb F_p}h(T+j)=0$. For $p=3$, $h=T^2+T$ this is $-1$.
   For $h$ a nonzero constant over the prime field, even a solution
   has the values $P(j)=P(0)+jh$ and hence a rational root. For $p=5$,
   the general solution for $T^2+T$ is
   $(T^3-T)/3+A(T^5-T)$. The cubic part alone takes the values
   $0,0,2,3,0$ on the field; constants 1 and 4 pass this *local* test.
   This does not prove irreducibility and we do not impose translation.
2. More strongly, over $\mathbb F_3$ **no common quadratic inner map** $W$
   can work for a quadratic shift with distinct roots over the algebraic
   closure. Indeed write $W=s(T-u)^2+y_0$, and normalize the outer
   polynomials $Q_1,Q_2$ to monic of the same degree $N$ (the common
   leading scalar in $P_i$ is $s^{-N}$). If both $Q_i(W)$ are irreducible,
   then $Q_i$ are irreducible and, for a root $\gamma_i$, both
   $(\gamma_i-y_0)/s$ must be nonsquares in $\mathbb F_{3^N}$ by the
   tower law. Their norms $(-1)^N Q_i(y_0)/s^N$ are nonsquares in
   $\mathbb F_3$, hence are equal. Thus $h(u)=0$; since the difference
   is quadratic in $T$ and a polynomial in $(T-u)^2$, $h$ has a double
   root. This rules out even nontranslation versions of this particular
   device for $\mathbb F_3$, $T^2+T$, not actual twins.
3. A single affine additive polynomial over the base field,
   $\sum a_i T^{q^i}+b$ of degree $q^r$, cannot just be declared
   irreducible for large $r$. If it is separable, Frobenius on its
   roots embeds in $\mathrm{AGL}_r(\mathbb F_q)$. A $q^r$-cycle for
   prime $q$ would force order $q^r$ in $\mathrm{GL}_{r+1}(\mathbb F_q)$,
   but a unipotent there has order at most $q^{\lceil\log_q(r+1)\rceil}$.
   The homogeneous *nonzero kernel* below instead needs a cyclic
   multiplicative orbit of length $q^r-1$.

## 1. One primitive determinant for two rows

Fix $\nu=2$, a nonsquare in both fields, and $\xi^2=\nu$ in $\mathbb F_{q^2}$;
$\xi^q=-\xi$. For a monic polynomial $A(Z)=\sum_{i=0}^r a_i Z^i$
write $A(Z)=E(Z^2)+ZO(Z^2)$, and let $c\in\mathbb F_q^\times$.
Define
\[
 L_\pm(T)=\sum_i a_i T^{q^i}+\xi(T\pm cT^q),\qquad
 C(Y)=\nu(1-c^2Y),\qquad
 H(Y)=(-1)^r(E(Y)^2-Y O(Y)^2-C(Y)).
\]
Then $H$ is monic of degree $r>1$. We will choose $A$ so that $H$ is
primitive (monic irreducible with a multiplicative generator as root).
For $\varphi:x\mapsto x^q$, put $Y=\varphi^2$. The coefficients in
$\mathbb F_{q^2}$ commute with $Y$ and $\varphi z=\bar z\varphi$.
For $U=E+\xi$ and $V=O\pm\xi c$ in $\mathbb F_{q^2}[Y]$,
\[
 (\bar U - V\varphi)(U+V\varphi)
   = \bar U U - V\bar V Y=(-1)^r H(Y).
\]
In particular the sign choice has disappeared and **no second prime
condition** is needed. The nonzero derivative $a_0+\xi$ gives a kernel
of dimension $r$ over $\mathbb F_q$. On it $\varphi^2$ is invertible
and killed by $H$, so primitivity gives one orbit of size $q^r-1$
on the nonzero vectors (a one-dimensional module over $\mathbb F_q[Y]/H$).
Therefore both $L_\pm/T$ are irreducible over $\mathbb F_{q^2}$.
For each choice it differs from its coefficient conjugate. Their product
is irreducible over $\mathbb F_q$ since $\varphi$ swaps the two disjoint
$\varphi^2$-orbits.

Writing $A^\#(X)=\sum_i a_i X^{(q^i-1)/(q-1)}$ gives
\[
 (L_\pm/T)(\overline{L_\pm}/T)=Q_\pm(T^{q-1}),\qquad
 Q_\pm(X)=(A^\#(X))^2-\nu(1\pm c X)^2,\qquad Q_--Q_+=4\nu c X .
\]
Consequently $Q_\pm$ themselves are irreducible of degree $N_r$. Impose
$a_0^2=1$ over $\mathbb F_3$, $a_0^2=4$ over $\mathbb F_5$. Thus
$Q_\pm(0)=2$ and $(-1)^r H(0)=2$, primitive in both base fields.

## 2. Target selection

* Since $N_r$ is even and $Q_\pm(0)=2$ nonsquare, the norm of a
  root is nonsquare. Taking a square root doubles the degree, and
  preserves that same constant term and even degree. Induction proves
  irreducibility of $Q_\pm((T-u)^{2^j})$; use $4\nu c=\lambda$.
* Over $\mathbb F_5$ let $h=aT^2+bT+d$ be as in §0. Choose $s\ne0$
  with $s^{N_r-1}=4\nu c/a$, possible uniquely since $N_r-1$ is odd.
  Put $W=s h/a=s(T+b/(2a))^2+y_0$,
  $y_0=-s\Delta/(4a^2)$. Then $s^{-N_r}Q_\pm(W)$ are monic with
  difference $h$ in the prescribed order. The quadratic character of
  $cy_0$ equals $-\chi(a\Delta)$, so $cy_0\ne\pm1$ under our hypothesis.
  Impose $A(y_0)=0$; then $A^\#(y_0)=0$ since
  $(q^i-1)/(q-1)\equiv i\bmod(q-1)$. Both
  $Q_\pm(y_0)=-2(1\pm c y_0)^2$ are nonsquares. Since $N_r$ is even,
  $(-1)^{N_r} Q_\pm(y_0)/s^{N_r}$ are nonsquares, giving both
  irreducibilities by the same quadratic tower argument.
  For $T^2+T$ take $c=2$, $s=1$, $y_0=1$. In this case substituting
  $T^{2^j}$ further gives shifts $T^{2^{j+1}}+T^{2^j}$ by the constant
  term argument. For the other nonsingular square class of $a\Delta$,
  one of $1\pm cy_0$ vanishes, forcing a square or zero: this scheme
  does **not** cover the other class.
* Different $H$ give different first polynomials: undo the fixed
  substitution (injective on polynomials), recover $(A^\#)^2$ and
  take its unique monic square root. The coefficients recover $A$.

## 3. Norm synthesis as a half-dimensional problem

Fix $B_0=Y$, or $Y(Y-y_0^2)$ if the second condition is imposed.
Require
\[
 H(0)=(-1)^r2,\qquad
 H(y_0^2)=-(-1)^r C(y_0^2)\quad\text{in the second case}.
\]
These are units: $cy_0\ne\pm1$. Write
$G=H+(-1)^r C$. Then $(-1)^rG(0)$ is the prescribed nonzero square.
Call a monic irreducible $\pi\ne Y$ inert if
$\chi((-1)^{\deg\pi}\pi(0))=-1$. Equivalently the class of $Y$ in its
residue field is a nonsquare, by taking the norm. The other primes split
under $Y=Z^2$. Thus the total number of inert factors of $G$ **counted
with multiplicity is even**. The only prime dividing $C$ is split.

If $G$ has no inert prime divisors, for each $\pi\mid G$ choose a monic
factor $F_\pi(Z)$ of $\pi(Z^2)$ of degree $\deg\pi$. Indeed a square
root of the class of $Y$ has exactly that degree, and its two choices
are not Frobenius conjugate over the base, since the square already
has degree $\deg\pi$. Taking $A=\prod_\pi F_\pi^{v_\pi(G)}$ gives
$A(Z)A(-Z)=(-1)^r G(Z^2)$ and hence exactly the prescribed $H$ of §1.
For $\pi=Y-y_0^2$ choose $Z-y_0$, enforcing $A(y_0)=0$.
It remains to count primitive $H$ with these splitting restrictions.

## 4. A uniform primitive sieve, including composite r

Write $Q=q^r$ in §§4–5 only. For $\alpha\in\mathbb F_Q^\times$ put
$H_\alpha(Y)=\prod_{j<r}(Y-\alpha^{q^j})$. Initially **do not** require
$\alpha$ to have degree $r$. Sift out those $\alpha$ which are $\ell$-th
powers for some odd prime $\ell\le r^2$ dividing $Q-1$; denote the
remaining set by $\mathcal U$. Let
\[
 \lambda_r=\prod_{\substack{\ell\mid Q-1,\ \ell\le r^2\\\ell\ {\rm odd}}}
      (1-1/\ell)\gg1/\log r
\]
by the ordinary Mertens estimate. For a squarefree polynomial $B$ containing
$B_0$, $\deg B\le r$, and any unit class $a\bmod B$, we have
\[
 \#\{\alpha\in\mathcal U:H_\alpha\equiv a\bmod B\}
 =\frac{Q\lambda_r}{\Phi(B)}
 +O\left(\frac{Q r^{-10}}{\Phi(B)}
          +e^{O(\log^2 r)} Q^{1/2}\right).                 \tag{4.1}
\]

Here is the justification, so that no independence of the two sieves is
presupposed. For a squarefree product $e$ of the indicated odd primes, detect
$e$-th powers in $\mathbb F_Q^\times$ by $e^{-1}\sum_{\psi^e=1}\psi(\alpha)$.
Detect the progression by orthogonality of $\chi\bmod B$ and lift $\chi$
to $\mathbb F_Q[Y]/B$ by the constant-extension norm. This norm sends
$Y-\alpha$ to $H_\alpha\bmod B$. It is surjective on units: over each
base residue field the tensor product is a product of finite fields
and their individual field norms are surjective. Multiplication by the
character $\psi$ of evaluation at $Y=0$ inserts $\psi(-\alpha)$, equal
to $\psi(\alpha)$ as $\psi$ has odd order. Its only component is at
$Y$, where the lifted $\chi$ has order dividing $q-1=2$ or $4$. Thus
the product is nonprincipal except when both are principal.

For a nonprincipal character modulo $B$ over $\mathbb F_Q$, its sum on
monic linear polynomials is $O(\deg B\sqrt Q)$: this is the first
coefficient of its Dirichlet L-polynomial (inverse root sizes 1 or
$\sqrt Q$, degree at most $\deg B-1$). See [Katz, opening discussion
of squarefree Dirichlet L-functions](https://web.math.princeton.edu/~nmk/dirichlet28.pdf)
and [Perret-Gentil, equation (20)](https://arxiv.org/pdf/1903.05491#page=20)
for the classical Weil input; imprimitive characters add only unit
Euler roots. The principal pair counts $Q+O(\deg B)$, since nonunits
are precisely the excluded linear factors of $B$. Averaging over
characters therefore gives $Q/(e\Phi(B))+O(r\sqrt Q)$ for the joint
test. Upper and lower Bonferroni truncations at adjacent depths near
$100\log r$ use at most $\exp(O(\log^2r))$ terms. The neglected positive
main-term masses are bounded by the tail of
$\sum_j (\sum_{\ell\le r^2}1/\ell)^j/j!$, which is $O(r^{-10})$.
This proves (4.1).

Now take
\[
 \delta=(\log r)^{-2},\qquad z=q^{(1/2-\delta)r},\qquad
 D=q^{(1/2-\delta/2)r},\qquad s=\log D/\log z.
\]
For a squarefree product $M$ of inert polynomials, $M\mid G_\alpha$
imposes the single unit class $H_\alpha\equiv-(-1)^r C\bmod M$;
$M$ is automatically coprime to $B_0$. On the prescribed progression
modulo $B_0$ the sieve density is multiplicative,
$g(\pi)=1/(|\pi|-1)$, where $|\pi|=q^{\deg\pi}$, and
$X=Q\lambda_r/\Phi(B_0)$. To apply the integer theorem literally we
give the embedding details.

### 4a. Ordinary labels with controlled logarithmic first moment

The number of inert primes of degree $d$ is
$M_d=q^d/(2d)+O(q^{d/2})$: count nonzero nonsquares in $\mathbb F_{q^d}$
and remove proper subfields. The same estimate holds for split primes.
Assign each inert prime $\pi$ of degree $d$ a different ordinary prime
label $l(\pi)$, comparable to $q^d$, in such a way that
\[
 \Big|\sum_{\deg\pi=d,\ {\rm inert}}\log(l(\pi)/q^d)\Big|=O(1).
\]
For all sufficiently large $d$ use disjoint intervals
$(a x,\sqrt q x)$, $x=q^d,\ a=1/\sqrt q$. There are more than $M_d$
primes in $(a x,1.3x)$ and more than $M_d$ in $(x,\sqrt q x)$ by
the ordinary prime number theorem: both widths after division by $x$
exceed $(\log q)/2$ for $q=3,5$. The smallest $M_d$ labels have
negative total log offset, as the mean rescaled prime in the first
interval tends to $(a+1.3)/2<1$ and log is concave. The largest
$M_d$ labels have positive total log offset. Slide a window of size
$M_d$ between them; each change is at most $\log q$. Assign the
finitely many initial labels arbitrarily from unused primes.

Set $\omega(l)/l=g(\pi)$ on these labels and 0 elsewhere. Each full
degree contributes $\frac12\log q+O(dq^{-d/2})$ to
$\sum_l(\omega(l)/l)\log l$; incomplete degrees cost $O(1)$ at the
two ends. Replacing $\omega(l)/l$ by $\omega(l)/(l-\omega(l))$ costs
a bounded sum. Thus the two-sided hypothesis $(\Omega_2)$ in
[Iwaniec, *The half dimensional sieve*, Theorem 1, pp. 71–72](https://matwbn.icm.edu.pl/ksiazki/aa/aa29/aa2914.pdf)
holds with fixed constants. Also
$\prod_{l<z}(1-\omega(l)/l)\asymp(\log z)^{-1/2}$.
The matching of the logarithmic moment is important; a bare bounded
ratio of labels would not on its own prove $(\Omega_2)$.

Encode each eligible $\alpha$ by the integer product of labels $<z$
of the distinct inert divisors of $G_\alpha$ and a unique auxiliary
prime $>D$. This makes a set, even for repeated polynomials. Every
squarefree product of labels $d'<D$ has $O(r/\log r)$ factors, by
comparison with the factorial. Hence its corresponding $M$ satisfies
$\deg(B_0 M)\le(1/2+o(1))r<r$, permitting (4.1). In the sum of sieve
remainders the first error in (4.1) is $O(Q r^{-10}\sqrt r)$ using
$\prod_{l<z}(1+g(\pi))\ll\sqrt r$ on the assigned labels. The second
is $\ll D e^{O(\log^2 r)}Q^{1/2}\ll Q r^{-10}$ by the actual **integer**
level $D$. No replacement of $D$ by a polynomial norm is required.

### 4b. Lower bound

For $1\le s\le2$ the lower coefficient in Iwaniec's Theorem 1 is
\[
 \sqrt{e^\gamma/(\pi s)}
 \int_1^s\frac{du}{\sqrt{u(u-1)}} \asymp\sqrt{s-1}\asymp\sqrt\delta
\]
up to an error $O((\log z)^{-c_0})$ for some absolute $c_0>0$.
This error is $o(\sqrt\delta)$ even as $s$ decreases to 1 here.
Consequently the number of surviving $\alpha$ is
$\gg Q/( \sqrt r\log^2 r)$.

## 5. The two omitted tails

**Large odd prime orders.** The norm of $\alpha$ is exactly $2$ by the
progression at $Y=0$, so in a cyclic parametrization its discrete log
is coprime to $q-1$. Only odd primes $\ell>r^2$ dividing $Q-1$ can
still prevent primitivity. Their union accounts for at most
$\sum_\ell (Q-1)/\ell\ll Q/r$ elements, negligible here. The remaining
$\alpha$ are generators, hence of degree $r$; each monic $H$ is counted
exactly $r$ times. We now have $\gg Q/(r^{3/2}\log^2 r)$ distinct primitive
$H$ with no small inert factor on the $G$ side.

**Large inert primes.** A surviving inert factor has degree at least
$r/2-\delta r-O_q(1)$ by label comparison. The parity in §3 forces
exactly two if any, allowing repetition. Thus
$G=S L L'$ with inert $L,L'$ and $S$ split-only, monic of degree
$k\le 2\delta r+O(1)$. For fixed $S$ and
$i=\deg L$ there are $\ll q^i/r$ choices for $L$, and only
$O(\delta r+1)$ choices of $i$. Given $S,L$, let $j=r-k-i\asymp r$.
The two polynomials $U=L'$ and $SLU-(-1)^rC$ must both be irreducible.
There are at most
\[
 \ll \frac{q^j}{r^2}\,B(S),\qquad
 B(S)=\prod_{\pi\mid S}(1-2/|\pi|)^{-1}                        \tag{5.1}
\]
such monic $U$ of degree $j$.

For completeness, in the exact CRT box for $U$ sieve by all primes
$\pi\nmid SLC$ of degree at most $j/32$, discarding two distinct
classes at each, of combined density $g_\pi=2/|\pi|<1$. For any
product of distinct such primes of degree $\le j$ the probability
of simultaneous bad classes is exactly the product of the densities.
For squarefree $d$ on these primes of degree $\le j/2$ set
$h(d)=\prod_{\pi\mid d}g_\pi/(1-g_\pi)$, $G_*=\sum_d h(d)$.
Minimizing the Selberg square is elementary: choose real $\lambda_d$
by downward inversion of
$\sum_{d:f\mid d}g(d)\lambda_d=\mu(f)h(f)/G_*$,
so $\lambda_1=1$. The mean of the square of the corresponding sum
of bad-divisor indicators is $1/G_*$, since
$g([d,e])=g(d)g(e)\sum_{f\mid(d,e)}1/h(f)$. This bounds the sifted
probability. In the full product $\prod(1+h(\pi))$ the normalized
mass is independent Bernoulli with inclusion probability $g_\pi$;
its expected degree is $\le 2\lfloor j/32\rfloor$. Thus a fixed
positive fraction lies below $j/2$ by Markov. Therefore
$1/G_*\ll\prod(1-2/|\pi|)\ll B(S)/j^2$ over the allowed primes,
using the polynomial prime counts (the prime $L$ is above the cutoff,
and $C$ costs a fixed constant). This proves (5.1) without any
distribution theorem for the large prime $L'$.

Finally
\[
 \sum_{\substack{S\ \text{split-only}\\\deg S\le K}}\frac{B(S)}{|S|}
 \le\prod_{\substack{\pi\ \text{split}\\\deg\pi\le K}}
 \left(1+\frac{1}{(1-2/|\pi|)(|\pi|-1)}\right)\ll\sqrt{K+1}
\]
by the split-prime count. On summing (5.1) the total discarded number
of $H$ is $\ll Q r^{-3}(\delta r+1)^{3/2}
\ll Q/(r^{3/2}\log^3 r)$, strictly smaller than the preceding lower
bound. This completes the norm synthesis for every sufficiently large
integer $r$, not just prime $r$. No inference about the missing degrees
between $N_r$ and $N_{r+1}$ follows.

## 6. Constants and direct tests

For $q=3,5$ and $a\ne0$, $T^q-T-a$ is irreducible since the
$q$-Frobenius translates a root by $a$ and its orbit has length $q$.
For $a=1$, reduction of $X^{(q^q-1)/\ell}$ modulo $X^q-X-1$
is not 1 for $\ell=13$ over $\mathbb F_3$ and $\ell=11,71$ over
$\mathbb F_5$ (replay below). The same holds for every $a$ by
scaling a root by $a$. For each such odd $\ell$ the root has full
$\ell$-part of its order in $\mathbb F_{q^q}^{\times}$; it is not an
$\ell$-th power, so adjoining an $\ell$-th root increases the degree
by $\ell$ (all $\ell$-th roots of unity are present). The norm of
the new root is the old root since $\ell$ is odd. Therefore for
each of the same primes it remains a nonpower, and the construction
iterates in arbitrary order. Take two different nonzero $a$ with
the desired difference. This gives the elementary constant towers
in §0. It does not require §§1–5.

Run `python3 -I -B odd-field-construction-replay.py` in this directory.
Finite certificates (low coefficient first):

* $\mathbb F_5$, $r=3,c=2$: $A=(2,0,2,1)$,
  $H=(3,4,1,1)$. The replay independently verifies primitivity,
  both degree-62 $Q$ and both degree-124 $Q(T^2+T)$ by the Frobenius
  irreducibility test. With $a_0=2$, $A(1)=0$, $c=2$, the numbers of
  primitive-determinant $A$ for $r=2,\ldots,6$ are $0,2,7,26,60$.
  The zero at $r=2$ is one reason not to assert all $r$.
  At $r=3$ the replay also checks all 40 good nondegenerate quadratic
  shifts, testing irreducibility directly for the 8 centered cases;
  the other 32 are translates. The 40 excluded cases meet the predicted
  critical-value obstruction for this specific construction.
* $\mathbb F_3$, $r=2,c=1$: $A=(1,0,1)$, $H=(2,1,1)$.
  With $a_0=1,c=1$ the corresponding counts without $A(1)=0$ are
  $1,2,5,14,25$. For the first seed of each $r\le4$, both projective
  polynomials are tested directly and their shared $T^2+T$ composition
  fails as predicted. The remaining large-degree certificates in the
  script use the determinant test, not brute-force factorization.

## 7. The reflection test over F3

In $\mathbb F_3$ let $h=T^2+T=(T-1)^2-1$ and $Z=T^3-T$. Distinct
quadratic reflection centers cannot repair the common-inner failure.
If $P$ is invariant under reflection about $u$, and $P+h$ under
reflection about $v\ne u$, set $a=(v-1)/(u-v)$ and
$P_0=a(T-u)^2$. Then $P_0+h$ is symmetric about $v$.
Subtract the particular pair. The remaining polynomial is fixed by
both reflections, hence by every translation and reflection; thus it
is $A(Z^2)$. If $u=1$ or $v=1$, one member is a polynomial in $Z^2$
alone (a constant can be absorbed). For positive degree this cannot
be irreducible: if its outer square composition were irreducible of
degree $2m$, a root has trace zero, and $T^3-T$ minus that root
splits in $\mathbb F_{3^{2m}}$. Otherwise $\{u,v\}=\{0,2\}$,
$a=1$, and $P_0+h=2(T-v)^2+1$. The two constant values at their
respective centers are $A(0)$ and $A(0)+1$, both nonzero and different.
They cannot satisfy the same required square class for the two equal
outer degrees. This excludes only the indicated reflection scheme at
degrees above two.

An orthogonal odd-degree candidate, **not a solution**, is to put
$Y=T-1$, $U=Y^2$ and $P=YB(Y^2)-(Y^2-1)/2$ for monic $B$ of
degree $m\ge1$. Then $P+h=-P(-Y)$ in the $Y$ coordinate, and their
product is
\[
 P(Y)(P(Y)+h)=-P(Y)P(-Y)
 =Y^2 B(Y^2)^2-(Y^2-1)^2/4=R(Y^2),
\]
where $R(U)=UB(U)^2-(U-1)^2$ (here $4=1$). Irreducibility
of $P$ is equivalent to that of $R$ of degree $2m+1$: in one direction
an odd-degree element and its square generate the same extension; in
the other, a root $\beta$ of irreducible $R$ satisfies
$\beta\ne1$, $B(\beta)\ne0$ and $Y=(\beta-1)/(2B(\beta))$ has
$Y^2=\beta$. This is a testable reduction, not a bound for the
number of prime values of $R$.

A useful additional no-go: the odd candidate cannot be obtained by just
projectivizing a **single** ternary additive polynomial and making a
homogeneous fractional-linear substitution. At degree $M=(3^r-1)/2$
the exponents $e_i=(3^i-1)/2$ of a projectivized additive polynomial
have ternary digits all 1 below position $i$, and $M-e_i$ has the
complementary 1 digits. Thus for any $a,b,c,d$ the polynomial
$(aY+b)^{e_i}(cY+d)^{M-e_i}$ is a product over $j=0,\dots,r-1$
of factors linear in $Y^{3^j}$. No power with a ternary digit 2 occurs,
so its second Hasse derivative vanishes identically. This remains true
under addition and subtraction, even for two different substitutions.
It excludes quadratic differences from this single-projective-layer
construction, and explains why the squared norm in §1 is significant.

## 8. F3 only: a frozen anti-reflection parity gate, not a prime theorem

In §7 take $m=3k$, $B=C^3$ for a monic polynomial $C$ of degree $k$,
and $n=6k+1$. In this paragraph $C$ is unrelated to the linear shift
in §1. Then
\[
 R=U C(U)^6-(U-1)^2,\quad UR'-R=1-U^2 .
\]
For $C(1)\ne0$, $R$ has no roots at $0,1,-1$ and is squarefree.
For its roots $\beta$, $\prod\beta=1$, so
\[
 \operatorname{disc}R=(-1)^{3k}\prod_\beta(1-\beta^2)
 =(-1)^{3k+1}R(1)R(-1),\qquad R(-1)=-1-C(-1)^2 .
\]
Thus requiring $C(-1)=0$ when $k$ is even, and $C(-1)\ne0$ when $k$
is odd, gives discriminant 1. Frobenius acting on the Vandermonde of
the roots then has sign $+1$. As $n$ is odd, every such $R$ has an odd
number of irreducible factors. The opposite gate forces an even number
and excludes **all** irreducibles.

Each factor of $R$ splits under $U=Y^2$ because its nonzero root in
the residue field is $((U-1)/C^3)^2$. For every squarefree $D$ coprime
to $U(U-1)(U+1)$, $\deg D\le k-2$, the fraction of accepted $C$ with
$D\mid R$ is exactly $2^{\omega(D)}/|D|$ if all its primes split,
zero otherwise. Indeed cubing is bijective in the finite residue fields;
take two square roots at each split prime and apply exact CRT with
the two gates. Thus the local sieve still has **dimension one** and
the free distribution level is only $(k-2)/(6k+1)$.
The first failure of a direct transfer is to call this a half-sieve:
there are half as many eligible primes but two classes per prime.
To force primality by mere exclusion would require ruling out
factors of degree at most $n/3$, since three or more factors remain
possible. No such exclusion is obtained here.

Independent finite replay counts for $k=1,\ldots,6$ by squarefree
factor-degree extraction: accepted $1,2,12,18,108,162$;
irreducible $1,2,5,7,27,33$. All opposite-gate cases with $C(1)\ne0$
have even factor count, and the prime $U^2+1$ has exact frequency
$2/9$ for $k\ge4$ in the test. The more general odd-reflection identity
was also checked for every monic $B$ through $m=5$, giving
$2,5,9,25,57$ irreducibles. These counts are not extrapolations.
