# v1.0.0: uniform twin primes and strong binary Goldbach in characteristic two

This release adds two unconditional Lean 4.36 formalizations over every fixed finite field $K$ of characteristic two (`Part63` and `Part64`), together with the companion bilingual manuscript in [`paper/char2-twin-primes-and-goldbach/`](paper/char2-twin-primes-and-goldbach/).

## What Lean proves

### Part63: uniform moving-shift twin primes and equal-degree Goldbach

Entry point: [`lean/SuperPolyChar2/Part63S94Closed.lean`](lean/SuperPolyChar2/Part63S94Closed.lean), declaration `SuperPolyChar2.Part63.S94Endpoint.even_moving_pairs_and_density`.

For every fixed finite field $K$ of characteristic two:

- Let $\mathcal{J}_n(K)$ be the set of nonzero polynomials $h \in K[T]$ of degree less than $n$ (requiring $T(T + 1) \mid h$ when $|K| = 2$, and unrestricted when $|K| \ge 4$).
- Let $N_n(K; h) = |\{P \in \mathcal{P}_n : P + h \in \mathcal{P}_n\}|$. Then

```math
\lim_{n \to \infty} \sup_{h \in \mathcal{J}_n(K)} \left|\frac{n^2 N_n(K; h)}{|K|^n \mathfrak{S}_K(h)} - 1\right| = 0.
```

- In particular, there exists an $h$-independent threshold $n_{\ast}(K)$ such that every $n \ge n_{\ast}(K)$ and every $h \in \mathcal{J}_n(K)$ admits monic irreducibles $P, Q \in \mathcal{P}_n$ with $P + Q = h$.

### Part64: uniform unequal-degree strong binary Goldbach

Entry point: [`lean/SuperPolyChar2/Part64StrongGoldbach.lean`](lean/SuperPolyChar2/Part64StrongGoldbach.lean) (118 modules).

For every fixed finite field $K$ of characteristic two:

- Let $\mathcal{H}_n(K)$ be the set of monic polynomials $H \in K[T]$ of degree $n$ (requiring $T(T + 1) \mid H$ when $|K| = 2$, and unrestricted when $|K| \ge 4$).
- `SuperPolyChar2.Part64.even_strong_goldbach_asymptotic`: let $G_n(K; H) = |\{(P, Q) \in \mathcal{P}_n \times \mathcal{P}_{n-1} : P + Q = H\}|$. Then

```math
\lim_{n \to \infty} \sup_{H \in \mathcal{H}_n(K)} \left|\frac{n(n - 1) G_n(K; H)}{|K|^{n-1} \mathfrak{S}_K(H)} - 1\right| = 0.
```

- `SuperPolyChar2.Part64.eventually_witnesses_of_uniformLimit`: existence of an $H$-independent threshold $n_{\ast}(K)$ above which every $H \in \mathcal{H}_n(K)$ is a sum $P + Q$ with $(P, Q) \in \mathcal{P}_n \times \mathcal{P}_{n-1}$.
- `strong_goldbach_f2t`: exact binary signature over $\mathbb{F}_2[T]$ ($\exists N_0, \forall F, N_0 \le \deg F \to (X^2 + X) \mid F \to \exists P, Q$ irreducible with $\deg P = \deg F$, $\deg Q < \deg F$, $F = P + Q$).

## Scope and limitations

- The smooth-collar reduction applies to every fixed prime power $q \ge 2$ (even or odd), whereas the compact-box closure is limited to characteristic two. Fixed odd prime powers remain open.
- Both asymptotic theorems are qualitative in $n$, and the existence threshold $n_{\ast}(K)$ is not effective as stated because the proof passes to the limit $\delta \downarrow 0$.
- The proofs are uniform over admissible targets for each fixed $K$, not uniform as $|K|$ grows with $n$.
- `Part63` and `Part64` use an in-library formalization of the character square-root input; they do not close `Part58`'s separate zero-Weil single-wall route.

## Verification

Verified on Lean `v4.36.0` (Mathlib4 commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Char2Chowla` commit `14025b636c5397ba9719350473e1b0e2361b17de`) at Lean verification commit `a304790`:

```sh
cd lean
lake --wfail build SuperPolyChar2 AxiomsCheck
lake env lean SuperPolyChar2/AxiomsCheck.lean
```

- `lake --wfail build SuperPolyChar2 AxiomsCheck`: exit 0, 20,952 build jobs across 1,237 Lean files, 0 warnings, 0 `sorry`, 0 `admit`.
- `lake env lean SuperPolyChar2/AxiomsCheck.lean`: exit 0, 1,423 listed declarations audited (3,372 unique audited declarations across the full build); all audited declarations depend exclusively on `propext`, `Classical.choice`, and `Quot.sound`.
