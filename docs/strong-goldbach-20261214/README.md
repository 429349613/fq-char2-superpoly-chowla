# Strong Binary Goldbach Extension ($\deg P = n$, $\deg Q = n - 1$, $P + Q = H$) — Working Blueprints (2026-12-14)

This directory archives the working paper-level blueprints and standalone standard-library Python 3.14 verification scripts extending the smooth-collar + characteristic-$2$ compact-box architecture of `paper/even-char-twin-primes/` to **unequal-degree Strong Binary Goldbach**:
$$G_n(q; H) := \#\bigl\{(P, Q) \in \mathcal{P}_n \times \mathcal{P}_{n-1} : P + Q = H\bigr\} \sim \mathfrak{S}_q(H)\,\frac{q^{n-1}}{n(n-1)}$$
uniformly over all admissible monic targets $H \in \mathcal{H}_n(q)$ ($\mathcal{H}_n(2) = \{H \in \mathcal{M}_n : T(T+1) \mid H\}$, $\mathcal{H}_n(q) = \mathcal{M}_n$ for $q = 2^a \ge 4$).

## Contents
- `S101_char2_strong_goldbach.md` & `s101_char2_strong_goldbach.py`: End-to-end blueprint covering Pillar 1 ($\sigma = 1$ short-interval smooth collar), Pillar 2A (Orientations 1 & 2 long axis with trace-pinned $Q_M$ bucketing), Pillar 2B (even-degree Stickelberger–Berlekamp $\infty$-residue formula and opposite-parity low diagonal), and Pillar 2C (4-way Brun thin seam). Verified via `py -3.14 -I -B`: **181,600/181,600 assertions passed (0 failures)**.
- `S103_strong_goldbach_smooth_collar.md` & `s103_strong_goldbach_smooth_collar.py`: Independent Pillar 1 derivation & verification for **all fixed prime powers $q \ge 2$ (even and odd)**, establishing $\mathfrak{S}_q^{\mathrm{GB}}(H) = \mathfrak{S}_q(H)$ (zero $\infty$-factor) and the full $\sigma = 1$ short-interval smooth-collar reduction with exponent $\frac{3}{2} - \sqrt{2}$. Verified via `py -3.14 -I -B`: **390/390 non-vacuous checks passed (0 failures)**.

## Honest Status
- These blueprints are **paper-level working proofs with exhaustive small-degree and exact-rational Python verification**.
- Independent even-row cross-verification (`S102`) and independent hostile red-team audit (`S104`) are still in progress; Lean 4.36 formalization has not yet started for the unequal-degree extension.
