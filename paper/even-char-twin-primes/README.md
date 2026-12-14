# Uniform Twin Primes over $\mathbb{F}_q[T]$ in Characteristic Two

**Author:** Changlong Du (Independent Researcher, ORCID: `0000-0002-2506-2270`)  
**Date:** 2026-12-14 (Paper-level bilingual manuscript; `LA_h`-free smooth-collar architecture)

## Files
- `main.pdf` / `main.tex`: English manuscript (48 pages; `0` compile errors, `0` warnings, `0` overfull/underfull boxes; online-verified `refs.bib`; cold-read referee pass applied).
- `main_zh.pdf` / `main_zh.tex`: Chinese manuscript (42 pages; strict 1-to-1 structural parity with `main.tex` across all 113 labels, 26 theorem environments, 60 numbered equations, and 263 display blocks).
- `refs.bib`: Shared BibTeX bibliography (`18 OK`, `0 MISMATCH`, `0 NOT FOUND` on Crossref/DataCite).
- `qa/`: `claim_ledger.md`, `notation_map.md`, `talk_outline.md`.

## Main Paper-Level Results
1. **Theorem 1.1 (Uniform twin primes and equal-degree low-degree Goldbach in characteristic two):** For every fixed even prime power $q = 2^a \ge 2$ (down to $\mathbb{F}_2[T]$),
   $$\lim_{n\to\infty}\sup_{h \in \mathcal{J}_n(q)}\left|\frac{n^2 N_n(q;h)}{q^n \mathfrak{S}_q(h)} - 1\right| = 0,$$
   where $\mathcal{J}_n(2) = \{h \in \mathbb{F}_2[T]\setminus\{0\} : \deg h < n,\ T(T+1)\mid h\}$ and $\mathcal{J}_n(q) = \{h \in \mathbb{F}_q[T]\setminus\{0\} : \deg h < n\}$ for $q \ge 4$.
2. **Theorem 1.2 (Characteristic-independent smooth-collar reduction, ALL fixed $q \ge 2$, even and odd):** Using a Gevrey-$G^2$ smooth half-edge collar and stratified $L^2$ analysis (relying only on Weil's RH for curves and 1D Kloosterman bounds), the uniform twin-prime asymptotic for *every* fixed prime power $q \ge 2$ reduces to vanishing of the compact signed box $K_h(w_{\mathrm{lo}}^{\mathrm{sm}})$ on degrees $\le (\frac{1}{2}-\delta)n$, with collar decay $\delta^{\frac{3}{2}-\sqrt{2}}\log(1/\delta) + e^{-0.03/\delta}$.
3. **Theorem 1.3 (Characteristic-two compact-box closure):** For every fixed even $q = 2^a \ge 2$ and $\delta \in (0, 5\cdot 10^{-5})$, $\sup_{h\in\mathcal{J}_n(q)} |K_h(w_{\mathrm{lo}}^{\mathrm{sm}})| \ll_{q,\delta} (\log n)^{32}/n^3$ using only polynomial exponent $B = 5$ in the long-axis estimate (no exponential-saving `LA_h` or profile lock).

## Verification Boundary
- **Paper level:** Full self-contained analytic proof in `main.tex` / `main_zh.tex`, cross-checked by standalone Python 3.14 suites (`100,573` assertions, 0 failures) and an adversarial PDF-only cold-read revision.
- **Lean 4.36 formalization:** Active on this branch (see Section 9 of `main.tex` for exact Tier 1 / Tier 2 scope). End-to-end Lean closure of Theorems 1.1–1.3 is still in progress and is **not** claimed in this paper-only archive commit.
- **Strong Binary Goldbach extension ($\deg P = n, \deg Q = n - 1$):** See `docs/strong-goldbach-20261214/` for the companion blueprints extending this architecture to unequal-degree strong binary Goldbach over every fixed even $q = 2^a \ge 2$.
