# v0.8.1: the actual signed Chen transition at X² + X

This release adds the unconditional Part54C transition theorem over the binary polynomial ring, for the fixed shift `h = X² + X`.

Let `E(n)` denote the absolute difference between the sum of the actual shifted signed Chen weight over degree-`n` monic irreducibles and its scheduled Buchstab sieve sum. The new theorem proves

```text
lim (n² E(n) / 2ⁿ) = 0  as n → ∞.
```

The weight, the cutoffs, and the two sums are the concrete definitions used in the formalization. See [the exact Lean theorem](lean/SuperPolyChar2/Part54CActualTransitionEnd.lean) and [the transition error definition](lean/SuperPolyChar2/Part54CScheduledTransition.lean).

The proof covers the balanced semiprime strip and the rough triple correction. It uses a signed CRT zero-mode calculation and a separate bound for nonzero completion frequencies, including the case where both polynomial boxes are incomplete. The proof is zero-Weil in the sense that it assumes no Weil reciprocal-root input. The required complete local Kloosterman bound uses the native finite-field Hasse theorem already in v0.8.0.

The remaining linearly supported weighted signed main term is open. The parity barrier remains intact: this estimate does not establish unconditional fixed-shift prime pairs, cross the ordinary prime distribution level 0.5207n, or give a distribution theorem for general short boxes. Part56B and other experimental routes are not included.

## Verification

With Lean 4.36 and the pinned dependencies:

```sh
cd lean
lake --wfail build SuperPolyChar2 AxiomsCheck
```

The new endpoint depends only on `propext`, `Classical.choice`, and `Quot.sound`. The existing [Visio-Vanitas attribution and Apache-2.0 notices](THIRD_PARTY_NOTICES.md) are retained unchanged.
