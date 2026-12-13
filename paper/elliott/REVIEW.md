# Verification record for Sharp multiplicative correlations in characteristic two

Reviewed on 13 December 2026. The [derivation](MANUSCRIPT.md) opens with a weight supported on primes. The [English paper](main.pdf) and [Chinese paper](main_zh.pdf) give the proof for all allowed weights. The [proof with code links](../../docs/elliott/PROOF.md) records the hypotheses and constants.

## Mathematical checks

* The shifts must be distinct, nonzero and of degree less than the averaging degree. A collision of rational intercepts makes the distinct-row estimate unavailable. The second moment removes the corresponding pairs before applying it.
* The prime-supported example gives the scale of the supremum. The lower bound for mixed shifts first accounts for the local obstruction at a full set of prohibited classes modulo a prime square. Its positive-density argument precedes the extraction of a real sign weight.
* The lower bound for the supremum does not give a matching estimate for a prescribed weight. The extension in the second theorem requires the specified values on large primes.

## Computational checks

The [Lean source revision](https://github.com/429349613/fq-char2-superpoly-chowla/tree/cada0ddd2f1f664de6aabbe7b1c949d7a443ac65) was used for both editions. The Lean 4.36.0 build with warnings treated as errors succeeded (20,308 jobs including cached work). The axiom reports for the following declarations listed only `propext`, `Classical.choice` and `Quot.sound`.

* `SuperPolyChar2.ExtensionThreshold.uniform_dilated_walsh`
* `Elliott.RowTransfer.prime_rows_walsh`
* `Elliott.RowTransfer.pair_walsh`

The formal results supply the uniform input and two estimates for Möbius rows. The sieve, the Liouville reduction, the perturbation argument and the lower bound remain paper proofs. The extremal theorems and the fixed-weight corollary have no end-to-end Lean verification.

All five [reproduction commands for Python](../../docs/elliott/PROOF.md#reproduction) passed. They cover 10,684 threshold checks, sieve and character identities, mixed rows over fields of orders two and four, rational cutoff budgets and finite sign choices. These calculations check finite identities and examples. The asymptotic estimates follow from the arguments in the text.

## Editorial checks

A second reading covered the local obstruction, prime collisions, uniformity in the field and the extraction of a single sign function. The revised exposition includes a prime-supported example and a calculation showing the loss from marking primes with too small a cutoff. The original 44 displays remain in order, with typographical changes to words inside two displays. The two added displays are unnumbered.

Both editions have 11 sections, 10 theorem-style environments, 25 labels, 34 cross-references, 6 citations and 46 displays. The bilingual checks, local bibliography checks and final TeX log checks passed. The notation scan flagged repeated letters in local arguments. Their meanings are fixed in the respective sections. All 10 English pages and 9 Chinese pages were rendered and inspected. Page breaks may vary with the installed Chinese fonts.

For the commands and file conventions see [the paper workflow](../README.md).
