# Third-party notices

The project's MIT license is in [LICENSE](LICENSE). Adapted material identified below retains its notices and is covered by the accompanying [Apache License, Version 2.0](LICENSES/Apache-2.0.txt).

| Local material | Provenance / action |
| --- | --- |
| lean/SuperPolyChar2/Part55ChenWeighted.lean, Part55ChenDivisorBudgets.lean, Part55ChenThreshold.lean | Existing headers already identify Visio-Vanitas / Apache-2.0 and distinguish new polynomial proofs. Pin [ZeroZ0ChenWeightedLiouville.lean](https://github.com/Visio-Vanitas/goldbach-sieve-parity-toolkit/blob/45d84ca2e8d1cbf91c205cdf0f42d087002edae4/lean/SieveParity/ZeroZ0ChenWeightedLiouville.lean). The local headers retain upstream attribution and describe the modifications. |
| lean/SuperPolyChar2/Part55OrdinaryBuchstab.lean | Adapted from [Visio-Vanitas goldbach-proofs: AbstractSieve.lean](https://github.com/Visio-Vanitas/goldbach-proofs/blob/50e2e4ce156308e45b9e751eccff9bbf1de7903d/lean/Conjectures/Goldbach/ChenProgressionsNThirtieth/Bjs/Sieve/AbstractSieve.lean), commit 50e2e4ce156308e45b9e751eccff9bbf1de7903d, theorem BuchstabSwitching.buchstab_identity. This is the Bjs source path, not a copied GRH vendor or the alternate Migrated k2/k3 paths. |
| Part55OrdinaryRosser* | New independent polynomial proof code from the standard Rosser–Iwaniec parity rule; imports the separately credited ordered Buchstab module. Do not characterize it as a copy of the source file. |
| `lean/vendor/hayes-436/` | Contains source from Ruiyi Zhang’s [Hayes character square-root proof](https://github.com/ryzfsu/hayes-characters-square-root-bound/tree/41ed23dbe570583c4152585598e7f11bce595778), pinned at `41ed23dbe570583c4152585598e7f11bce595778` and adapted for Lean 4.36. Apache-2.0; see the vendored [license](lean/vendor/hayes-436/LICENSE) and [port notice](lean/vendor/hayes-436/PORT-NOTICE.md). |
