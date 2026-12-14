# Upstream, license and compatibility

This isolated experiment uses Ruiyi Zhang's Hayes character square-root proof
(https://github.com/ryzfsu/hayes-characters-square-root-bound/tree/41ed23dbe570583c4152585598e7f11bce595778)
at commit 41ed23dbe570583c4152585598e7f11bce595778. Retained source
headers, author attribution and original Apache License 2.0 (LICENSE).
The compatibility check makes no changes to the host package lock files.

* Source ZIP SHA256 d2c24e772c12bb21b5efbff4c7638a1175fb776499365012a1be782fc1d425f0
  (GitHub codeload). Original license SHA256
  cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30.
* The 19 HayesCharacters modules are the transitive closure of
  ProductTowerDomain and MovedTowerDomainDescent. Lean 4.36.0 + mathlib
  fc4f59e577feb1a4956671bc04ac18aaaf8cd842 are used; no dependency update.
  Upstream lean-toolchain is v4.35.0 and mathlib pin is
  56a005855ea17e0b0958f73ec801ae140b0a1679. The compatibility edits rename
  two strong induction case tags and qualify five occurrences of
  AddMonoidAlgebra.coeff_one_zero. The compatibility runner records these seven non-notice edits in compat.patch.
* TowerPort/Closure.lean adapts generic excerpts of FullBoxMomentsClosure
  and MomentClosure into a separate namespace and quantifies over the
  universe of E. No F3 endpoint or characteristic-three implication is imported.
* TowerPort/SplitBound.lean records our depth-only pole and cardinality
  constants; some rewrites follow FullBoxMomentsClosure. The geometric
  domain is proved, not assumed, and p=2 is instantiated explicitly.
* TowerPort/FiniteBound.lean specializes to finite places with arbitrary
  multiplicities. Its finite-type constructors are adapted from
  FullBoxMomentsClosure. TowerPort/NativeBridge.lean, JointBridge.lean
  and JointCount.lean provide local interfaces for coefficient Frobenius,
  the top subgroup and the native split labels in SuperPolyChar2.
* For the 19 upstream files the check uses the nine upstream options from
  lakefile.lean with all other warnings as errors. The six TowerPort files
  use warningAsError=true, autoImplicit=false and relaxedAutoImplicit=false;
  no linter is disabled in these wrappers.
* This package exposes the split point and fibre estimates. These are not
  standalone proofs of a nonsplit ray L-function root estimate.

