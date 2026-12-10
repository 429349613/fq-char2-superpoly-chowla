import SuperPolyChar2.Part49dAveragedTypeI
import SuperPolyChar2.Part48h3WeightedModuli

/-! # The averaged Type I estimate on arbitrary weighted short-modulus sets -/

namespace SuperPolyChar2.Part49d

open Filter Finset Polynomial Char2Chowla.Part27a1 Part46f Part47a Part48h Part49c
open scoped Classical Topology
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- At the logarithmic half-degree margin one may take any subset of the
monic degree-l layer and any real cofactor weights bounded by one. -/
theorem averaged_typeI {h : K[X]} (hh : h≠0) :
    ∀ᶠ n : ℕ in atTop, ∀ D l : ℕ, 200*l≤n →
      D+l+bvMargin (qK K) n+h.natDegree≤n/2 →
      ∀ (S : Finset K[X]), S⊆monics K l → ∀ w : K[X]→ℝ, (∀ d∈S, |w d|≤1) →
      ∀ f : K[X]→ℤ, (f=muK ∨ f=lambdaK) →
      |∑ P ∈ monicIrredFinsetK K D, ∑ d ∈ S, w d*(progressionSum n (P*d) h f:ℝ)| ≤
        28*(n:ℝ)^3*(qK K:ℝ)^(n-bvMargin (qK K) n) :=
  arbitrary_signed_blocks (large_mark_rows hh)

end SuperPolyChar2.Part49d
