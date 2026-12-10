import SuperPolyChar2.Part41pUniformity

/-! # Level-one variance for moving ordered tuples in characteristic two -/

namespace SuperPolyChar2.Part41p

open Polynomial Filter Char2Chowla.Part27a1 Char2Chowla.Part30a
open SuperPolyChar2.Part35 SuperPolyChar2.Part41k
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- The off-diagonal error decays exponentially in the total degree, uniformly in the
level and every ordered injective tuple of shifts of degree less than n. -/
theorem moving_bdh_exponential {L : ℕ} (hL : 1 ≤ L) :
    ∀ᶠ n : ℕ in atTop, ∀ D : ℕ, 1 ≤ D → D < n → ∀ h : Fin L → K[X],
      Function.Injective h → (∀ i,(h i).natDegree < n) →
      bdhVarianceK K h n D ≤ (1+(L:ℝ)^2)*(qK K:ℝ)^((D:ℤ)-n) +
        (qK K:ℝ)^(-(Part41k.interior (L*2)/2)*(n:ℝ)) := by
  filter_upwards [moving_walsh_exponential (K:=K) (L*2) (by omega)] with n hw
  intro D hD hDn h hi hd
  exact bdh_variance_le_of_walsh_bound_K hL hD hDn hi hd (by positivity)
    (fun shifts hinj hdeg => hw shifts hinj hdeg 0)

end SuperPolyChar2.Part41p
