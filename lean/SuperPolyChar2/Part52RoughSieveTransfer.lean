import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic

/-!
# Signed transfer through finite sieve envelopes

These lemmas isolate the finite summation step. They assert no analytic
estimate for the upper-weighted sum or the gap between the envelopes.
-/

namespace SuperPolyChar2.Part52RoughSieveTransfer

open scoped BigOperators

theorem abs_signed_sum_le_upper_add_gap {ι : Type*} (s : Finset ι)
    (f rough lower upper : ι → ℝ)
    (hf : ∀ i ∈ s, |f i| ≤ 1)
    (hl : ∀ i ∈ s, lower i ≤ rough i)
    (hu : ∀ i ∈ s, rough i ≤ upper i) :
    |∑ i ∈ s, f i * rough i| ≤
      |∑ i ∈ s, f i * upper i| + ∑ i ∈ s, (upper i - lower i) := by
  have hsplit :
      (∑ i ∈ s, f i * rough i) =
        (∑ i ∈ s, f i * upper i) - ∑ i ∈ s, f i * (upper i - rough i) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_sub, sub_sub_cancel]
  rw [hsplit]
  calc
    _ ≤ |∑ i ∈ s, f i * upper i| + |∑ i ∈ s, f i * (upper i - rough i)| :=
      abs_sub _ _
    _ ≤ |∑ i ∈ s, f i * upper i| + ∑ i ∈ s, (upper i - lower i) := by
      apply add_le_add_right
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum
      intro i hi
      have hgap : 0 ≤ upper i - rough i := sub_nonneg.mpr (hu i hi)
      rw [abs_mul, abs_of_nonneg hgap]
      calc
        |f i| * (upper i - rough i) ≤ 1 * (upper i - rough i) :=
          mul_le_mul_of_nonneg_right (hf i hi) hgap
        _ ≤ upper i - lower i := by simpa using sub_le_sub_left (hl i hi) (upper i)

theorem abs_normalized_signed_sum_le {ι : Type*} (s : Finset ι)
    (f rough lower upper : ι → ℝ) (η ε mass : ℝ)
    (hf : ∀ i ∈ s, |f i| ≤ 1)
    (hl : ∀ i ∈ s, lower i ≤ rough i)
    (hu : ∀ i ∈ s, rough i ≤ upper i)
    (hmass : 0 < mass)
    (hupper : |∑ i ∈ s, f i * upper i| ≤ η * mass)
    (hgap : (∑ i ∈ s, (upper i - lower i)) ≤ ε * mass) :
    |(∑ i ∈ s, f i * rough i) / mass| ≤ η + ε := by
  rw [abs_div, abs_of_pos hmass, div_le_iff₀ hmass, add_mul]
  exact (abs_signed_sum_le_upper_add_gap s f rough lower upper hf hl hu).trans
    (add_le_add hupper hgap)

end SuperPolyChar2.Part52RoughSieveTransfer

#print axioms SuperPolyChar2.Part52RoughSieveTransfer.abs_signed_sum_le_upper_add_gap
#print axioms SuperPolyChar2.Part52RoughSieveTransfer.abs_normalized_signed_sum_le
