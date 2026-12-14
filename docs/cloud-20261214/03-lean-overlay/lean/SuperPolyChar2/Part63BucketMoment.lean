import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Basic.Real.Basic

/-! Taking the second moment on the class side costs at most the true
multiplicity. A sum of separately absolute-valued character modes is not used. -/
namespace SuperPolyChar2.Part63
open Finset

theorem second_moment_le_of_bucket_card {X Y : Type*} [DecidableEq Y]
    (s : Finset X) (t : Finset Y) (label : X → Y) (amplitude : Y → ℝ)
    (M : ℕ) (hmap : ∀ x ∈ s, label x ∈ t)
    (hsize : ∀ y ∈ t, (s.filter fun x => label x = y).card ≤ M) :
    (∑ x ∈ s, (amplitude (label x))^2) ≤ (M : ℝ) * ∑ y ∈ t, (amplitude y)^2 := by
  rw [← sum_fiberwise_of_maps_to hmap, mul_sum]
  apply sum_le_sum
  intro y hy
  have e : (∑ x ∈ s.filter (fun x => label x = y), (amplitude (label x))^2) =
      ∑ _x ∈ s.filter (fun x => label x = y), (amplitude y)^2 := by
    apply sum_congr rfl
    intro x hx
    rw [(mem_filter.mp hx).2]
  rw [e, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsize y hy) (sq_nonneg _)

end SuperPolyChar2.Part63
