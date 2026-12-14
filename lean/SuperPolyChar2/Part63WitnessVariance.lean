import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite witness insertion on the long axes.  `Z i x` may include the
axis masks. The common reference `p` need not be an exact expectation.
The off-diagonal is ordered; the denominator always uses the original
number of axes, not the number left after erasing one. -/

namespace SuperPolyChar2.Part63

open Finset
open scoped BigOperators

variable {I X G U V : Type*}

/-- The weight inserted before Cauchy on the original sample. -/
noncomputable def axisWitness (A : Finset I) (p : ℝ) (Z : I → X → ℝ) (x : X) : ℝ :=
  (𝔼 i ∈ A, Z i x) / p

theorem axisWitness_sub_one (A : Finset I) (p : ℝ) (Z : I → X → ℝ)
    (hA : A.Nonempty) (hp : p ≠ 0) (x : X) :
    axisWitness A p Z x - 1 = (∑ i ∈ A, (Z i x - p)) / ((A.card : ℝ) * p) := by
  rw [axisWitness, ← div_self hp, ← sub_div]
  have h : (𝔼 i ∈ A, Z i x) - p = 𝔼 i ∈ A, (Z i x - p) := by
    rw [expect_sub_distrib, expect_const hA]
  rw [h, expect_eq_sum_div_card, div_mul_eq_div_div]

/-- Exact second moment, without a centering or independence hypothesis. -/
theorem axisWitness_variance [DecidableEq I]
    (A : Finset I) (S : Finset X) (p : ℝ) (Z : I → X → ℝ)
    (hA : A.Nonempty) (hp : p ≠ 0) :
    (𝔼 x ∈ S, (axisWitness A p Z x - 1)^2) =
      ((∑ i ∈ A, 𝔼 x ∈ S, (Z i x - p)^2) +
        ∑ i ∈ A, ∑ j ∈ A.erase i, 𝔼 x ∈ S, (Z i x - p) * (Z j x - p)) /
          ((A.card : ℝ) * p)^2 := by
  simp_rw [axisWitness_sub_one A p Z hA hp, div_pow]
  rw [← expect_div]
  congr 1
  simp_rw [sq, sum_mul_sum]
  rw [expect_sum_comm, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [expect_sum_comm]
  exact (add_sum_erase A (fun j => 𝔼 x ∈ S, (Z i x - p) * (Z j x - p)) hi).symm

/-- Insertion error with an arbitrary original coefficient.  No bound on
that coefficient, nor factorization of it in the sample variable, is used. -/
theorem axisWitness_insert_sq_le (A : Finset I) (S : Finset X)
    (p : ℝ) (Z : I → X → ℝ) (f : X → ℝ) :
    ((𝔼 x ∈ S, f x * axisWitness A p Z x) - (𝔼 x ∈ S, f x))^2 ≤
      (𝔼 x ∈ S, f x ^ 2) * (𝔼 x ∈ S, (axisWitness A p Z x - 1)^2) := by
  rw [← expect_sub_distrib]
  simpa only [mul_sub, mul_one] using
    expect_mul_sq_le_sq_mul_sq S f (fun x => axisWitness A p Z x - 1)

/-- A bijection onto the original sample, with one common label and two
free coordinates, certifies conditional independence.  This is an exact
identity for the centered signed cross term, before absolute values. -/
theorem axis_covariance_of_product_fibers
    (S : Finset X) (labels : Finset G) (left : Finset U) (right : Finset V)
    (p : ℝ) (f g : X → ℝ) (a : G → U → ℝ) (b : G → V → ℝ)
    (φ : G × U × V → X)
    (hφ : Set.BijOn φ (↑(labels ×ˢ (left ×ˢ right))) ↑S)
    (h : ∀ l ∈ labels, ∀ u ∈ left, ∀ v ∈ right,
      f (φ (l,u,v)) = a l u ∧ g (φ (l,u,v)) = b l v) :
    (𝔼 x ∈ S, (f x - p) * (g x - p)) =
      𝔼 l ∈ labels, (𝔼 u ∈ left, (a l u - p)) * (𝔼 v ∈ right, (b l v - p)) := by
  symm
  calc
    _ = 𝔼 z ∈ labels ×ˢ (left ×ˢ right), (a z.1 z.2.1 - p) * (b z.1 z.2.2 - p) := by
      rw [expect_product]
      apply expect_congr rfl
      intro l _
      rw [expect_product, expect_mul_expect]
    _ = _ := by
      refine expect_nbij φ (fun _ hx => hφ.mapsTo hx) ?_ hφ.injOn hφ.surjOn
      rintro ⟨l,u,v⟩ hz
      obtain ⟨hl, huv⟩ := mem_product.mp hz
      obtain ⟨hu, hv⟩ := mem_product.mp huv
      obtain ⟨hf,hg⟩ := h l hl u hu v hv
      rw [hf, hg]


/-- Transposition of the two axes preserves the ordered off-diagonal. -/
theorem axis_offdiag_swap [DecidableEq I] (A : Finset I) (f : I → I → ℝ) :
    (∑ i ∈ A, ∑ j ∈ A.erase i, f i j) =
      ∑ i ∈ A, ∑ j ∈ A.erase i, f j i := by
  have he (g : I → I → ℝ) :
      (∑ i ∈ A, ∑ j ∈ A.erase i, g i j) =
        (∑ i ∈ A, ∑ j ∈ A, g i j) - ∑ i ∈ A, g i i := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    exact sum_erase_eq_sub hi
  rw [he f, he (fun i j => f j i), sum_comm]

/-- After conditioning on the common label, apply the two-square inequality
to the signed fiber means. Summation over ordered pairs absorbs the factor
two. No assumption of independence over the entire sample is necessary. -/
theorem axisWitness_variance_le_fiber [DecidableEq I]
    (A : Finset I) (S : Finset X) (p : ℝ) (Z : I → X → ℝ)
    (hA : A.Nonempty) (hp : p ≠ 0)
    (labels : Finset G) (box : Finset U) (Y : I → I → G → U → ℝ)
    (hpair : ∀ i ∈ A, ∀ j ∈ A.erase i, ∃ φ : G × U × U → X,
      Set.BijOn φ (↑(labels ×ˢ (box ×ˢ box))) ↑S ∧
      ∀ l ∈ labels, ∀ u ∈ box, ∀ v ∈ box,
        Z i (φ (l,u,v)) = Y i j l u ∧ Z j (φ (l,u,v)) = Y j i l v) :
    (𝔼 x ∈ S, (axisWitness A p Z x - 1)^2) ≤
      ((∑ i ∈ A, 𝔼 x ∈ S, (Z i x - p)^2) +
        ∑ i ∈ A, ∑ j ∈ A.erase i, 𝔼 l ∈ labels, (𝔼 u ∈ box, (Y i j l u - p))^2) /
          ((A.card : ℝ) * p)^2 := by
  rw [axisWitness_variance A S p Z hA hp]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply add_le_add_right
  let E (i j : I) := 𝔼 l ∈ labels, (𝔼 u ∈ box, (Y i j l u - p))^2
  have h2 :
      2 * (∑ i ∈ A, ∑ j ∈ A.erase i, 𝔼 x ∈ S, (Z i x - p) * (Z j x - p)) ≤
        ∑ i ∈ A, ∑ j ∈ A.erase i, (E i j + E j i) := by
    simp only [mul_sum]
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    obtain ⟨φ,hφ,h⟩ := hpair i hi j hj
    rw [axis_covariance_of_product_fibers S labels box box p (Z i) (Z j)
      (Y i j) (Y j i) φ hφ h]
    unfold E
    rw [mul_expect, ← expect_add_distrib]
    refine expect_le_expect fun l _ => ?_
    rw [← mul_assoc]
    exact two_mul_le_add_sq _ _
  simp only [sum_add_distrib] at h2
  rw [← axis_offdiag_swap A E, ← two_mul] at h2
  exact le_of_mul_le_mul_left h2 zero_lt_two

/-- Exact cancellation on a matched pair when the first row has reference
mean on every fiber. The other row need not be centered there. -/
theorem axis_covariance_zero_of_fiber_mean
    (S : Finset X) (labels : Finset G) (left : Finset U) (right : Finset V)
    (p : ℝ) (f g : X → ℝ) (a : G → U → ℝ) (b : G → V → ℝ)
    (φ : G × U × V → X)
    (hφ : Set.BijOn φ (↑(labels ×ˢ (left ×ˢ right))) ↑S)
    (h : ∀ l ∈ labels, ∀ u ∈ left, ∀ v ∈ right,
      f (φ (l,u,v)) = a l u ∧ g (φ (l,u,v)) = b l v)
    (hl : left.Nonempty) (ha : ∀ l ∈ labels, (𝔼 u ∈ left, a l u) = p) :
    (𝔼 x ∈ S, (f x - p) * (g x - p)) = 0 := by
  rw [axis_covariance_of_product_fibers S labels left right p f g a b φ hφ h]
  refine expect_eq_zero fun l hmem => ?_
  rw [expect_sub_distrib, expect_const hl, ha l hmem, sub_self, zero_mul]

end SuperPolyChar2.Part63

