import SuperPolyChar2.Part62ScreenWeights
import SuperPolyChar2.Part62Cells

/-!
# The four fixed cells in a product of two contrasts

Both subtractions stay inside the fixed-modulus sum. The absolute value
is taken only after the two degree choices have been combined on each side.
-/

namespace SuperPolyChar2.Part62

open Polynomial Finset Filter UniqueFactorizationMonoid
open Part46a Part46f Part46h1 Part36b1b Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical Topology
noncomputable section


private theorem screen_product_sums {ι κ τ : Type*}
    (A : Finset ι) (P : Finset κ) (Q : Finset τ) (v : ι → κ → ℝ) (w : ι → τ → ℝ) :
    (∑ a ∈ A, (∑ p ∈ P, v a p) * ∑ q ∈ Q, w a q) =
      ∑ p ∈ P, ∑ q ∈ Q, ∑ a ∈ A, v a p * w a q := by
  simp_rw [sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem screen_row_joint (N i j : ℕ) (D E U V R S : Pol) :
    (∑ A ∈ monics K N, rowCount i U V (D*A+shift) * rowCount j R S (E*A+shift)) =
      fullCell N i j D E U V R S := by
  unfold rowCount fullCell joint
  rw [screen_product_sums]
  apply sum_congr rfl
  intro B _
  apply sum_congr rfl
  intro C _
  apply sum_congr rfl
  intro A _
  by_cases h : U*V*B ∣ D*A+shift <;> simp [h]

private theorem screen_joint_diff (N m l : ℕ) (D E U V R S : Pol) :
    (∑ A ∈ monics K N,
      (rowCount m U V (D*A+shift) - rowCount l U V (D*A+shift)) *
      (rowCount m R S (E*A+shift) - rowCount l R S (E*A+shift))) =
      fixedDiff N m l D E U V R S := by
  simp only [sub_mul, mul_sub, sum_sub_distrib, screen_row_joint, fixedDiff, four]
  ring

abbrev ScreenPair := Finset Pol × Finset Pol

def screenPairs (n : ℕ) : Finset ScreenPair := screenSupports n ×ˢ screenSupports n

def screenCoeff (p : ScreenPair) : ℝ := screenSign p.1 * screenSign p.2

def screenRow (j : ℕ) (p : ScreenPair) (G : Pol) :=
  rowCount j (screenMod p.1) (screenMod p.2) G

theorem screen_layer {n j : ℕ} (hr : RangeData n) (hj : low n ≤ j) (G : Pol) :
    layerSum j (approx n) G =
      ∑ p ∈ screenPairs n, screenCoeff p * screenRow j p G := by
  rw [screen_layer_expand hr hj, screenPairs, sum_product]
  rfl

private theorem screen_contrast {n m : ℕ} (hr : RangeData n) (hm : Center n m) (G : Pol) :
    contrast n m G =
      ∑ p ∈ screenPairs n, screenCoeff p * (screenRow m p G - screenRow (low n) p G) := by
  have he := hr.third_le
  have ht := hr.thirdLow
  unfold third at he
  have hj : low n ≤ m := by have := hm.1; omega
  rw [contrast, screen_layer hr hj, screen_layer hr le_rfl, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => (mul_sub ..).symm

/-- Exact simultaneous expansion of the two truncated contrasts. -/
theorem screen_cross_identity {n m : ℕ} (hr : RangeData n) (hm : Center n m)
    (N : ℕ) (D E : Pol) :
    (∑ A ∈ monics K N, contrast n m (D*A+shift) * contrast n m (E*A+shift)) =
     ∑ p ∈ screenPairs n, ∑ q ∈ screenPairs n, (screenCoeff p * screenCoeff q) *
       fixedDiff N m (low n) D E (screenMod p.1) (screenMod p.2)
         (screenMod q.1) (screenMod q.2) := by
  simp_rw [screen_contrast hr hm]
  rw [screen_product_sums]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro q _
  rw [← screen_joint_diff, mul_sum]
  exact sum_congr rfl fun _ _ => mul_mul_mul_comm ..


end
end SuperPolyChar2.Part62
