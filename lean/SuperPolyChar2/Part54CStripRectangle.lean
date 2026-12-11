import SuperPolyChar2.Part54CBinaryFourier
import SuperPolyChar2.Part54CStripGcd
import SuperPolyChar2.Part54CStripAffine
import SuperPolyChar2.Part54CStripAnnihilator
import SuperPolyChar2.Part54CStripHasseCRT

/-! # Connecting reindexed affine Fourier rows to the gcd average -/
namespace SuperPolyChar2.Part54CStripRectangle
open Finset Polynomial Char2Chowla.Part27a1
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K]

noncomputable local instance (k : Type*) [Field k] [Fintype k] (n : ℕ) :
    Fintype (degreeLT k n) := fintypeDegreeLTK k n

/-- After exact reindexing into the two unscaled dual boxes, the Fourier
coefficient bound and the CRT complete-kernel bound give the rectangle error. -/
theorem error_of_reindexed_rows (m a b : ℕ) (ha : a ≤ m) (hb : b ≤ m)
    {c : K[X]} (hc : c.Monic) (hs : Squarefree c) (hm : c.natDegree=m)
    (count main : ℝ)
    (A B F : degreeLT K (m-a) × degreeLT K (m-b) → ℝ)
    (hidentity : count-main =
      (∑ x ∈ Part54CStripGcd.rows K (m-a) (m-b), A x*B x*F x) /
        (qK K:ℝ)^(2*m))
    (hA : ∀ x, |A x| ≤ (qK K:ℝ)^a)
    (hB : ∀ x, |B x| ≤ (qK K:ℝ)^b)
    (hCRT : ∀ x ∈ Part54CStripGcd.rows K (m-a) (m-b),
      |F x| ≤ (2:ℝ)^(irredSuppK c).card * Real.sqrt ((qK K:ℝ)^c.natDegree) *
        Real.sqrt (((qK K)^((Part54CStripGcd.commonGcd c x.1.val x.2.val).natDegree) : ℕ) : ℝ)) :
    |count-main| ≤ (4:ℝ)^(irredSuppK c).card * Real.sqrt ((qK K:ℝ)^m) := by
  have qpos : (0:ℝ) < qK K := by exact_mod_cast Fintype.card_pos (α:=K)
  rw [hidentity,abs_div,abs_of_nonneg (by positivity : 0 ≤ (qK K:ℝ)^(2*m))]
  have H := Part54CStripGcd.mean_complete_squarefree (m-a) (m-b) hc hs F hCRT
  rw [hm] at H
  let S := Part54CStripGcd.rows K (m-a) (m-b)
  have hsum : |∑ x ∈ S, A x*B x*F x| ≤ (qK K:ℝ)^(a+b)*(∑ x ∈ S, |F x|) := by
    apply (abs_sum_le_sum_abs _ _).trans
    rw [mul_sum]
    apply sum_le_sum
    intro x _
    rw [abs_mul,abs_mul,pow_add]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hA x) (hB x) (abs_nonneg _) (by positivity)) (abs_nonneg _)
  refine (div_le_div_of_nonneg_right hsum (by positivity)).trans ?_
  convert H using 1
  rw [show 2*m=(a+b)+((m-a)+(m-b)) by omega,pow_add]
  field_simp
  dsimp [S]
  simp only [pow_add]
  ring

/-- Restrict a complete sum to the embedded dual support and remove its
zero term, preserving that term exactly before taking absolute values. -/
theorem supported_sum_sub_zero {ι ρ : Type*} [Fintype ι] [Fintype ρ] [Zero ι] [Zero ρ]
    (e : ι ↪ ρ) (e0 : e 0=0) (T : ρ → ℝ)
    (vanish : ∀ z, (∀ x, e x ≠ z) → T z=0) :
    (∑ z : ρ, T z) - T 0 = ∑ x ∈ (univ.erase (0:ι)), T (e x) := by
  have H : (∑ z : ρ, T z) = ∑ x : ι, T (e x) := by
    have hsub : (univ.map e) ⊆ (univ : Finset ρ) := subset_univ _
    rw [←sum_subset hsub]
    · rw [sum_map]
    · intro z _ hz
      apply vanish z
      intro x E
      exact hz (mem_map.mpr ⟨x,mem_univ _,E⟩)
  rw [H,←sum_erase_add _ _ (mem_univ (0:ι)),e0,add_sub_cancel_right]


end
end SuperPolyChar2.Part54CStripRectangle
#print axioms SuperPolyChar2.Part54CStripRectangle.error_of_reindexed_rows

#print axioms SuperPolyChar2.Part54CStripRectangle.supported_sum_sub_zero
