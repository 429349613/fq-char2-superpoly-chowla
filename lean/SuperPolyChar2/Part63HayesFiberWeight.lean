import SuperPolyChar2.Part63HayesFixedDeficit
import SuperPolyChar2.Part63RayPlancherel

/-! Character weights on actual labelled finite fibres. The algebra
below never presumes that the labelling map is surjective; the geometric
per-class upper bound is supplied separately. -/

namespace SuperPolyChar2.Part63
open Finset
open scoped Classical
noncomputable section

variable {A G : Type*} [CommGroup G] [Fintype G]

def labelledFiberCard (S : Finset A) (label : A → G) (g : G) : ℝ :=
  ((S.filter (fun x => label x = g)).card : ℝ)

omit [CommGroup G] in
theorem labelledFiberCard_weighted (S : Finset A) (label : A → G) (w : G → ℝ) :
    (∑ g : G, w g * labelledFiberCard S label g) = ∑ x ∈ S, w (label x) := by
  classical
  calc
    _ = ∑ g : G, ∑ _x ∈ S.filter (fun x => label x = g), w g := by
      simp [labelledFiberCard, mul_comm]
    _ = ∑ g : G, ∑ x ∈ S.filter (fun x => label x = g), w (label x) := by
      apply sum_congr rfl
      intro g _
      apply sum_congr rfl
      intro x hx
      rw [(mem_filter.mp hx).2]
    _ = _ := sum_fiberwise_of_maps_to (s := S) (t := univ) (g := label)
      (fun _ _ => mem_univ _) (fun x => w (label x))

theorem hayes_weight_nonneg (χ : RayChar G) (g : G) : 0 ≤ 1 - (charVal χ g).re := by
  have h := Complex.re_le_norm (charVal χ g)
  rw [norm_charVal] at h
  exact sub_nonneg.mpr h

theorem hayes_weight_total (χ : RayChar G) (hnp : χ ≠ 1) :
    (∑ g : G, (1 - (charVal χ g).re)) = (Fintype.card G : ℝ) := by
  rw [sum_sub_distrib, ← Complex.re_sum, sum_charVal, ite_eq_right hnp]
  simp

/-- A pulled-back character is allowed to become principal. Its
nonnegative weights are then all zero, so the same mass bound holds. -/
theorem hayes_weight_total_le (χ : RayChar G) :
    (∑ g : G, (1 - (charVal χ g).re)) ≤ (Fintype.card G : ℝ) := by
  by_cases h : χ = 1
  · subst χ
    simp [charVal]
  · exact (hayes_weight_total χ h).le

/-- Populate the one-sided moment criterion with actual finite fibres:
there is no independence, surjectivity, or triangle bound on phases here. -/
theorem splitFiberData_of_labelled_points_allow_principal (S : Finset A) (label : A → G)
    (χ : RayChar G) (N E D : ℝ)
    (hcount : ∀ g, labelledFiberCard S label g ≤ (N+E)/(Fintype.card G:ℝ))
    (htotal : N-D ≤ (S.card:ℝ)) :
    Nonempty (SplitFiberData (-(∑ x ∈ S, (charVal χ (label x)).re)) N E D) := by
  classical
  let e := Fintype.equivFin G
  let weight : G → ℝ := fun g => 1-(charVal χ g).re
  let count := labelledFiberCard S label
  have hperm (f : G → ℝ) : (∑ i : Fin (Fintype.card G), f (e.symm i)) = ∑ g : G, f g :=
    Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
  have hc : (∑ g : G, count g) = (S.card : ℝ) := by
    simpa only [one_mul, sum_const, nsmul_eq_mul, mul_one] using
      (labelledFiberCard_weighted S label (fun _ => (1:ℝ)))
  refine ⟨⟨Fintype.card G, Fintype.card_pos, (fun i => weight (e.symm i)),
    (fun i => count (e.symm i)), fun i => hayes_weight_nonneg χ (e.symm i), ?_,
    fun i => hcount (e.symm i), ?_, ?_⟩⟩
  · rw [hperm weight]
    exact hayes_weight_total_le χ
  · rwa [hperm count, hc]
  · rw [hperm (fun g => weight g * count g), hperm count, hc]
    change _ = (∑ g : G, weight g * labelledFiberCard S label g) - (S.card:ℝ)
    rw [labelledFiberCard_weighted, show (∑ x ∈ S, weight (label x)) =
      ∑ x ∈ S, (1 - (charVal χ (label x)).re) from rfl, sum_sub_distrib]
    simp only [sum_const, nsmul_eq_mul, mul_one]
    ring

theorem splitFiberData_of_labelled_points (S : Finset A) (label : A → G)
    (χ : RayChar G) (_hnp : χ ≠ 1) (N E D : ℝ)
    (hcount : ∀ g, labelledFiberCard S label g ≤ (N+E)/(Fintype.card G:ℝ))
    (htotal : N-D ≤ (S.card:ℝ)) :
    Nonempty (SplitFiberData (-(∑ x ∈ S, (charVal χ (label x)).re)) N E D) :=
  splitFiberData_of_labelled_points_allow_principal S label χ N E D hcount htotal


end
end SuperPolyChar2.Part63