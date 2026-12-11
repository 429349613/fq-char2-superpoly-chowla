import SuperPolyChar2.Part53U3Density

/-! # Transfer of normalized arithmetic-box errors to admissible shifts -/
namespace SuperPolyChar2.Part53AdmissibleError
open Filter Finset
open scoped Classical Topology
noncomputable section

/-- A positive-density admissible slice inherits the full off-box second
moment. Adding a uniform error in the normalized box main term preserves
the vanishing second moment. The model itself need not be bounded. -/
theorem mean_square_of_variance_and_uniform {I : Type*}
    (U S : ℕ → Finset I) (actual box model : ℕ → I → ℝ)
    (e : ℕ → ℝ) {δ : ℝ} (δp : 0 < δ)
    (hS : ∀ᶠ n in atTop, S n ⊆ U n ∧ δ*((U n).card:ℝ) ≤ (S n).card)
    (hvar : Tendsto (fun n => (∑ h ∈ U n,(actual n h-box n h)^2) /
      ((U n).card:ℝ)) atTop (𝓝 0))
    (he : Tendsto e atTop (𝓝 0))
    (hu : ∀ᶠ n in atTop, ∀ h ∈ S n, |box n h-model n h| ≤ e n) :
    Tendsto (fun n => (∑ h ∈ S n,(actual n h-model n h)^2) /
      ((S n).card:ℝ)) atTop (𝓝 0) := by
  have lim := ((hvar.div_const δ).add (he.pow 2)).const_mul 2
  simp only [zero_div, zero_pow (by decide : (2:ℕ) ≠ 0), add_zero, mul_zero] at lim
  apply squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) ?_ lim
  filter_upwards [hS,hu] with n hn H
  by_cases ns : (S n).card = 0
  · rw [ns,Nat.cast_zero,div_zero]
    positivity
  have sp : (0:ℝ) < (S n).card := by exact_mod_cast Nat.pos_of_ne_zero ns
  have up : (0:ℝ) < (U n).card := by
    have := card_le_card hn.1
    exact_mod_cast (Nat.pos_of_ne_zero ns).trans_le this
  have sumE : (∑ h ∈ S n,(actual n h-model n h)^2) ≤
      2*((∑ h ∈ U n,(actual n h-box n h)^2) + ((S n).card:ℝ)*(e n)^2) := by
    calc
      _ ≤ ∑ h ∈ S n,2*((actual n h-box n h)^2+(e n)^2) := by
        apply sum_le_sum
        intro h hh
        have hsq := pow_le_pow_left₀ (abs_nonneg _) (H h hh) 2
        rw [sq_abs] at hsq
        nlinarith only [hsq, sq_nonneg ((actual n h-box n h)-(box n h-model n h))]
      _ = 2*((∑ h ∈ S n,(actual n h-box n h)^2)+((S n).card:ℝ)*(e n)^2) := by
        rw [←mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        have Hs : (∑ h ∈ S n,(actual n h-box n h)^2) ≤
            (∑ h ∈ U n,(actual n h-box n h)^2) :=
          sum_le_sum_of_subset_of_nonneg hn.1 (fun h _ _ => sq_nonneg (actual n h-box n h))
        exact mul_le_mul_of_nonneg_left (add_le_add Hs le_rfl) (by norm_num)
  have sdiv : (∑ h ∈ U n,(actual n h-box n h)^2)/((S n).card:ℝ) ≤
      ((∑ h ∈ U n,(actual n h-box n h)^2)/((U n).card:ℝ))/δ := by
    rw [div_div]
    exact div_le_div_of_nonneg_left (by positivity) (mul_pos up δp)
      (by simpa [mul_comm] using hn.2)
  calc
    _ ≤ (2*((∑ h ∈ U n,(actual n h-box n h)^2) + ((S n).card:ℝ)*(e n)^2)) /
      ((S n).card:ℝ) := div_le_div_of_nonneg_right sumE sp.le
    _ = 2*((∑ h ∈ U n,(actual n h-box n h)^2)/((S n).card:ℝ) + (e n)^2) := by
      field_simp [sp.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add sdiv le_rfl) (by norm_num)

end
end SuperPolyChar2.Part53AdmissibleError
#print axioms SuperPolyChar2.Part53AdmissibleError.mean_square_of_variance_and_uniform
