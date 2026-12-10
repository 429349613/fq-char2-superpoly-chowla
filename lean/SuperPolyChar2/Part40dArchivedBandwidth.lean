import SuperPolyChar2.Part37fSemiprimeConductors

/-! # The sublinear bandwidth follows from the positive linear band -/

namespace SuperPolyChar2.Part40d

open Filter Polynomial Finset
open Char2Chowla.Part27a1
open SuperPolyChar2.Part37h
open scoped Topology Classical

/-- The total degree can equal the sum of the factor degrees or exceed it by one. -/
theorem sublinear_window_inside_linear_band {D : ℕ} (hD : 0 < D) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ A B : ℕ, n ≤ A+B+1 →
      (B:ℝ) ≤ n * Real.exp (-c * Real.log n / Real.log (Real.log n)) → B ≤ A/D := by
  let T : ℝ := (D:ℝ)+2
  have hT : 0 < T := by dsimp [T]; positivity
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hsmall := hlog.eventually (Real.isLittleO_log_id_atTop.bound (div_pos hc hT))
  filter_upwards [hsmall, hlog.eventually_gt_atTop 1] with n hsmall hl A B hn hB
  have h1 : 1 < Real.log n := hl
  have h2 := Real.log_pos h1
  change ‖Real.log (Real.log n)‖ ≤ c/T * ‖Real.log n‖ at hsmall
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos h2,abs_of_pos (by linarith : 0 < Real.log n)] at hsmall
  have hdiv : T ≤ c*Real.log n / Real.log (Real.log n) := by
    apply (le_div_iff₀ h2).mpr
    calc _ ≤ T * (c/T * Real.log n) := mul_le_mul_of_nonneg_left hsmall hT.le
         _ = _ := by field_simp
  have hexp : Real.exp (-c*Real.log n / Real.log (Real.log n)) ≤ 1/T := by
    rw [neg_mul, neg_div, Real.exp_neg, ← one_div]
    apply one_div_le_one_div_of_le hT
    exact hdiv.trans (by linarith [Real.add_one_le_exp (c*Real.log n / Real.log (Real.log n))])
  have hBt : (B:ℝ)*T ≤ n := by
    apply (le_div_iff₀ hT).mp
    exact hB.trans ((mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg _)).trans_eq (by ring))
  dsimp [T] at hBt
  have hnat : B*(D+2) ≤ n := by exact_mod_cast hBt
  apply (Nat.le_div_iff_mul_le hD).mpr
  rw [Nat.mul_add, Nat.mul_two] at hnat
  by_cases hb : B=0
  · simp [hb]
  · omega

/-- The actual normalized shifted-semiprime correlation in the sublinear total-degree window. -/
theorem shifted_semiprime_sublinear_window {K : Type*} [Field K] [Fintype K] [CharP K 2]
    (k : ℕ) (hk : 1 ≤ k) {c : ℝ} (hc : 0<c) :
    ∀ᶠ A : ℕ in atTop, ∀ B : ℕ, 1 ≤ B → A^3 ≤ qK K^B →
      (B:ℝ) ≤ (A+B:ℕ) * Real.exp (-c * Real.log (A+B:ℕ) / Real.log (Real.log (A+B:ℕ))) →
      ∀ h : Fin k → K[X], Function.Injective h → (∀ i, h i ≠ 0) → (∀ i, (h i).natDegree < B) →
      |(∑ p ∈ monicIrredFinsetK K A, ∑ q ∈ monicIrredFinsetK K B, ∏ i, (muK (p*q+h i):ℝ)) /
        ((Iq K A:ℝ)*(Iq K B:ℝ))| ≤ 3 / Real.sqrt A := by
  let D := 10000*(effectiveRows K (2*k)+1)
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (sublinear_window_inside_linear_band (D := D) (by dsimp [D]; positivity) hc)
  filter_upwards [eventually_ge_atTop N,Part37f.shifted_semiprime_linear_decay_Fq (K:=K) k hk]
    with A ha hprim B hb hq hw h hi h0 hd
  exact hprim B hb hq (hN (A+B) (by omega) A B (by omega) hw) h hi h0 hd

end SuperPolyChar2.Part40d
