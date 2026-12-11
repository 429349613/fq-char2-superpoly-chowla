import SuperPolyChar2.Part55OrdinaryParityCalibration

/-! # Exact weighted monic parity on a divisibility progression -/
namespace SuperPolyChar2.Part55OrdinaryParityRemainder
open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A Char2Chowla.Part27b2CS
open Part46f Part46h1 Part55OrdinaryParityCalibration
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

omit [CharP K 2] in
theorem divisor_monic_lambda {D : K[X]} (hD : D.Monic) {n : ℕ} (dn : D.natDegree ≤ n) :
    (∑ F ∈ (monics K n).filter (fun F => D∣F), (lambdaK F:ℂ)) =
      (lambdaK D:ℂ) * ∑ G ∈ monics K (n-D.natDegree), (lambdaK G:ℂ) := by
  rw [mul_sum]
  symm
  refine sum_bij (fun G _ => D*G) ?_ ?_ ?_ ?_
  · intro G hg
    obtain ⟨hm,hd⟩ := mem_monic_layer.mp hg
    exact mem_filter.mpr ⟨mem_monic_layer.mpr ⟨hD.mul hm,by rw [hD.natDegree_mul hm,hd];omega⟩,
      dvd_mul_right ..⟩
  · intro G _ H _ he
    exact mul_left_cancel₀ hD.ne_zero he
  · intro F hf
    obtain ⟨hF,G,rfl⟩ := mem_filter.mp hf
    obtain ⟨hm,hd⟩ := mem_monic_layer.mp hF
    have hG := Monic.of_mul_monic_left hD hm
    exact ⟨G,mem_monic_layer.mpr ⟨hG,by rw [hD.natDegree_mul hG] at hd;omega⟩,rfl⟩
  · intro G _
    rw [lambdaK_mul,Int.cast_mul]

theorem divisor_monic_lambda_norm {D : K[X]} (hD : D.Monic) {n : ℕ}
    (dn : D.natDegree ≤ n) :
    ‖∑ F ∈ (monics K n).filter (fun F => D∣F), (lambdaK F:ℂ)‖ ≤
      (qK K:ℝ)^((n-D.natDegree+1)/2) := by
  rw [divisor_monic_lambda hD dn,actual_lambda_coefficient,norm_mul]
  have L : ‖(lambdaK D:ℂ)‖ = 1 := by simp [lambdaK,hD.ne_zero,norm_pow]
  rw [L,one_mul]
  have q : (1:ℝ)≤qK K := by
    exact_mod_cast (Fintype.card_pos (α:=K))
  split_ifs
  · rw [norm_pow,Complex.norm_natCast]
    exact pow_le_pow_right₀ q (by omega)
  · rw [norm_neg,norm_pow,Complex.norm_natCast]


/-- Uniform over all unit-bounded coefficients supported on monic divisors of
degree at most L. A positive gap n-L gives the required exponential saving. -/
theorem weighted_calibration_remainder (n L : ℕ) (hLn : L ≤ n)
    (T : Finset K[X]) (w : K[X] → ℂ)
    (ht : ∀ D ∈ T, D.Monic ∧ D.natDegree ≤ L ∧ ‖w D‖ ≤ 1) :
    ‖∑ D ∈ T, w D*(∑ F ∈ (monics K n).filter (fun F => D∣F), (lambdaK F:ℂ))‖ ≤
      (L+1 : ℝ)*(qK K:ℝ)^(n-(n-L)/2) := by
  let q : ℝ := qK K
  have q1 : 1 ≤ q := by
    change (1:ℝ) ≤ (qK K:ℝ)
    exact_mod_cast (Fintype.card_pos (α:=K))
  have m (D : K[X]) (hD : D ∈ T) : D.natDegree ∈ range (L+1) :=
    mem_range.mpr (by have := (ht D hD).2.1; omega)
  have c (d : ℕ) : (((T.filter (fun D => D.natDegree=d)).card):ℝ) ≤ q^d := by
    have sub : T.filter (fun D => D.natDegree=d) ⊆ monics K d := fun D hD =>
      mem_monic_layer.mpr ⟨(ht D (mem_filter.mp hD).1).1,(mem_filter.mp hD).2⟩
    have h := card_le_card sub
    have e : (monics K d).card = qK K ^ d := by
      let : Fintype (MonicDegK K d) := fintypeMonicDegK K d
      rw [monics, card_image_of_injective _ Subtype.val_injective, card_univ, card_monicDegK]
    rw [e] at h
    dsimp [q]
    exact_mod_cast h
  let v (D : K[X]) : ℝ := ‖w D * (∑ F ∈ (monics K n).filter (fun F => D∣F), (lambdaK F:ℂ))‖
  calc
    _ ≤ ∑ D ∈ T, v D := norm_sum_le _ _
    _ = ∑ d ∈ range (L+1), ∑ D ∈ T.filter (fun D => D.natDegree=d), v D :=
      (sum_fiberwise_of_maps_to m v).symm
    _ ≤ ∑ _d ∈ range (L+1), q^(n-(n-L)/2) := by
      apply sum_le_sum
      intro d hd
      have dL : d≤L := by have := mem_range.mp hd; omega
      calc
        _ ≤ ∑ _D ∈ T.filter (fun D => D.natDegree=d), q^((n-d+1)/2) := by
          apply sum_le_sum
          intro D hD
          obtain ⟨hT,deg⟩ := mem_filter.mp hD
          have B := divisor_monic_lambda_norm (ht D hT).1 ((ht D hT).2.1.trans hLn)
          dsimp [v]
          rw [norm_mul]
          have nn := norm_nonneg (∑ F ∈ (monics K n).filter (fun F => D∣F), (lambdaK F:ℂ))
          have H := mul_le_mul_of_nonneg_right (ht D hT).2.2 nn
          rw [one_mul] at H
          exact H.trans (by simpa only [deg] using B)
        _ ≤ q^d*q^((n-d+1)/2) := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (c d) (by positivity)
        _ ≤ _ := by
          rw [←pow_add]
          exact pow_le_pow_right₀ q1 (by omega)
    _ = _ := by simp [q]


end
end SuperPolyChar2.Part55OrdinaryParityRemainder

#print axioms SuperPolyChar2.Part55OrdinaryParityRemainder.divisor_monic_lambda
#print axioms SuperPolyChar2.Part55OrdinaryParityRemainder.divisor_monic_lambda_norm

#print axioms SuperPolyChar2.Part55OrdinaryParityRemainder.weighted_calibration_remainder
