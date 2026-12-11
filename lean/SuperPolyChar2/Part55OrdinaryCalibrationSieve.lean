import SuperPolyChar2.Part55OrdinaryParityRemainder

/-! # Finite comparison of parity-weighted monic sieves with their density model -/
namespace SuperPolyChar2.Part55OrdinaryCalibrationSieve
open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A Char2Chowla.Part27b2CS
open Part46f Part46h1 Part55OrdinaryParityRemainder
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

omit [CharP K 2] in
theorem monic_divisor_card {D : K[X]} (hD : D.Monic) {n : ℕ}
    (dn : D.natDegree ≤ n) :
    ((monics K n).filter (fun F => D∣F)).card = qK K^(n-D.natDegree) := by
  calc
    _ = (monics K (n-D.natDegree)).card := by
      symm
      refine card_bij (fun G _ => D*G) ?_ ?_ ?_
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
    _ = _ := by
      let : Fintype (MonicDegK K (n-D.natDegree)) := fintypeMonicDegK K _
      rw [monics,card_image_of_injective _ Subtype.val_injective,card_univ,card_monicDegK]

def weightedDivisor (T : Finset K[X]) (w : K[X] → ℂ) (F : K[X]) : ℂ :=
  ∑ D ∈ T.filter (fun D => D∣F), w D

theorem weighted_monic_calibration (n L : ℕ) (hLn : L ≤ n)
    (T : Finset K[X]) (w : K[X] → ℂ) (c : ℂ)
    (ht : ∀ D ∈ T, D.Monic ∧ D.natDegree ≤ L ∧ ‖w D‖ ≤ 1) (hc : ‖c‖ ≤ 1) :
     ‖(∑ F ∈ monics K n, weightedDivisor T w F*(1+c*(lambdaK F:ℂ))) -
        (∑ D ∈ T, w D*(qK K:ℂ)^(n-D.natDegree))‖ ≤
      (L+1 : ℝ)*(qK K:ℝ)^(n-(n-L)/2) := by
  have exchange (v : K[X] → ℂ) :
      (∑ F ∈ monics K n, weightedDivisor T w F*v F) =
        ∑ D ∈ T, w D*(∑ F ∈ (monics K n).filter (fun F => D∣F), v F) := by
    unfold weightedDivisor
    simp_rw [sum_mul,mul_sum, sum_filter]
    rw [sum_comm]

  rw [exchange]
  have E (D : K[X]) (hD : D∈T) :
      w D*(∑ F ∈ (monics K n).filter (fun F => D∣F), (1+c*(lambdaK F:ℂ))) =
        w D*(qK K:ℂ)^(n-D.natDegree) +
        c*(w D*(∑ F ∈ (monics K n).filter (fun F => D∣F), (lambdaK F:ℂ))) := by
    rw [sum_add_distrib, ←mul_sum, sum_const, nsmul_eq_mul,
      monic_divisor_card (ht D hD).1 ((ht D hD).2.1.trans hLn)]
    push_cast
    ring
  rw [sum_congr rfl E,sum_add_distrib,add_sub_cancel_left,←mul_sum,norm_mul]
  exact (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans
    (by simpa only [one_mul] using weighted_calibration_remainder n L hLn T w ht)

end
end SuperPolyChar2.Part55OrdinaryCalibrationSieve

#print axioms SuperPolyChar2.Part55OrdinaryCalibrationSieve.weighted_monic_calibration
