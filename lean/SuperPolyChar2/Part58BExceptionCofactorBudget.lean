import SuperPolyChar2.Part58BExceptionCofactors
import SuperPolyChar2.Part58BExceptionBudget

/-! # Weighted cofactor screens with the complementary-range cutoffs -/
namespace SuperPolyChar2.Part58BExceptions
open Filter
open scoped Topology
noncomputable section

/-- First screen on b: floor(floor(m/40000)/4). -/
def leftCofactorMass (n i j : ℕ) : ℝ :=
  if 1000*(i+j) ≤ 969*n then
    (leftPowerCount n i j ((n-i-j)/40000/4) : ℝ)
  else 0

/-- First screen on d: floor(m/40000). -/
def rightCofactorMass (n i j : ℕ) : ℝ :=
  if 1000*(i+j) ≤ 969*n then
    (rightPowerCount n i j ((n-i-j)/40000) : ℝ)
  else 0

private theorem rounded_decay {A n e K : ℕ} (kpos : 0 < K)
    (he : 31*n ≤ K * (e+1)) (hA : A * 2^e ≤ 32 * 2^n) :
    (A : ℝ) / 2^n ≤ 64 * ((2 : ℝ) ^ (-31/(K : ℝ)))^n := by
  have hp : (0 : ℝ) < K := by exact_mod_cast kpos
  have hh : (31 : ℝ) * n ≤ (K : ℝ) * ((e : ℝ) + 1) := by exact_mod_cast he
  have hx : (31 : ℝ) * n / K ≤ (e : ℝ) + 1 := (div_le_iff₀ hp).mpr (by linarith)
  have ha : (A : ℝ) * 2^e ≤ 32 * (2 : ℝ)^n := by exact_mod_cast hA
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2^n)).mpr
  apply le_of_mul_le_mul_right _ (by positivity : (0 : ℝ) < 2^e)
  apply ha.trans
  rw [show (64 : ℝ) = 32*2 by norm_num, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_natCast (2:ℝ) n, ← Real.rpow_natCast (2:ℝ) e]
  have hpow : (2 : ℝ) ^ (n : ℝ) ≤ 2 * (2 : ℝ) ^ (-31 / (K : ℝ) * n) *
      (2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ (e : ℝ) := by
    rw [mul_comm 2 ((2 : ℝ) ^ (-31 / (K : ℝ) * n)), ← Real.rpow_add_one (by norm_num : (2:ℝ) ≠ 0), ← Real.rpow_add (by norm_num : (0:ℝ) < 2),
      ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [div_mul_eq_mul_div, neg_mul, neg_div]
    linarith
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 32)

theorem left_cofactor_decay (n i j : ℕ) :
    leftCofactorMass n i j / 2^n ≤ 64 * ((2 : ℝ) ^ (-31/320000000 : ℝ))^n := by
  unfold leftCofactorMass
  split_ifs with hr
  · simpa only [Nat.cast_ofNat] using rounded_decay (K := 320000000) (by decide)
      (by omega) (left_powerful_screen (n := n) (i := i) (j := j) (by omega) ((n-i-j)/40000/4))
  · rw [zero_div]; positivity

theorem right_cofactor_decay (n i j : ℕ) :
    rightCofactorMass n i j / 2^n ≤ 64 * ((2 : ℝ) ^ (-31/80000000 : ℝ))^n := by
  unfold rightCofactorMass
  split_ifs with hr
  · simpa only [Nat.cast_ofNat] using rounded_decay (K := 80000000) (by decide)
      (by omega) (right_powerful_screen (n := n) (i := i) (j := j) (by omega) ((n-i-j)/40000))
  · rw [zero_div]; positivity

theorem weighted_left_cofactor :
    Tendsto (fun n : ℕ => blockMass leftCofactorMass n / (2 : ℝ)^n) atTop (𝓝 0) := by
  apply weighted_exception_budget (C := 64)
    (ρ := (2 : ℝ)^(-31/320000000 : ℝ)) (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)) 0
  · intro n i j; unfold leftCofactorMass; split_ifs <;> positivity
  · exact Eventually.of_forall fun n i _ j _ => by
      simpa only [pow_zero, mul_one] using left_cofactor_decay n i j

theorem weighted_right_cofactor :
    Tendsto (fun n : ℕ => blockMass rightCofactorMass n / (2 : ℝ)^n) atTop (𝓝 0) := by
  apply weighted_exception_budget (C := 64)
    (ρ := (2 : ℝ)^(-31/80000000 : ℝ)) (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)) 0
  · intro n i j; unfold rightCofactorMass; split_ifs <;> positivity
  · exact Eventually.of_forall fun n i _ j _ => by
      simpa only [pow_zero, mul_one] using right_cofactor_decay n i j

end
end SuperPolyChar2.Part58BExceptions

#print axioms SuperPolyChar2.Part58BExceptions.left_cofactor_decay
#print axioms SuperPolyChar2.Part58BExceptions.right_cofactor_decay
#print axioms SuperPolyChar2.Part58BExceptions.weighted_left_cofactor
#print axioms SuperPolyChar2.Part58BExceptions.weighted_right_cofactor
