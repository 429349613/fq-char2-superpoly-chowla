import SuperPolyChar2.Part47jCharacterWeights

/-! # Exact monic Liouville totals for the Rosser parity calibration -/
namespace SuperPolyChar2.Part55OrdinaryParityCalibration
open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A Char2Chowla.Part27b2CS
open Part46f Part47c Part47j
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeMonicDegK

private def trivial : PolynomialCharacter (1 : K[X]) where
  value := 1
  periodic _ _ _ := rfl
  norm_eq f := by
    have hc : IsCoprime f (1 : K[X]) := ⟨0,1,by simp⟩
    simp [hc]

private def geometric (q : ℂ) : PowerSeries ℂ := PowerSeries.mk fun n => q^n

private def linear (q : ℂ) : PowerSeries ℂ := 1 - PowerSeries.C q * PowerSeries.X

private theorem coeff_shift (p : PowerSeries ℂ) (n : ℕ) :
    PowerSeries.coeff n (p * PowerSeries.X) =
      if 1 ≤ n then PowerSeries.coeff (n-1) p else 0 := by
  simpa only [pow_one] using PowerSeries.coeff_mul_X_pow' p 1 n

private theorem geom_linear (q : ℂ) : geometric q * linear q = 1 := by
  ext n
  simp only [linear,mul_sub,mul_one,map_sub,←mul_assoc,coeff_shift,PowerSeries.coeff_mul_C,geometric,PowerSeries.coeff_mk,
    PowerSeries.coeff_one]
  cases n with
  | zero => simp
  | succ n => simp [pow_succ]

private theorem L_trivial :
    LSeries (trivial (K:=K)) = geometric (qK K) := by
  ext n
  simp [LSeries, PolynomialCharacter.monicSum,trivial,geometric,card_monicDegK]

private theorem L_square :
    LSeries (Part46l.sqChar (trivial (K:=K))) = geometric (qK K) := by
  ext n
  simp [LSeries, PolynomialCharacter.monicSum,Part46l.sqChar,trivial,geometric,card_monicDegK]

private theorem mu_trivial :
    weightedSeries (trivial (K:=K)) muK = linear (qK K) := by
  have H := mobius_series_mul_L (trivial (K:=K))
  rw [L_trivial] at H
  calc
    _ = (weightedSeries (trivial (K:=K)) muK * geometric (qK K)) * linear (qK K) := by
      rw [mul_assoc,geom_linear,mul_one]
    _ = _ := by rw [H,one_mul]

private theorem lambda_trivial [CharP K 2] :
    weightedSeries (trivial (K:=K)) lambdaK =
      PowerSeries.expand 2 (by decide) (geometric (qK K)) * linear (qK K) := by
  rw [liouville_series, L_square, mu_trivial]

theorem actual_lambda_coefficient [CharP K 2] (n : ℕ) :
    (∑ F ∈ monics K n, (lambdaK F:ℂ)) =
      if 2∣n then (qK K:ℂ)^(n/2) else -(qK K:ℂ)^((n+1)/2) := by
  have E := congrArg (PowerSeries.coeff n) (lambda_trivial (K:=K))
  simp only [coeff_weightedSeries,weightedCoeff,trivial,MonoidHom.one_apply,one_mul,
    linear,mul_sub,mul_one,map_sub,←mul_assoc,coeff_shift,PowerSeries.coeff_mul_C,PowerSeries.coeff_expand,
    geometric,PowerSeries.coeff_mk] at E
  rw [E]
  cases n with
  | zero => simp
  | succ n =>
    have e : (2∣n+1) ↔ ¬2∣n := by omega
    by_cases H : 2∣n
    · simp [e,H,pow_succ,show (n+1+1)/2=n/2+1 by omega]
    · simp [e,H]

end
end SuperPolyChar2.Part55OrdinaryParityCalibration

#print axioms SuperPolyChar2.Part55OrdinaryParityCalibration.actual_lambda_coefficient
