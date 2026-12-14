import SuperPolyChar2.Part63S86CaseTwoHeavyFrequency

/-! Absorb the fixed cutoff-ratio powers in the actual Case 2 arithmetic
estimate. The result is already on the correct n^{-2} scale, with the
one factor δ coming from the height of the smooth collar kernel. -/

namespace SuperPolyChar2.Part63.S86CaseTwo
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK

def freqDecayConst (K : Type*) [Field K] [Fintype K] : ℝ :=
  freqConst K * (1000:ℝ)^2 * (2000:ℝ)^(FExp+YExp) *
    (FExp.factorial:ℝ)*(100:ℝ)^FExp * Real.exp (1/10)

private theorem cut_ratio (x t : ℝ) :
    x/((freqCut x t:ℝ)+1) ≤ 1000*(1+|t|) := by
  apply (div_le_iff₀ (by positivity)).mpr
  have H := (div_lt_iff₀ (by positivity : (0:ℝ)<1000*(1+|t|))).mp (freqCut_next x t)
  linarith only [H]

theorem heavy_frequency_decay {n : ℕ} {h : K[X]} {δ : ℝ}
    (hn : 0<n) (hd : 0<δ) (hd1 : δ≤1)
    (hh : h.degree<n) (h0 : h ≠ 0) (hadm : qK K = 2 → X*(X+1)∣h) (ξ t : ℝ) :
    (δ*(n:ℝ)^2) *
      ((∑ F : MonicDegK K n, if IsCoprime h F.val ∧ heavySmoothRegion δ n F.val then
        (∏ P∈irredSuppK F.val,freqWeight (δ*n) ξ P.natDegree) *
          (∏ P∈irredSuppK (F.val+h),freqWeight n t P.natDegree) else 0) /
        (qK K:ℝ)^n) ≤
      freqDecayConst K * movingSingular h * Real.exp (-(3:ℝ)/(100*δ)) *
        (1+|ξ|)^(FExp+1)*(1+|t|)^(YExp+1) := by
  let u := ((freqCut (δ*n) ξ : ℕ):ℝ)+1
  let v := ((freqCut n t : ℕ):ℝ)+1
  let P := 1+|ξ|
  let Q := 1+|t|
  let σ := movingSingular h
  let C := freqConst K
  let R := Real.exp (-(1:ℝ)/(25*δ))
  let S := Real.exp (1/10:ℝ)
  have nh : 0 < (n:ℝ) := by exact_mod_cast hn
  have pu : 0<u := by dsimp [u]; positivity
  have pv : 0<v := by dsimp [v]; positivity
  have pP : 0<P := by dsimp [P]; positivity
  have pQ : 0<Q := by dsimp [Q]; positivity
  have σ0 : 0≤σ := (by norm_num : (0:ℝ)≤1/9).trans (movingSingular_ge_ninth hadm)
  have C0 : 0≤C := by unfold C freqConst Part52JointBinBound.rate; positivity
  have R0 : 0≤R := by dsimp [R]; positivity
  have S0 : 0≤S := by dsimp [S]; positivity
  have hF : δ*n/u≤1000*P := cut_ratio (δ*n) ξ
  have hY : (n:ℝ)/v≤1000*Q := cut_ratio n t
  have n1 : (1:ℝ)≤n := by exact_mod_cast hn
  have cutF : ((n:ℝ)+1)/u≤(2000/δ)*P := by
    have D := mul_le_mul_of_nonneg_left hF (show 0≤2/δ by positivity)
    have e1 : (2/δ)*(δ*n/u) = 2*n/u := by field_simp
    have e2 : (2/δ)*(1000*P) = (2000/δ)*P := by ring
    rw [e1,e2] at D
    exact (div_le_div_of_nonneg_right (by linarith only [n1]) pu.le).trans D
  have cutY : ((n:ℝ)+1)/v≤2000*Q := by
    have H := mul_le_mul_of_nonneg_left hY (show (0:ℝ)≤2 by norm_num)
    have e : 2*((n:ℝ)/v)=2*n/v := by ring
    rw [e] at H
    exact (div_le_div_of_nonneg_right (by linarith only [n1]) pv.le).trans
      (H.trans_eq (by ring))
  have h := actual_heavy_frequency hn hd hd1 hh h0 hadm ξ t
  have h' := mul_le_mul_of_nonneg_left h (show 0≤δ*(n:ℝ)^2 by positivity)
  apply h'.trans
  change δ*(n:ℝ)^2*((R*S)*(C*σ/(u*v)*(((n:ℝ)+1)/u)^FExp*(((n:ℝ)+1)/v)^YExp)) ≤ _
  have scalar :
      (δ*n/u)*((n:ℝ)/v)*((((n:ℝ)+1)/u)^FExp)*(((n:ℝ)+1)/v)^YExp ≤
        (1000*P)*(1000*Q)*(((2000/δ)*P)^FExp)*((2000*Q)^YExp) :=
    mul_le_mul (mul_le_mul (mul_le_mul hF hY (by positivity) (by positivity))
      (pow_le_pow_left₀ (by positivity) cutF _) (by positivity) (by positivity))
      (pow_le_pow_left₀ (by positivity) cutY _) (by positivity) (by positivity)
  have Abs := heavy_rankin_absorb FExp (x:=δ⁻¹) (by positivity)
  have ER : Real.exp (-δ⁻¹/25) = R := by unfold R; congr 1; ring
  have ES : Real.exp (-3*δ⁻¹/100) = Real.exp (-(3:ℝ)/(100*δ)) := by congr 1; ring
  rw [ER,ES] at Abs
  calc
    _ = (C*σ*R*S)*((δ*n/u)*((n:ℝ)/v)*((((n:ℝ)+1)/u)^FExp)*(((n:ℝ)+1)/v)^YExp) := by
      field_simp
    _ ≤ (C*σ*R*S)*((1000*P)*(1000*Q)*(((2000/δ)*P)^FExp)*((2000*Q)^YExp)) :=
      mul_le_mul_of_nonneg_left scalar (by positivity)
    _ = (C*σ*S*(1000:ℝ)^2*(2000:ℝ)^(FExp+YExp)*P^(FExp+1)*Q^(YExp+1))*(δ⁻¹^FExp*R) := by
      rw [mul_pow,mul_pow,div_eq_mul_inv,mul_pow,pow_add (2000:ℝ),pow_succ P,pow_succ Q]
      ring
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_left Abs (by positivity)).trans_eq
      unfold freqDecayConst C S σ P Q
      ring

end
end SuperPolyChar2.Part63.S86CaseTwo

#print axioms SuperPolyChar2.Part63.S86CaseTwo.heavy_frequency_decay
