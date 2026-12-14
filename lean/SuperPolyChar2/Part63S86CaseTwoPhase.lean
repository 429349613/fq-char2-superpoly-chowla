import SuperPolyChar2.Part63S86CaseTwoRankin
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Actual Rankin-twisted Fourier factors at the two S86 Case 2 scales.
The floor cutoffs are valid at ξ=0 and t=0, and when the band is empty. -/

namespace SuperPolyChar2.Part63.S86CaseTwo
noncomputable section

def freqCut (x t : ℝ) : ℕ := ⌊x/(1000*(1+|t|))⌋₊

def freqWeight (x t : ℝ) (d : ℕ) : ℝ :=
  ‖Complex.exp (Complex.I * ((2*Real.pi*t*(d:ℝ)/x:ℝ):ℂ)) - 1‖

def rankinFreq (x t : ℝ) (d : ℕ) : ℝ :=
  (if (d:ℝ)<x then Real.exp ((d:ℝ)/(10*x)) else 1)*freqWeight x t d

theorem freqCut_fit {x t : ℝ} (hx : 0 ≤ x) :
    ((freqCut x t:ℕ):ℝ) ≤ x/(1000*(1+|t|)) :=
  Nat.floor_le (by positivity)

theorem freqCut_next (x t : ℝ) :
    x/(1000*(1+|t|)) < ((freqCut x t:ℕ):ℝ)+1 :=
  Nat.lt_floor_add_one _

theorem freqCut_degrees {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (n : ℕ) (ξ t : ℝ) :
    1000*max (freqCut (δ*n) ξ) (freqCut n t) ≤ n := by
  have N : (0:ℝ)≤n := by positivity
  have L (x u : ℝ) (hx0 : 0≤x) (hxn : x≤n) : 1000*freqCut x u ≤ n := by
    have H := mul_le_mul_of_nonneg_left (freqCut_fit (t:=u) hx0) (show (0:ℝ)≤1000 by norm_num)
    have H' : (1000:ℝ)*(freqCut x u:ℝ) ≤ x/(1+|u|) := by
      apply H.trans_eq
      field_simp
    have X : x/(1+|u|)≤x := by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith only [mul_nonneg hx0 (abs_nonneg u)]
    exact_mod_cast (H'.trans X).trans hxn
  by_cases hh : freqCut (δ*n) ξ ≤ freqCut n t
  · rw [max_eq_right hh]
    exact L n t N le_rfl
  · rw [max_eq_left (le_of_not_ge hh)]
    exact L (δ*n) ξ (mul_nonneg hδ N) (by nlinarith only [mul_le_mul_of_nonneg_right hδ1 N])

theorem freqWeight_nonneg (x t : ℝ) (d : ℕ) : 0 ≤ freqWeight x t d := norm_nonneg _

theorem freqWeight_le_two (x t : ℝ) (d : ℕ) : freqWeight x t d ≤ 2 := by
  unfold freqWeight
  exact (norm_sub_le _ _).trans_eq (by rw [Complex.norm_exp_I_mul_ofReal,norm_one]; norm_num)

theorem rankinFreq_nonneg (x t : ℝ) (d : ℕ) : 0 ≤ rankinFreq x t d := by
  unfold rankinFreq
  split_ifs <;> exact mul_nonneg (by positivity) (freqWeight_nonneg x t d)

theorem rankinFreq_le_four {x : ℝ} (hx : 0<x) (t : ℝ) (d : ℕ) : rankinFreq x t d≤4 := by
  unfold rankinFreq
  have f : (if (d:ℝ)<x then Real.exp ((d:ℝ)/(10*x)) else 1) ≤ 2 := by
    split_ifs with H
    · exact (heavy_rankin_factor_lt_two hx H).le
    · norm_num
  simpa only [show (2:ℝ)*2=4 by norm_num] using
    mul_le_mul f (freqWeight_le_two x t d) (freqWeight_nonneg _ _ _) (by norm_num : (0:ℝ)≤2)

theorem freqWeight_le_linear {x : ℝ} (hx : 0<x) (t : ℝ) (d : ℕ) :
    freqWeight x t d ≤ 8* |t| *(d:ℝ)/x := by
  unfold freqWeight
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x:=2*Real.pi*t*(d:ℝ)/x)).trans ?_
  rw [Real.norm_eq_abs,abs_div,abs_mul,abs_mul,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*Real.pi),
    abs_of_nonneg (by positivity : (0:ℝ)≤d),abs_of_pos hx]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith only [Real.pi_lt_four] : (2:ℝ)*Real.pi≤8) (abs_nonneg t)) (by positivity)) hx.le

theorem rankinFreq_le_linear {x : ℝ} (hx : 0<x) (t : ℝ) (d : ℕ) :
    rankinFreq x t d ≤ 16* |t| *(d:ℝ)/x := by
  unfold rankinFreq
  have f : (if (d:ℝ)<x then Real.exp ((d:ℝ)/(10*x)) else 1) ≤ 2 := by
    split_ifs with H
    · exact (heavy_rankin_factor_lt_two hx H).le
    · norm_num
  apply (mul_le_mul f (freqWeight_le_linear hx t d) (freqWeight_nonneg _ _ _) (by norm_num)).trans_eq
  ring

private theorem weighted_cutoff {x : ℝ} (hx : 0<x) (t : ℝ) {d : ℕ}
    (hd : d ≤ freqCut x t) :
    |t| * (d:ℝ)/x ≤ 1/1000 := by
  have H : (d:ℝ) ≤ x/(1000*(1+|t|)) :=
    (show (d:ℝ)≤freqCut x t from by exact_mod_cast hd).trans (freqCut_fit hx.le)
  have Dh := (le_div_iff₀ (by positivity : 0<(1000:ℝ)*(1+|t|))).mp H
  apply (div_le_iff₀ hx).mpr
  nlinarith only [Dh,show 0≤(d:ℝ) by positivity]

theorem rankinFreq_small {x : ℝ} (hx : 0<x) {t : ℝ} {d : ℕ} (hd : d≤freqCut x t) :
    rankinFreq x t d ≤ 16/1000 := by
  apply (rankinFreq_le_linear hx t d).trans
  have H := mul_le_mul_of_nonneg_left (weighted_cutoff hx t hd) (show (0:ℝ)≤16 by norm_num)
  calc
    _ = 16*(|t| *(d:ℝ)/x) := by ring
    _ ≤ _ := by norm_num at H ⊢; exact H

theorem freqWeight_small {x : ℝ} (hx : 0<x) {t : ℝ} {d : ℕ} (hd : d≤freqCut x t) :
    freqWeight x t d ≤ 8/1000 := by
  apply (freqWeight_le_linear hx t d).trans
  have H := mul_le_mul_of_nonneg_left (weighted_cutoff hx t hd) (show (0:ℝ)≤8 by norm_num)
  calc
    _ = 8*(|t| *(d:ℝ)/x) := by ring
    _ ≤ _ := by norm_num at H ⊢; exact H

end
end SuperPolyChar2.Part63.S86CaseTwo

#print axioms SuperPolyChar2.Part63.S86CaseTwo.freqCut_degrees
#print axioms SuperPolyChar2.Part63.S86CaseTwo.rankinFreq_small
#print axioms SuperPolyChar2.Part63.S86CaseTwo.freqWeight_small
