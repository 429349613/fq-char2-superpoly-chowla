import SuperPolyChar2.Part55OrdinaryCalibrationLimit

/-! # Exact floor level and relative, not absolute, calibration error -/
namespace SuperPolyChar2.Part55OrdinaryCalibrationRate
open Filter Part53GeneralPooledLimit Part55UniversalMertens Part55SwitchProfile Char2Chowla.Part27a1
open scoped Topology
noncomputable section

def level (δ : ℝ) (n : ℕ) : ℕ := ⌊(1-δ)*(n:ℝ)⌋₊

theorem level_le (δ : ℝ) (δ0 : 0≤δ) (n : ℕ) : level δ n≤n := by
  unfold level
  exact Nat.floor_le_of_le (by nlinarith [show (0:ℝ)≤n by positivity])

theorem level_ratio {δ : ℝ} (δ1 : δ≤1) :
    Tendsto (fun n : ℕ => (level δ n:ℝ)/(n:ℝ)) atTop (𝓝 (1-δ)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  have invlim : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  apply squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) _ invlim
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n np
  have p : (0:ℝ)<n := by exact_mod_cast np
  have f₀ : (level δ n:ℝ)≤(1-δ)*(n:ℝ) := Nat.floor_le (by positivity)
  have f₁ : (1-δ)*(n:ℝ)<(level δ n:ℝ)+1 := Nat.lt_floor_add_one _
  have u : (level δ n:ℝ)/(n:ℝ) ≤ 1-δ := (div_le_iff₀ p).mpr f₀
  rw [abs_of_nonpos (sub_nonpos.mpr u),neg_sub]
  rw [show 1-δ-(level δ n:ℝ)/(n:ℝ) =
      ((1-δ)*(n:ℝ)-(level δ n:ℝ))/(n:ℝ) by field_simp, ←one_div]
  exact div_le_div_of_nonneg_right (by linarith) p.le

theorem level_div_strictCut {δ u : ℝ} (δ1 : δ≤1) (up : 0<u) :
    Tendsto (fun n : ℕ => (level δ n:ℝ)/(strictCut u n:ℝ)) atTop (𝓝 ((1-δ)*u)) := by
  have Q := (level_ratio δ1).mul (strictCut_ratio_tendsto up)
  apply Q.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have n0 : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  change ((level δ n:ℝ)/(n:ℝ))*((n:ℝ)/(strictCut u n:ℝ))=_
  field_simp

variable (K : Type*) [Field K] [Fintype K] [CharP K 2]

/-- The same exact strict cutoff supplies the positive normalized Euler
limit. This is the extra factor missing from a bound divided only by q^n. -/
theorem scaled_euler_limit {u : ℝ} (up : 0<u) :
    Tendsto (fun n : ℕ => (n:ℝ)*universalMertensProduct K (strictCut u n)) atTop
      (𝓝 (u*Real.exp (-Real.eulerMascheroniConstant))) := by
  have M := (universal_mertens (K:=K)).comp (strictCut_tendsto up)
  have Q := (strictCut_ratio_tendsto up).mul M
  apply Q.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have n0 : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  have z0 : (strictCut u n:ℝ)≠0 := by
    exact_mod_cast (show strictCut u n≠0 by unfold strictCut; omega)
  change ((n:ℝ)/(strictCut u n:ℝ))*
      ((strictCut u n:ℝ)*universalMertensProduct K (strictCut u n)) = _
  field_simp

/-- Vanishing quantitative cost of the finite signed divisor remainder
after division by the actual mass q^n V₀(strictCut u n), for each fixed δ. -/
theorem normalized_remainder_tendsto {δ u : ℝ} (δ0 : 0<δ) (δ1 : δ≤1) (up : 0<u) :
    Tendsto (fun n : ℕ =>
      ((level δ n:ℝ)+1)*(qK K:ℝ)^(n-(n-level δ n)/2) /
        ((qK K:ℝ)^n*universalMertensProduct K (strictCut u n))) atTop (𝓝 0) := by
  let q : ℝ := qK K
  let r : ℝ := q⁻¹
  have q1 : 1<q := by
    change (1:ℝ)<(Fintype.card K:ℝ)
    exact_mod_cast Fintype.one_lt_card
  have qp : 0<q := by linarith
  have rp : 0<r := inv_pos.mpr qp
  have r1 : r<1 := inv_lt_one_of_one_lt₀ q1
  let b := r^(δ/4)
  have bp : 0≤b := Real.rpow_nonneg rp.le _
  have b1 : b<1 := Real.rpow_lt_one rp.le r1 (by linarith)
  have poly := tendsto_pow_const_mul_const_pow_of_lt_one 2 bp b1
  have poly2 : Tendsto (fun n : ℕ => (2:ℝ)*((n:ℝ)^2*b^n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using poly.const_mul 2
  have mid : Tendsto (fun n : ℕ => ((level δ n:ℝ)+1)*(n:ℝ)*r^((n-level δ n)/2))
      atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ poly2
    filter_upwards [eventually_ge_atTop (1:ℕ),
      tendsto_atTop.mp (tendsto_natCast_atTop_atTop (R:=ℝ)) (2/δ)] with n hn hd
    have gc : 2≤δ*(n:ℝ) := by
      have Y := (div_le_iff₀ δ0).mp hd
      linarith only [Y]
    have f₀ : (level δ n:ℝ)≤(1-δ)*(n:ℝ) := Nat.floor_le (by positivity)
    have LN := level_le δ δ0.le n
    have J : (((n-level δ n)/2:ℕ):ℝ)*2+1 ≥ (n:ℝ)-(level δ n:ℝ) := by
      rw [←Nat.cast_sub LN]
      exact_mod_cast (show (n-level δ n)/2*2+1≥n-level δ n by omega)
    have ej : δ/4*(n:ℝ)≤(((n-level δ n)/2:ℕ):ℝ) := by nlinarith only [f₀,J,gc]
    have R : r^((n-level δ n)/2)≤b^n := by
      rw [←Real.rpow_natCast r, ←Real.rpow_natCast b, ←Real.rpow_mul rp.le]
      exact Real.rpow_le_rpow_of_exponent_ge rp r1.le ej
    have A : ((level δ n:ℝ)+1)*(n:ℝ)≤2*(n:ℝ)^2 := by
      have Lc : (level δ n:ℝ)≤n := by exact_mod_cast LN
      have hc : (1:ℝ)≤n := by exact_mod_cast hn
      nlinarith
    calc
      _ ≤ (2*(n:ℝ)^2)*b^n := mul_le_mul A R (by positivity) (by positivity)
      _ = _ := by ring
  have lim := mid.div (scaled_euler_limit K up) (by positivity)
  rw [zero_div] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  let V := universalMertensProduct K (strictCut u n)
  let j := (n-level δ n)/2
  have jn : j≤n := by dsimp [j]; omega
  have N : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  have V0 : V≠0 := (universal_positive (K:=K) _).ne'
  change (((level δ n:ℝ)+1)*(n:ℝ)*r^j)/((n:ℝ)*V) =
    ((level δ n:ℝ)+1)*q^(n-j)/(q^n*V)
  rw [show q^n=q^(n-j)*q^j by rw [←pow_add,Nat.sub_add_cancel jn],show r=q⁻¹ from rfl,inv_pow]
  field_simp [N,V0,qp.ne']

end
end SuperPolyChar2.Part55OrdinaryCalibrationRate
#print axioms SuperPolyChar2.Part55OrdinaryCalibrationRate.level_div_strictCut
#print axioms SuperPolyChar2.Part55OrdinaryCalibrationRate.normalized_remainder_tendsto


