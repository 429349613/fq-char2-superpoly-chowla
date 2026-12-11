import SuperPolyChar2.Part53LogSchedule

/-! # The actual logarithmic window meets the mixed-band hypotheses -/
namespace SuperPolyChar2.Part53LogSchedule
open Filter Asymptotics

theorem window_pos (n : ℕ) : 1 ≤ window n := by unfold window rankCut; omega

theorem window_poly : ∀ᶠ (n : ℕ) in atTop, (2:ℝ)^window n ≤ (n:ℝ)^48 := by
  filter_upwards [eventually_ge_atTop 4] with n hn
  have u : 2*(n+1) ≤ n*n := by
    calc
      _ ≤ 4*n := by omega
      _ ≤ _ := Nat.mul_le_mul_right n hn
  have H := (upper_window n).trans (Nat.pow_le_pow_left u 24)
  rw [←pow_two,←pow_mul] at H
  exact_mod_cast H

theorem window_log_le {n : ℕ} (hn : 1≤n) :
    (window n:ℝ) ≤ 24*(Real.log (n:ℝ)/Real.log 2+2) := by
  have p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let L := Nat.log 2 (n+1)
  have hp : (2:ℝ)^L ≤ 2*(n:ℝ) := by
    exact_mod_cast (Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)).trans
      (by omega : n+1 ≤ 2*n)
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have logs := Real.log_le_log (pow_pos (by norm_num : (0:ℝ)<2) L) hp
  rw [Real.log_pow,Real.log_mul (by norm_num : (2:ℝ)≠0) np.ne'] at logs
  have e : (window n:ℝ) = 24*((L:ℝ)+1) := by
    unfold window rankCut L
    push_cast
    ring
  rw [e]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have A : (L:ℝ) ≤ (Real.log (n:ℝ)+Real.log 2)/(Real.log 2) := by
    apply (le_div_iff₀ p).mpr
    linarith
  rw [add_div,div_self p.ne'] at A
  linarith

theorem window_sqrt : ∀ᶠ (n : ℕ) in atTop, (window n:ℝ) ≤ Real.sqrt (n:ℝ) := by
  have p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := ((isLittleO_log_rpow_atTop (r:=1/2) (by norm_num)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))).bound (div_pos p (by norm_num : (0:ℝ)<48))
  have t : Tendsto (fun n : ℕ => Real.sqrt (n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h, t.eventually (eventually_ge_atTop (96:ℝ)), eventually_ge_atTop 1]
    with n H Hs hn
  change ‖Real.log (n:ℝ)‖ ≤ (Real.log 2/48)*‖(n:ℝ)^(1/2:ℝ)‖ at H
  rw [←Real.sqrt_eq_rpow,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)] at H
  have L : Real.log (n:ℝ)/Real.log 2 ≤ Real.sqrt (n:ℝ)/48 := by
    apply (div_le_iff₀ p).mpr
    have E := (le_abs_self (Real.log (n:ℝ))).trans H
    nlinarith only [E]
  refine (window_log_le hn).trans ?_
  change 96 ≤ Real.sqrt (n:ℝ) at Hs
  linarith

theorem window_rough_cut : ∀ᶠ (n : ℕ) in atTop, window n < n/3+1 := by
  have t : Tendsto (fun n : ℕ => Real.sqrt (n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [window_sqrt,t.eventually (eventually_ge_atTop (4:ℝ)),
    eventually_ge_atTop 1] with n hn h4 hn1
  change 4 ≤ Real.sqrt (n:ℝ) at h4
  have hs : 4*Real.sqrt (n:ℝ) ≤ n := by
    have H := mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg (n:ℝ))
    nlinarith only [H,Real.sq_sqrt (show 0≤(n:ℝ) by positivity)]
  have Hn : 4*(window n) ≤ n := by exact_mod_cast (by linarith : (4:ℝ)*window n≤n)
  omega

end SuperPolyChar2.Part53LogSchedule

#print axioms SuperPolyChar2.Part53LogSchedule.window_poly
#print axioms SuperPolyChar2.Part53LogSchedule.window_sqrt
#print axioms SuperPolyChar2.Part53LogSchedule.window_rough_cut
