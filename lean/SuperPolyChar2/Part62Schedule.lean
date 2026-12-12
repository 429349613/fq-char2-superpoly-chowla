import SuperPolyChar2.Part62Base

/-! # The common logarithmic and arithmetic windows -/

namespace SuperPolyChar2.Part62

open Filter Char2Chowla.Part27a1
open scoped Topology
noncomputable section

structure RangeData (n : ℕ) : Prop where
  big : 1000000 ≤ n
  logBig : 100 ≤ lg n
  logLo : n ≤ 2^(lg n)
  logHi : 2^(lg n) ≤ 2*n
  short : 1 ≤ cut n
  mid : cut n < screen n
  small : screen n ≤ low n
  len : 100000 * (depth n * screen n + cut n + 4*(lg n)^4 + 10) ≤ n
  side : cut n ≤ third n
  trip : n < 4 * third n
  third_le : third n ≤ edge n
  edge_lt : edge n < n/2
  mark : edge n + depth n * cut n + Part49c.bvMargin (qK K) n + 2 ≤ n/2
  weight : depth n * cut n ≤ 3*(lg n)^4
  width : n/2 - edge n ≤ 4*(lg n)^4
  gap : 3*third n + cut n ≤ n
  lower : n ≤ 3*third n + cut n + 2
  triWidth : n - 2*third n ≤ edge n
  splice : 3 * ((n - edge n)/2) + cut n ≤ n
  thirdLow : 3*low n + cut n ≤ n
  screenLower : n ≤ 2 * screen n * (lg n)^3

theorem lg_tendsto : Tendsto lg atTop atTop := by
  refine tendsto_atTop.2 fun B => ?_
  filter_upwards [eventually_ge_atTop (2^B+1)] with n hn
  have h : n ≤ 2^lg n := Nat.le_pow_clog (by decide) n
  by_contra! lt
  have := h.trans (Nat.pow_le_pow_right (by decide : 0<2) lt.le)
  omega

theorem cut_tendsto : Tendsto cut atTop atTop := by
  apply tendsto_atTop_mono _ lg_tendsto
  intro n
  unfold cut
  exact Nat.le_self_pow (by decide : 2 ≠ 0) _

theorem lg_bound {n : ℕ} (hn : 1<n) : 2^lg n ≤ 2*n := by
  have hp : 0<lg n := Nat.clog_pos (by decide) hn
  have h : 2^(lg n).pred < n := Nat.pow_pred_clog_lt_self 2 hn
  rw [← Nat.succ_pred_eq_of_pos hp,pow_succ]
  omega

theorem lg_pow_small (a c : ℕ) : ∀ᶠ n : ℕ in atTop, c*(lg n)^a ≤ n := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt a (show (1:ℝ)<2 by norm_num)).comp
    lg_tendsto
  have lim := h.const_mul ((2:ℝ)*c)
  simp only [mul_zero] at lim
  filter_upwards [lim.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)),
      eventually_ge_atTop 2] with n ht hn
  change 2*(c:ℝ)*((lg n:ℝ)^a / (2:ℝ)^(lg n)) < 1 at ht
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at ht
  have hd : 2*c*(lg n)^a < 2^lg n := by exact_mod_cast ht
  have := lg_bound hn
  rw [mul_assoc] at hd
  omega

theorem cut_pay (a c : ℕ) : ∀ᶠ n : ℕ in atTop, ((n:ℝ)+1)^a ≤ (2:ℝ)^(cut n / (c+1)) := by
  filter_upwards [lg_tendsto.eventually (eventually_ge_atTop (2*a*(c+1)+1))] with n hu
  have h : n ≤ 2^lg n := Nat.le_pow_clog (by decide) n
  have hbase : n+1 ≤ 2^(lg n+1) := by
    rw [pow_succ]
    have : 0<2^lg n := by positivity
    omega
  have hle : (lg n+1)*a ≤ cut n / (c+1) := by
    rw [Nat.le_div_iff_mul_le (by omega), cut, pow_two]
    calc
      _ ≤ (lg n * 2)*a*(c+1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      _ = lg n*(2*a*(c+1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have hb : (n:ℝ)+1 ≤ (2:ℝ)^(lg n+1) := by exact_mod_cast hbase
  apply (pow_le_pow_left₀ (by positivity) hb a).trans
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) hle

theorem exp_pay (a c : ℕ) : ∀ᶠ n : ℕ in atTop, ((n:ℝ)+1)^a ≤ (2:ℝ)^(n / (c+1)) := by
  filter_upwards [cut_pay a c, lg_pow_small 2 1] with n h hle
  have l : cut n ≤ n := by simpa only [cut,one_mul] using hle
  exact h.trans (pow_le_pow_right₀ (by norm_num) (Nat.div_le_div_right l))

theorem screen_tendsto : Tendsto screen atTop atTop := by
  refine tendsto_atTop.2 fun B => ?_
  filter_upwards [lg_pow_small 3 B,lg_tendsto.eventually (eventually_ge_atTop 1)] with n h hu
  exact (Nat.le_div_iff_mul_le (pow_pos (show 0<lg n from hu) 3)).mpr h

theorem factorial_pay (a : ℕ) : ∀ᶠ n : ℕ in atTop,
    (3 * (1+Real.log n))^(depth n) / ((depth n).factorial : ℝ) ≤ 1 / ((n:ℝ)+1)^a := by
  have big := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (Real.exp 6))
  filter_upwards [cut_pay (a+7) 0,big,eventually_ge_atTop 1] with n hp hb hn
  have he : 0<(n:ℝ) := by exact_mod_cast (show 0<n from hn)
  have hl : 0≤Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  let x : ℝ := 3*(1+Real.log n)
  have hx : 0≤x := by unfold x; positivity
  have h := Real.pow_div_factorial_le_exp (2*x) (by positivity) (depth n)
  rw [mul_pow, mul_div_assoc] at h
  have e : Real.exp (2*x) ≤ ((n:ℝ)+1)^7 := by
    have ee : 2*x=6+(6:ℕ)*Real.log n := by unfold x; norm_num; ring
    rw [ee, Real.exp_add, Real.exp_nat_mul,Real.exp_log he]
    calc
      _ ≤ ((n:ℝ)+1)*((n:ℝ)+1)^6 :=
        mul_le_mul (by change Real.exp 6 ≤ _; linarith) (by gcongr; linarith)
          (by positivity) (by positivity)
      _ = _ := by ring
  have pay : ((n:ℝ)+1)^a*((n:ℝ)+1)^7 ≤ (2:ℝ)^depth n := by
    rw [←pow_add]
    change ((n:ℝ)+1)^(a+7) ≤ (2:ℝ)^(cut n/1) at hp
    rw [Nat.div_one] at hp
    exact hp.trans (pow_le_pow_right₀ (by norm_num) (by unfold depth; omega))
  change x ^ depth n / _ ≤ _
  have hy : 0 ≤ x^depth n / ((depth n).factorial:ℝ) := by positivity
  have h1 := (mul_le_mul_of_nonneg_right pay hy).trans (h.trans e)
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have h2 : (x ^ depth n / ((depth n).factorial:ℝ))*((n:ℝ)+1)^a ≤ 1 :=
    le_of_mul_le_mul_right (by rw [one_mul]; convert h1 using 1; ring)
      (show 0<((n:ℝ)+1)^7 by positivity)
  rwa [div_mul_eq_mul_div,div_le_one (by positivity)] at h2

private theorem margin_upper {n : ℕ} (hn : 1 ≤ n) : Part49c.bvMargin (qK K) n ≤ 12*lg n := by
  have hq : qK K = 2 := by simp [qK,K]
  rw [hq,Part49c.bvMargin,Nat.ceil_le]
  push_cast
  have h : (n:ℝ) ≤ (2:ℝ)^(lg n) := by exact_mod_cast Nat.le_pow_clog (by decide : 1<2) n
  have e := Real.log_le_log (show 0<(n:ℝ) by exact_mod_cast hn) h
  rw [Real.log_pow] at e
  apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr
  linarith

set_option maxHeartbeats 1000000 in
theorem range_data : ∀ᶠ n : ℕ in atTop, RangeData n := by
  filter_upwards [eventually_ge_atTop 1000000, lg_tendsto.eventually (eventually_ge_atTop 600000),
    lg_pow_small 5 2, lg_pow_small 4 2000000] with n hn hu h5 h4
  have hp : 0 < lg n := by omega
  have hc : 100 ≤ cut n := by
    unfold cut
    have h := Nat.pow_le_pow_left hu 2
    norm_num at h
    omega
  have hu2 : 12*lg n ≤ cut n := by
    unfold cut
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  have hc4 : cut n ≤ (lg n)^4 := Nat.pow_le_pow_right hp (by decide : 2≤4)
  have h4e : (lg n)^4 = cut n * cut n := by
    unfold cut
    ring
  have hbig4 : 2*cut n ≤ (lg n)^4 := by
    rw [h4e]
    exact Nat.mul_le_mul_right _ (by omega)
  have hm : cut n < screen n := by
    change cut n+1 ≤ n / (lg n)^3
    rw [Nat.le_div_iff_mul_le (by positivity)]
    calc
      _ ≤ (2*cut n)*(lg n)^3 := Nat.mul_le_mul_right _ (by omega)
      _ = 2*(lg n)^5 := by unfold cut; ring
      _ ≤ _ := h5
  have hmul : screen n * (lg n)^3 ≤ n := Nat.div_mul_le_self _ _
  have hsmall : 600000 * (depth n * screen n) ≤ 3*n := by
    calc
      _ ≤ lg n * (depth n * screen n) := Nat.mul_le_mul_right _ hu
      _ ≤ lg n * (3*cut n * screen n) := Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ (by unfold depth; omega))
      _ = 3 * (screen n * (lg n)^3) := by unfold cut; ring
      _ ≤ _ := Nat.mul_le_mul_left 3 hmul
  have hbase : 100000 * (depth n * screen n + cut n + 4*(lg n)^4 + 10) ≤ n := by omega
  have hd : depth n * cut n ≤ 3*(lg n)^4 := by
    rw [h4e,← mul_assoc]
    exact Nat.mul_le_mul_right _ (by unfold depth; omega)
  have hs := Nat.le_mul_of_pos_left (screen n) (show 0<depth n by unfold depth; omega)
  have hhi := lg_bound (show 1<n by omega)
  have hlo : n ≤ 2^lg n := Nat.le_pow_clog (by decide) n
  have hmar := margin_upper (show 1≤n by omega)
  have hsl : n ≤ 2 * screen n * (lg n)^3 := by
    have lt : n < screen n * (lg n)^3 + (lg n)^3 := Nat.lt_div_mul_add (by positivity)
    rw [← Nat.succ_mul] at lt
    exact lt.le.trans (Nat.mul_le_mul_right _ (by omega))
  refine ⟨hn,by omega,hlo,hhi,by omega,hm,?_,hbase,?_,?_,?_,?_,?_,hd,?_,?_,?_,?_,?_,?_,hsl⟩
  all_goals (simp only [low,third,edge]; omega)

end
end SuperPolyChar2.Part62
