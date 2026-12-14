import SuperPolyChar2.Part63LowDiagonalGate
import SuperPolyChar2.Part63LowDiagonalGatedCubic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Uniform small-diagonal asymptotics, with r shifted by at most one
to enforce the physical parity. Only the exponentially decreasing
terms absorb the number of divisors of the moving h. -/
namespace SuperPolyChar2.Part63
open Part36b1b Polynomial Finset Filter Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical Topology BigOperators
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

theorem compactLow_eventually_poly_exp {q c C : ℝ} (hq : 1 < q)
    (hc : 0 < c) (hC : 0 ≤ C) (B d : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      C*((n:ℝ)+1)^d*q^(-c*(n:ℝ))*(n:ℝ)^B ≤ 1/4 := by
  let a := c*Real.log q
  have ha : 0 < a := mul_pos hc (Real.log_pos hq)
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((d+B:ℕ):ℝ) a ha).comp
    tendsto_natCast_atTop_atTop
  have ht' := ht.const_mul (C*2^d)
  rw [mul_zero] at ht'
  filter_upwards [ht'.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4)),
    eventually_ge_atTop (1:ℕ)] with n hn hn₁
  have hNr : 1 ≤ (n:ℝ) := by exact_mod_cast hn₁
  have he : q^(-c*(n:ℝ)) = Real.exp (-a*(n:ℝ)) := by
    rw [Real.rpow_def_of_pos (zero_lt_one.trans hq)]
    unfold a
    congr 1
    ring
  change (C*2^d) * ((n:ℝ)^((d+B:ℕ):ℝ)*Real.exp (-a*(n:ℝ))) < 1/4 at hn
  rw [Real.rpow_natCast,pow_add] at hn
  rw [he]
  refine le_of_lt (lt_of_le_of_lt ?_ hn)
  calc
    _ ≤ C*(2*(n:ℝ))^d*Real.exp (-a*(n:ℝ))*(n:ℝ)^B := by
      gcongr
      linarith
    _ = _ := by rw [mul_pow]; ring

private theorem compactLow_pow_div_floor {q : ℝ} (hq : 1 < q)
    {n d : ℕ} (_hd : 0 < d) (hn : 2*d ≤ n) :
    1/q^(n/d) ≤ q^(-(1/(2*(d:ℝ)))*(n:ℝ)) := by
  have hn' : n ≤ 2*d*(n/d) := by
    have ht := Nat.mod_lt n _hd
    have he := Nat.mod_add_div n d
    have hprod : d ≤ d*(n/d) := Nat.le_mul_of_pos_right d (Nat.div_pos (by omega) _hd)
    rw [Nat.mul_assoc]
    omega
  rw [one_div, ←Real.rpow_natCast, ←Real.rpow_neg (zero_lt_one.trans hq).le]
  apply Real.rpow_le_rpow_of_exponent_le hq.le
  have hD : 0 < 2*(d:ℝ) := by positivity
  have hN : (n:ℝ) ≤ (2*(d:ℝ))*((n/d:ℕ):ℝ) := by exact_mod_cast hn'
  have hle : (n:ℝ)/(2*(d:ℝ)) ≤ ((n/d:ℕ):ℝ) := by
    apply (div_le_iff₀ hD).2
    linarith only [hN,show ((n/d:ℕ):ℝ)*(2*(d:ℝ))=(2*(d:ℝ))*((n/d:ℕ):ℝ) by ring]
  linarith only [hle,show (n:ℝ)/(2*(d:ℝ))=(1/(2*(d:ℝ)))*(n:ℝ) by ring]

set_option maxHeartbeats 600000 in
private theorem compactLow_cubic_exp {n : ℕ} (hn : 2000 ≤ n) :
    compactLowCubicRate K (n/10) (n/1000) ≤
      (513:ℝ)^((512:ℝ)⁻¹)*(qK K:ℝ)^(-(1/1024000:ℝ)*(n:ℝ)) := by
  let q : ℝ := qK K
  have hq : 1 < q := (by norm_num : (1:ℝ)<2).trans_le (qK_cast_ge_two (K:=K))
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hh : 2*(n/1000) ≤ n/10 := by omega
  have hs : q^(n/1000) ≤ Real.sqrt (q^(n/10)) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).2
    rw [←pow_mul,Nat.mul_comm]
    exact pow_le_pow_right₀ hq.le hh
  have hb : 2/Real.sqrt (q^(n/10)) + 511*(q^(n/1000))⁻¹ ≤ 513 * (1/q^(n/1000)) := by
    refine (add_le_add (div_le_div_of_nonneg_left (by norm_num) (pow_pos hq0 _) hs) le_rfl).trans_eq ?_
    ring
  have hh' := compactLow_pow_div_floor hq (d:=1000) (by decide) (by omega : 2*1000 ≤ n)
  unfold compactLowCubicRate
  change (2/Real.sqrt (q^(n/10)) + 511*(q^(n/1000))⁻¹)^((512:ℝ)⁻¹) ≤ _
  have hB := hb.trans (mul_le_mul_of_nonneg_left hh' (by norm_num))
  refine (Real.rpow_le_rpow (by positivity) hB (by positivity : 0 ≤ (512:ℝ)⁻¹)).trans_eq ?_
  rw [Real.mul_rpow (by norm_num) (by positivity),←Real.rpow_mul hq0.le]
  congr 2
  push_cast
  ring

set_option maxHeartbeats 600000 in
/-- The divisor-weighted linear saving is uniform before summing over
outer cells. No q^{o(n)} factor is applied to the sublinear axis. -/
theorem compactLow_short_rate_exp :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} {h : K[X]}, 20000 ≤ n → h ≠ 0 → h.natDegree ≤ n →
      ((monicDivisorsK h).card:ℝ)*(64*((n:ℝ)+1)^4)*
        (compactLowCubicRate K (n/10) (n/1000)+
          ((n+1:ℕ):ℝ)/(qK K:ℝ)^(n/5000)+((n+1:ℕ):ℝ)/(qK K:ℝ)^(n/5000)+
          1/(qK K:ℝ)^(n/10)) ≤
        C*((n:ℝ)+1)^5*(qK K:ℝ)^(-(1/2048000:ℝ)*(n:ℝ)) := by
  obtain ⟨C,hC,hτ⟩ := compactLow_shift_divisor_bound (K:=K) (by norm_num : (0:ℝ) < 1/2048000)
  let R := (513:ℝ)^((512:ℝ)⁻¹)
  refine ⟨64*C*(R+3),by positivity,?_⟩
  intro n h hn hh hd
  let q : ℝ := qK K
  let N : ℝ := (n:ℝ)+1
  let e : ℝ := -(1/1024000:ℝ)*(n:ℝ)
  have hq : 1<q := (by norm_num : (1:ℝ)<2).trans_le (qK_cast_ge_two (K:=K))
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hN : 1 ≤ N := by unfold N; linarith [show (0:ℝ)≤n by positivity]
  have hT : (monicDivisorsK h).card ≤ C*q^((1/2048000:ℝ)*(n:ℝ)) := by
    refine (hτ h hh).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    exact Real.rpow_le_rpow_of_exponent_le hq.le
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hd) (by norm_num))
  have h5000 : 1/q^(n/5000) ≤ q^e :=
    (compactLow_pow_div_floor hq (d:=5000) (by decide) (by omega : 2*5000 ≤ n)).trans
      (Real.rpow_le_rpow_of_exponent_le hq.le (by unfold e; norm_num; linarith [show (0:ℝ)≤n by positivity]))
  have h10 : 1/q^(n/10) ≤ q^e :=
    (compactLow_pow_div_floor hq (d:=10) (by decide) (by omega : 2*10 ≤ n)).trans
      (Real.rpow_le_rpow_of_exponent_le hq.le (by unfold e; norm_num; linarith [show (0:ℝ)≤n by positivity]))
  have hRT := compactLow_cubic_exp (K:=K) (by omega : 2000 ≤ n)
  have hR0 : 0 ≤ R := by positivity
  change (monicDivisorsK h).card*(64*N^4)*
      (compactLowCubicRate K (n/10) (n/1000)+
        ((n+1:ℕ):ℝ)/q^(n/5000)+((n+1:ℕ):ℝ)/q^(n/5000)+1/q^(n/10)) ≤ _
  push_cast
  change (monicDivisorsK h).card*(64*N^4)*
      (compactLowCubicRate K (n/10) (n/1000)+N/q^(n/5000)+N/q^(n/5000)+1/q^(n/10)) ≤ _
  have hBound : compactLowCubicRate K (n/10) (n/1000)+
      N/q^(n/5000)+N/q^(n/5000)+1/q^(n/10) ≤ (R+3)*N*q^e := by
    have hNR : R ≤ R*N := by nlinarith only [mul_nonneg hR0 (sub_nonneg.mpr hN)]
    have hE₁ : N/q^(n/5000) ≤ N*q^e := by
      simpa only [mul_one_div] using mul_le_mul_of_nonneg_left h5000 (zero_le_one.trans hN)
    have hE₂ : q^e ≤ N*q^e := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hN (Real.rpow_nonneg hq0.le _)
    have hE₀ := (show compactLowCubicRate K (n/10) (n/1000) ≤ R*q^e from hRT).trans
      (mul_le_mul_of_nonneg_right hNR (Real.rpow_nonneg hq0.le _))
    exact (add_le_add (add_le_add (add_le_add hE₀ hE₁) hE₁) (h10.trans hE₂)).trans_eq (by ring)
  have hRnn : 0 ≤ compactLowCubicRate K (n/10) (n/1000) := by
    unfold compactLowCubicRate
    positivity
  calc
    _ ≤ (C*q^((1/2048000:ℝ)*(n:ℝ)))*(64*N^4)*((R+3)*N*q^e) := by gcongr
    _ = _ := by
      have he : q^((1/2048000:ℝ)*(n:ℝ))*q^e = q^(-(1/2048000:ℝ)*(n:ℝ)) := by
        rw [←Real.rpow_add hq0]
        congr 1
        unfold e
        ring
      change _ = 64*C*(R+3)*N^5*q^(-(1/2048000:ℝ)*(n:ℝ))
      rw [←he]
      ring


end
end SuperPolyChar2.Part63
