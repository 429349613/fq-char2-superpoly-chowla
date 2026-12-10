import SuperPolyChar2.Part46mSemiprimeMass
import SuperPolyChar2.Part47fSieveSchedule

/-! # Prime normalization of the one-third semiprime and triprime layers -/

namespace SuperPolyChar2.Part46m2

open Filter Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A Part47f
open scoped Topology
variable (K : Type*) [Field K] [Fintype K] [CharP K 2]

/-- Keeping the proper-divisor error in the elementary prime-polynomial
identity gives asymptotic constant one for the degree-n prime count. -/
theorem prime_ratio_one :
    Tendsto (fun n : ℕ => (n:ℝ)*Iq K n/(qK K:ℝ)^n) atTop (𝓝 1) := by
  let Q : ℝ := qK K
  have hQ : 1<Q := by dsimp only [Q,qK];exact_mod_cast (Fintype.one_lt_card : 1<Fintype.card K)
  have qp := zero_lt_one.trans hQ
  have e := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr qp.le) (inv_lt_one_of_one_lt₀ hQ)
  have ht : Tendsto (fun n : ℕ => n-(n/2+1)) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (2*b+4)] with n hn
    omega
  have low : Tendsto (fun n : ℕ => (1:ℝ)-(Q⁻¹)^(n-(n/2+1))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, sub_zero] using
      (tendsto_const_nhds (x:=(1:ℝ))).sub (e.comp ht)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    have h := Part32c.Iq_exact_lower_bound (K:=K) (by omega : 1≤n)
    have hr : Q^n≤(n:ℝ)*Iq K n + Q^(n/2+1) := by dsimp only [Q];exact_mod_cast h
    have hp : (Q⁻¹)^(n-(n/2+1)) * Q^n = Q^(n/2+1) := by
      conv_lhs => rhs; rw [show n=(n-(n/2+1))+(n/2+1) by omega, pow_add]
      rw [inv_pow,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ qp.ne'),one_mul]
    change 1-(Q⁻¹)^(n-(n/2+1))≤_ / Q^n
    rw [le_div_iff₀ (pow_pos qp n)]
    linarith only [hr,hp]
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    rw [div_le_iff₀ (pow_pos (qK_cast_pos (K:=K)) n),one_mul]
    exact_mod_cast Iq_upper_bound (K:=K) hn

theorem inverse_prime_ratio_one :
    Tendsto (fun n : ℕ => (qK K:ℝ)^n/((n:ℝ)*Iq K n)) atTop (𝓝 1) := by
  simpa only [inv_div,inv_one] using (prime_ratio_one K).inv₀ (by norm_num)

private theorem inv_nat : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))

private theorem gap_zero :
    Tendsto (fun n : ℕ => ((n-3*roughCut n:ℕ):ℝ)/(n:ℝ)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => n.sqrt) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b^2)] with n hn
    exact Nat.le_sqrt'.mpr hn
  have hi := inv_nat.comp ht
  have hi' := hi.add (inv_nat.const_mul 5)
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity)
  · filter_upwards [cutoff_geometry (C:=0) (by norm_num),eventually_ge_atTop (1:ℕ)] with n H hn
    have hgap := H.2.2.2.2.2.2.2.2.1
    have hnR : 0<(n:ℝ) := by exact_mod_cast hn
    have hs : 1≤n.sqrt := Nat.le_sqrt'.mpr (by simpa using hn)
    have hsR : 0<(n.sqrt:ℝ) := by exact_mod_cast hs
    have hgR : ((n-3*roughCut n:ℕ):ℝ) ≤ n.sqrt+5 := by exact_mod_cast hgap
    have sq : (n.sqrt:ℝ)*(n.sqrt:ℝ) ≤ n := by exact_mod_cast Nat.sqrt_le n
    change _ ≤ (n.sqrt:ℝ)⁻¹+5*(n:ℝ)⁻¹
    have lm : (n.sqrt:ℝ)/(n:ℝ) ≤ (n.sqrt:ℝ)⁻¹ := by
      rw [←one_div,div_le_div_iff₀ hnR hsR,one_mul];exact sq
    calc _ ≤ ((n.sqrt:ℝ)+5)/n := div_le_div_of_nonneg_right hgR hnR.le
      _ ≤ _ := by rw [add_div]; simpa only [div_eq_mul_inv] using add_le_add_left lm (5*(n:ℝ)⁻¹)
  · simpa only [Function.comp_def,mul_zero,zero_add] using hi'

theorem rough_cut_ratio : Tendsto (fun n : ℕ => (roughCut n:ℝ)/(n:ℝ)) atTop (𝓝 (1/3)) := by
  have lim := ((tendsto_const_nhds (x:=(1:ℝ))).sub gap_zero).div_const 3
  apply (show Tendsto (fun n : ℕ => (1-((n-3*roughCut n:ℕ):ℝ)/(n:ℝ))/3) atTop (𝓝 (1/3)) by
    simpa only [sub_zero] using lim).congr'
  filter_upwards [cutoff_geometry (C:=0) (by norm_num),eventually_ge_atTop (1:ℕ)] with n H hn
  have he := H.2.2.2.1
  have hr : (n:ℝ)=3*(roughCut n:ℝ)+((n-3*roughCut n:ℕ):ℝ) := by exact_mod_cast he
  have hp : 0<(n:ℝ) := by exact_mod_cast hn
  field_simp; linarith

theorem rough_log_ratio :
    Tendsto (fun n : ℕ => Real.log (((n-roughCut n:ℕ):ℝ)/roughCut n)) atTop (𝓝 (Real.log 2)) := by
  have hlim := (rough_cut_ratio.inv₀ (by norm_num)).sub (tendsto_const_nhds (x:=(1:ℝ)))
  have ratio : Tendsto (fun n : ℕ => ((n-roughCut n:ℕ):ℝ)/roughCut n) atTop (𝓝 2) := by
    apply (show Tendsto (fun n : ℕ => ((roughCut n:ℝ)/(n:ℝ))⁻¹-1) atTop (𝓝 2) by
      convert hlim using 1; norm_num).congr'
    filter_upwards [cutoff_geometry (C:=0) (by norm_num)] with n H
    have hz : 0<(roughCut n:ℝ) := by exact_mod_cast H.1
    have fit : roughCut n ≤ n := by unfold roughCut; omega
    rw [Nat.cast_sub fit,inv_div]
    field_simp
  exact ratio.log (by norm_num)

theorem semiprime_mass_le_log_two {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, (∑ d ∈ Icc (roughCut n) (n/2), (Iq K d:ℝ)*Iq K (n-d)) /
        Iq K n ≤ Real.log 2 + ε := by
  have ht : Tendsto roughCut atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [cutoff_geometry (C:=0) (by norm_num),eventually_ge_atTop (4*b)] with n H hb
    have := H.2.2.2.2.1; omega
  have hi := inv_nat.comp ht
  have up := (rough_log_ratio.add (hi.const_mul 2)).mul (inverse_prime_ratio_one K)
  have small := up.eventually_lt_const (show (Real.log 2+2*0)*1<Real.log 2+ε by linarith)
  filter_upwards [small, cutoff_geometry (C:=0) (by norm_num),eventually_ge_atTop (1:ℕ)] with n h H hn
  have u := Part46m.semiprime_mass K (n:=n) H.1 (by have := H.2.2.2.1; omega)
  have pos : 0<(n:ℝ) := by exact_mod_cast hn
  have q := pow_pos (qK_cast_pos (K:=K)) n
  have mu := mul_le_mul_of_nonneg_right u (show 0≤(qK K:ℝ)^n/((n:ℝ)*Iq K n) by positivity)
  change (Real.log _ + 2*((roughCut n:ℝ)⁻¹))*_ < _ at h
  refine le_trans ?_ (mu.trans (by simpa only [div_eq_mul_inv] using h.le))
  by_cases zero : Iq K n=0
  · simp [zero]
  · have hpos : (0:ℝ)<Iq K n := by exact_mod_cast Nat.pos_of_ne_zero zero
    apply le_of_eq; field_simp

theorem ordered_triprime_ratio_zero :
    Tendsto (fun n : ℕ => (Part46b.orderedTriprimes K (roughCut n) (n-3*roughCut n):ℝ)/Iq K n)
      atTop (𝓝 0) := by
  have hsum := (gap_zero.add inv_nat)
  have lim := (hsum.pow 2).const_mul 128
  apply squeeze_zero' (g:=fun n : ℕ => 128*(((n-3*roughCut n:ℕ):ℝ)/n + (n:ℝ)⁻¹)^2)
    (Eventually.of_forall fun _ => by positivity)
  · filter_upwards [cutoff_geometry (C:=0) (by norm_num),eventually_ge_atTop (1:ℕ)] with n H hn
    have h := Part46b.ordered_triprime_quadratic K H.1 H.2.2.2.1 H.2.2.2.2.1.le
    have pos : 0<(n:ℝ) := by exact_mod_cast hn
    by_cases e : Iq K n=0
    · simp [e]; positivity
    · have hp : (0:ℝ)<Iq K n := by exact_mod_cast Nat.pos_of_ne_zero e
      have hR : (n:ℝ)^2*Part46b.orderedTriprimes K (roughCut n) (n-3*roughCut n) ≤
          128*((n-3*roughCut n:ℕ)+1:ℝ)^2*Iq K n := by exact_mod_cast h
      rw [div_le_iff₀ hp]
      field_simp
      linarith only [hR]
  · simpa only [add_zero,zero_pow (by decide : (2:ℕ)≠0),mul_zero] using lim

end SuperPolyChar2.Part46m2
