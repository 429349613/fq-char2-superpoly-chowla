import SuperPolyChar2.Part47dPrimeRemainder
import SuperPolyChar2.Part47fSieveSchedule
import SuperPolyChar2.Part45wGlobalSchedule

/-! # Normalized error terms in the shifted-prime sieve -/

namespace SuperPolyChar2.Part47g

open Filter Finset Polynomial Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part46f Part47f
open scoped Topology Classical

private theorem gap_budget :
    ∀ᶠ n : ℕ in atTop, (n.sqrt:ℝ) ≤ (n:ℝ)*rate n ∧
      (smallPrimeCut n:ℝ) ≤ n := by
  filter_upwards [small_cut_bounds,inverse_scale_le_rate,eventually_ge_atTop 1] with n hcut inv hn
  let u := scale n
  have power : u^24 = (n:ℝ) := scale_pow n
  have uneg : 0≤u := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hu : 1 ≤ u := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have hp : 0<u := by linarith
  have root : (n.sqrt:ℝ) ≤ u^12 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [←pow_mul, show (12:ℕ)*2=24 by decide, power]
    exact_mod_cast (by simpa only [sq] using Nat.sqrt_le n)
  have root' : (n.sqrt:ℝ) ≤ (n:ℝ)*u⁻¹ := by
    rw [←div_eq_mul_inv, le_div_iff₀ hp, ←power]
    refine (mul_le_mul_of_nonneg_right root hp.le).trans ?_
    rw [←pow_succ]
    exact pow_le_pow_right₀ hu (by decide)
  exact ⟨root'.trans (mul_le_mul_of_nonneg_left inv (Nat.cast_nonneg _)),
    hcut.2.2.2.1.trans ((pow_le_pow_right₀ hu (by decide : (16:ℕ)≤24)).trans_eq power)⟩

/-- The entire Type I saving can pay a fixed polynomial and still leave an
inverse power of n after normalizing by the number of irreducibles. -/
theorem typeI_normalized (K : Type*) [Field K] [Fintype K] [CharP K 2] (P : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      ((n:ℝ)+1)^P * (qK K:ℝ)^((n:ℝ)-2*n*rate n)/(Iq K n:ℝ) ≤ rate n := by
  let q : ℝ := qK K
  have hq : 1 < q := by dsimp [q]; linarith [qK_cast_ge_two (K:=K)]
  have qp : 0<q := by linarith
  filter_upwards [gap_budget,polynomial_costs,
    Part45w.polynomial_paid_by_gap hq (show 0 < (2:ℝ)*2^P by positivity) (P+2) 1
      (by decide),eventually_ge_atTop 1] with n room pols pay hn
  have N : (1:ℝ)≤n := by exact_mod_cast hn
  have Np : (0:ℝ)<n := by linarith
  have prime : q^n ≤ 2*((n:ℝ)*Iq K n) := by dsimp [q]; exact_mod_cast Iq_lower_bound (K:=K) hn
  have ip : 0 < (Iq K n:ℝ) := by
    by_contra! H
    nlinarith [pow_pos qp n,mul_nonpos_of_nonneg_of_nonpos Np.le H]
  have den : q^n/(Iq K n:ℝ) ≤ 2*(n:ℝ) := (div_le_iff₀ ip).mpr (by linarith)
  have ratepos : 0 ≤ rate n := (inv_nonneg.mpr Np.le).trans pols.2.2
  have hh : 2*((n:ℝ)+1)^P*(n:ℝ)^2 ≤ q^(2*(n:ℝ)*rate n) := by
    have Hp := pay n.sqrt le_rfl
    simp only [Nat.div_one] at Hp
    have Hn := pow_le_pow_left₀ (by positivity : 0≤(n:ℝ)+1) (by linarith : (n:ℝ)+1≤2*n) P
    have gain := Real.rpow_le_rpow_of_exponent_le hq.le
      (show (n.sqrt:ℝ) ≤ 2*(n:ℝ)*rate n by nlinarith [room.1,mul_nonneg Np.le ratepos])
    rw [Real.rpow_natCast] at gain
    refine le_trans ?_ (Hp.trans gain)
    rw [mul_pow] at Hn
    calc 2*((n:ℝ)+1)^P*n^2 ≤ 2*((2:ℝ)^P*(n:ℝ)^P)*n^2 := by gcongr
         _ = _ := by rw [pow_add]; ring
  change ((n:ℝ)+1)^P*q^((n:ℝ)-2*n*rate n)/(Iq K n:ℝ) ≤ _
  rw [Real.rpow_sub qp, Real.rpow_natCast]
  have qpos : 0<q^(2*(n:ℝ)*rate n) := Real.rpow_pos_of_pos qp _
  calc _ = (q^n/(Iq K n:ℝ))*(((n:ℝ)+1)^P / q^(2*(n:ℝ)*rate n)) := by ring
       _ ≤ (2*(n:ℝ))*(((n:ℝ)+1)^P / q^(2*(n:ℝ)*rate n)) :=
         mul_le_mul_of_nonneg_right den (by positivity)
       _ ≤ (n:ℝ)⁻¹ := by
         rw [←mul_div_assoc, div_le_iff₀ qpos, inv_mul_eq_div,le_div_iff₀ Np]
         nlinarith only [hh]
       _ ≤ _ := pols.2.2

/-- Normalize the tie, Bonferroni and Type II errors at the cutoffs actually
used in the two Buchstab sums. -/
theorem elementary_errors (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    ∀ᶠ n : ℕ in atTop,
      let q : ℝ := qK K
      let I : ℝ := Iq K n
      let z : ℝ := smallPrimeCut n
      let k := depth n
      0<I ∧ (q^n/z^2)/I ≤ 8*rate n ∧
      (q^n*z^2/2^k)/I ≤ 2*rate n ∧ (I/((n:ℝ)+1)^2)/I ≤ rate n := by
  filter_upwards [polynomial_costs,gap_budget,depth_saving,small_cut_bounds,
    eventually_ge_atTop (1:ℕ)] with n err room hk hncut hn
  intro q I z k
  have qpos : 0<q := qK_cast_pos
  have N : (1:ℝ)≤n := by exact_mod_cast hn
  have Np : (0:ℝ)<n := by linarith
  have hI : q^n ≤ 2*((n:ℝ)*I) := by dsimp [q,I]; exact_mod_cast Iq_lower_bound (K:=K) hn
  have ip : 0<I := by by_contra! H; nlinarith [pow_pos qpos n,mul_nonpos_of_nonneg_of_nonpos Np.le H]
  have qi : q^n/I ≤ 2*n := (div_le_iff₀ ip).mpr (by linarith)
  have zp : 0<z := by dsimp [z]; exact_mod_cast (show 0<smallPrimeCut n by have := hncut.1;omega)
  have bp : (0:ℝ)<2^k := by positivity
  have zs : z ≤ n := room.2
  refine ⟨ip,?_,?_,?_⟩
  · calc _ = (q^n/I) / z^2 := by ring
         _ ≤ 2*n/z^2 := div_le_div_of_nonneg_right qi (by positivity)
         _ ≤ _ := by rw [mul_div_assoc]; linarith only [err.1]
  · calc _ = (q^n/I)*(z^2/2^k) := by ring
         _ ≤ (2*n)*(z^2/2^k) := mul_le_mul_of_nonneg_right qi (by positivity)
         _ ≤ 2*(n:ℝ)⁻¹ := by
           rw [inv_eq_one_div, ←div_eq_mul_one_div, ←mul_div_assoc,div_le_div_iff₀ bp Np]
           have hpow := (pow_le_pow_right₀ N (by decide : (4:ℕ)≤12)).trans hk
           have hzz := pow_le_pow_left₀ zp.le zs 2
           nlinarith [mul_le_mul_of_nonneg_right hzz (sq_nonneg (n:ℝ))]
         _ ≤ _ := mul_le_mul_of_nonneg_left err.2.2 (by norm_num)
  · calc _ = 1/((n:ℝ)+1)^2 := by field_simp
         _ ≤ 1/(n:ℝ) := by
           exact div_le_div_of_nonneg_left zero_le_one Np (by nlinarith [sq_nonneg (n:ℝ)])
         _ ≤ _ := by simpa only [one_div] using err.2.2

/-- Normalized width of the marked degree band in the sieve and tie errors. -/
theorem marked_width_le_four {z y n : ℕ} (hz : 0<z) (h4 : n<4*z) (hy : y≤n) :
    ((Icc z y).card:ℝ)/(z:ℝ) ≤ 4 := by
  rw [div_le_iff₀ (by exact_mod_cast hz : (0:ℝ)<z),Nat.card_Icc]
  exact_mod_cast (by omega : y+1-z ≤ 4*z)

/-- The four raw errors, all on the monic degree layer. -/
noncomputable def errorBudget (K : Type*) [Field K] [Fintype K] (n : ℕ) : ℝ :=
  6*(qK K:ℝ)^((n:ℝ)-2*n*rate n) + 45*((qK K:ℝ)^n / (smallPrimeCut n:ℝ)^2) +
  (5*Real.exp 2)*((qK K:ℝ)^n*(smallPrimeCut n:ℝ)^2 / 2^(depth n)) +
  2*((Iq K n:ℝ)/((n:ℝ)+1)^2)

/-- The prime-count normalization of the full error budget. -/
theorem normalized_error_sum (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    ∀ᶠ n : ℕ in atTop,
      errorBudget K n/(Iq K n:ℝ) ≤ (6+360+10*Real.exp 2+2)*rate n := by
  filter_upwards [typeI_normalized K 0,elementary_errors K] with n H E
  have TI := H
  simp only [pow_zero,one_mul] at TI
  obtain ⟨_,h1,h2,h3⟩ := E
  unfold errorBudget
  simp only [div_eq_mul_inv] at TI h1 h2 h3 ⊢
  linarith only [TI,h1,h3,mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 5*Real.exp 2)]

/-- Apply the finite Buchstab prime remainder inequality to the scheduled
sieve sum, with every normalization relative to the actual prime count. -/
theorem prime_from_error_sum {K : Type*} [Field K] [Fintype K] [CharP K 2]
    (f : K[X] → ℤ) (hf : ∀ F, |f F|≤1) (h : K[X]) {C : ℝ} (hC : 0≤C)
    (H : ∀ᶠ n : ℕ in atTop, |(sieveSum f h n (roughCut n) (sieveTop C n):ℝ)| ≤ errorBudget K n) :
    ∀ᶠ n : ℕ in atTop, |((∑ P ∈ monicIrredFinsetK K n, f (P+h) : ℤ):ℝ)|/(Iq K n:ℝ) ≤
      (6+360+10*Real.exp 2+2+18*(C+5)+1536)*rate n := by
  filter_upwards [H,cutoff_geometry hC,prime_remainder_cost hC,normalized_error_sum K] with n hs geom cost full
  obtain ⟨hz,_,hzy,hdeg,h4,h2,h3,_⟩ := geom
  have H' := Part47d.prime_remainder_bound f hf h hz hzy hdeg h4 h2 h3
  have bound := (div_le_div_of_nonneg_right hs (Nat.cast_nonneg (Iq K n))).trans full
  linarith only [H',cost,bound]

end SuperPolyChar2.Part47g
