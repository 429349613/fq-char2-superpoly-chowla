import SuperPolyChar2.Part47i3TaylorCoefficients
import SuperPolyChar2.Part47fSieveSchedule

/-! # A uniform near-square-root circle for the reciprocal character polynomial

The first part of the power-sum estimate is truncated at logarithmic depth.
The reciprocal-root tail is summed before Cauchy's inequality is applied.
The resulting envelope still absorbs the factor required for a Liouville
numerator evaluated at the square of the circle radius.
-/

namespace SuperPolyChar2.Part47m

open Filter Finset Real Polynomial Char2Chowla.Part27a1
open Part47c Part47f
open scoped Topology

noncomputable def depth (q : ℝ) (n : ℕ) : ℕ := ⌊Real.log n / Real.log q⌋₊

noncomputable def radius (q : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-(Real.log q)/2 - 4*rate n*Real.log q)

noncomputable def circleLog (q ρ : ℝ) (M D : ℕ) : ℝ :=
  (∑ k ∈ range M, (q*ρ)^(k+1)/(k+1:ℝ)) +
    (D*(Real.sqrt q*ρ)^(M+1)/(M+1:ℝ))*(1-Real.sqrt q*ρ)⁻¹

private theorem floor_schedule (q : ℝ) (hq : 1<q) :
    ∀ᶠ n : ℕ in atTop, 1≤(n:ℝ) ∧ 1≤Real.log n ∧ 1≤Real.log (Real.log n) ∧
      8≤Real.log (Real.log n)*Real.log q ∧ (Real.log n)^2 ≤ Real.log q * Real.sqrt n := by
  have κ := Real.log_pos hq
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hL := Real.tendsto_log_atTop.comp ht
  have hH := Real.tendsto_log_atTop.comp hL
  have hsmall := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ)<1/2)).bound κ
  filter_upwards [ht.eventually_ge_atTop 1,hL.eventually_ge_atTop 1,hH.eventually_ge_atTop 1,
    hH.eventually_ge_atTop (8/Real.log q),ht.eventually hsmall] with n hn h₁ h₂ h₃ h₄
  change 8/Real.log q ≤ Real.log (Real.log n) at h₃
  change 1≤Real.log (n:ℝ) at h₁
  change ‖Real.log (n:ℝ)^(2:ℝ)‖ ≤ Real.log q * ‖(n:ℝ)^(1/2:ℝ)‖ at h₄
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith : 0≤Real.log (n:ℝ)) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),←Real.sqrt_eq_rpow,
    Real.rpow_two] at h₄
  exact ⟨hn,h₁,h₂,(div_le_iff₀ κ).mp h₃,h₄⟩

private theorem geometric_cut {t : ℝ} (ht : 0<t) {N : ℝ} (hN : 1≤N) (htN : 1≤N*t) :
    (1-Real.exp (-t))⁻¹ ≤ 2*N := by
  have h := Real.add_one_le_exp t
  have hup : Real.exp (-t) ≤ 1/(1+t) := by
    rw [Real.exp_neg,←one_div]
    apply div_le_div_of_nonneg_left zero_le_one (by linarith)
    linarith
  have hpos : 0 < 1-Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  rw [←one_div,div_le_iff₀ hpos]
  have h₁ : 1 ≤ 2*N*(1-(1/(1+t))) := by
    field_simp [show (0:ℝ)<1+t by linarith]
    nlinarith [mul_nonneg (sub_nonneg.mpr hN) ht.le]
  exact h₁.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hup 1) (by linarith))

set_option maxHeartbeats 600000 in
/-- The same radius and cutoff work for all character polynomials of degree
at most n. The third conclusion bounds the full circle logarithm; the last
pays for the Liouville factor without changing the chosen radius. -/
theorem eventual_circle (q : ℝ) (hq : 1<q) :
    ∀ᶠ n : ℕ in atTop, let ρ := radius q n
      let M := depth q n
      0<ρ ∧ Real.sqrt q*ρ<1 ∧
      (∀ D : ℕ, D≤n → circleLog q ρ M D ≤ 3*(n:ℝ)/Real.log n) ∧
      (1-q*ρ^2)⁻¹ ≤ Real.exp (4*(n:ℝ)/Real.log n) ∧
      (∀ k : ℕ, k≤n →
        Real.exp (7*(n:ℝ)/Real.log n)/ρ^k ≤ q^((k:ℝ)/2+5*n*rate n)) := by
  filter_upwards [floor_schedule q hq] with n sch
  let L := Real.log (n:ℝ)
  let H := Real.log L
  let κ := Real.log q
  let t := 4*rate n*κ
  let M := depth q n
  let ρ := radius q n
  have hn : 1≤(n:ℝ) := sch.1
  have hL : 1≤L := sch.2.1
  have hH : 1≤H := sch.2.2.1
  have hHκ : 8≤H*κ := sch.2.2.2.1
  have hLsq : L^2≤κ*Real.sqrt n := sch.2.2.2.2
  have hκ : 0<κ := Real.log_pos hq
  have hLpos : 0<L := by linarith
  have hrate : rate n=H/L := rfl
  have ht : 0<t := by dsimp only [t];rw [hrate];positivity
  have hρ : ρ=Real.exp (-κ/2-t) := rfl
  have hqpos : 0<q := by linarith
  have sqrt_eq : Real.sqrt q=Real.exp (κ/2) := by
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hqpos]; congr 1;ring
  have hsp : Real.sqrt q*ρ=Real.exp (-t) := by
    rw [sqrt_eq,hρ,←Real.exp_add];congr 1;ring
  have hqr : q*ρ ≤ Real.exp (κ/2) := by
    calc q*ρ = Real.exp (κ + (-κ/2-t)) := by rw [Real.exp_add,Real.exp_log hqpos,hρ]
         _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hM : (M:ℝ) ≤ L/κ := Nat.floor_le (div_nonneg hLpos.le hκ.le)
  have hM' : L/κ < (M:ℝ)+1 := Nat.lt_floor_add_one _
  have hMt : 4*H ≤ ((M:ℝ)+1)*t := by
    have hfloor := (div_lt_iff₀ hκ).mp hM'
    dsimp only [t];rw [hrate]
    field_simp [hLpos.ne']
    nlinarith [mul_nonneg (by linarith : 0 ≤ ((M:ℝ)+1)*κ-L) (by linarith : 0≤H)]
  have hG := geometric_cut ht (show 1≤(M:ℝ)+1 by linarith [Nat.cast_nonneg (α:=ℝ) M]) (show 1≤((M:ℝ)+1)*t by linarith)
  have hsq : (Real.sqrt (n:ℝ))^2=n := Real.sq_sqrt (Nat.cast_nonneg n)
  have hMl : (M:ℝ)*L ≤ Real.sqrt n := by
    apply (mul_le_mul_of_nonneg_right hM hLpos.le).trans
    rw [div_mul_eq_mul_div,div_le_iff₀ hκ]
    nlinarith
  have hMroot : (Real.exp (κ/2))^M ≤ Real.sqrt n := by
    rw [←Real.exp_nat_mul,Real.sqrt_eq_rpow,Real.rpow_def_of_pos (by linarith : 0<(n:ℝ))]
    apply Real.exp_le_exp.mpr
    change (M:ℝ)*(κ/2) ≤ L*(1/2)
    linarith [(le_div_iff₀ hκ).mp hM]
  have hhead : (∑ k ∈ range M, (q*ρ)^(k+1)/(k+1:ℝ)) ≤ (n:ℝ)/L := by
    calc
      _ ≤ ∑ _k ∈ range M, Real.sqrt n := by
        apply sum_le_sum
        intro k hk
        have hk' := mem_range.mp hk
        apply (div_le_self (by rw [hρ];positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) k] : 1≤(k:ℝ)+1)).trans
        apply (pow_le_pow_left₀ (by rw [hρ];positivity) hqr _).trans
        exact (pow_le_pow_right₀ (Real.one_le_exp (by linarith)) (by omega)).trans hMroot
      _ ≤ _ := by
        rw [sum_const,Finset.card_range,nsmul_eq_mul,le_div_iff₀ hLpos]
        nlinarith [mul_le_mul_of_nonneg_right hMl (Real.sqrt_nonneg n)]
  have hw : 0<Real.exp (-t) := Real.exp_pos _
  have hw1 : Real.exp (-t)<1 := Real.exp_lt_one_iff.mpr (by linarith)
  have htailpow : (Real.exp (-t))^(M+1) ≤ 1/L := by
    rw [←Real.exp_nat_mul,one_div,←Real.exp_log hLpos,← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    push_cast
    dsimp only [H] at hMt
    linarith
  have htail (D : ℕ) (hD : D≤n) :
      (D*(Real.exp (-t))^(M+1)/((M:ℝ)+1))*(1-Real.exp (-t))⁻¹ ≤ 2*n/L := by
    calc _ ≤ ((n:ℝ)*(1/L)/((M:ℝ)+1))*(2*((M:ℝ)+1)) := by gcongr
         _ = _ := by field_simp
  have hρpos : 0<ρ := by rw [hρ];positivity
  refine ⟨hρpos, hsp ▸ hw1, ?_, ?_, ?_⟩
  · intro D hD
    change circleLog q ρ M D ≤ 3*(n:ℝ)/L
    rw [circleLog,hsp]
    exact (add_le_add hhead (htail D hD)).trans_eq (by ring)
  · have he : q*ρ^2=(Real.exp (-t))^2 := by rw [←hsp,mul_pow,Real.sq_sqrt hqpos.le]
    have hg' : (1-q*ρ^2)⁻¹ ≤ 2*((M:ℝ)+1) := by
      apply LE.le.trans _ hG
      rw [he]
      apply inv_anti₀ (sub_pos.mpr hw1)
      nlinarith [mul_nonneg hw.le (sub_nonneg.mpr hw1.le)]
    apply hg'.trans
    apply (show 2*((M:ℝ)+1) ≤ 4*n/L+1 from ?_).trans (Real.add_one_le_exp _)
    have hroot : Real.sqrt n ≤ n := by nlinarith [Real.sqrt_nonneg (n:ℝ)]
    have hl1 : L≤n := by dsimp only [L]; exact Real.log_le_self (by linarith)
    field_simp [hLpos]
    nlinarith
  · intro k hk
    change Real.exp (7*(n:ℝ)/L)/ρ^k ≤ _
    rw [hρ,←Real.exp_nat_mul,←Real.exp_sub,Real.rpow_def_of_pos hqpos,Real.exp_le_exp]
    change 7*(n:ℝ)/L - (k:ℝ)*(-κ/2-t) ≤ κ*((k:ℝ)/2+5*n*rate n)
    dsimp only [t]; rw [hrate]
    field_simp [hLpos.ne']
    have hkn : (k:ℝ)≤n := by exact_mod_cast hk
    have hpaid := mul_nonneg (by linarith only [hHκ] : 0≤H*κ-7) (Nat.cast_nonneg (α:=ℝ) n)
    have hsmall := mul_nonneg (sub_nonneg.mpr hkn) (mul_nonneg (by linarith only [hH] : 0≤H) hκ.le)
    nlinarith only [hpaid,hsmall]


/-- Uniform reciprocal-series coefficient estimate, including all smaller
coefficient indices needed in the Liouville convolution. -/
theorem nonprincipal_coefficients {K : Type*} [Field K] [Fintype K] [CharP K 2]
    (W : Weil1948Inputs K) :
    ∀ᶠ N : ℕ in atTop, ∀ {m : K[X]}, m.Monic → 0<m.natDegree → m.natDegree≤N →
      ∀ (χ : PolynomialCharacter m), ¬χ.IsPrincipal → ∀ S : PowerSeries ℂ,
      (χ.lPolynomial : PowerSeries ℂ)*S=1 → ∀ k : ℕ, k≤N →
      ‖PowerSeries.coeff k S‖ ≤ (qK K:ℝ)^((k:ℝ)/2+5*N*rate N) := by
  let q : ℝ := qK K
  have hq : 1<q := by dsimp only [q];linarith [qK_cast_ge_two (K:=K)]
  filter_upwards [eventual_circle q hq, floor_schedule q hq] with N hc hN
  dsimp only at hc
  obtain ⟨hρ,hsmall,hsum,_,hfinal⟩ := hc
  intro m hm hd hmN χ hnp S hS k hk
  have hi := Part47i.inverse_series_coeff_bound W hm hd χ hnp S hS
    (radius q N) (depth q N) k hρ hsmall
  apply hi.trans
  apply LE.le.trans _ (hfinal k hk)
  apply div_le_div_of_nonneg_right _ (pow_pos hρ k).le
  apply Real.exp_le_exp.mpr
  have hlog : 0<Real.log (N:ℝ) := lt_of_lt_of_le zero_lt_one hN.2.1
  exact (hsum m.natDegree hmN).trans (div_le_div_of_nonneg_right
    (by linarith [Nat.cast_nonneg (α:=ℝ) N]) hlog.le)

/-- A polynomial counting factor can be paid once after the coefficient
convolution, while retaining the individual coefficient index in the main
square-root exponent. -/
theorem cardinal_factor (q : ℝ) (hq : 1<q) :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)+1 ≤ q^((N:ℝ)*rate N) := by
  filter_upwards [floor_schedule q hq,eventually_ge_atTop 4] with N H h4
  have hN : (4:ℝ)≤N := by exact_mod_cast h4
  have hL : 1≤Real.log (N:ℝ) := H.2.1
  have hH : 1≤Real.log (Real.log (N:ℝ)) := H.2.2.1
  have hκ := Real.log_pos hq
  have hsum : Real.log ((N:ℝ)+1) ≤ 2*Real.log N := by
    have hn : 0<(N:ℝ) := by linarith
    apply (Real.log_le_log (by linarith) (show (N:ℝ)+1≤2*N by linarith)).trans
    rw [Real.log_mul (by norm_num) hn.ne']
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hroot : 2*Real.sqrt (N:ℝ) ≤ N := by
    have h := Real.sq_sqrt (Nat.cast_nonneg N)
    have hr : 2≤Real.sqrt (N:ℝ) := Real.le_sqrt_of_sq_le (by nlinarith)
    nlinarith
  rw [Real.rpow_def_of_pos (by linarith),←Real.log_le_iff_le_exp (by linarith)]
  apply hsum.trans
  rw [rate]; field_simp [show 0<Real.log (N:ℝ) by linarith]
  nlinarith [H.2.2.2.2, mul_le_mul_of_nonneg_left hroot hκ.le,
    mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) hκ.le) (sub_nonneg.mpr hH)]

end SuperPolyChar2.Part47m
