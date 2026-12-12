import SuperPolyChar2.Part48dSmallConductor
import SuperPolyChar2.Part47i4MobiusCoefficients
import SuperPolyChar2.Part52RootGapArithmetic
import SuperPolyChar2.Part52PrimeDiscrepancy

/-! # A uniform weak reciprocal-root bound in characteristic two

At a fixed modulus the multiplicative cost of the cofactor disappears
when taking the exponential growth rate of the inverse polynomial.
-/

namespace SuperPolyChar2.ExtensionWeakRoots

open Polynomial Finset Filter Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part47c Part47j Part47i Part46l4 Part47e
open scoped Classical Topology

private theorem geometric_coefficient (a : ℂ) (S : PowerSeries ℂ)
    (inv : (1 - PowerSeries.C a * PowerSeries.X) * S = 1) (n : ℕ) :
    PowerSeries.coeff n S = a^n := by
  rw [sub_mul, one_mul, mul_assoc] at inv
  induction n with
  | zero =>
    have H := congrArg (PowerSeries.coeff 0) inv
    rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, mul_zero,
      sub_zero, PowerSeries.coeff_zero_one] at H
    simpa using H
  | succ n ih =>
    have H := congrArg (PowerSeries.coeff (n+1)) inv
    have E : PowerSeries.coeff (n+1) (PowerSeries.X * S) = PowerSeries.coeff n S := by
      simpa only [pow_one] using PowerSeries.coeff_X_pow_mul S 1 n
    rw [map_sub, PowerSeries.coeff_C_mul, E, ih, PowerSeries.coeff_one,
      ite_eq_right (Nat.succ_ne_zero _)] at H
    rw [pow_succ']
    exact sub_eq_zero.mp H

private theorem inverse_factor_bound (b : ℂ[X]) (S : PowerSeries ℂ) (a : ℂ)
    (inv : (1 - PowerSeries.C a * PowerSeries.X) * ((b : PowerSeries ℂ)*S) = 1)
    {R C : ℝ} (cp : 0 ≤ C) (hr : 1 ≤ R)
    (B : ∀ᶠ n : ℕ in atTop, ‖PowerSeries.coeff n S‖ ≤ C*R^n) :
    ‖a‖ ≤ R := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp B
  let A := ∑ i ∈ range (b.natDegree+1), ‖b.coeff i‖*C
  have bound (n : ℕ) (hn : N+b.natDegree ≤ n) : ‖a‖^n ≤ A*R^n := by
    rw [← norm_pow, ← geometric_coefficient a _ inv, PowerSeries.coeff_mul,
      Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Polynomial.coeff_coe]
    have trunc : (∑ i ∈ range (n+1), b.coeff i * PowerSeries.coeff (n-i) S) =
        ∑ i ∈ range (b.natDegree+1), b.coeff i * PowerSeries.coeff (n-i) S := by
      apply (sum_subset (range_mono (by omega)) ?_).symm
      intro i _ hi
      rw [mem_range] at hi
      rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    rw [trunc]
    unfold A
    rw [sum_mul]
    apply (norm_sum_le ..).trans
    apply sum_le_sum
    intro i hi
    rw [mem_range] at hi
    rw [norm_mul,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (hN (n-i) (by omega)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hr (Nat.sub_le n i)) cp)
  have rp : 0 < R := by linarith
  by_contra! bad
  have div : 1 < ‖a‖ / R := (one_lt_div rp).mpr bad
  obtain ⟨n,hn,hg⟩ := ((eventually_ge_atTop (N+b.natDegree)).and
    ((tendsto_pow_atTop_atTop_of_one_lt div).eventually (eventually_gt_atTop A))).exists
  rw [div_pow,lt_div_iff₀ (pow_pos rp _)] at hg
  exact (not_lt_of_ge (bound n hn)) hg

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK

/-- No restriction on the order or conductor of a nonprincipal character. -/
theorem reciprocal_root_bound {m : K[X]} (hm : m.Monic) (χ : PolynomialCharacter m)
    (hχ : ¬χ.IsPrincipal) {d : ℕ} {α : Fin d → ℂ} (fac : χ.RootFactorization α)
    (i : Fin d) {δ : ℝ} (pos : 0 < δ) (small : δ < 1/74) :
    ‖α i‖ ≤ (qK K:ℝ)^(1-δ) := by
  let b := ∏ j ∈ univ.erase i, (1-C (α j)*X)
  have factor : χ.lPolynomial = (1-C (α i)*X)*b :=
    Eq.trans fac (mul_prod_erase univ (fun j => 1-C (α j)*X) (mem_univ i)).symm
  have eq := mobius_series_mul_L χ
  rw [mul_comm, LSeries_eq_lPolynomial χ hm hχ, factor] at eq
  simp only [Polynomial.coe_sub,Polynomial.coe_mul,Polynomial.coe_C,Polynomial.coe_X,
    Polynomial.coe_one,mul_assoc] at eq
  have qr : (1:ℝ) ≤ qK K := by exact_mod_cast (Fintype.card_pos : 1 ≤ Fintype.card K)
  have qp : (0:ℝ) < qK K := by linarith
  apply inverse_factor_bound b (weightedSeries χ muK) (α i) eq
    (C:=(qK K:ℝ)^m.natDegree) (by positivity) (Real.one_le_rpow qr (by linarith))
  filter_upwards [Part48d.periodic_cancellation (K:=K) pos small] with n T
  rw [coeff_weightedSeries, weightedCoeff_eq_monic_layer]
  have A := T m hm χ.value (fun f => by rw [χ.norm_eq]; split <;> norm_num)
    χ.periodic muK (Or.inl rfl)
  rw [← Real.rpow_mul_natCast qp.le, sub_mul, one_mul, sub_eq_add_neg, Real.rpow_add qp,
    Real.rpow_natCast, ← neg_mul]
  exact A

/-- The Euler trace has a uniform exponential saving with linear modulus cost. -/
theorem euler_trace_bound {m : K[X]} (hm : m.Monic) (χ : PolynomialCharacter m)
    (hχ : ¬χ.IsPrincipal) {δ : ℝ} (pos : 0 < δ) (small : δ < 1/74)
    {n : ℕ} (hn : 0 < n) :
    ‖χ.eulerTrace n‖ ≤ (m.natDegree:ℝ)*((qK K:ℝ)^(1-δ))^n := by
  obtain ⟨α,fac⟩ := factor_unit_constant χ.lPolynomial.natDegree χ.lPolynomial rfl
    ((coeff_lPolynomial hm χ hχ 0).trans (monicSum_zero_degree χ))
  have deg : χ.lPolynomial.natDegree ≤ m.natDegree := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [coeff_lPolynomial hm χ hχ]
    exact Part46l.monic_sum_zero hm χ hχ (by omega)
  rw [hasEulerTraceIdentity hm χ hχ _ α fac n hn, norm_neg]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _ : Fin χ.lPolynomial.natDegree, ((qK K:ℝ)^(1-δ))^n := by
      apply sum_le_sum
      intro i _
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (reciprocal_root_bound hm χ hχ fac i pos small) _
    _ = (χ.lPolynomial.natDegree:ℝ) * ((qK K:ℝ)^(1-δ))^n := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast deg) (by positivity)

/-- A bound for each complete prime-character sum including proper powers. -/
theorem prime_trace_bound {m : K[X]} (hm : m.Monic) (χ : PolynomialCharacter m)
    (hχ : ¬χ.IsPrincipal) {δ : ℝ} (pos : 0 < δ) (small : δ < 1/74)
    {n : ℕ} (hn : 0 < n) :
    (n:ℝ)*‖∑ P ∈ monicIrredFinsetK K n, χ.value P‖ ≤
      (m.natDegree:ℝ)*((qK K:ℝ)^(1-δ))^n + n*(Real.sqrt (qK K))^n := by
  have E := Part52RootGapArithmetic.prime_power_error χ hn
  have H := norm_sub_le (χ.eulerTrace n) (χ.eulerTrace n -
    (n:ℂ) * ∑ P ∈ monicIrredFinsetK K n, χ.value P)
  rw [sub_sub_cancel, norm_mul, Complex.norm_natCast] at H
  exact H.trans (add_le_add (euler_trace_bound hm χ hχ pos small hn) E)

open Part52PrimeDiscrepancy

set_option maxHeartbeats 1400000 in
/-- Fourier inversion on every monic modulus, including non-squarefree ones. -/
theorem prime_class_bound {M a : K[X]} (hm : M.Monic) (ha : IsCoprime a M)
    {n : ℕ} (hn : M.natDegree < n) {δ : ℝ} (pos : 0 < δ) (small : δ < 1/74) :
    (n:ℝ) * discrepancy n M a ≤
      (M.natDegree:ℝ)*((qK K:ℝ)^(1-δ))^n + n*(Real.sqrt (qK K))^n := by
  classical
  let := residueFintype hm
  let := Fintype.ofFinite (MulChar (AdjoinRoot M) ℂ)
  let u := ((unit_mk_iff M a).mpr ha).unit
  let C := MulChar (AdjoinRoot M) ℂ
  let w (χ : C) := χ (↑(u⁻¹) : AdjoinRoot M)
  let S (χ : C) := ∑ P ∈ monicIrredFinsetK K n, χ (AdjoinRoot.mk M P)
  let N := ((monicIrredFinsetK K n).filter (fun P => M ∣ P-a)).card
  let φ := residueUnitCount M
  have φpos : 0 < (φ:ℝ) := Part48e.totient_pos hm
  have nonzero : (φ:ℂ) ≠ 0 := by exact_mod_cast φpos.ne'
  have H : (∑ χ : C, w χ * S χ) = (φ:ℂ)*(N:ℂ) := by
    unfold S
    simp_rw [mul_sum]
    rw [sum_comm]
    have rows (P : K[X]) : (∑ χ : C, w χ * χ (AdjoinRoot.mk M P)) =
        if M∣P-a then (φ:ℂ) else 0 := by
      have e : φ = Nat.card (AdjoinRoot M)ˣ :=
        Part46l5.residue_unit_count_eq_card_units hm
      rw [e]
      exact Part46l4.class_fourier (m:=M) ha P
    simp_rw [rows]
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    exact mul_comm _ _
  have prin : w 1 * S 1 = (Iq K n:ℂ) := by
    have hv : w 1 = 1 := MulChar.one_apply (u⁻¹).isUnit
    rw [hv, one_mul]
    unfold S
    have each (P) (hp : P∈monicIrredFinsetK K n) :
        (1:C) (AdjoinRoot.mk M P) = 1 := by
      obtain ⟨_,hi,pd⟩ := mem_monicIrredFinsetK_iff.mp hp
      apply MulChar.one_apply
      apply (unit_mk_iff M P).mpr
      apply hi.coprime_iff_not_dvd.mpr
      intro d
      have b := natDegree_le_of_dvd d hm.ne_zero
      omega
    rw [sum_congr rfl each]
    simp [Iq]
  have rest : (∑ χ ∈ (univ : Finset C).erase 1, w χ*S χ) =
      (φ:ℂ)*(N:ℂ) - (Iq K n:ℂ) := by
    apply eq_sub_of_add_eq
    rw [←prin,sum_erase_add _ _ (mem_univ _)]
    exact H
  change (n:ℝ) * ‖(N:ℂ)-(Iq K n:ℂ)/(φ:ℂ)‖ ≤ _
  have he : (N:ℂ)-(Iq K n:ℂ)/(φ:ℂ) =
      (∑ χ ∈ (univ : Finset C).erase 1, w χ*S χ)/(φ:ℂ) := by
    rw [rest]
    field_simp
  rw [he,norm_div,Complex.norm_natCast,div_eq_mul_inv,mul_comm _ (φ:ℝ)⁻¹]
  let B := (M.natDegree:ℝ)*((qK K:ℝ)^(1-δ))^n + n*(Real.sqrt (qK K))^n
  have count : (Fintype.card C:ℝ) = φ := by
    have h := Part46l4.orthogonal (1 : AdjoinRoot M)
    dsimp only [C,φ]
    rw [Part46l5.residue_unit_count_eq_card_units hm]
    exact_mod_cast (show (Fintype.card (MulChar (AdjoinRoot M) ℂ):ℂ) =
      (Nat.card (AdjoinRoot M)ˣ:ℂ) by simpa using h)
  have B0 : 0 ≤ B := by unfold B; positivity
  rw [mul_left_comm, inv_mul_le_iff₀ φpos]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le ..) (Nat.cast_nonneg n)).trans
  rw [mul_sum]
  calc
    _ ≤ ∑ _χ ∈ (univ : Finset C).erase 1, B := by
      apply sum_le_sum
      intro χ hχ
      rw [norm_mul,show ‖w χ‖=1 from
        Complex.norm_eq_one_of_mem_rootsOfUnity (χ.apply_mem_rootsOfUnity (u⁻¹)), one_mul]
      exact prime_trace_bound hm (liftCharacter M χ) (lifted_nonprincipal (mem_erase.mp hχ).1)
        pos small (by omega : 0 < n)
    _ ≤ ∑ _χ : C, B := sum_le_sum_of_subset_of_nonneg (erase_subset ..) (fun _ _ _ => B0)
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,count]


/-- A relative-to-the-monic-layer exponential bound uniform in all reduced classes. -/
theorem uniform_prime_progressions {δ : ℝ} (pos : 0 < δ) (small : δ < 1/74) :
    ∀ᶠ n : ℕ in atTop, ∀ M a : K[X], M.Monic → IsCoprime a M → M.natDegree < n →
    discrepancy n M a ≤ ((M.natDegree:ℝ)+1) * (qK K:ℝ)^((1-δ)*(n:ℝ)) / n := by
  let q : ℝ := qK K
  have qp : 0 < q := qK_cast_pos
  have q1 : 1 < q := by dsimp [q]; linarith [qK_cast_ge_two (K:=K)]
  let r := q^(1-δ)
  have rp : 0 < r := Real.rpow_pos_of_pos qp _
  have rt : Real.sqrt q < r := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_lt_rpow_of_exponent_lt q1 (by linarith)
  have L := tendsto_self_mul_const_pow_of_lt_one
    (div_nonneg (Real.sqrt_nonneg q) rp.le) ((div_lt_one rp).mpr rt)
  filter_upwards [(tendsto_order.mp L).2 1 (by norm_num), eventually_ge_atTop 1]
    with n hn n1
  intro M a hm ha hdeg
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n from n1)
  rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (pow_pos rp n), one_mul] at hn
  rw [Real.rpow_mul_natCast (show (0:ℝ) ≤ qK K from qp.le), le_div_iff₀ np, mul_comm _ (n:ℝ)]
  have H := prime_class_bound hm ha hdeg pos small
  change _ ≤ ((M.natDegree:ℝ)+1)*r^n
  rw [add_mul,one_mul]
  exact H.trans (add_le_add le_rfl hn.le)

end SuperPolyChar2.ExtensionWeakRoots
