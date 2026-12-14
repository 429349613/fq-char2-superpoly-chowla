import SuperPolyChar2.Part63CompactLongAxis
import SuperPolyChar2.Part63HayesCharTwo
import SuperPolyChar2.Part63MovingMangoldt
import SuperPolyChar2.Part52PrimeVaughan
import SuperPolyChar2.Part47i2NewtonRoots
import SuperPolyChar2.Part63S94CompactDominance
import SuperPolyChar2.Part63EulerSummation

namespace SuperPolyChar2.Part63
open Polynomial Finset Char2Chowla.Part27a1
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
/-- The true finite-modulus Newton--Euler coefficient, with no
primitiveness/squarefreeness/degree restriction. -/
theorem s94_native_dirichlet_trace {M : K[X]} (hm : M.Monic) (hp : 0 < M.natDegree)
    (χ : Part47c.PolynomialCharacter M) (hnp : ¬ χ.IsPrincipal) {j : ℕ} (hj : 0 < j) :
    ‖χ.eulerTrace j‖ ≤ ((M.natDegree : ℝ)-1) * (Real.sqrt (qK K))^j := by
  obtain ⟨d,a,hd,hf,ha⟩ := (weil1948Inputs_charTwo K).nonprincipal hm hp χ hnp
  rw [Part47i.hasEulerTraceIdentity hm χ hnp d a hf j hj, norm_neg]
  calc
    _ ≤ ∑ _ : Fin d, (Real.sqrt (qK K))^j :=
      (norm_sum_le ..).trans (sum_le_sum (fun i _ => by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (ha i) _))
    _ ≤ _ := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (le_sub_iff_add_le.mpr (by exact_mod_cast hd))
        (by positivity)


end
end SuperPolyChar2.Part63

namespace SuperPolyChar2.Part63

open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part46f Part46h1 Part46l4
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- Actual reduced-class Mangoldt sum (as opposed to a prime-only proxy).
The principal correction remains visible, and the bound is uniform in
the reduced class. No assumption on repeated factors of the modulus. -/
theorem s94_native_mangoldt_AP {M a : K[X]} (hm : M.Monic) (hdeg : 0 < M.natDegree)
    (ha : IsCoprime a M) {n : ℕ} (hn : 0 < n) :
    |(∑ P ∈ monics K n, if M ∣ P-a then movingLambda P else 0) -
      (qK K : ℝ)^n / (Nat.card (AdjoinRoot M)ˣ : ℝ)| ≤
        (∑ d ∈ range (M.natDegree+1), 2*(d:ℝ)*(Iq K d:ℝ)) +
          (M.natDegree:ℝ) * (Real.sqrt (qK K))^n := by
  classical
  let : Fintype (AdjoinRoot M) := residueFintype hm
  let C := MulChar (AdjoinRoot M) ℂ
  let : Fintype C := Fintype.ofFinite _
  let : NeZero (Monoid.exponent (AdjoinRoot M)ˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  let T (χ : C) := (liftCharacter M χ).eulerTrace n
  let u := ((unit_mk_iff M a).mpr ha).unit
  let w (χ : C) := χ (↑(u⁻¹) : AdjoinRoot M)
  let N := Nat.card (AdjoinRoot M)ˣ
  let P₀ := (qK K : ℂ)^n
  let B₀ : ℝ := ∑ d ∈ range (M.natDegree+1), 2*(d:ℝ)*(Iq K d:ℝ)
  let B := B₀ + (M.natDegree:ℝ) * (Real.sqrt (qK K))^n
  let L := ∑ P ∈ monics K n, if M ∣ P-a then movingLambda P else 0
  let R (χ : C) := T χ - (if χ=1 then P₀ else 0)
  have ht (χ : C) : T χ =
      ∑ P ∈ monics K n, χ (AdjoinRoot.mk M P) * (movingLambda P : ℂ) := by
    unfold T
    rw [← Part52PrimeVaughan.primePowerWeight_trace, Part47j.weightedCoeff]
    apply sum_congr rfl
    intro P hp
    change χ (AdjoinRoot.mk M P) * _ = χ (AdjoinRoot.mk M P) * _
    rw [movingLambda, Complex.ofReal_intCast, Part53AdditiveVaughanArithmetic.mangoldt,
      (mem_monic_layer.mp hp).2]
  have hsum : (∑ χ : C, w χ * T χ) = (N:ℂ) * (L:ℂ) := by
    simp_rw [ht, mul_sum, ← mul_assoc]
    rw [sum_comm]
    have hc (P : K[X]) : (∑ χ : C, w χ * χ (AdjoinRoot.mk M P)) =
        if M ∣ P-a then (N:ℂ) else 0 := class_fourier ha P
    simp_rw [← sum_mul, hc]
    rw [Complex.ofReal_sum, mul_sum]
    apply sum_congr rfl
    intro P _
    by_cases h : M ∣ P-a <;> simp [h]
  have hw (χ : C) : ‖w χ‖ = 1 :=
    Complex.norm_eq_one_of_mem_rootsOfUnity (χ.apply_mem_rootsOfUnity (u⁻¹))
  have hw₀ : w 1 = 1 := MulChar.one_apply (u⁻¹).isUnit
  have hbase : ‖T 1 - P₀‖ ≤ B₀ := by
    apply Part46l.principal_trace_error hm.ne_zero (liftCharacter M 1) _ hn
    intro f hf
    exact MulChar.one_apply ((unit_mk_iff M f).mpr hf)
  have hB₀ : 0 ≤ B₀ := by dsimp only [B₀]; positivity
  have hTr (χ : C) : ‖R χ‖ ≤ B := by
    by_cases hχ : χ=1
    · subst χ
      dsimp only [R]
      rw [ite_eq_left rfl]
      exact hbase.trans (le_add_of_nonneg_right (by positivity))
    · dsimp only [R]
      rw [ite_eq_right hχ, sub_zero]
      apply (s94_native_dirichlet_trace hm hdeg (liftCharacter M χ)
        (lifted_nonprincipal hχ) hn).trans
      exact (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (by positivity)).trans
        (le_add_of_nonneg_left hB₀)
  have hprin : (∑ χ : C, w χ * (if χ=1 then P₀ else 0)) = P₀ := by
    rw [sum_eq_single 1]
    · rw [hw₀, ite_eq_left rfl, one_mul]
    · intro χ _ hχ
      rw [ite_eq_right hχ, mul_zero]
    · simp
  have hs : (∑ χ : C, w χ * R χ) = (N:ℂ) * (L:ℂ) - P₀ := by
    simp only [R, mul_sub, sum_sub_distrib, hsum, hprin]
  have hc : Fintype.card C = N := by
    rw [← Nat.card_eq_fintype_card]
    exact MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity (AdjoinRoot M) ℂ
  have hnorm : ‖(N:ℂ) * (L:ℂ) - P₀‖ ≤ (N:ℝ)*B := by
    rw [← hs]
    calc
      _ ≤ ∑ χ : C, ‖w χ * R χ‖ := norm_sum_le ..
      _ ≤ ∑ _χ : C, B := sum_le_sum fun χ _ => by
        rw [norm_mul, hw, one_mul]
        exact hTr χ
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, hc]
  have hN : 0 < (N:ℝ) := by exact_mod_cast Nat.card_pos (α := (AdjoinRoot M)ˣ)
  have hNz : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have e : (N:ℂ) * (L:ℂ) - P₀ = (N:ℂ) * ((L:ℂ) - P₀ / (N:ℂ)) := by
    rw [mul_sub, ← mul_div_assoc, mul_div_cancel_left₀ _ hNz]
  rw [e, norm_mul, Complex.norm_natCast] at hnorm
  have H := le_of_mul_le_mul_left hnorm hN
  change ‖L - (qK K : ℝ)^n/(N:ℝ)‖ ≤ B
  rw [← Complex.norm_real]
  simpa only [P₀, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_natCast] using H

/-- The actual uniform single-modulus estimate in the Ch2 window.
This uses the elementary principal bound below the half-degree to
keep the total error at polynomial times the square-root scale. -/
theorem s94_native_mangoldt_AP_half {M a : K[X]} (hm : M.Monic) (hdeg : 0 < M.natDegree)
    (ha : IsCoprime a M) {n : ℕ} (hn : 0 < n) (hhalf : 2*M.natDegree ≤ n) :
    |(∑ P ∈ monics K n, if M ∣ P-a then movingLambda P else 0) -
      (qK K : ℝ)^n / (Nat.card (AdjoinRoot M)ˣ : ℝ)| ≤
        (3*(M.natDegree:ℝ)+2) * (Real.sqrt (qK K))^n := by
  apply (s94_native_mangoldt_AP hm hdeg ha hn).trans
  have hq : 1 ≤ (qK K : ℝ) := by linarith [qK_cast_ge_two (K := K)]
  have hr : 1 ≤ Real.sqrt (qK K) := Real.one_le_sqrt.mpr hq
  have hrows :
      (∑ d ∈ range (M.natDegree+1), 2*(d:ℝ)*(Iq K d:ℝ)) ≤
        2*((M.natDegree:ℝ)+1) * (Real.sqrt (qK K))^n := by
    calc
      _ ≤ ∑ _d ∈ range (M.natDegree+1), 2 * (Real.sqrt (qK K))^n := by
        refine sum_le_sum fun d hd => ?_
        have hd' : d ≤ M.natDegree := Nat.lt_succ_iff.mp (mem_range.mp hd)
        have hp : (d:ℝ)*(Iq K d:ℝ) ≤ (qK K : ℝ)^d := by
          by_cases h : d=0
          · simp [h]
          · exact_mod_cast (Iq_upper_bound (K := K) (Nat.pos_of_ne_zero h))
        have hs : (qK K : ℝ)^d ≤ (Real.sqrt (qK K))^n := by
          calc
            _ = (Real.sqrt (qK K))^(2*d) := by rw [pow_mul, Real.sq_sqrt (by positivity)]
            _ ≤ _ := pow_le_pow_right₀ hr (by omega)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hp.trans hs) (by norm_num)
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring
  calc
    _ ≤ 2*((M.natDegree:ℝ)+1) * (Real.sqrt (qK K))^n +
        (M.natDegree:ℝ) * (Real.sqrt (qK K))^n := add_le_add hrows le_rfl
    _ = (3*(M.natDegree:ℝ)+2) * (Real.sqrt (qK K))^n := by ring


/-- The missing degree-zero conductor case is the full monic
von Mangoldt sum, with no spectral argument. -/
theorem s94_native_mangoldt_modone {n : ℕ} (hn : 0 < n) :
    (∑ P ∈ monics K n, movingLambda P) = (qK K : ℝ)^n := by
  let χ : Part47c.PolynomialCharacter (1 : K[X]) :=
    { value := 1
      periodic := fun _ _ _ => rfl
      norm_eq := fun P => by
        have hc : IsCoprime P (1:K[X]) := ⟨0,1,by simp⟩
        simp [hc] }
  have H : χ.eulerTrace n = (qK K:ℂ)^n := by
    unfold Part47c.PolynomialCharacter.eulerTrace
    simp only [χ, MonoidHom.one_apply, one_pow, mul_one, sum_const, nsmul_eq_mul]
    change (∑ d ∈ n.divisors, (Iq K d : ℂ) * d) = _
    exact_mod_cast (by simpa only [mul_comm] using sum_divisors_mul_Iq_eq_pow (K := K) n hn :
      ∑ d ∈ n.divisors, Iq K d * d = qK K ^ n)
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_natCast, ← H,
    ← Part52PrimeVaughan.primePowerWeight_trace, Part47j.weightedCoeff]
  apply sum_congr rfl
  intro P hp
  rw [movingLambda, Complex.ofReal_intCast, Part53AdditiveVaughanArithmetic.mangoldt,
    (mem_monic_layer.mp hp).2]
  change _ = 1 * _
  rw [one_mul]


end
end SuperPolyChar2.Part63

#print axioms SuperPolyChar2.Part63.s94_native_mangoldt_AP

#print axioms SuperPolyChar2.Part63.s94_native_mangoldt_AP_half

#print axioms SuperPolyChar2.Part63.s94_native_mangoldt_modone

namespace SuperPolyChar2.Part63

open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part46f Part46h1 Part47e
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK

/-- Only the original reduced residue class, not a class modulo M*h. -/
def ch2APraw (n : ℕ) (h M : K[X]) : ℝ :=
  ∑ G ∈ monics K n, if M ∣ G-h then movingLambda G else 0

def ch2APgated (n : ℕ) (h M : K[X]) : ℝ :=
  ∑ G ∈ monics K n, if IsCoprime h G ∧ M ∣ G-h then movingLambda G else 0

/-- A bound on all powers of primes of h that can be removed in the
degree layer. Individual primes are counted once, even if h is not
squarefree, and the bound is uniform in the class and modulus M. -/
theorem ch2_gate_loss {h M : K[X]} (hh : h ≠ 0) (n : ℕ) :
    0 ≤ ch2APraw n h M - ch2APgated n h M ∧
    ch2APraw n h M - ch2APgated n h M ≤ h.natDegree := by
  let phase (G : K[X]) : ℝ := if M ∣ G-h ∧ ¬ IsCoprime h G then 1 else 0
  have e : ch2APraw n h M - ch2APgated n h M =
      ∑ G ∈ monics K n, (Part53AdditiveVaughanArithmetic.mangoldt G : ℝ) * phase G := by
    unfold ch2APraw ch2APgated
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun G _ => ?_
    by_cases hD : M ∣ G-h <;> by_cases hC : IsCoprime h G <;>
      simp [phase, movingLambda, hD, hC]
  rw [e, GenericPowerTail.mangoldt_phase_prime_powers]
  constructor
  · exact sum_nonneg fun d _ => sum_nonneg fun P _ =>
      mul_nonneg (Nat.cast_nonneg _) (by dsimp only [phase]; positivity)
  · let S (d : ℕ) := (monicIrredFinsetK K d).filter (fun P => P ∣ h)
    let U := n.divisors.biUnion S
    have hs : Set.PairwiseDisjoint (↑n.divisors : Set ℕ) S := by
      intro i _ j _ hij
      apply Finset.disjoint_left.mpr
      intro P hi hj
      have hpi := (mem_monicIrredFinsetK_iff.mp (mem_filter.mp hi).1).2.2
      have hpj := (mem_monicIrredFinsetK_iff.mp (mem_filter.mp hj).1).2.2
      exact hij (hpi.symm.trans hpj)
    have bd (P : K[X]) (hp : P ∈ U) : P.Monic ∧ Prime P ∧ P ∣ h := by
      obtain ⟨d,_,hpd⟩ := mem_biUnion.mp hp
      obtain ⟨hm,hi,_⟩ := mem_monicIrredFinsetK_iff.mp (mem_filter.mp hpd).1
      exact ⟨hm,hi.prime,(mem_filter.mp hpd).2⟩
    have div : (∏ P ∈ U, P) ∣ h :=
      (prod_monic_primes_dvd_iff_K (fun P hP => (bd P hP).1)
        (fun P hP => (bd P hP).2.1) h).mpr (fun P hP => (bd P hP).2.2)
    have hU : (∑ P ∈ U, P.natDegree) ≤ h.natDegree :=
      (natDegree_prod_of_monic U (fun P => P) (fun P hP => (bd P hP).1)).symm.le.trans
        (natDegree_le_of_dvd div hh)
    calc
      _ ≤ ∑ d ∈ n.divisors, ∑ P ∈ monicIrredFinsetK K d,
          if P ∣ h then (P.natDegree:ℝ) else 0 := by
        refine sum_le_sum fun d _ => sum_le_sum fun P hp => ?_
        obtain ⟨_,hP,hPd⟩ := mem_monicIrredFinsetK_iff.mp hp
        rw [hPd]
        by_cases hhP : P ∣ h
        · rw [ite_eq_left hhP]
          exact mul_le_of_le_one_right (by positivity) (by dsimp only [phase]; split <;> norm_num)
        · rw [ite_eq_right hhP]
          have hC : IsCoprime h (P^(n/d)) := (hP.coprime_iff_not_dvd.mpr hhP).symm.pow_right
          simp [phase, hC]
      _ = ∑ P ∈ U, (P.natDegree:ℝ) := by
        simp_rw [← Finset.sum_filter]
        exact (Finset.sum_biUnion hs).symm
      _ ≤ _ := by exact_mod_cast hU

variable [CharP K 2]

/-- Reuse the true one-dimensional AP with only the exceptional h powers
removed. Also includes the degree-zero divisor D=1. -/
theorem ch2_gated_AP_bound {h D : K[X]} (hh : h ≠ 0)
    (hD : D.Monic) (hDh : IsCoprime D h) {n : ℕ} (hn : 0 < n)
    (hhalf : 2*D.natDegree ≤ n) :
    |ch2APgated n h D - (qK K:ℝ)^n / (residueUnitCount D : ℝ)| ≤
      (3*(D.natDegree:ℝ)+2) * (Real.sqrt (qK K))^n + h.natDegree := by
  have hraw :
      |ch2APraw n h D - (qK K:ℝ)^n / (residueUnitCount D : ℝ)| ≤
        (3*(D.natDegree:ℝ)+2) * (Real.sqrt (qK K))^n := by
    by_cases hdeg : 0 < D.natDegree
    · rw [ch2APraw, Part46l5.residue_unit_count_eq_card_units hD]
      exact s94_native_mangoldt_AP_half hD hdeg hDh.symm hn hhalf
    · have h1 : D = 1 := eq_one_of_monic_natDegree_zero hD (by omega)
      subst D
      have hφ : residueUnitCount (1:K[X]) = 1 := by
        rw [residueUnitCount, filter_true_of_mem (fun _ _ => isCoprime_one_right), card_univ,
          card_degreeLTK, natDegree_one, pow_zero]
      rw [ch2APraw, show (∑ G ∈ monics K n, if (1:K[X]) ∣ G-h then movingLambda G else 0)
        = ∑ G ∈ monics K n, movingLambda G by simp, s94_native_mangoldt_modone hn,
        hφ, Nat.cast_one, div_one, sub_self, abs_zero]
      positivity
  have hgate := ch2_gate_loss (M := D) hh n
  have he : |ch2APgated n h D - ch2APraw n h D| ≤ h.natDegree := by
    rw [abs_sub_comm, abs_of_nonneg hgate.1]
    exact hgate.2
  exact (abs_sub_le _ _ _).trans ((add_le_add he hraw).trans_eq (add_comm _ _))

omit [Fintype K] in
private theorem ch2_char2_sub_eq_add (a h : K[X]) : a-h = a+h := by
  have hh : h + h = 0 := CharTwo.add_self_eq_zero h
  rw [sub_eq_add_neg, neg_eq_of_add_eq_zero_right hh]

/-- Each marked D becomes the true residue class h after reflection.
Nonreduced classes contribute *exactly zero*, not a distribution error. -/
theorem ch2_single_row {h : K[X]} {n : ℕ} (D : K[X]) :
    movingGatedBracket n h movingLambda (fun F => if D ∣ F then 1 else 0) =
      if IsCoprime D h then ch2APgated n h D else 0 := by
  unfold movingGatedBracket ch2APgated
  rw [monics, sum_image Subtype.val_injective.injOn]
  simp only [ch2_char2_sub_eq_add, mul_ite, mul_one, mul_zero]
  split_ifs with hDh
  · apply sum_congr rfl
    intro G _
    by_cases hh : IsCoprime h G.val <;> simp [hh]
  · apply sum_eq_zero
    intro G _
    by_cases hh : IsCoprime h G.val
    · have hb : ¬ D ∣ G.val+h := by
        intro hd
        exact hDh (((shift_unit_self.mpr hh).of_isCoprime_of_dvd_right hd).symm)
      simp [hh,hb]
    · simp [hh]

/-- Expand the actual moving Ch2 expression through the physical monic
divisors; no residue condition at primes of h is appended to D. -/
theorem ch2_bracket_expansion {n : ℕ} {h : K[X]} (hd : h.degree < n) (w : ℕ → ℝ) :
    movingGatedBracket n h (movingSmoothDivisor n w) movingLambda =
      ∑ d ∈ range (n+1), w d * ∑ D ∈ monics K d,
        if IsCoprime D h then (muK D:ℝ) * ch2APgated n h D else 0 := by
  rw [movingGatedBracket_comm hd (movingSmoothDivisor n w)]
  unfold movingSmoothDivisor
  rw [movingGatedBracket_linear_right n hd]
  apply sum_congr rfl
  intro d _
  congr 1
  have he : movingMuRow d (K := K) = fun F => ∑ D ∈ monics K d, (muK D:ℝ) *
      (if D ∣ F then 1 else 0) := by
    funext F
    unfold movingMuRow
    simp only [mul_ite, mul_one, mul_zero]
  rw [he, movingGatedBracket_linear_right n hd]
  apply sum_congr rfl
  intro D _
  rw [ch2_single_row (h := h) D, mul_ite, mul_zero]

end
end SuperPolyChar2.Part63

#print axioms SuperPolyChar2.Part63.ch2_gate_loss
#print axioms SuperPolyChar2.Part63.ch2_gated_AP_bound
#print axioms SuperPolyChar2.Part63.ch2_single_row
#print axioms SuperPolyChar2.Part63.ch2_bracket_expansion

namespace SuperPolyChar2.Part63

open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part46f Part46h1 Part47e
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK

/-- The true Ch2 arithmetic Euler coefficients, with the h-coprime gate. -/
def ch2Coeff (h : K[X]) (d : ℕ) : ℝ :=
  ∑ D ∈ monics K d, if IsCoprime D h then (muK D:ℝ) / (residueUnitCount D:ℝ) else 0

def ch2Cum (h : K[X]) (d : ℕ) : ℝ := ∑ i ∈ range (d+1), ch2Coeff h i

theorem ch2_coeff_cum (h : K[X]) (d : ℕ) :
    EulerSummation.coeff (ch2Cum h) d = ch2Coeff h d := by
  cases d with
  | zero => simp [ch2Cum, EulerSummation.coeff]
  | succ d => rw [EulerSummation.coeff, ch2Cum, ch2Cum, sum_range_succ, add_sub_cancel_left]

theorem ch2_sbp (h : K[X]) (w : ℕ → ℝ) {N : ℕ} (hw : w N = 0) :
    (∑ d ∈ range N, w d * ch2Coeff h d) =
      ∑ d ∈ range N, EulerSummation.diff w d * ch2Cum h d := by
  simpa only [ch2_coeff_cum] using EulerSummation.sum_identity (ch2Cum h) w hw

variable [CharP K 2]

def ch2Row (n : ℕ) (h : K[X]) (d : ℕ) : ℝ :=
  ∑ D ∈ monics K d, if IsCoprime D h then (muK D:ℝ) * ch2APgated n h D else 0

theorem ch2_row_error {n d : ℕ} (hn : 0 < n) (hhalf : 2*d ≤ n) {h : K[X]} (hh : h ≠ 0) :
    |ch2Row n h d - (qK K:ℝ)^n * ch2Coeff h d| ≤
      (qK K:ℝ)^d * ((3*(d:ℝ)+2) * (Real.sqrt (qK K))^n + h.natDegree) := by
  unfold ch2Row ch2Coeff
  rw [mul_sum, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  let B := (3*(d:ℝ)+2) * (Real.sqrt (qK K))^n + h.natDegree
  calc
    _ ≤ ∑ _D ∈ monics K d, B := by
      apply sum_le_sum
      intro D hD
      by_cases hc : IsCoprime D h
      · simp only [hc, ite_true]
        rw [show (muK D:ℝ) * ch2APgated n h D -
            (qK K:ℝ)^n * ((muK D:ℝ)/(residueUnitCount D:ℝ)) =
            (muK D:ℝ) * (ch2APgated n h D -
              (qK K:ℝ)^n/(residueUnitCount D:ℝ)) by ring, abs_mul]
        have hmu : |(muK D : ℝ)| ≤ 1 := by exact_mod_cast abs_muK_le_one D
        apply (mul_le_of_le_one_left (abs_nonneg _) hmu).trans
        obtain ⟨hm,hd⟩ := mem_monic_layer.mp hD
        simpa only [hd] using ch2_gated_AP_bound hh hm hc hn (hd.symm ▸ hhalf)
      · simp [hc]
        dsimp only [B]
        positivity
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, monics, card_image_of_injective _ Subtype.val_injective,
        card_univ, card_monicDegK, Nat.cast_pow]

theorem ch2_weighted_error {n : ℕ} (hn : 0 < n) {h : K[X]} (hh : h ≠ 0)
    (hd : h.degree < n) (w : ℕ → ℝ) (hs : ∀ d, w d ≠ 0 → 2*d ≤ n) :
    |movingGatedBracket n h (movingSmoothDivisor n w) movingLambda -
      (qK K:ℝ)^n * ∑ d ∈ range (n+1), w d * ch2Coeff h d| ≤
      ∑ d ∈ range (n+1), |w d| * ((qK K:ℝ)^d *
        ((3*(d:ℝ)+2) * (Real.sqrt (qK K))^n + h.natDegree)) := by
  rw [ch2_bracket_expansion hd w, mul_sum, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro d _
  by_cases hw : w d = 0
  · simp [hw]
  · change |w d * ch2Row n h d - (qK K:ℝ)^n * (w d * ch2Coeff h d)| ≤ _
    rw [show w d * ch2Row n h d - (qK K:ℝ)^n * (w d * ch2Coeff h d) =
      w d * (ch2Row n h d - (qK K:ℝ)^n * ch2Coeff h d) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_left (ch2_row_error hn (hs d hw) hh) (abs_nonneg _)

/-- A convenient polynomial-times-exponential bound before division
by q^n. No constants depend on the residue class or h. -/
theorem ch2_weighted_cutoff_error {n k : ℕ} (hn : 0 < n)
    (hk : 2*k ≤ n) {h : K[X]} (hh : h ≠ 0) (hd : h.degree < n)
    (w : ℕ → ℝ) (hz : ∀ d, k < d → w d = 0)
    {W : ℝ} (hW : 0 ≤ W) (hw : ∀ d, |w d| ≤ W) :
    |movingGatedBracket n h (movingSmoothDivisor n w) movingLambda -
      (qK K:ℝ)^n * ∑ d ∈ range (n+1), w d * ch2Coeff h d| ≤
      ((k:ℝ)+1) * W * (qK K:ℝ)^k *
        ((3*(k:ℝ)+2) * (Real.sqrt (qK K))^n + h.natDegree) := by
  apply (ch2_weighted_error hn hh hd w (fun d hd => by
    have hdk : d ≤ k := Nat.le_of_not_gt fun hbad => hd (hz d hbad)
    omega)).trans
  have hs : range (k+1) ⊆ range (n+1) := range_mono (by omega)
  have ht : (∑ d ∈ range (n+1), |w d| * ((qK K:ℝ)^d *
      ((3*(d:ℝ)+2) * (Real.sqrt (qK K))^n + h.natDegree))) =
        ∑ d ∈ range (k+1), |w d| * ((qK K:ℝ)^d *
          ((3*(d:ℝ)+2) * (Real.sqrt (qK K))^n + h.natDegree)) :=
    (sum_subset hs (fun i _ hi => by
      have hik : k < i := by have hn' := not_lt.mp (mem_range.not.mp hi); omega
      simp only [hz i hik, abs_zero, zero_mul])).symm
  have hq : 1 ≤ (qK K:ℝ) := by linarith [qK_cast_ge_two (K := K)]
  rw [ht]
  calc
    _ ≤ ∑ _d ∈ range (k+1), W * ((qK K:ℝ)^k *
          ((3*(k:ℝ)+2) * (Real.sqrt (qK K))^n + h.natDegree)) := by
      refine sum_le_sum fun d hdm => ?_
      have hdk : d ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hdm)
      have hdkr : (d:ℝ) ≤ k := by exact_mod_cast hdk
      refine mul_le_mul (hw d) ?_ (by positivity) hW
      exact mul_le_mul (pow_le_pow_right₀ hq hdk) (by gcongr) (by positivity) (by positivity)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring

end
end SuperPolyChar2.Part63

#print axioms SuperPolyChar2.Part63.ch2_coeff_cum
#print axioms SuperPolyChar2.Part63.ch2_sbp
#print axioms SuperPolyChar2.Part63.ch2_row_error
#print axioms SuperPolyChar2.Part63.ch2_weighted_error
#print axioms SuperPolyChar2.Part63.ch2_weighted_cutoff_error

namespace SuperPolyChar2.Part63

open Polynomial Finset Char2Chowla.Part27a1
open scoped Classical
noncomputable section

/-- Last possible index of the physical smooth short-divisor weight. -/
def ch2SmoothCut (x : ℝ) (n : ℕ) : ℕ := ⌊(1/2-1/x)*(n:ℝ)⌋₊

theorem ch2_smooth_cut_spec {x : ℝ} (hx : 12 ≤ x) {n : ℕ} (hn : 0 < n) :
    2*ch2SmoothCut x n ≤ n ∧
    ∀ d, ch2SmoothCut x n < d → s86SmoothDegreeWeight x n d = 0 := by
  have hxp : 0 < x := by linarith
  have hnp : (0:ℝ) < n := by exact_mod_cast hn
  let t : ℝ := (1/2-1/x)*(n:ℝ)
  have hsmall : 1/x ≤ (1:ℝ)/2 := (div_le_iff₀ hxp).mpr (by linarith)
  have ht : 0 ≤ t := mul_nonneg (sub_nonneg.mpr hsmall) hnp.le
  have hk : (ch2SmoothCut x n:ℝ) ≤ t := Nat.floor_le ht
  have htn : t ≤ (n:ℝ)/2 := by
    calc
      _ ≤ (1/2:ℝ)*(n:ℝ) :=
        mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) hnp.le
      _ = _ := by ring
  refine ⟨by exact_mod_cast (show 2 * (ch2SmoothCut x n:ℝ) ≤ n by linarith), ?_⟩
  intro d hd
  have hdf : (ch2SmoothCut x n:ℝ)+1 ≤ d := by exact_mod_cast Nat.succ_le_of_lt hd
  have hf : t < (ch2SmoothCut x n:ℝ)+1 := Nat.lt_floor_add_one t
  have hlt : 1/2 - 1/x < (d:ℝ)/n := (lt_div_iff₀ hnp).mpr (hf.trans_le hdf)
  apply s86SmoothDegreeWeight_zero_of_near
  exact ((lt_div_iff₀ hxp).mp (by linarith only [hlt] :
    1/2 - (d:ℝ)/n < 1/x)).le

/-- Exact early differences suffice for a geometric Euler tail. No need
to bound a Fourier transform of the smooth transition. -/
theorem ch2_smooth_early_diff {x : ℝ} (hx : 12 ≤ x) {n : ℕ} (hn : 0 < n)
    {i : ℕ} (hi : i < n/3) :
    EulerSummation.diff (s86SmoothDegreeWeight x n) i = 1 := by
  have hnat : 3*(i+1) ≤ n := by
    have h := Nat.mul_div_le n 3
    omega
  have hreal : (3:ℝ)*(((i+1:ℕ):ℝ)) ≤ n := by exact_mod_cast hnat
  have hnp : (0:ℝ) < n := by exact_mod_cast hn
  have hratio : (((i+1:ℕ):ℝ))/(n:ℝ) ≤ 1/3 :=
    (div_le_iff₀ hnp).mpr (by linarith only [hreal])
  have hfar : 2 ≤ (1/2 - (((i+1:ℕ):ℝ))/(n:ℝ))*x := by
    calc
      _ ≤ (1/6:ℝ)*x := by linarith only [hx]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hratio]) (by linarith only [hx])
  exact s94_smooth_degree_linear_diff (by linarith only [hx]) (by omega) hfar

variable {K : Type*} [Field K] [Fintype K]

/-- Finite summation by parts for the actual smooth weight. The sole tail
quantity on the right is the true Ch2 Euler coefficient norm. -/
theorem ch2_smooth_sbp_tail {x : ℝ} (hx : 12 ≤ x) {n : ℕ} (hn : 0 < n)
    (h : K[X]) {R : ℝ} (hR : 1 ≤ R) :
    |(∑ d ∈ range (n+1), s86SmoothDegreeWeight x n d * ch2Coeff h d) -
      ∑ d ∈ range (n+1), ch2Cum h d| * R ^ (n/3) ≤
        ((n:ℝ)/2+1) * ∑ d ∈ range (n+1), |ch2Cum h d| * R^d := by
  let w := s86SmoothDegreeWeight x n
  have hterm : w (n+1) = 0 := by
    unfold w s86SmoothDegreeWeight halfWeight
    rw [max_eq_left (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]), zero_mul]
  rw [ch2_sbp h w hterm, ← sum_sub_distrib]
  have hR₀ : 0 ≤ R := (by norm_num : 0 ≤ (1:ℝ)).trans hR
  apply (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs ..) (by positivity)).trans
  rw [sum_mul, mul_sum]
  apply sum_le_sum
  intro d _
  by_cases hd : d < n/3
  · rw [ch2_smooth_early_diff hx hn hd, one_mul, sub_self, abs_zero, zero_mul]
    positivity
  · have hd' : n/3 ≤ d := le_of_not_gt hd
    have hl : 0 ≤ EulerSummation.diff w d :=
      s94_smooth_degree_diff_nonneg (by linarith only [hx]) n d
    have hu : EulerSummation.diff w d ≤ (n:ℝ)/2 :=
      (sub_le_self _ (s94_smooth_weight_nonneg x n (d+1))).trans (s94_smooth_weight_le_half x n d)
    have ht : |EulerSummation.diff w d - 1| ≤ (n:ℝ)/2+1 := abs_le.mpr
      ⟨by linarith [Nat.cast_nonneg (α := ℝ) n], by linarith only [hu]⟩
    rw [show EulerSummation.diff w d * ch2Cum h d - ch2Cum h d =
      (EulerSummation.diff w d - 1) * ch2Cum h d by ring, abs_mul, mul_assoc]
    exact mul_le_mul ht (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR hd') (abs_nonneg _))
      (by positivity) (by positivity)

variable [CharP K 2]

/-- True Ch2 is now connected to its exact Euler cumulants, with the
physical gate and all prime-power exceptions paid. To finish the Ch2
limit one needs only the Euler norm and evaluation of these cumulants. -/
theorem ch2_actual_to_euler {x : ℝ} (hx : 12 ≤ x) {n : ℕ} (hn : 0 < n)
    {h : K[X]} (hh : h ≠ 0) (hd : h.degree < n) {R : ℝ} (hR : 1 ≤ R) :
    let k := ch2SmoothCut x n
    |movingGatedBracket n h (movingSmoothDivisor n (s86SmoothDegreeWeight x n)) movingLambda /
        (qK K:ℝ)^n - ∑ d ∈ range (n+1), ch2Cum h d| ≤
       ((k:ℝ)+1) * ((n:ℝ)/2) * (qK K:ℝ)^k *
         ((3*(k:ℝ)+2) * (Real.sqrt (qK K))^n + h.natDegree) / (qK K:ℝ)^n +
       (((n:ℝ)/2+1) * ∑ d ∈ range (n+1), |ch2Cum h d| * R^d) / R^(n/3) := by
  let k := ch2SmoothCut x n
  let w := s86SmoothDegreeWeight x n
  obtain ⟨hk,hz⟩ := ch2_smooth_cut_spec hx hn
  have hW (d : ℕ) : |w d| ≤ (n:ℝ)/2 := by
    rw [abs_of_nonneg (s94_smooth_weight_nonneg x n d)]
    exact s94_smooth_weight_le_half x n d
  have ha := ch2_weighted_cutoff_error hn hk hh hd w hz (show 0 ≤ (n:ℝ)/2 by positivity) hW
  have hq := pow_pos (qK_cast_pos (K := K)) n
  let qn := (qK K : ℝ)^n
  let A := movingGatedBracket n h (movingSmoothDivisor n w) movingLambda
  let B := ∑ d ∈ range (n+1), w d * ch2Coeff h d
  have he : A/qn - B = (A-qn*B)/qn := by
    rw [sub_div, mul_div_cancel_left₀ _ hq.ne']
  have ha' : |A/qn - B| ≤
      ((k:ℝ)+1) * ((n:ℝ)/2) * (qK K:ℝ)^k *
        ((3*(k:ℝ)+2) * (Real.sqrt (qK K))^n + h.natDegree) / qn := by
    rw [he, abs_div, abs_of_pos hq]
    exact div_le_div_of_nonneg_right ha hq.le
  have hb := (le_div_iff₀ (pow_pos ((by norm_num : 0 < (1:ℝ)).trans_le hR) (n/3))).mpr
    (ch2_smooth_sbp_tail hx hn h hR)
  exact (abs_sub_le _ (∑ d ∈ range (n+1), w d * ch2Coeff h d) _).trans (add_le_add ha' hb)

end
end SuperPolyChar2.Part63

#print axioms SuperPolyChar2.Part63.ch2_smooth_cut_spec
#print axioms SuperPolyChar2.Part63.ch2_smooth_early_diff
#print axioms SuperPolyChar2.Part63.ch2_smooth_sbp_tail
#print axioms SuperPolyChar2.Part63.ch2_actual_to_euler

namespace SuperPolyChar2.Part63
open Polynomial Finset Char2Chowla.Part27a1
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK

set_option maxHeartbeats 1800000 in
/-- Actual V5 common schedule with H supplied, still only on the retained
centered rows; not yet the removed rows or original signed sum. -/
theorem s94_native_v5_centered_uniform {J : ℕ} (hJ : 0 < J) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ A : ℕ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ d l v : ℕ, l ≤ d → 68*n ≤ J*(n-2*d) → J*v ≤ n →
    let z := 16*n/J
    ∃ r k m : ℕ, z ≤ r ∧ z ≤ m ∧ k+1 = r+m ∧ d+l+(n-d-l) = n ∧
      r+2*m = n-d-l+1 ∧ r+(n-d-l) = 2*k+1 ∧
    ∀ (s Q h : K[X]), s.Monic → Q.Monic → Squarefree Q → IsCoprime Q h →
      h.degree < (n : WithBot ℕ) → Q.natDegree+2*s.natDegree = d → 2*s.natDegree ≤ z →
    ∃ row : CompactAxisRows K r k m,
      (∀ Δ : degreeLT K r, Δ.val ≠ 0 →
        (∀ b i z, (row Δ b (i,z)).val = (row Δ b (i,0)).val + Δ.val * z.val) ∧
        ∃ E : RayAxis Δ.val r →
            (degreeLT K (r-1) × degreeLT K m × degreeLT K m ≃ MonicDegK K (n-d-l)),
          ∀ b i x y, Part32a.axisD b.val.1 (E b (i,x,y)).val = (row Δ b (i,x)).val) ∧
      (∑ Δ, ∑ i ∈ compactRetained s Q h l row Δ,
        ‖compactCenteredError s Q h row (witnessDegree J (d+r+v)) Δ i‖^2) /
        ((Iq K r : ℝ)^2 * (qK K : ℝ)^(r-1) * (qK K : ℝ)^l *
          (compactWitnessDensity (witnessDegree J (d+r+v)) (s^2 * Q))^2) ≤ C₁ / (n:ℝ)^A :=
  compact_axis_centered_uniform (hayesSqrtRoots_charTwo K) hJ

end
end SuperPolyChar2.Part63

#print axioms SuperPolyChar2.Part63.s94_native_v5_centered_uniform
