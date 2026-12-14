import SuperPolyChar2.Part63S86CaseOneTuples
import SuperPolyChar2.Part63HayesCharTwo
import SuperPolyChar2.Part46l4FourierAP

/-! # The independent prime boxes: exact finite Fourier decomposition

The principal character sees the prime exclusions at both h and M. For
all other characters the radius loss is paid on every coordinate of the
tuple, not just one. Composite moduli, the unit modulus, and repeated
degrees are allowed. -/

namespace SuperPolyChar2.Part63.S86.CaseOne

open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open SuperPolyChar2.Part46l4 SuperPolyChar2.Part47e
open SuperPolyChar2.Part53RaySeries SuperPolyChar2.Part53RayPolynomial
open SuperPolyChar2.Part53RayEuler SuperPolyChar2.Part53RayPrime
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]

def siftedCount (h M : K[X]) (j : ℕ) : ℕ :=
  ((monicIrredFinsetK K j).filter (fun P => ¬ P ∣ h ∧ ¬ P ∣ M)).card

def apCount (h U M : K[X]) {r : ℕ} (d : Fin r → ℕ) : ℕ :=
  ((primeBox h d).filter (fun P => M ∣ U * (∏ i, P i) + h)).card

def apMain (h U M : K[X]) {r : ℕ} (d : Fin r → ℕ) : ℝ :=
  if IsCoprime U M then (∏ i, (siftedCount h M (d i):ℝ)) / residueUnitCount M else 0

def apError (h M : K[X]) {r : ℕ} (d : Fin r → ℕ) : ℝ :=
  ∏ i, (((M.natDegree:ℝ)+1) * Real.sqrt (qK K) ^ (d i) + h.natDegree) / d i

def primeChar (h : K[X]) {M : K[X]} (χ : MulChar (AdjoinRoot M) ℂ)
    (j : ℕ) : ℂ :=
  ∑ P ∈ (monicIrredFinsetK K j).filter (fun P => ¬ P ∣ h), χ (AdjoinRoot.mk M P)

theorem primeChar_one (h M : K[X]) (j : ℕ) :
    primeChar h (1 : MulChar (AdjoinRoot M) ℂ) j = (siftedCount h M j : ℂ) := by
  let D := (monicIrredFinsetK K j).filter (fun P => ¬ P ∣ h)
  have ht : D.filter (fun P => ¬ P ∣ M) =
      (monicIrredFinsetK K j).filter (fun P => ¬ P ∣ h ∧ ¬ P ∣ M) := filter_filter _ _ _
  unfold primeChar siftedCount
  rw [← ht, ← sum_boole]
  apply sum_congr rfl
  intro P hp
  have hi := (mem_monicIrredFinsetK.mp (mem_filter.mp hp).1).2.2
  by_cases hP : P ∣ M
  · rw [ite_eq_right (not_not.mpr hP)]
    exact MulChar.map_nonunit _ ((unit_mk_iff M P).not.mpr
      (fun hc => hi.coprime_iff_not_dvd.mp hc hP))
  · rw [ite_eq_left hP]
    exact MulChar.one_apply ((unit_mk_iff M P).mpr (hi.coprime_iff_not_dvd.mpr hP))

theorem box_character (h U : K[X]) {M : K[X]} (χ : MulChar (AdjoinRoot M) ℂ)
    {r : ℕ} (d : Fin r → ℕ) :
    (∑ P ∈ primeBox h d, χ (AdjoinRoot.mk M (U * ∏ i, P i))) =
      χ (AdjoinRoot.mk M U) * ∏ i, primeChar h χ (d i) := by
  rw [show (∏ i, primeChar h χ (d i)) =
    ∑ P ∈ primeBox h d, ∏ i, χ (AdjoinRoot.mk M (P i)) from
    prod_univ_sum (fun i => (monicIrredFinsetK K (d i)).filter (fun P => ¬ P ∣ h))
      (fun _ P => χ (AdjoinRoot.mk M P)), mul_sum]
  simp only [map_mul, map_prod]

variable [CharP K 2]

/-- The finite-character specialization (top depth zero) of the proved
Hayes bound. Nonzero h is enough, regardless of its repeated factors. -/
private theorem primeChar_bound {h M : K[X]} (hm : M.Monic) (hh : h ≠ 0)
    [Fintype (AdjoinRoot M)] (χ : MulChar (AdjoinRoot M) ℂ) (hχ : χ ≠ 1)
    {j : ℕ} (hj : 0 < j) :
    ‖primeChar h χ j‖ ≤ (((M.natDegree : ℝ)+1)*Real.sqrt (qK K)^j + h.natDegree)/j := by
  let ψ : Ray M 0 →* ℂ := χ.toMonoidHom.comp ((Units.coeHom (AdjoinRoot M)).comp
    (MonoidHom.fst _ _))
  have hψ : ∃ g, ψ g ≠ 1 := by
    by_contra! he
    exact hχ (MulChar.eq_one_iff.mpr (fun u => he (u,1)))
  have hv (P : K[X]) (hP : P ∈ (monicIrredFinsetK K j).filter (fun P => ¬ P ∣ h)) :
      valueOnMonics (rayWeight M 0 ψ) P = χ (AdjoinRoot.mk M P) := by
    have hp := (mem_monicIrredFinsetK.mp (mem_filter.mp hP).1).1
    rw [valueOnMonics, dite_eq_left hp]
    change rayValue M 0 ψ P hp = _
    unfold rayValue Part53RaySeries.point
    split_ifs with hu
    · change χ hu.unit.val = χ (AdjoinRoot.mk M P)
      rw [hu.unit_spec]
    · exact (χ.map_nonunit hu).symm
  rw [primeChar, ← sum_congr rfl hv]
  simpa using (hayesSqrtRoots_charTwo K).sifted_prime_bound hm ψ hψ hh hj

/-- The discrepancy is the product of individual radii, with no loss of
φ(M). The principal expression retains the true exclusion count for M,
including its intersections with h (when present). -/
theorem ap_discrepancy {h M : K[X]} (hm : M.Monic) (hh : h ≠ 0)
    (hc : IsCoprime h M) (U : K[X]) {r : ℕ} {d : Fin r → ℕ} (hd : ∀ i, 0 < d i) :
    |(apCount h U M d : ℝ) - apMain h U M d| ≤ apError h M d := by
  let : Fintype (AdjoinRoot M) := residueFintype hm
  let C := MulChar (AdjoinRoot M) ℂ
  let : Fintype C := Fintype.ofFinite _
  let : NeZero (Monoid.exponent (AdjoinRoot M)ˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  let u := ((unit_mk_iff M (-h)).mpr hc.neg_left).unit
  let w (χ : C) := χ (↑(u⁻¹) : AdjoinRoot M)
  let N := Nat.card (AdjoinRoot M)ˣ
  let T (χ : C) := χ (AdjoinRoot.mk M U) * ∏ i, primeChar h χ (d i)
  let P₀ : ℂ := if IsCoprime U M then ∏ i, (siftedCount h M (d i):ℂ) else 0
  have hN : 0 < (N:ℝ) := by exact_mod_cast Nat.card_pos (α := (AdjoinRoot M)ˣ)
  have hNz : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have card : Fintype.card C = N := by
    rw [← Nat.card_eq_fintype_card]
    exact MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity (AdjoinRoot M) ℂ
  have hT (χ : C) : T χ =
      ∑ P ∈ primeBox h d, χ (AdjoinRoot.mk M (U * ∏ i, P i)) :=
    (box_character h U χ d).symm
  have hsum : (∑ χ : C, w χ * T χ) = (N:ℂ) * (apCount h U M d : ℂ) := by
    simp_rw [hT, mul_sum]
    rw [sum_comm]
    have he (P : Fin r → K[X]) :
        (∑ χ : C, w χ * χ (AdjoinRoot.mk M (U * ∏ i, P i))) =
          if M ∣ U * (∏ i, P i) + h then (N:ℂ) else 0 := by
      rw [← sub_neg_eq_add]
      exact class_fourier hc.neg_left _
    simp_rw [he]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    rfl
  have principal : T 1 = P₀ := by
    unfold T P₀
    simp only [primeChar_one]
    by_cases hU : IsCoprime U M
    · rw [ite_eq_left hU, MulChar.one_apply ((unit_mk_iff M U).mpr hU), one_mul]
    · rw [ite_eq_right hU, MulChar.map_nonunit _ ((unit_mk_iff M U).not.mpr hU), zero_mul]
  have w1 : w 1 = 1 := MulChar.one_apply (u⁻¹).isUnit
  have e : (∑ χ ∈ (univ : Finset C).erase 1, w χ * T χ) =
      (N:ℂ) * ((apCount h U M d:ℂ) - P₀ / (N:ℂ)) := by
    rw [mul_sub, ← mul_div_assoc, mul_div_cancel_left₀ _ hNz, ← hsum,
      ← add_sum_erase _ _ (mem_univ (1:C)), w1, principal, one_mul, add_sub_cancel_left]
  have ht (χ : C) (hχ : χ ≠ 1) : ‖w χ * T χ‖ ≤ apError h M d := by
    have hw : ‖w χ‖ = 1 :=
      Complex.norm_eq_one_of_mem_rootsOfUnity (χ.apply_mem_rootsOfUnity (u⁻¹))
    have hU : ‖χ (AdjoinRoot.mk M U)‖ ≤ 1 := by
      by_cases hu : IsUnit (AdjoinRoot.mk M U)
      · obtain ⟨u,hu⟩ := hu
        rw [← hu]
        exact le_of_eq (Complex.norm_eq_one_of_mem_rootsOfUnity (χ.apply_mem_rootsOfUnity u))
      · rw [χ.map_nonunit hu, norm_zero]; exact zero_le_one
    rw [norm_mul, hw, one_mul, show T χ = χ (AdjoinRoot.mk M U) *
      ∏ i, primeChar h χ (d i) by rfl, norm_mul, norm_prod]
    exact (mul_le_of_le_one_left (by positivity) hU).trans
      (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => primeChar_bound hm hh χ hχ (hd i)))
  have E : 0 ≤ apError h M d := by unfold apError; positivity
  have hnorm : ‖(N:ℂ) * ((apCount h U M d:ℂ) - P₀ / (N:ℂ))‖ ≤ (N:ℝ)*apError h M d := by
    rw [← e]
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ _χ ∈ (univ : Finset C).erase 1, apError h M d :=
        sum_le_sum fun χ hχ => ht χ (mem_erase.mp hχ).1
      _ ≤ ∑ _χ : C, apError h M d :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => E)
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, card]
  rw [norm_mul, Complex.norm_natCast] at hnorm
  have H := le_of_mul_le_mul_left hnorm hN
  have main : (apMain h U M d:ℂ) = P₀ / (N:ℂ) := by
    rw [apMain, Part46l5.residue_unit_count_eq_card_units hm]
    by_cases hu : IsCoprime U M <;> simp [P₀,hu,N]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, Complex.ofReal_natCast, main]
  exact H

/-- A signed divisor expansion. Nonnegativity of the *coefficients* is
neither assumed nor needed. -/
def expansion (E : Finset K[X]) (β : K[X] → ℝ) (Y : K[X]) : ℝ :=
  ∑ M ∈ E, if M ∣ Y then β M else 0

omit [CharP K 2] in
theorem box_expansion (h U : K[X]) {r : ℕ} (d : Fin r → ℕ)
    (E : Finset K[X]) (β : K[X] → ℝ) :
    boxMass h U (expansion E β) d = ∑ M ∈ E, β M * (apCount h U M d:ℝ) := by
  unfold boxMass expansion
  rw [sum_comm]
  apply sum_congr rfl
  intro M _
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rfl

theorem expansion_discrepancy {h : K[X]} (hh : h ≠ 0) (U : K[X])
    {r : ℕ} {d : Fin r → ℕ} (hd : ∀ i, 0 < d i) (E : Finset K[X]) (β : K[X] → ℝ)
    (he : ∀ M ∈ E, M.Monic ∧ IsCoprime h M) :
    |boxMass h U (expansion E β) d - ∑ M ∈ E, β M * apMain h U M d| ≤
      ∑ M ∈ E, |β M| * apError h M d := by
  rw [box_expansion, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro M hm
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (ap_discrepancy (he M hm).1 hh (he M hm).2 U hd)
    (abs_nonneg _)

private theorem product_gap {ι : Type*} (S : Finset ι)
    {A B R : ι → ℝ} {ε : ℝ} (he : 0 ≤ ε)
    (hb : ∀ i, 0 ≤ B i) (hba : ∀ i, B i ≤ A i) (har : ∀ i, A i ≤ R i)
    (hd : ∀ i, A i - B i ≤ ε * R i) :
    (∏ i ∈ S, A i) - (∏ i ∈ S, B i) ≤ S.card * ε * ∏ i ∈ S, R i := by
  classical
  have ha (i) := (hb i).trans (hba i)
  have hr (i) := (ha i).trans (har i)
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hB : 0 ≤ ∏ j ∈ S, B j := prod_nonneg fun j _ => hb j
    have hR : 0 ≤ ∏ j ∈ S, R j := prod_nonneg fun j _ => hr j
    have hBR := prod_le_prod₀ (s:=S) (fun j _ => hb j)
      (fun j _ => (hba j).trans (har j))
    have h1 := (mul_le_mul_of_nonneg_left ih (ha i)).trans
      (mul_le_mul_of_nonneg_right (har i) (by positivity))
    have h2 := (mul_le_mul_of_nonneg_right (hd i) hB).trans
      (mul_le_mul_of_nonneg_left hBR (mul_nonneg he (hr i)))
    rw [prod_insert hi, prod_insert hi, prod_insert hi, card_insert_of_notMem hi, Nat.cast_add,
      Nat.cast_one]
    linarith only [h1,h2]

/-- Count with h exclusions only. -/
def freeCount (h : K[X]) (j : ℕ) : ℕ :=
  ((monicIrredFinsetK K j).filter (fun P => ¬ P ∣ h)).card

theorem freeCount_bound (h : K[X]) {j : ℕ} (hj : 0 < j) :
    (freeCount h j:ℝ) ≤ (qK K:ℝ)^j / j := by
  have h1 : freeCount h j ≤ Iq K j := card_le_card (filter_subset _ _)
  have h2 := (Nat.mul_le_mul_left j h1).trans (Iq_upper_bound (K:=K) hj)
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact_mod_cast h2

omit [CharP K 2] in
theorem sifted_le (h M : K[X]) (j : ℕ) : siftedCount h M j ≤ freeCount h j := by
  apply card_le_card
  intro P hp
  obtain ⟨a,b,c⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨a,b⟩

omit [CharP K 2] in
/-- The h-excluded prime layer loses at most deg M / j entries upon
deleting the factors of M. This is an absolute, not a relative, bound:
a completely empty allowed layer causes no singularity. -/
theorem deletion_bound (h : K[X]) {M : K[X]} (hm : M.Monic)
    {j : ℕ} (hj : 0 < j) :
    (freeCount h j:ℝ) - siftedCount h M j ≤ (M.natDegree:ℝ) / j := by
  let A := (monicIrredFinsetK K j).filter (fun P => ¬ P ∣ h)
  let B := A.filter (fun P => P ∣ M)
  have hB : B ⊆ (monicIrredFinsetK K j).filter (fun P => P ∣ M) := by
    intro P hp
    obtain ⟨a,b⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_filter.mp a).1,b⟩
  have hcard := (card_le_card hB).trans (Part33a.card_irred_dvd_le hm.ne_zero hj)
  have hsplit : B.card + siftedCount h M j = freeCount h j := by
    have e := card_filter_add_card_filter_not (s:=A) (fun P => P ∣ M)
    simpa only [B, A, siftedCount, freeCount, filter_filter] using e
  have hle : (B.card:ℝ) * j ≤ M.natDegree := by
    exact_mod_cast (Nat.le_div_iff_mul_le hj).mp hcard
  rw [← hsplit, Nat.cast_add, add_sub_cancel_right, le_div_iff₀ (by positivity)]
  exact hle

def density (U M : K[X]) : ℝ :=
  if IsCoprime U M then (residueUnitCount M:ℝ)⁻¹ else 0

def volume (K : Type*) [Field K] [Fintype K] {r : ℕ} (d : Fin r → ℕ) : ℝ :=
  ∏ i, ((qK K:ℝ)^d i / d i)

omit [CharP K 2] in
theorem density_nonneg (U M : K[X]) : 0 ≤ density U M := by
  unfold density
  split <;> positivity

omit [CharP K 2] in
theorem volume_nonneg {r : ℕ} (d : Fin r → ℕ) : 0 ≤ volume K d := by
  unfold volume
  positivity

theorem principal_gap (h U : K[X]) {M : K[X]} (hm : M.Monic)
    {r a : ℕ} {d : Fin r → ℕ} (ha : 0 < a) (hd : ∀ i, a ≤ d i) :
    |apMain h U M d - density U M * ∏ i, (freeCount h (d i):ℝ)| ≤
      density U M * (r * ((M.natDegree:ℝ) / (qK K:ℝ)^a) * volume K d) := by
  have hq : 1 ≤ (qK K:ℝ) := by linarith [qK_cast_ge_two (K:=K)]
  have hqa := pow_pos (qK_cast_pos (K:=K)) a
  let A (i : Fin r) := (freeCount h (d i):ℝ)
  let B (i : Fin r) := (siftedCount h M (d i):ℝ)
  let R (i : Fin r) := (qK K:ℝ)^d i / d i
  have hb (i) : 0 ≤ B i := Nat.cast_nonneg _
  have hba (i) : B i ≤ A i := by unfold B A; exact_mod_cast (sifted_le h M (d i))
  have har (i) : A i ≤ R i := freeCount_bound h (ha.trans_le (hd i))
  have hgap (i) : A i - B i ≤ ((M.natDegree:ℝ) / (qK K:ℝ)^a) * R i := by
    apply (deletion_bound h hm (ha.trans_le (hd i))).trans
    have hp : 0 < (d i:ℝ) := by exact_mod_cast ha.trans_le (hd i)
    unfold R
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right hp, div_mul_eq_mul_div, le_div_iff₀ hqa]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq (hd i)) (by positivity)
  have hAB : (∏ i, B i) ≤ ∏ i, A i :=
    prod_le_prod₀ (fun i _ => hb i) (fun i _ => hba i)
  have eq : apMain h U M d = density U M * ∏ i, B i := by
    unfold apMain density B
    split <;> simp [div_eq_inv_mul]
  rw [eq, ← mul_sub, abs_mul, abs_of_nonneg (density_nonneg U M),
    abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hAB)]
  have h₀ : 0 ≤ (M.natDegree:ℝ) / (qK K:ℝ)^a := by positivity
  have H := product_gap univ h₀ hb hba har hgap
  rw [card_univ, Fintype.card_fin] at H
  exact mul_le_mul_of_nonneg_left H (density_nonneg _ _)

/-- After normalising by the full independent-prime volume, the
nonprincipal error sees half the *sum* of the dᵢ. -/
theorem apError_bound (h M : K[X]) {r : ℕ} {d : Fin r → ℕ} :
    apError h M d ≤
      (((M.natDegree:ℝ) + 1 + h.natDegree)^r / (Real.sqrt (qK K))^(∑ i, d i)) *
        volume K d := by
  let q := (qK K:ℝ)
  let C := (M.natDegree:ℝ) + 1 + h.natDegree
  have hq : 1 ≤ q := by unfold q; linarith [qK_cast_ge_two (K:=K)]
  have hsq : 1 ≤ Real.sqrt q := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    simpa using hq
  have hsq' : 0 < Real.sqrt q := by linarith
  calc
    _ ≤ ∏ i, (C / (Real.sqrt q)^(d i)) * (q^(d i) / d i) := by
      apply prod_le_prod₀
      · intro i _
        positivity
      intro i _
      have hp : 1 ≤ (Real.sqrt q)^(d i) := one_le_pow₀ hsq
      have e : q^(d i) = (Real.sqrt q)^(d i) * (Real.sqrt q)^(d i) := by
        rw [← mul_pow, ← sq, Real.sq_sqrt (by linarith)]
      rw [← mul_div_assoc, e, ← mul_assoc, div_mul_cancel₀ _ (pow_pos hsq' _).ne']
      apply div_le_div_of_nonneg_right _ (by positivity)
      change ((M.natDegree:ℝ)+1) * Real.sqrt q ^ (d i) + h.natDegree ≤ _
      unfold C
      rw [add_mul _ (h.natDegree:ℝ)]
      exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hp)
    _ = _ := by
      rw [prod_mul_distrib, prod_div_distrib, prod_const, card_univ, Fintype.card_fin,
        prod_pow_eq_pow_sum]
      rfl

/-- Exact main-sieve transfer with two distinct error budgets. Deletion
costs the φ-weighted coefficient norm; no q^m loss is allowed in that
term. The absolute coefficient norm appears only with q^{-N/2}. -/
theorem signed_transfer {h : K[X]} (hh : h ≠ 0) (U : K[X])
    {r a m : ℕ} {d : Fin r → ℕ} (ha : 0 < a) (hd : ∀ i, a ≤ d i)
    (E : Finset K[X]) (β : K[X] → ℝ)
    (he : ∀ M ∈ E, M.Monic ∧ IsCoprime h M ∧ M.natDegree ≤ m) :
    |boxMass h U (expansion E β) d -
      (∑ M ∈ E, β M * density U M) * (∏ i, (freeCount h (d i):ℝ))| ≤
      (((m:ℝ) + 1 + h.natDegree)^r / Real.sqrt (qK K)^(∑ i, d i) * (∑ M ∈ E, |β M|) +
        r * ((m:ℝ) / (qK K:ℝ)^a) * (∑ M ∈ E, |β M| * density U M)) * volume K d := by
  let R := ((m:ℝ) + 1 + h.natDegree)^r / Real.sqrt (qK K)^(∑ i, d i)
  let D := r * ((m:ℝ) / (qK K:ℝ)^a)
  rw [box_expansion, sum_mul, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  rw [mul_sum, mul_sum, ← sum_add_distrib, sum_mul]
  apply sum_le_sum
  intro M hm
  obtain ⟨hM,hc,hdeg⟩ := he M hm
  have hdeg' : (M.natDegree:ℝ) ≤ m := by exact_mod_cast hdeg
  have hR : apError h M d ≤ R * volume K d := by
    apply (apError_bound h M).trans
    apply mul_le_mul_of_nonneg_right _ (volume_nonneg _)
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
  have hD : r * ((M.natDegree:ℝ) / (qK K:ℝ)^a) ≤ D :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hdeg' (by positivity)) (by positivity)
  have e := (ap_discrepancy hM hh hc U (fun i => ha.trans_le (hd i))).trans hR
  have f := (principal_gap h U hM ha hd).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hD (volume_nonneg _)) (density_nonneg _ _))
  rw [mul_assoc, ← mul_sub, abs_mul]
  apply (mul_le_mul_of_nonneg_left ((abs_sub_le _ (apMain h U M d) _).trans
    (add_le_add e f)) (abs_nonneg _)).trans
  exact le_of_eq (by unfold D R; ring)

/-- A signed divisor majorant on the exact shifted prime boxes suffices.
Only the principal term keeps the signs. -/
theorem sieve_box_upper {h : K[X]} (hh : h ≠ 0) (U : K[X])
    {r a m : ℕ} {d : Fin r → ℕ} (ha : 0 < a) (hd : ∀ i, a ≤ d i)
    (E : Finset K[X]) (β : K[X] → ℝ)
    (he : ∀ M ∈ E, M.Monic ∧ IsCoprime h M ∧ M.natDegree ≤ m)
    {G : K[X] → ℝ} (hg : ∀ P ∈ primeBox h d, G (U * (∏ i, P i) + h) ≤
      expansion E β (U * (∏ i, P i) + h))
    {H : ℝ} (hp : 0 ≤ H) (hmain : (∑ M ∈ E, β M * density U M) ≤ H) :
    boxMass h U G d ≤
      (H + (((m:ℝ) + 1 + h.natDegree)^r / Real.sqrt (qK K)^(∑ i, d i) * (∑ M ∈ E, |β M|) +
        r * ((m:ℝ) / (qK K:ℝ)^a) * (∑ M ∈ E, |β M| * density U M))) * volume K d := by
  have hf : (∏ i, (freeCount h (d i):ℝ)) ≤ volume K d :=
    prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => freeCount_bound h (ha.trans_le (hd i)))
  have hm := (mul_le_mul_of_nonneg_right hmain
    (show 0 ≤ (∏ i, (freeCount h (d i):ℝ)) by positivity)).trans
      (mul_le_mul_of_nonneg_left hf hp)
  have hg' : boxMass h U G d ≤ boxMass h U (expansion E β) d := sum_le_sum hg
  have e := (le_abs_self _).trans (signed_transfer hh U ha hd E β he)
  rw [add_mul]
  linarith only [hg', hm, e]

attribute [local instance] fintypeDegreeLTK fintypeMonicDegK

omit [CharP K 2] in
private theorem layer_norm {m : ℕ} (E : Finset K[X]) (β : K[X] → ℝ)
    (he : ∀ M ∈ E, M.Monic ∧ M.natDegree ≤ m)
    {W : ℝ} (hw : 0 ≤ W) (hb : ∀ M ∈ E, |β M| ≤ W)
    (g : K[X] → ℝ) (hg : ∀ M, 0 ≤ g M)
    {L : ℝ} (hl : ∀ j ≤ m, (∑ M : MonicDegK K j, g M.val) ≤ L) :
    (∑ M ∈ E, |β M| * g M) ≤ (m+1:ℝ) * (W*L) := by
  have hm (M) (hM : M ∈ E) : M.natDegree ∈ range (m+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (he M hM).2)
  rw [← sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ _j ∈ range (m+1), W * L := by
      apply sum_le_sum
      intro j hj
      let A := E.filter (fun M => M.natDegree = j)
      have hA : A ⊆ Part46f.monics K j := by
        intro M hM
        exact Part46h1.mem_monic_layer.mpr ⟨(he M (mem_filter.mp hM).1).1,
          (mem_filter.mp hM).2⟩
      have hmono : (∑ M ∈ A, g M) ≤ L := by
        apply (sum_le_sum_of_subset_of_nonneg hA (fun M _ _ => hg M)).trans
        rw [Part46f.monics, sum_image Subtype.val_injective.injOn]
        exact hl j (Nat.le_of_lt_succ (mem_range.mp hj))
      apply le_trans _ (mul_le_mul_of_nonneg_left hmono hw)
      rw [mul_sum]
      exact sum_le_sum (fun M hM => mul_le_mul_of_nonneg_right
        (hb M (mem_filter.mp hM).1) (hg M))
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_range, Nat.cast_add, Nat.cast_one]

theorem coefficient_norms (U : K[X]) {m : ℕ} (E : Finset K[X]) (β : K[X] → ℝ)
    (he : ∀ M ∈ E, M.Monic ∧ M.natDegree ≤ m)
    {W : ℝ} (hw : 0 ≤ W) (hb : ∀ M ∈ E, |β M| ≤ W) :
    (∑ M ∈ E, |β M|) ≤ (m+1:ℝ) * (W * (qK K:ℝ)^m) ∧
    (∑ M ∈ E, |β M| * density U M) ≤ (m+1:ℝ) * (W * Real.exp 3) := by
  constructor
  · have hq : 1 ≤ (qK K:ℝ) := by linarith [qK_cast_ge_two (K:=K)]
    have h (j) (hj : j ≤ m) : (∑ _M : MonicDegK K j, (1:ℝ)) ≤ (qK K:ℝ)^m := by
      rw [sum_const, nsmul_eq_mul, card_univ, card_monicDegK, Nat.cast_pow, mul_one]
      exact pow_le_pow_right₀ hq hj
    simpa only [mul_one] using layer_norm E β he hw hb (fun _ => 1) (fun _ => zero_le_one) h
  · apply layer_norm E β he hw hb _ (density_nonneg U)
    intro j _
    apply le_trans _ (Part48e.reciprocal_totient_layer (K:=K) j)
    apply sum_le_sum
    intro M _
    unfold density
    split
    · exact le_rfl
    · positivity

/-- A common q^{-a} factor in both errors. The nonprincipal product
needs only 2(m+a) ≤ N, where N is the total rough degree. -/
theorem common_power {h : K[X]} (hh : h ≠ 0) (U : K[X]) {r a m : ℕ}
    {d : Fin r → ℕ} (ha : 0 < a) (hd : ∀ i, a ≤ d i)
    (hroom : 2*(m+a) ≤ ∑ i, d i)
    (E : Finset K[X]) (β : K[X] → ℝ)
    (he : ∀ M ∈ E, M.Monic ∧ IsCoprime h M ∧ M.natDegree ≤ m)
    {W : ℝ} (hw : 0 ≤ W) (hb : ∀ M ∈ E, |β M| ≤ W)
    {G : K[X] → ℝ} (hg : ∀ P ∈ primeBox h d, G (U * (∏ i, P i) + h) ≤
      expansion E β (U * (∏ i, P i) + h))
    {H : ℝ} (hp : 0 ≤ H) (hmain : (∑ M ∈ E, β M * density U M) ≤ H) :
    boxMass h U G d ≤
      (H + (m+1:ℝ) * W * (((m:ℝ)+1+h.natDegree)^r + r * (m:ℝ) * Real.exp 3) /
        (qK K:ℝ)^a) * volume K d := by
  have hq : 1 ≤ (qK K:ℝ) := by linarith [qK_cast_ge_two (K:=K)]
  have hs : 1 ≤ Real.sqrt (qK K) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    simpa using hq
  have hs' : (qK K:ℝ)^(m+a) ≤ (Real.sqrt (qK K))^(∑ i, d i) := by
    apply le_trans _ (pow_le_pow_right₀ hs hroom)
    rw [pow_mul, Real.sq_sqrt (by positivity)]
  obtain ⟨hA,hD⟩ := coefficient_norms U E β
    (m:=m) (fun M hM => ⟨(he M hM).1, (he M hM).2.2⟩) hw hb
  apply (sieve_box_upper hh U ha hd E β he hg hp hmain).trans
  apply mul_le_mul_of_nonneg_right _ (volume_nonneg _)
  apply add_le_add le_rfl
  have hmq := pow_pos (qK_cast_pos (K:=K)) m
  have haq := pow_pos (qK_cast_pos (K:=K)) a
  have h1 := div_le_div_of_nonneg_left (show 0 ≤ ((m:ℝ)+1+h.natDegree)^r by positivity)
    (pow_pos (qK_cast_pos (K:=K)) (m+a)) hs'
  have h2 := mul_le_mul h1 hA (by positivity) (by positivity)
  have h3 := mul_le_mul_of_nonneg_left hD
    (by positivity : 0 ≤ (r:ℝ) * ((m:ℝ) / (qK K:ℝ)^a))
  apply (add_le_add h2 h3).trans
  apply le_of_eq
  rw [pow_add]
  field_simp

omit [CharP K 2] in
theorem volume_eq {r : ℕ} (d : Fin r → ℕ) :
    volume K d = (qK K:ℝ)^(∑ i, d i) / ∏ i, (d i:ℝ) := by
  rw [volume, prod_div_distrib, prod_pow_eq_pow_sum]

/-- The stipulated 0.022n moduli always have the room required by
common_power. The factor 2 here multiplies the *rounded-up* endpoint. -/
theorem degree_room {x : ℝ} (hx : 20000 < x) {n : ℕ} (hn : 1 ≤ (n:ℝ)/x)
    {m u : ℕ} (hm : 1000*m ≤ 22*n) (hu : 5*u ≤ 2*n) :
    2 * (m + ⌈(n:ℝ)/x⌉₊) ≤ n - u := by
  have hx' : 0 < x := by linarith
  have ha := Nat.ceil_lt_add_one (show 0 ≤ (n:ℝ)/x by positivity)
  have h : 1000 * (⌈(n:ℝ)/x⌉₊:ℝ) ≤ n := by
    have he : 20000 * ((n:ℝ)/x) ≤ n := by
      rw [← mul_div_assoc, div_le_iff₀ hx']
      nlinarith only [mul_le_mul_of_nonneg_right hx.le (Nat.cast_nonneg (α:=ℝ) n)]
    linarith
  have h' : 1000 * ⌈(n:ℝ)/x⌉₊ ≤ n := by exact_mod_cast h
  omega

/-- A short signed majorant yields the exact box input in CaseOneTuples.
The polynomial coefficient budget is displayed explicitly, not absorbed
by a nonuniform constant. This is a conditional interface, not a
construction of the opposite-side majorant. -/
theorem majorant_to_boxes {x : ℝ} (hx : 20000 < x) {n : ℕ} (hn : 1 ≤ (n:ℝ)/x)
    {h : K[X]} (hh : h ≠ 0) {G : K[X] → ℝ} {B : ℝ}
    (cert : ∀ U : K[X], U.Monic → IsCoprime h U → 5 * U.natDegree ≤ 2*n →
      (∀ P ∈ irredSuppK U, (P.natDegree:ℝ) < (n:ℝ)/x) →
      ∀ r : ℕ, 2 ≤ r → r ≤ ⌊x⌋₊ → ∀ d : Fin r → ℕ,
      (∀ i, (n:ℝ)/x ≤ d i) → (∑ i, d i) = n - U.natDegree →
      ∃ (m : ℕ) (E : Finset K[X]) (β : K[X] → ℝ) (W H : ℝ),
        1000*m ≤ 22*n ∧ (∀ M ∈ E, M.Monic ∧ IsCoprime h M ∧ M.natDegree ≤ m) ∧
        0 ≤ W ∧ (∀ M ∈ E, |β M| ≤ W) ∧
        (∀ P ∈ primeBox h d, G (U * (∏ i, P i) + h) ≤ expansion E β (U * (∏ i, P i) + h)) ∧
        0 ≤ H ∧ (∑ M ∈ E, β M * density U M) ≤ H ∧
        (H + (m+1:ℝ) * W * (((m:ℝ)+1+h.natDegree)^r + r * (m:ℝ) * Real.exp 3) /
            (qK K:ℝ)^⌈(n:ℝ)/x⌉₊) * (qK K:ℝ)^(n-U.natDegree) ≤ B * ThreeSmallest.sieve U) :
    BoxEstimate x n h G B := by
  intro U hm hc hu hs r hr hr' d hd hsum
  obtain ⟨m,E,β,W,H,hdeg,he,hw,hb,hg,hp,hmain,hsum'⟩ := cert U hm hc hu hs r hr hr' d hd hsum
  have ha : 0 < ⌈(n:ℝ)/x⌉₊ := Nat.ceil_pos.mpr (by linarith)
  have hd' (i) := Nat.ceil_le.mpr (hd i)
  have hroom : 2*(m+⌈(n:ℝ)/x⌉₊) ≤ ∑ i, d i := hsum.symm ▸ degree_room hx hn hdeg hu
  apply (common_power hh U ha hd' hroom E β he hw hb hg hp hmain).trans
  rw [volume_eq, hsum, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hsum' (by positivity)

end
end SuperPolyChar2.Part63.S86.CaseOne
