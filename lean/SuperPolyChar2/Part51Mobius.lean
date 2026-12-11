import SuperPolyChar2.Part51Obstruction
import SuperPolyChar2.Part51VdC
import SuperPolyChar2.Part51APFibres
import SuperPolyChar2.Part51Weyl
import SuperPolyChar2.Part51InfinityDegree

/-!
# Frontier 10A: actual fixed-derivative Mobius fibres
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace SuperPolyChar2.Part51Mobius

open Polynomial Finset
open scoped Classical
open Part51 Part51VdC Part51Obstruction
open Char2Chowla.Part27a1 Char2Chowla.Part27a3A

section Field

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- Multiplying by a squarefree core makes the odd split vanish precisely
on that core times a square. -/
theorem split1_core_mul_eq_zero_iff {Q F : K[X]} (hm : Q.Monic) (hs : Squarefree Q) :
    split1K (Q * F) = 0 ↔ ∃ U : K[X], F = Q * U ^ 2 := by
  constructor
  · intro h
    by_cases hz : F = 0
    · exact ⟨0, by simp [hz]⟩
    obtain ⟨R, hWm, hWs, hRn, hF⟩ := sqfreeCore_spec hz
    let V := split0K (Q * F)
    have hV : Q * F = V ^ 2 := by
      simpa [h, V] using frobenius_split_exists_K (Q * F)
    have hVn : V ≠ 0 := by
      intro h0
      exact mul_ne_zero hm.ne_zero hz (by simp [hV, h0])
    have heq : sqfreeCore F hz * (Q * R) ^ 2 = Q * V ^ 2 := by
      rw [← hV]
      calc
        _ = Q * (Q * (sqfreeCore F hz * R ^ 2)) := by ring
        _ = _ := congrArg (fun x => Q * (Q * x)) hF.symm
    have hcore := monic_core_unique hm hWm hs hWs hVn (mul_ne_zero hm.ne_zero hRn) heq.symm
    exact ⟨R, hcore ▸ hF⟩
  · rintro ⟨U, rfl⟩
    rw [show Q * (Q * U ^ 2) = (Q * U) ^ 2 by ring]
    exact split1_sq _

/-- Equality of the actual odd coordinates is an exact polynomial orbit. -/
theorem actual_odd_fiber_iff {d : ℕ} {S Q B F G : K[X]} (c : Fin d → K[X])
    (hS : S ≠ 0) (hm : Q.Monic) (hs : Squarefree Q) :
    split1K (linearized 1 (S ^ 2 * Q) B c G) =
      split1K (linearized 1 (S ^ 2 * Q) B c F) ↔
    ∃ U : K[X], G = F + Q * U ^ 2 := by
  simp only [odd_linearized]
  have he : S * split1K (Q * G) + split1K B = S * split1K (Q * F) + split1K B ↔
      split1K (Q * (G - F)) = 0 := by
    have hsplit : split1K (Q * (G - F)) = split1K (Q * G) - split1K (Q * F) := by
      rw [mul_sub]
      simp only [sub_eq_add_neg, CharTwo.neg_eq, split1K_add]
    rw [hsplit, sub_eq_zero]
    constructor
    · intro h
      exact mul_left_cancel₀ hS (add_right_cancel h)
    · intro h
      rw [h]
  simp only [odd_progression]
  rw [he, split1_core_mul_eq_zero_iff hm hs]
  constructor
  · rintro ⟨U, h⟩
    exact ⟨U, (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)⟩
  · rintro ⟨U, rfl⟩
    exact ⟨U, add_sub_cancel_left _ _⟩


omit [Fintype K] [CharP K 2] in
private theorem mul_sq_degree_lt_iff {Q U : K[X]} (hQ : Q ≠ 0) (n : ℕ) :
    (Q * U ^ 2).degree < n ↔ U ∈ degreeLT K ((n + 1 - Q.natDegree) / 2) := by
  by_cases hU : U = 0
  · simp [hU]
  have hQU : Q * U ^ 2 ≠ 0 := mul_ne_zero hQ (pow_ne_zero 2 hU)
  rw [← natDegree_lt_iff_degree_lt hQU, mem_degreeLT, ← natDegree_lt_iff_degree_lt hU,
      natDegree_mul hQ (pow_ne_zero 2 hU), Polynomial.natDegree_pow]
  omega

/-- On a derivative fibre of monic inputs, all admissible shifts occur with
equal weight in exactly one degree box. This includes the singleton case
where the degree window has size zero. -/
noncomputable def monic_odd_fiber_equiv_degreeLT {d n : ℕ} {S Q B : K[X]}
    (c : Fin d → K[X]) (F : MonicDegK K n) (hS : S ≠ 0) (hQ : Q.Monic)
    (hs : Squarefree Q) :
    degreeLT K ((n + 1 - Q.natDegree) / 2) ≃
      {G : MonicDegK K n //
        split1K (linearized 1 (S ^ 2 * Q) B c G.1) =
          split1K (linearized 1 (S ^ 2 * Q) B c F.1)} := by
  let lift (U : degreeLT K ((n + 1 - Q.natDegree) / 2)) :
      {G : MonicDegK K n //
        split1K (linearized 1 (S ^ 2 * Q) B c G.1) =
          split1K (linearized 1 (S ^ 2 * Q) B c F.1)} := by
    have hdeg := (mul_sq_degree_lt_iff hQ.ne_zero n).mpr U.2
    have hFn : F.1.degree = n := (degree_eq_natDegree (Monic.ne_zero F.2.1)).trans (by rw [F.2.2])
    rw [← hFn] at hdeg
    refine ⟨⟨F.1 + Q * U.1 ^ 2, ?_, ?_⟩,
      (actual_odd_fiber_iff c hS hQ hs).mpr ⟨U.1, rfl⟩⟩
    · rw [Monic, leadingCoeff_add_of_degree_lt' hdeg]
      exact F.2.1
    · exact natDegree_eq_of_degree_eq_some (by rw [degree_add_eq_left_of_degree_lt hdeg, hFn])
  refine Equiv.ofBijective lift ⟨?_, ?_⟩
  · intro U V h
    apply Subtype.ext
    have hsqu : U.1 ^ 2 = V.1 ^ 2 :=
      mul_left_cancel₀ hQ.ne_zero (add_left_cancel (congrArg (fun G => G.1.1) h))
    have hsub : U.1 - V.1 = 0 := by
      apply eq_zero_of_pow_eq_zero (n := 2)
      rw [sub_eq_add_neg, CharTwo.neg_eq, CharTwo.add_sq, hsqu, CharTwo.add_self_eq_zero]
    exact sub_eq_zero.mp hsub
  · intro G
    obtain ⟨U, hU⟩ := (actual_odd_fiber_iff c hS hQ hs).mp G.2
    have hFn : F.1.degree = n := (degree_eq_natDegree (Monic.ne_zero F.2.1)).trans (by rw [F.2.2])
    have hGn : G.1.1.degree = n := (degree_eq_natDegree (Monic.ne_zero G.1.2.1)).trans (by rw [G.1.2.2])
    have hd := degree_sub_lt_left (hGn.trans hFn.symm) (Monic.ne_zero G.1.2.1)
      (G.1.2.1.trans F.2.1.symm)
    rw [hGn, hU, add_sub_cancel_left] at hd
    exact ⟨⟨U, (mul_sq_degree_lt_iff hQ.ne_zero n).mp hd⟩,
      Subtype.ext (Subtype.ext hU.symm)⟩


omit [Fintype K] [CharP K 2] in
private theorem monic_mul_box {R U : K[X]} (hR : R.Monic) {t : ℕ}
    (hU : U ∈ degreeLT K t) : R * U ∈ degreeLT K (R.natDegree + t) := by
  by_cases hz : U = 0
  · simp [hz]
  have hu := (natDegree_lt_iff_degree_lt hz).mpr (mem_degreeLT.mp hU)
  apply mem_degreeLT.mpr
  rw [← natDegree_lt_iff_degree_lt (mul_ne_zero hR.ne_zero hz), natDegree_mul hR.ne_zero hz]
  exact Nat.add_lt_add_left hu _

/-- Monic Euclidean division gives uniform residue and quotient coordinates
in each interval of exactly the displayed size. -/
noncomputable def boxDivEquiv {R : K[X]} (hR : R.Monic) (t : ℕ) :
    degreeLT K (R.natDegree + t) ≃
      degreeLT K R.natDegree × degreeLT K t := by
  let f (U : degreeLT K (R.natDegree + t)) :
      degreeLT K R.natDegree × degreeLT K t :=
    (⟨U.1 %ₘ R, mem_degreeLT.mpr ((degree_modByMonic_lt _ hR).trans_eq
      (degree_eq_natDegree hR.ne_zero))⟩, ⟨U.1 /ₘ R, by
      by_cases h0 : U.1 /ₘ R = 0
      · simp [h0]
      have hn : U.1 ≠ 0 := by intro h; simp [h] at h0
      have hd := (natDegree_lt_iff_degree_lt hn).mpr (mem_degreeLT.mp U.2)
      rw [mem_degreeLT, ← natDegree_lt_iff_degree_lt h0, natDegree_divByMonic _ hR]
      have hRt : R.natDegree ≤ U.1.natDegree := by
        by_contra! hc
        apply h0
        apply (divByMonic_eq_zero_iff hR).2
        rw [degree_eq_natDegree hn, degree_eq_natDegree hR.ne_zero]
        exact WithBot.coe_lt_coe.mpr hc
      omega⟩)
  let g (UV : degreeLT K R.natDegree × degreeLT K t) : degreeLT K (R.natDegree + t) :=
    ⟨UV.1.1 + R * UV.2.1, (degreeLT K _).add_mem
      (mem_degreeLT.mpr ((mem_degreeLT.mp UV.1.2).trans_le
        (WithBot.coe_le_coe.mpr (Nat.le_add_right _ _)))) (monic_mul_box hR UV.2.2)⟩
  refine { toFun := f, invFun := g, left_inv := ?_, right_inv := ?_ }
  · intro U
    exact Subtype.ext (modByMonic_add_div U.1 R)
  · intro UV
    have hdeg : UV.1.1.degree < R.degree := by
      rw [degree_eq_natDegree hR.ne_zero]
      exact mem_degreeLT.mp UV.1.2
    have hmod : (R * UV.2.1) %ₘ R = 0 :=
      (modByMonic_eq_zero_iff_dvd hR).2 (dvd_mul_right _ _)
    apply Prod.ext <;> apply Subtype.ext
    · change (UV.1.1 + R * UV.2.1) %ₘ R = UV.1.1
      rw [add_modByMonic, (modByMonic_eq_self_iff hR).2 hdeg, hmod, add_zero]
    · change (UV.1.1 + R * UV.2.1) /ₘ R = UV.2.1
      rw [add_divByMonic, (divByMonic_eq_zero_iff hR).2 hdeg, zero_add,
        mul_divByMonic_cancel_left _ hR]

/-- Explicit simultaneous anchor: divide by the frozen modulus, then
split the quotient into its low and high coefficient blocks. The only live
coordinate changes the input shift by a multiple of the frozen modulus. -/
noncomputable def boxFreezeEquiv {R : K[X]} (hR : R.Monic) (lo hi : ℕ) :
    degreeLT K (R.natDegree + ((X ^ lo : K[X]).natDegree + hi)) ≃
      degreeLT K R.natDegree × (degreeLT K (X ^ lo : K[X]).natDegree × degreeLT K hi) :=
  (boxDivEquiv hR ((X ^ lo : K[X]).natDegree + hi)).trans
    (Equiv.prodCongr (Equiv.refl _) (boxDivEquiv (monic_X_pow lo) hi))


omit [Fintype K] [CharP K 2] in
@[simp] theorem boxDivEquiv_symm_val {R : K[X]} (hR : R.Monic) (t : ℕ)
    (xy : degreeLT K R.natDegree × degreeLT K t) :
    ((boxDivEquiv hR t).symm xy).1 = xy.1.1 + R * xy.2.1 := rfl

omit [Fintype K] [CharP K 2] in
@[simp] theorem boxFreezeEquiv_symm_val {R : K[X]} (hR : R.Monic) (lo hi : ℕ)
    (xy : degreeLT K R.natDegree × (degreeLT K (X ^ lo : K[X]).natDegree × degreeLT K hi)) :
    ((boxFreezeEquiv hR lo hi).symm xy).1 =
      xy.1.1 + R * (xy.2.1.1 + X^lo * xy.2.2.1) := rfl

noncomputable local instance boxFintype (n : ℕ) : Fintype (degreeLT K n) :=
  fintypeDegreeLTK K n

noncomputable local instance monicFintype (n : ℕ) : Fintype (MonicDegK K n) :=
  fintypeMonicDegK K n

/-- Exact finite Möbius sum on an actual odd-coordinate fibre. The sum on
the right runs over every input shift once, not just a selected orbit. -/
theorem sum_fixed_odd_mobius {d n : ℕ} {S Q B : K[X]}
    (c : Fin d → K[X]) (F : MonicDegK K n) (hS : S ≠ 0) (hQ : Q.Monic)
    (hs : Squarefree Q) :
    (∑ G : {G : MonicDegK K n //
        split1K (linearized 1 (S ^ 2 * Q) B c G.1) =
          split1K (linearized 1 (S ^ 2 * Q) B c F.1)},
        muK (linearized 1 (S^2*Q) B c G.1.1)) =
      ∑ U : degreeLT K ((n + 1 - Q.natDegree) / 2),
        muK (linearized 1 (S^2*Q) B c (F.1 + Q * U.1^2)) := by
  exact (Fintype.sum_equiv (monic_odd_fiber_equiv_degreeLT c F hS hQ hs) _ _
    (fun _ => rfl)).symm

omit [CharP K 2] in
/-- Freeze the residue and the high quotient block by exact uniform
counting. An estimate on each live low block gives the same estimate on the
whole fibre, with no loss in modulus density. -/
theorem boxFreeze_average_le {R : K[X]} (hR : R.Monic) (lo hi : ℕ)
    (f : K[X] → ℝ) (δ : ℝ)
    (h : ∀ (r : degreeLT K R.natDegree) (b : degreeLT K hi),
      |∑ w : degreeLT K (X ^ lo : K[X]).natDegree,
        f (r.1 + R * (w.1 + X^lo*b.1))| ≤
        (Fintype.card (degreeLT K (X ^ lo : K[X]).natDegree) : ℝ) * δ) :
    |∑ a : degreeLT K (R.natDegree + ((X ^ lo : K[X]).natDegree + hi)), f a.1| ≤
      (Fintype.card (degreeLT K (R.natDegree + ((X ^ lo : K[X]).natDegree + hi))) : ℝ) * δ := by
  let e := (boxFreezeEquiv hR lo hi).symm
  rw [← Fintype.sum_equiv e (fun xy => f (xy.1.1 + R*(xy.2.1.1 + X^lo*xy.2.2.1)))
    (fun a => f a.1) (fun xy => by rw [show (e xy).1 = _ from boxFreezeEquiv_symm_val hR lo hi xy]),
    ← Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul]
  simp only [Fintype.sum_prod_type]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _r : degreeLT K R.natDegree, ∑ _b : degreeLT K hi,
        (Fintype.card (degreeLT K (X^lo : K[X]).natDegree) : ℝ)*δ := by
      apply sum_le_sum
      intro r _
      rw [Finset.sum_comm]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => h r b)
    _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul]; ring


open Part50SwanBridge Part50FiniteBridge
open Char2Chowla.Part27a2A

/-- The local signed factor defined on the whole row, even where a
different prime has a pole. At its own pole the factor is zero. -/
noncomputable def maskedPrimePower (D P E : K[X]) : ℝ :=
  let r := crtFactor2K D P
  primePoleMask P E *
    (Char2Chowla.Part1.signZ2 (finitePrimePowerCRTBit D E (bezoutCofK E (r^2)) P) : ℝ)

omit [Fintype K] [CharP K 2] in
private theorem not_dvd_congr {P E E' : K[X]} (h : P ∣ E'-E) : ¬P ∣ E ↔ ¬P ∣ E' := by
  have hp := primePoleMask_congr h
  unfold primePoleMask at hp
  by_cases hE : P ∣ E <;> by_cases hE' : P ∣ E' <;> simp_all

omit [Fintype K] [CharP K 2] in
private theorem local_data {D P : K[X]} (hP : P ∈ irredSuppK D) :
    let r := crtFactor2K D P
    r.Monic ∧ 1 ≤ (r^2).natDegree ∧ P ∣ r^2 := by
  have hI := irreducible_of_mem_irredSuppK hP
  have hM := monic_of_mem_irredSuppK hP
  have he := multK_pos_of_mem_irredSuppK hP
  change (P ^ multK D P).Monic ∧ 1 ≤ ((P ^ multK D P)^2).natDegree ∧
    P ∣ (P ^ multK D P)^2
  refine ⟨hM.pow _, ?_, ?_⟩
  · rw [Polynomial.natDegree_pow, Polynomial.natDegree_pow]
    have hp := hI.natDegree_pos
    have hh := Nat.mul_pos (show 0 < 2 by decide) (Nat.mul_pos he hp)
    omega
  · exact (dvd_pow_self _ he.ne').trans (dvd_pow_self _ (by decide))

omit [Fintype K] [CharP K 2] in
private theorem local_power_inverse {D P E : K[X]} (hP : P ∈ irredSuppK D)
    (he : ¬ P ∣ E) :
    let r := crtFactor2K D P
    r^2 ∣ E * bezoutCofK E (r^2) - 1 := by
  exact bezoutCofK_spec ((((irreducible_of_mem_irredSuppK hP).coprime_iff_not_dvd.mpr he).symm.pow_right).pow_right)

omit [Fintype K] in
/-- Every repeated-prime signed factor really is frozen by its full squared
modulus, including the pole case. There is no global inverse assumption. -/
theorem maskedPrimePower_congr {D P E E' : K[X]} (hP : P ∈ irredSuppK D)
    (hd : (crtFactor2K D P)^2 ∣ E'-E) :
    maskedPrimePower D P E' = maskedPrimePower D P E := by
  obtain ⟨hm, hdeg, hp⟩ := local_data hP
  have hc := not_dvd_congr (hp.trans hd)
  unfold maskedPrimePower
  by_cases hE : P ∣ E
  · have hE' : P ∣ E' := not_not.mp (hc.not.mp (not_not.mpr hE))
    simp [primePoleMask, hE, hE']
  · have hE' := hc.mp hE
    simp only [primePoleMask, ite_eq_right hE, ite_eq_right hE', one_mul]
    dsimp only [finitePrimePowerCRTBit]
    rw [finite_residue_congr hm hdeg hd (local_power_inverse hP hE')
      (local_power_inverse hP hE)]


omit [Fintype K] [CharP K 2] in
private theorem crtFactor2_dvd_conductor {D P : K[X]} (hD : D.Monic)
    (hP : P ∈ irredSuppK D) : crtFactor2K D P ∣ D := by
  have h : crtFactor2K D P ∣ ∏ x ∈ irredSuppK D, crtFactor2K D x :=
    dvd_prod_of_mem (fun x => crtFactor2K D x) hP
  exact (congrArg (fun x => crtFactor2K D P ∣ x) (monic_eq_prod_irredSuppK hD)).mpr h

omit [Fintype K] [CharP K 2] in
private theorem monic_conductor_coprime {D E : K[X]} (hD : D.Monic)
    (hall : ∀ P ∈ irredSuppK D, ¬ P ∣ E) : IsCoprime E D := by
  apply (isCoprime_of_irreducible_dvd (x := D) (y := E)
    (fun hh => hD.ne_zero hh.1) ?_).symm
  intro p hpi hpd hpe
  have hpm : (normalize p).Monic :=
    (Polynomial.normalize_eq_self_iff_monic (by simpa using hpi.ne_zero)).mp (normalize_idem p)
  have hpn : Irreducible (normalize p) := irreducible_normalize_iff.mpr hpi
  have nd : normalize p ∣ D := (normalize_dvd_iff).mpr hpd
  have ne : normalize p ∣ E := (normalize_dvd_iff).mpr hpe
  exact hall _ ((mem_irredSuppK_iff hD.ne_zero).mpr ⟨hpm,hpn,nd⟩) ne

omit [Fintype K] in
private theorem maskedPrimePower_eq_global {D E a P : K[X]} (hD : D.Monic)
    (hP : P ∈ irredSuppK D) (ha : D^2 ∣ E*a-1) (hn : ¬P ∣ E) :
    maskedPrimePower D P E =
      (Char2Chowla.Part1.signZ2 (finitePrimePowerCRTBit D E a P) : ℝ) := by
  obtain ⟨hm,hdeg,_⟩ := local_data hP
  have hloc := (pow_dvd_pow_of_dvd (crtFactor2_dvd_conductor hD hP) 2).trans ha
  simp only [maskedPrimePower, primePoleMask, ite_eq_right hn, one_mul, finitePrimePowerCRTBit]
  rw [finite_residue_congr hm hdeg (by rw [sub_self]; exact dvd_zero _)
    (local_power_inverse hP hn) hloc]

/-- Actual Möbius with every arithmetic factor localized separately. In
particular, freezing a repeated factor is valid even if the varying pivot
is at a pole. The scalar normalization affects only the finite row. -/
theorem mobius_eq_localized_prime_powers (E D : K[X]) (hD : D ≠ 0) :
    (muK (E^2 + X*D^2) : ℝ) =
      (Char2Chowla.Part1.signZ2 (((E^2+X*D^2).natDegree : ZMod 2) +
        explicitInfinityTrace E D) : ℝ) *
        ∏ P ∈ irredSuppK (oddModulus D),
          maskedPrimePower (oddModulus D) P (C D.leadingCoeff⁻¹ * E) := by
  rw [mobius_eq_masked_phase_product E D hD]
  let M := oddModulus D
  let V := C D.leadingCoeff⁻¹ * E
  have hM := oddModulus_monic hD
  have hv : IsUnit (C D.leadingCoeff⁻¹ : K[X]) :=
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hD)))
  have hd (P : K[X]) : P ∣ V ↔ P ∣ E := by
    refine ⟨fun h => (IsUnit.dvd_mul_left hv).mp h, fun h => dvd_mul_of_dvd_right h _⟩
  by_cases hall : ∀ P ∈ irredSuppK M, ¬ P ∣ V
  · have hi : M^2 ∣ V * oddInverse E D - 1 :=
      bezoutCofK_spec ((monic_conductor_coprime hM hall).pow_right)
    apply congrArg (_ * ·)
    apply prod_congr rfl
    intro P hP
    rw [maskedPrimePower_eq_global hM hP hi (hall P hP)]
    simp [V,primePoleMask, (hd P).not.mp (hall P hP)]
  · push Not at hall
    obtain ⟨P,hP,he⟩ := hall
    have he' : P ∣ C D.leadingCoeff⁻¹ * E := he
    rw [prod_eq_zero hP (by simp [primePoleMask, (hd P).mp he]),
      prod_eq_zero hP (by simp [maskedPrimePower,primePoleMask,he'])]


open Part41a Part39a
open Char2Chowla.Part27b1A

private theorem delta_finset_prod {V ι : Type*} [Add V]
    (s : Finset ι) (ds : List V) (f : ι → V → ℝ) (x : V) :
    deltaListR ds (fun y => ∏ i ∈ s, f i y) x = ∏ i ∈ s, deltaListR ds (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    induction ds generalizing x with
    | nil => rfl
    | cons a ds ih =>
      rw [deltaListR, show deltaOneR a (fun _ => 1) = (fun _ => 1) by funext y; simp [deltaOneR]]
      exact ih x
  | insert a s ha ih =>
    simp only [prod_insert ha,delta_product,ih]

/-- Normalize the driver using actual new polynomial coefficients rather
than imposing a phase invariance assumption. -/
theorem evenDriver_scale {V : Type*} [AddCommGroup V] (L : V →+ K[X])
    (S Q B F U R : K[X]) {d : ℕ} (c : Fin d → K[X]) (u : K) (x : V) :
    C u * evenDriver L S Q B F U R c x =
      evenDriver L (C u*S) Q ((C u)^2*B) F U R (fun j => C u * c j) x := by
  unfold evenDriver
  rw [← show split0K ((C u)^2 *
    linearized 1 (S^2*Q) B c (F+Q*(U+R*L x)^2)) =
    C u * split0K (linearized 1 (S^2*Q) B c (F+Q*(U+R*L x)^2)) by
    rw [← C_pow,split0K_C_mul,sqrtK_sq]]
  congr 1
  let G := F+Q*(U+R*L x)^2
  have hsum : (C u)^2 * (∑ j, (c j * frobIter (j : ℕ) G)^2) =
      ∑ j, (C u*c j * frobIter (j : ℕ) G)^2 := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  change (C u)^2 * linearized 1 (S^2*Q) B c G = _
  simp only [linearized, one_mul, mul_add]
  rw [hsum]
  ring

omit [Fintype K] in
theorem maskedPrimePower_simple {D P E : K[X]} (_hP : P ∈ irredSuppK D)
    (hs : multK D P = 1) :
    maskedPrimePower D P E = primePoleMask P E *
      (Char2Chowla.Part1.signZ2 (simpleLocalPhase P
        (∏ Q ∈ (irredSuppK D).erase P, crtFactor2K D Q) E) : ℝ) := by
  by_cases hp : P ∣ E
  · simp [maskedPrimePower,primePoleMask,hp]
  · simp [maskedPrimePower, finitePrimePowerCRTBit, simpleLocalPhase, hp,
      show crtFactor2K D P = P by rw [crtFactor2K, hs, pow_one]]

/-- A bin built from the actual simple-prime masks and arithmetic signs on
the driver. Its three-cube identity follows from the residue formula, rather
than being a postulated property of a selected partition. -/
noncomputable def arithmeticBin {V : Type*} [AddCommGroup V]
    (L : V →+ K[X]) (H : AddSubgroup V) (s : Finset K[X])
    (S Q B F U R D : K[X]) {d : ℕ} (c : Fin d → K[X])
    (hP : ∀ P ∈ s, P ∈ irredSuppK D) (hW : ∀ P ∈ s, ∀ z : H, P ∣ L z.val) :
    Bin V where
  subgroup := H
  mask x := ∏ P ∈ s, primePoleMask P (evenDriver L S Q B F U R c x)
  phase x := ∏ P ∈ s, (Char2Chowla.Part1.signZ2
    (simpleLocalPhase P (∏ Q ∈ (irredSuppK D).erase P, crtFactor2K D Q)
      (evenDriver L S Q B F U R c x)) : ℝ)
  mask_abs := by
    intro x
    rw [Finset.abs_prod]
    calc
      _ ≤ ∏ _p ∈ s, (1:ℝ) := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
        (fun _ _ => primePoleMask_abs_le _ _)
      _ = 1 := by simp
  mask_inv := by
    intro x h
    apply prod_congr rfl
    intro P hp
    simp only [evenDriver,map_add,mul_add,← add_assoc]
    exact actual_prime_mask_invariant S Q B F (U+R*L x) R P (L h.val) c (hW P hp h)
  phase_cube := by
    intro a b e
    funext x
    rw [delta_finset_prod]
    apply Finset.prod_eq_one
    intro P hp
    exact congrFun (actual_simple_phase_bin_cube L H S Q B F U R P _ c
      (monic_of_mem_irredSuppK (hP P hp)) (irreducible_of_mem_irredSuppK (hP P hp))
      (hW P hp) a b e) x


/-- A shift by the frozen modulus fixes the whole even coordinate modulo
that modulus. This applies simultaneously to all chosen prime powers. -/
theorem evenDriver_dvd_frozen_increment {V : Type*} [AddCommGroup V]
    (L : V →+ K[X]) (S Q B F U R : K[X]) {d : ℕ}
    (c : Fin d → K[X]) (x : V) :
    R ∣ evenDriver L S Q B F U R c x - evenDriver L S Q B F U R c 0 := by
  have h := evenDriver_shift_formula L S Q B F U R c 0 x
  rw [zero_add] at h
  rw [h, add_assoc, add_sub_cancel_left]
  apply dvd_add
  · apply dvd_sum
    intro j _
    apply dvd_mul_of_dvd_right
    have hm := modulus_dvd_frobIter (j : ℕ) R (Q*R*(L x)^2)
    convert hm using 2
    ring
  · exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

/-- The finite factor at every site frozen by the chosen modulus is
constant, including when some site in the row has an actual pole. -/
theorem frozen_maskedPrimePower_evenDriver {V : Type*} [AddCommGroup V]
    (L : V →+ K[X]) (S Q B F U R D P : K[X]) {d : ℕ}
    (c : Fin d → K[X]) (x : V) (hp : P ∈ irredSuppK D)
    (hR : (crtFactor2K D P)^2 ∣ R) :
    maskedPrimePower D P (evenDriver L S Q B F U R c x) =
      maskedPrimePower D P (evenDriver L S Q B F U R c 0) :=
  maskedPrimePower_congr hp (hR.trans (evenDriver_dvd_frozen_increment L S Q B F U R c x))

private theorem arithmeticBin_value {V : Type*} [AddCommGroup V]
    (L : V →+ K[X]) (H : AddSubgroup V) (s : Finset K[X])
    (S Q B F U R D : K[X]) {d : ℕ} (c : Fin d → K[X])
    (hP : ∀ P ∈ s, P ∈ irredSuppK D) (hW : ∀ P ∈ s, ∀ z : H, P ∣ L z.val)
    (hs : ∀ P ∈ s, multK D P = 1) (x : V) :
    let b := arithmeticBin L H s S Q B F U R D c hP hW
    b.mask x * b.phase x =
      ∏ P ∈ s, maskedPrimePower D P (evenDriver L S Q B F U R c x) := by
  dsimp only [arithmeticBin]
  rw [← prod_mul_distrib]
  exact prod_congr rfl (fun p hp => (maskedPrimePower_simple (hP p hp) (hs p hp)).symm)

/-- Purely algebraic no-sign-loss case: degree parity disappears when
the even coordinate has strictly larger degree than the odd coordinate. -/
theorem mobius_evenDegree_infinity_and_local (E D : K[X]) (hD : D ≠ 0)
    (hED : D.natDegree < E.natDegree) :
    (muK (E^2 + X*D^2) : ℝ) =
      (Char2Chowla.Part1.signZ2 (infinityTrace E D) : ℝ) *
        ∏ P ∈ irredSuppK (oddModulus D),
          maskedPrimePower (oddModulus D) P (C D.leadingCoeff⁻¹ * E) := by
  rw [mobius_eq_localized_prime_powers E D hD, ← infinityTrace_eq_explicitInfinityTrace hD]
  have hodd : (X * D^2).natDegree = 2*D.natDegree+1 := by
    rw [natDegree_mul X_ne_zero (pow_ne_zero _ hD), natDegree_X, Polynomial.natDegree_pow]
    omega
  rw [natDegree_add_eq_left_of_natDegree_lt (by rw [hodd, Polynomial.natDegree_pow]; omega),
    Polynomial.natDegree_pow]
  have hz : (2 : ZMod 2) = 0 := by decide
  simp [hz]

/-- Pointwise factorization of the real Möbius observable into two
arithmetic bins, the actual infinity sign and the remaining actual pivot.
The frozen factor is independent of the row variable. -/
theorem actual_twoBin_factorization {V : Type*} [AddCommGroup V]
    (L : V →+ K[X]) (H₁ H₂ : AddSubgroup V) (s₁ s₂ s₀ : Finset K[X])
    (S Q B F U R D P : K[X]) {d : ℕ} (c : Fin d → K[X])
    (hD : D ≠ 0)
    (h₁ : ∀ p ∈ s₁, p ∈ irredSuppK (oddModulus D))
    (h₂ : ∀ p ∈ s₂, p ∈ irredSuppK (oddModulus D))
    (h₀ : ∀ p ∈ s₀, p ∈ irredSuppK (oddModulus D))
    (hS₁ : ∀ p ∈ s₁, multK (oddModulus D) p = 1)
    (hS₂ : ∀ p ∈ s₂, multK (oddModulus D) p = 1)
    (hW₁ : ∀ p ∈ s₁, ∀ z : H₁, p ∣ L z.val)
    (hW₂ : ∀ p ∈ s₂, ∀ z : H₂, p ∣ L z.val)
    (hR : ∀ p ∈ s₀, (crtFactor2K (oddModulus D) p)^2 ∣ R)
    (hd₁₂ : Disjoint s₁ s₂) (hd₁₂₀ : Disjoint (s₁ ∪ s₂) s₀)
    (hp : P ∉ (s₁ ∪ s₂) ∪ s₀)
    (hcover : irredSuppK (oddModulus D) = insert P ((s₁ ∪ s₂) ∪ s₀))
    (hdeg : ∀ x, D.natDegree < (evenDriver L S Q B F U R c x).natDegree) :
    let M := oddModulus D
    let u := C D.leadingCoeff⁻¹
    let E := evenDriver L S Q B F U R c
    let En := evenDriver L (u*S) Q (u^2*B) F U R (fun j => u*c j)
    let b₁ := arithmeticBin L H₁ s₁ (u*S) Q (u^2*B) F U R M (fun j => u*c j) h₁ hW₁
    let b₂ := arithmeticBin L H₂ s₂ (u*S) Q (u^2*B) F U R M (fun j => u*c j) h₂ hW₂
    let A := ∏ p ∈ s₀, maskedPrimePower M p (En 0)
    (fun x => (muK ((E x)^2 + X*D^2) : ℝ)) = withBins [b₁,b₂]
      (fun x => (Char2Chowla.Part1.signZ2 (infinityTrace (E x) D) : ℝ) *
        (A * maskedPrimePower M P (En x))) := by
  intro M u E En b₁ b₂ A
  funext x
  rw [mobius_evenDegree_infinity_and_local (E x) D hD (hdeg x)]
  have he : C D.leadingCoeff⁻¹ * E x = En x := evenDriver_scale L S Q B F U R c _ x
  rw [he]
  change _ * (∏ p ∈ irredSuppK M, maskedPrimePower M p (En x)) = _
  rw [show irredSuppK M = _ from hcover, prod_insert hp, prod_union hd₁₂₀, prod_union hd₁₂]
  have hf : (∏ p ∈ s₀, maskedPrimePower M p (En x)) = A :=
    prod_congr rfl fun p hx => frozen_maskedPrimePower_evenDriver L (u*S) Q (u^2*B)
      F U R M p (fun j => u*c j) x (h₀ p hx) (hR p hx)
  rw [hf]
  have hb₁ := arithmeticBin_value L H₁ s₁ (u*S) Q (u^2*B) F U R M
    (fun j => u*c j) h₁ hW₁ hS₁ x
  have hb₂ := arithmeticBin_value L H₂ s₂ (u*S) Q (u^2*B) F U R M
    (fun j => u*c j) h₂ hW₂ hS₂ x
  dsimp only at hb₁ hb₂
  change _ = b₁.mask x * (b₁.phase x *
    (b₂.mask x * (b₂.phase x * (_ * (A * maskedPrimePower M P (En x))))))
  rw [show (∏ p ∈ s₁, maskedPrimePower M p (En x)) = b₁.mask x*b₁.phase x from hb₁.symm,
      show (∏ p ∈ s₂, maskedPrimePower M p (En x)) = b₂.mask x*b₂.phase x from hb₂.symm]
  ring


/-- The arithmetic phase observable on an actual anchored input box uses
one fixed derivative coordinate throughout the box. -/
theorem evenDriver_actual_value {V : Type*} [AddCommGroup V]
    (L : V →+ K[X]) (S Q B F U R : K[X]) {d : ℕ} (c : Fin d → K[X])
    (hS : S ≠ 0) (hQ : Q.Monic) (hs : Squarefree Q) (x : V) :
    let D := split1K (linearized 1 (S^2*Q) B c F)
    linearized 1 (S^2*Q) B c (F+Q*(U+R*L x)^2) =
      (evenDriver L S Q B F U R c x)^2 + X*D^2 := by
  intro D
  have h := (actual_odd_fiber_iff (B := B) (F := F) (G := F+Q*(U+R*L x)^2)
    c hS hQ hs).mpr ⟨U+R*L x,rfl⟩
  let G := linearized 1 (S^2*Q) B c (F+Q*(U+R*L x)^2)
  change G = (split0K G)^2 + X*D^2
  exact (frobenius_split_exists_K G).trans (congrArg (fun t => (split0K G)^2 + X*t^2) h)

omit [Fintype K] in
theorem maskedPrimePower_abs_le (D P E : K[X]) : |maskedPrimePower D P E| ≤ 1 := by
  dsimp only [maskedPrimePower]
  rw [abs_mul, ← Int.cast_abs, abs_signZ2_K, Int.cast_one, mul_one]
  exact primePoleMask_abs_le _ _


section FiniteGroup

variable {V : Type*} [AddCommGroup V] [Fintype V]

omit [Fintype V] in
private theorem scalar_delta {A : ℝ} (ds : List V) (g : V → ℝ) :
    deltaListR ds (fun x => A*g x) = fun x => A^(2^ds.length) * deltaListR ds g x := by
  induction ds generalizing A g with
  | nil => simp [deltaListR]
  | cons h ds ih =>
    have he : deltaOneR h (fun x => A*g x) = fun y => (A^2)*deltaOneR h g y := by
      funext y
      simp only [deltaOneR]
      ring
    rw [deltaListR,he,ih]
    simp only [List.length_cons, pow_succ' (a := (2:ℕ)), pow_mul, deltaListR]

private theorem scalar_delta_mean_le (A : ℝ) (hA : |A| ≤ 1) (ds : List V) (g : V → ℝ) :
    |wAvg (deltaListR ds (fun x => A*g x))| ≤ |wAvg (deltaListR ds g)| := by
  rw [scalar_delta]
  unfold wAvg
  rw [← Finset.mul_sum, mul_div_assoc, abs_mul, abs_pow]
  exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hA)

private noncomputable local instance (H : AddSubgroup V) : Fintype H := Fintype.ofFinite H

omit [AddCommGroup V] in
private theorem extra_post_mono (k : ℕ) (ds : List V) {f g : List V → ℝ}
    (h : ∀ xs, f xs ≤ g xs) : fullPostMean k ds f ≤ fullPostMean k ds g := by
  induction k generalizing ds with
  | zero => exact h ds
  | succ k ih => exact mean_mono fun x => ih _

private theorem bin_extra_post_mono (bs : List (Bin V)) (k : ℕ) (ds : List V)
    {f g : List V → ℝ} (h : ∀ xs, f xs ≤ g xs) :
    binPostMean bs ds (fun ys => fullPostMean k ys f) ≤
      binPostMean bs ds (fun ys => fullPostMean k ys g) := by
  induction bs generalizing ds with
  | nil => exact extra_post_mono k ds h
  | cons b bs ih => exact mean_mono fun a => mean_mono fun b => mean_mono fun c => ih _

/-- A scalar from frozen prime powers can be dropped at the end of
differencing without requiring it to be invertible. -/
theorem frozen_scalar_post_le (A : ℝ) (hA : |A| ≤ 1) (bs : List (Bin V))
    (k : ℕ) (p : V → ℝ) :
    (binPostMean bs [] fun ds =>
      fullPostMean k ds fun ts => |wAvg (deltaListR ts (fun x => A*p x))|) ≤
    (binPostMean bs [] fun ds =>
      fullPostMean k ds fun ts => |wAvg (deltaListR ts p)|) :=
  bin_extra_post_mono bs k [] fun ts => scalar_delta_mean_le A hA ts p


private theorem avg_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (f : β → ℝ) : wAvg (fun x => f (e x)) = wAvg f := by
  unfold wAvg
  rw [Fintype.card_congr e, Fintype.sum_equiv e _ _ (fun _ => rfl)]

private theorem avg_prod {α β : Type*} [Fintype α] [Fintype β]
    (f : α × β → ℝ) : wAvg f = wAvg (fun x : α => wAvg (fun y : β => f (x,y))) := by
  unfold wAvg
  rw [Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type]
  simp only [div_eq_mul_inv, mul_inv_rev, Finset.sum_mul, mul_assoc]

private theorem avg_pi_cons {n : ℕ} {A : Fin (n+1) → Type*}
    [∀ i, Fintype (A i)] (g : (∀ i, A i) → ℝ) :
    wAvg g = wAvg (fun a : A 0 => wAvg (fun t : ∀ i : Fin n, A i.succ => g (Fin.cons a t))) := by
  rw [← avg_equiv (Fin.consEquiv A) g, avg_prod]
  rfl

/-- Average over independent subgroup choices, with a separate subgroup
for each actual shift. -/
noncomputable def directionPostMean (hs : List (AddSubgroup V)) (ds : List V)
    (f : List V → ℝ) : ℝ :=
  match hs with
  | [] => f ds
  | H::hs => wAvg (fun a : H => directionPostMean hs (ds++[a.1]) f)

private noncomputable def topDirEquiv : (⊤ : AddSubgroup V) ≃ V where
  toFun := Subtype.val
  invFun := fun x => ⟨x,trivial⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private theorem directionPost_top (k : ℕ) (ds : List V) (f : List V → ℝ) :
    directionPostMean (List.replicate k (⊤ : AddSubgroup V)) ds f =
      fullPostMean k ds f := by
  induction k generalizing ds with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, directionPostMean, fullPostMean, ih]
    exact avg_equiv (topDirEquiv (V := V)) (fun h => fullPostMean k (ds++[h]) f)

/-- Each arithmetic bin contributes three independent draws from its
subgroup. Additional draws use precisely the full subgroup. -/
theorem bin_extra_directions (b₁ b₂ : Bin V) (k : ℕ) (f : List V → ℝ) :
    (binPostMean [b₁,b₂] [] fun ds => fullPostMean k ds f) =
      directionPostMean
        ([b₁.subgroup,b₁.subgroup,b₁.subgroup,b₂.subgroup,b₂.subgroup,b₂.subgroup] ++
          List.replicate k (⊤ : AddSubgroup V)) [] f := by
  simp only [List.cons_append,List.nil_append,binPostMean,directionPostMean,directionPost_top]

/-- Replacement of nested shift averages by the uniform average over the
finite dependent product of all allowed subgroup directions. -/
theorem directionPost_pi (hs : List (AddSubgroup V)) (ds : List V) (f : List V → ℝ) :
    directionPostMean hs ds f =
      wAvg (fun t : (i : Fin hs.length) → hs[i] =>
        f (ds ++ List.ofFn (fun i => (t i).1))) := by
  induction hs generalizing ds with
  | nil =>
    let e : Unit ≃ ((i : Fin (([] : List (AddSubgroup V)).length)) →
        ([] : List (AddSubgroup V))[i]) :=
      { toFun := fun _ i => Fin.elim0 i
        invFun := fun _ => ()
        left_inv := fun _ => rfl
        right_inv := fun _ => funext fun i => Fin.elim0 i }
    rw [← avg_equiv e]
    simp [directionPostMean,wAvg]
  | cons H hs ih =>
    rw [avg_pi_cons]
    simp only [directionPostMean]
    congr 1
    funext a
    rw [ih]
    congr 1
    funext t
    congr 1
    simp only [List.ofFn_succ,List.append_assoc,List.singleton_append]
    rfl


/-- Exact coordinate transport for the list of subgroup choices. -/
theorem directionPost_pi_transport (hs : List (AddSubgroup V)) (ds : List V)
    {A : Fin hs.length → Type*} [∀ i, Fintype (A i)]
    (e : ∀ i, A i ≃ hs[i]) (f : List V → ℝ) :
    directionPostMean hs ds f =
      wAvg (fun w : ∀ i, A i => f (ds++List.ofFn (fun i => (e i (w i)).1))) := by
  rw [directionPost_pi]
  exact (avg_equiv (Equiv.piCongrRight e) _).symm

omit [Fintype V] in
private theorem deltaListR_eq_prod_bits (ds : List V) (f : V → ℝ) (x : V) :
    deltaListR ds f x = ∏ b : Fin ds.length → Bool, f (x+bitShiftSum ds b) := by
  classical
  induction ds generalizing f x with
  | nil =>
    simp only [deltaListR,List.length_nil,bitShiftSum,Finset.univ_eq_empty,sum_empty,add_zero]
    have huniq : (univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext b
      simp only [mem_univ,mem_singleton,true_iff]
      funext i
      exact Fin.elim0 i
    rw [huniq,prod_singleton]
  | cons a ds ih =>
    rw [deltaListR,ih (deltaOneR a f) x]
    unfold deltaOneR
    rw [prod_mul_distrib]
    let e : (Bool × (Fin ds.length → Bool)) ≃ (Fin (a::ds).length → Bool) :=
      { toFun := fun p i => Fin.cases p.1 p.2 i
        invFun := fun b => (b 0, fun j => b j.succ)
        left_inv := fun ⟨_,_⟩ => Prod.ext rfl (funext fun _ => rfl)
        right_inv := fun _ => funext fun i => by refine Fin.cases rfl (fun _ => rfl) i }
    rw [← Fintype.prod_equiv e (fun p => f (x+bitShiftSum (a::ds) (e p)))
      (fun b => f (x+bitShiftSum (a::ds) b)) (fun _ => rfl), Fintype.prod_prod_type, Fintype.prod_bool]
    have hf (g : Fin ds.length → Bool) :
        bitShiftSum (a::ds) (e (false,g)) = bitShiftSum ds g := by
      unfold bitShiftSum
      change (∑ i : Fin (ds.length+1), if e (false,g) i then (a::ds)[i] else 0) = _
      rw [Fin.sum_univ_succ]
      simp [e]
      rfl
    have ht (g : Fin ds.length → Bool) :
        bitShiftSum (a::ds) (e (true,g)) = a + bitShiftSum ds g := by
      unfold bitShiftSum
      change (∑ i : Fin (ds.length+1), if e (true,g) i then (a::ds)[i] else 0) = _
      rw [Fin.sum_univ_succ]
      simp [e]
      rfl
    simp_rw [hf,ht]
    rw [mul_comm]
    congr 1
    apply prod_congr rfl
    intro b _
    rw [add_assoc,add_comm a,← add_assoc]

omit [Fintype V] in
/-- Exact cube product over subsets of the actual shift list. Distinct
subsets remain distinct factors even when their polynomial offsets collide. -/
theorem deltaListR_eq_prod_subsets (ds : List V) (f : V → ℝ) (x : V) :
    deltaListR ds f x = ∏ s : Finset (Fin ds.length), f (x+∑ i ∈ s, ds[i]) := by
  classical
  let e : (Fin ds.length → Bool) ≃ Finset (Fin ds.length) :=
    { toFun := fun b => univ.filter (fun i => b i)
      invFun := fun s i => decide (i ∈ s)
      left_inv := by intro b; funext i; by_cases h : b i <;> simp [h]
      right_inv := by intro s; ext i; simp }
  rw [deltaListR_eq_prod_bits]
  apply Fintype.prod_equiv e
  intro b
  change f (x+∑ i : Fin ds.length, if b i then ds[i] else 0) =
    f (x+∑ i ∈ (univ.filter fun i => b i = true), ds[i])
  rw [sum_filter]


omit [Fintype V] in
theorem deltaListR_ofFn {n : ℕ} (s : Fin n → V) (f : V → ℝ) (x : V) :
    deltaListR (List.ofFn s) f x = ∏ t : Finset (Fin n), f (x+∑ i ∈ t, s i) := by
  rw [deltaListR_eq_prod_subsets]
  let e := (finCongr (List.length_ofFn (f := s))).toEmbedding
  let E : Finset (Fin (List.ofFn s).length) ≃ Finset (Fin n) :=
    (finCongr (List.length_ofFn (f := s))).finsetCongr
  apply Fintype.prod_equiv E
  intro t
  change f (x+∑ i ∈ t, (List.ofFn s)[i]) = f (x+ ∑ i ∈ t.map e, s i)
  rw [sum_map]
  congr 2
  exact sum_congr rfl (fun i _ => List.getElem_ofFn _)

end FiniteGroup

/-- Convert an actual two-bin post-pivot moment estimate into the scheduled
pointwise-good-fibre rate. All factors preceding the pivot estimate are
arithmetically instantiated: local phase, frozen scalar, and anchored
infinity. This theorem does not establish the pivot moment premise. -/
theorem actual_fibre_from_post_pivot {V : Type*} [AddCommGroup V] [Fintype V]
    (L : V →+ K[X]) (H₁ H₂ : AddSubgroup V) (s₁ s₂ s₀ : Finset K[X])
    (S Q B F U R D P : K[X]) {d : ℕ} (c : Fin d → K[X])
    (hD : D ≠ 0)
    (h₁ : ∀ p ∈ s₁, p ∈ irredSuppK (oddModulus D))
    (h₂ : ∀ p ∈ s₂, p ∈ irredSuppK (oddModulus D))
    (h₀ : ∀ p ∈ s₀, p ∈ irredSuppK (oddModulus D))
    (hS₁ : ∀ p ∈ s₁, multK (oddModulus D) p = 1)
    (hS₂ : ∀ p ∈ s₂, multK (oddModulus D) p = 1)
    (hW₁ : ∀ p ∈ s₁, ∀ z : H₁, p ∣ L z.val)
    (hW₂ : ∀ p ∈ s₂, ∀ z : H₂, p ∣ L z.val)
    (hR : ∀ p ∈ s₀, (crtFactor2K (oddModulus D) p)^2 ∣ R)
    (hd₁₂ : Disjoint s₁ s₂) (hd₁₂₀ : Disjoint (s₁ ∪ s₂) s₀)
    (hp : P ∉ (s₁ ∪ s₂) ∪ s₀)
    (hcover : irredSuppK (oddModulus D) = insert P ((s₁ ∪ s₂) ∪ s₀))
    (hdeg : ∀ x, D.natDegree < (evenDriver L S Q B F U R c x).natDegree)
    (e v k : ℕ) (hv : 0 < v)
    (hrel : (evenDriver L S Q B F U R c 0).natDegree = D.natDegree + e + 1)
    (hgap : ∀ h, (evenDriver L S Q B F U R c h - evenDriver L S Q B F U R c 0).natDegree +
      v ≤ (evenDriver L S Q B F U R c 0).natDegree)
    (hlen : Nat.log2 ((2*e-1)/v)+3 < 6+k)
    (q l n err W : ℝ) (hq : 2 ≤ q) (hl : 1 ≤ l)
    (hn : 1+32*(2:ℝ)^d ≤ n) (hk : (2:ℝ)^(6+k) ≤ 16*n/l)
    (hl2 : 144*n*(Real.log n/Real.log q) ≤ l^2)
    (herr : err ≤ (2:ℝ)^d * (2:ℝ)^(6+k) * q^(-l))
    (hW : W^2 ≤ (1+2*(2:ℝ)^d*(2:ℝ)^(6+k))*q^(-l))
    (hpost :
      let M := oddModulus D
      let u := C D.leadingCoeff⁻¹
      let En := evenDriver L (u*S) Q (u^2*B) F U R (fun j => u*c j)
      let b₁ := arithmeticBin L H₁ s₁ (u*S) Q (u^2*B) F U R M (fun j => u*c j) h₁ hW₁
      let b₂ := arithmeticBin L H₂ s₂ (u*S) Q (u^2*B) F U R M (fun j => u*c j) h₂ hW₂
      (binPostMean [b₁,b₂] [] fun ds => fullPostMean k ds fun ts =>
        |wAvg (deltaListR ts (fun x => maskedPrimePower M P (En x)))|) ≤ err + W) :
    |wAvg (fun x => (muK ((evenDriver L S Q B F U R c x)^2 + X*D^2) : ℝ))| ≤
      2*n^(-(9:ℝ)/4) := by
  have hb := actual_twoBin_factorization L H₁ H₂ s₁ s₂ s₀ S Q B F U R D P c
    hD h₁ h₂ h₀ hS₁ hS₂ hW₁ hW₂ hR hd₁₂ hd₁₂₀ hp hcover hdeg
  dsimp only at hb hpost
  rw [hb]
  let M := oddModulus D
  let u := C D.leadingCoeff⁻¹
  let En := evenDriver L (u*S) Q (u^2*B) F U R (fun j => u*c j)
  let b₁ := arithmeticBin L H₁ s₁ (u*S) Q (u^2*B) F U R M (fun j => u*c j) h₁ hW₁
  let b₂ := arithmeticBin L H₂ s₂ (u*S) Q (u^2*B) F U R M (fun j => u*c j) h₂ hW₂
  let A := ∏ p ∈ s₀, maskedPrimePower M p (En 0)
  let G := fun x => maskedPrimePower M P (En x)
  have ha : |A| ≤ 1 := by
    unfold A
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => maskedPrimePower_abs_le _ _ _)
  have hh := Part51InfinityDegree.bins_drop_actual_infinity [b₁,b₂] k (fun x => A*G x)
    L S Q B F U R D c e v hv hD hrel hgap (by simpa using hlen)
  apply Part51Weyl.fibre_12sqrt_decay hq hl d (6+k) hn hk hl2 herr hW
  exact (hh.trans (frozen_scalar_post_le A ha [b₁,b₂] k G)).trans hpost

end Field


section Aggregation

variable {α β : Type*} [Fintype α]

/-- Exact fibre accounting for bounded real observables, using a finite
image even if the codomain of the fibre map is infinite. -/
theorem sum_le_good_bad [DecidableEq β] (p : α → β) (f : α → ℝ) (bad : β → Prop)
    [DecidablePred bad] (ε : ℝ) (hε : 0 ≤ ε) (hf : ∀ i, |f i| ≤ 1)
    (hg : ∀ b, ¬bad b →
      |∑ i ∈ (univ : Finset α).filter (fun i => p i = b), f i| ≤
        (((univ : Finset α).filter (fun i => p i = b)).card : ℝ)*ε) :
    |∑ i, f i| ≤ (Fintype.card α : ℝ)*ε +
      (((univ : Finset α).filter (fun i => bad (p i))).card : ℝ) := by
  let I := (univ : Finset α).image p
  let S := fun b => (univ : Finset α).filter (fun i => p i = b)
  have hmem : ∀ i ∈ (univ : Finset α), p i ∈ I := fun i hi => mem_image_of_mem p hi
  rw [← sum_fiberwise_of_maps_to hmem f]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ b ∈ I, (((S b).card : ℝ)*ε + (if bad b then (S b).card else 0 : ℝ)) := by
      apply sum_le_sum
      intro b _
      by_cases hb : bad b
      · rw [ite_eq_left hb]
        have hb' : |∑ i ∈ S b, f i| ≤ ((S b).card : ℝ) := by
          apply (abs_sum_le_sum_abs _ _).trans
          simpa using sum_le_sum (s := S b) (fun i _ => hf i)
        exact hb'.trans (le_add_of_nonneg_left (mul_nonneg (by positivity) hε))
      · rw [ite_eq_right hb, add_zero]
        exact hg b hb
    _ = _ := by
      rw [sum_add_distrib, ← sum_mul]
      have hcard : ∑ b ∈ I, ((S b).card : ℝ) = Fintype.card α := by
        simpa only [S, sum_const, nsmul_eq_mul, mul_one, card_univ] using
          sum_fiberwise_of_maps_to hmem (fun _ => (1 : ℝ))
      have hbad : ∑ b ∈ I, (if bad b then (S b).card else 0 : ℝ) =
          (((univ : Finset α).filter (fun i => bad (p i))).card : ℝ) := by
        have ht := sum_fiberwise_of_maps_to' hmem (fun b => if bad b then (1:ℝ) else 0)
        simp only [← sum_filter, sum_const, nsmul_eq_mul, mul_one] at ht
        rw [← ht]
        exact sum_congr rfl (fun b _ => by by_cases hb : bad b <;> simp [S, hb])
      rw [hcard,hbad]



private theorem card_filter_eq_subtype {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    ((univ : Finset α).filter p).card = Fintype.card {a : α // p a} := by
  classical
  rw [← Fintype.card_coe]
  exact Fintype.card_congr (Equiv.subtypeEquiv (Equiv.refl α) (fun a => by simp))

/-- Count bad inputs using their exact coordinate pushforward. This
retains every member of a residue class and needs no Euler-factor bound. -/
theorem uniform_bad_pullback {α β : Type*} [Fintype α] [Fintype β]
    (p : α → β) (bad : β → Prop) (N : ℕ)
    (hf : ∀ b : β, Fintype.card {a : α // p a = b} = N) :
    ((univ : Finset α).filter (fun a => bad (p a))).card =
      ((univ : Finset β).filter bad).card * N := by
  classical
  let S := (univ : Finset α).filter (fun a => bad (p a))
  let T := (univ : Finset β).filter bad
  have hmaps : ∀ a ∈ S, p a ∈ T := fun a ha => mem_filter.mpr
      ⟨mem_univ _, (mem_filter.mp ha).2⟩
  rw [show ((univ : Finset α).filter (fun a => bad (p a))).card = S.card from rfl,
      card_eq_sum_card_fiberwise hmaps]
  calc
    _ = ∑ _b ∈ T, N := by
      apply sum_congr rfl
      intro b hb
      have hbad : bad b := (mem_filter.mp hb).2
      have hset : S.filter (fun a => p a = b) =
          (univ : Finset α).filter (fun a => p a = b) := by
        ext a
        simp only [S,mem_filter,mem_univ,true_and,and_iff_right_iff_imp]
        exact fun ha => ha.symm ▸ hbad
      rw [hset]
      rw [card_filter_eq_subtype]
      exact hf b
    _ = _ := by simp [T,Nat.mul_comm]


/-- The exact proportional bad mass is preserved under a positive uniform
finite pushforward. -/
theorem uniform_bad_density {α β : Type*} [Fintype α] [Fintype β]
    (p : α → β) (bad : β → Prop) (N : ℕ) (hN : 0 < N)
    (hf : ∀ b : β, Fintype.card {a : α // p a = b} = N) :
    (((univ : Finset α).filter (fun a => bad (p a))).card : ℝ) / Fintype.card α =
      (((univ : Finset β).filter bad).card : ℝ) / Fintype.card β := by
  have hc : Fintype.card α = Fintype.card β * N := by
    simpa using (uniform_bad_pullback p (fun _ => True) N hf)
  rw [uniform_bad_pullback p bad N hf, hc, Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_right _ _ (by exact_mod_cast hN.ne')]

end Aggregation


section ActualSum

open Part39a Part41a Part50SwanBridge Char2Chowla.Part27b1A
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable local instance sumBoxFintype (n : ℕ) : Fintype (degreeLT K n) :=
  fintypeDegreeLTK K n

noncomputable local instance sumMonicFintype (n : ℕ) : Fintype (MonicDegK K n) :=
  fintypeMonicDegK K n


private theorem sum_on_fiber {α β : Type*} [Fintype α] [DecidableEq β] (p : α → β)
    (g : α → ℝ) (b : β) :
    (∑ i ∈ (univ : Finset α).filter (fun i => p i = b), g i) =
      ∑ i : {i : α // p i = b}, g i.1 := by
  exact sum_subtype _ (fun _ => by simp) g

private theorem abs_avg_iff_scaled {α : Type*} [Fintype α] (g : α → ℝ) (ε : ℝ)
    (h0 : 0 < (Fintype.card α : ℝ)) :
    |wAvg g| ≤ ε ↔ |∑ a, g a| ≤ (Fintype.card α : ℝ)*ε := by
  unfold wAvg
  rw [abs_div, abs_of_pos h0, div_le_iff₀ h0,mul_comm]

omit [Fintype K] [CharP K 2] in
private theorem abs_mu_real (x : K[X]) : |(muK x : ℝ)| ≤ 1 := by
  rw [← Int.cast_abs]
  exact_mod_cast abs_muK_le_one x

/-- Aggregate the exact fixed-odd-coordinate estimates. A bad derivative
set is charged by its actual mass of monic inputs, not by cardinality in
the raw polynomial codomain. -/
theorem monic_mobius_good_bad {d n : ℕ} (S Q B : K[X]) (c : Fin d → K[X])
    (hS : S ≠ 0) (hQ : Q.Monic) (hs : Squarefree Q)
    (bad : K[X] → Prop) (ε : ℝ) (hε : 0 ≤ ε)
    (hgood : ∀ F : MonicDegK K n,
      ¬bad (split1K (linearized 1 (S^2*Q) B c F.1)) →
      |wAvg (fun U : degreeLT K ((n+1-Q.natDegree)/2) =>
        (muK (linearized 1 (S^2*Q) B c (F.1+Q*U.1^2)) : ℝ))| ≤ ε) :
    |wAvg (fun F : MonicDegK K n => (muK (linearized 1 (S^2*Q) B c F.1) : ℝ))| ≤
      ε + (((univ : Finset (MonicDegK K n)).filter
        (fun F => bad (split1K (linearized 1 (S^2*Q) B c F.1)))).card : ℝ) /
          Fintype.card (MonicDegK K n) := by
  let p (F : MonicDegK K n) := split1K (linearized 1 (S^2*Q) B c F.1)
  let g (F : MonicDegK K n) := (muK (linearized 1 (S^2*Q) B c F.1) : ℝ)
  have hg (i : MonicDegK K n) : |g i| ≤ 1 := abs_mu_real _
  have hflt (b : K[X]) (hb : ¬bad b) :
      |∑ i ∈ (univ : Finset (MonicDegK K n)).filter (fun i => p i = b), g i| ≤
        (((univ : Finset (MonicDegK K n)).filter (fun i => p i = b)).card : ℝ)*ε := by
      let T := (univ : Finset (MonicDegK K n)).filter (fun i => p i = b)
      by_cases hT : T.Nonempty
      · obtain ⟨F,hF⟩ := hT
        have hFb : p F = b := (mem_filter.mp hF).2
        have hnot : ¬bad (p F) := by rw [hFb]; exact hb
        have hloc := hgood F hnot
        have hTeq : T = (univ : Finset (MonicDegK K n)).filter (fun i => p i = p F) := by
          simp only [T,hFb]
        change |∑ i ∈ T, g i| ≤ (T.card : ℝ)*ε
        rw [hTeq]
        rw [sum_on_fiber p g (p F)]
        change |∑ G : {G : MonicDegK K n //
          split1K (linearized 1 (S^2*Q) B c G.1) = split1K (linearized 1 (S^2*Q) B c F.1)},
          (muK (linearized 1 (S^2*Q) B c G.1.1) : ℝ)| ≤ _
        rw [← Int.cast_sum, sum_fixed_odd_mobius c F hS hQ hs, Int.cast_sum]
        have hcard : Fintype.card {i : MonicDegK K n // p i = p F} =
            ((univ : Finset (MonicDegK K n)).filter (fun i => p i = p F)).card :=
          (card_filter_eq_subtype _).symm
        rw [← hcard, ← Fintype.card_congr (monic_odd_fiber_equiv_degreeLT c F hS hQ hs)]
        have h0 : (0:ℝ) < Fintype.card (degreeLT K ((n+1-Q.natDegree)/2)) := by
          rw [card_degreeLTK, Nat.cast_pow]
          exact pow_pos (by exact_mod_cast (Fintype.card_pos (α := K))) _
        exact (abs_avg_iff_scaled _ ε h0).mp hloc
      · have h0 := Finset.not_nonempty_iff_eq_empty.mp hT
        change |∑ i ∈ T, g i| ≤ (T.card : ℝ)*ε
        simp [h0]
  have h := sum_le_good_bad p g bad ε hε hg hflt
  have h0 : (0:ℝ) < Fintype.card (MonicDegK K n) := by
    rw [card_monicDegK, Nat.cast_pow]
    exact pow_pos (by exact_mod_cast (Fintype.card_pos (α := K))) _
  unfold wAvg
  rw [abs_div, abs_of_pos h0]
  apply (div_le_div_of_nonneg_right h h0.le).trans
  rw [add_div, mul_comm _ ε, mul_div_cancel_right₀ _ h0.ne']


/-- Exact surjectivity and uniformity of the odd split on a monic input
layer. The target may be the even-parity coefficient box or the odd-parity
monic layer; it must have the correct degree-window cardinality. -/
theorem odd_coordinate_uniform {β : Type*} [Fintype β] {n : ℕ} {Q : K[X]}
    (hQ : Q.Monic) (hs : Squarefree Q) (hQn : Q.natDegree ≤ n)
    (p : MonicDegK K n → β) (v : β → K[X]) (hv : Function.Injective v)
    (hp : ∀ F, v (p F) = split1K (Q * F.1))
    (hβ : Fintype.card β = qK K ^ ((n+Q.natDegree)/2)) :
    ∀ b : β, Fintype.card {F : MonicDegK K n // p F = b} =
      qK K ^ ((n+1-Q.natDegree)/2) := by
  classical
  let I := (univ : Finset (MonicDegK K n)).image p
  let t := (n+1-Q.natDegree)/2
  have hpos : 0 < qK K ^ t := pow_pos Fintype.card_pos _
  let c : Fin 0 → K[X] := Fin.elim0
  have hsplit (F : MonicDegK K n) :
      split1K (linearized 1 ((1:K[X])^2*Q) 0 c F.1) = v (p F) := by
    rw [odd_linearized,odd_progression, hp]
    simp
  have hcount (F : MonicDegK K n) :
      Fintype.card {G : MonicDegK K n // p G = p F} = qK K ^ t := by
    let e := Equiv.subtypeEquiv (Equiv.refl (MonicDegK K n))
      (p := fun G => p G = p F)
      (q := fun G => split1K (linearized 1 ((1:K[X])^2*Q) 0 c G.1) =
        split1K (linearized 1 ((1:K[X])^2*Q) 0 c F.1))
      (fun G => by simp only [Equiv.refl_apply, hsplit, hv.eq_iff])
    rw [Fintype.card_congr e,
      ← Fintype.card_congr (monic_odd_fiber_equiv_degreeLT c F one_ne_zero hQ hs),
      card_degreeLTK]
  have hI (b : β) (hb : b ∈ I) :
      ((univ : Finset (MonicDegK K n)).filter (fun F => p F = b)).card = qK K ^ t := by
    obtain ⟨F,_,rfl⟩ := mem_image.mp hb
    rw [card_filter_eq_subtype]
    exact hcount F
  have h1 := card_eq_sum_card_fiberwise (f := p) (s := (univ : Finset (MonicDegK K n)))
    (t := I) (fun x hx => mem_image_of_mem p hx)
  simp only [card_univ, card_monicDegK] at h1
  have hsum :
      (∑ b ∈ I, ((univ : Finset (MonicDegK K n)).filter (fun a => p a = b)).card) =
        I.card * qK K ^ t := by
    calc
      _ = ∑ _b ∈ I, qK K ^ t := sum_congr rfl hI
      _ = _ := by simp [Nat.mul_comm]
  rw [hsum] at h1
  have hn : (n+Q.natDegree)/2 + t = n := by dsimp [t]; omega
  have hIcard : I.card = Fintype.card β := by
    apply Nat.eq_of_mul_eq_mul_right hpos
    rw [← h1,hβ,← pow_add,hn]
  have hIfull : I = univ := eq_univ_of_card I hIcard
  intro b
  rw [← card_filter_eq_subtype]
  exact hI b (by rw [hIfull]; exact mem_univ _)

/-- Exact odd-coordinate distribution when the product degree is even. -/
theorem odd_coordinate_even_layer {n m : ℕ} {Q : K[X]} (hQ : Q.Monic)
    (hs : Squarefree Q) (hQn : Q.natDegree ≤ n) (hm : n + Q.natDegree = 2*m)
    (D : degreeLT K m) :
    Fintype.card {F : MonicDegK K n // split1K (Q*F.1) = D.1} =
      qK K ^ ((n+1-Q.natDegree)/2) := by
  let M (F : MonicDegK K n) : MonicDegK K (2*m) :=
    ⟨Q*F.1, hQ.mul F.2.1, by
      rw [natDegree_mul hQ.ne_zero (Monic.ne_zero F.2.1), F.2.2, add_comm, hm]⟩
  let p (F : MonicDegK K n) := ((frobSplitEquivEvenK (K := K) m) (M F)).2
  have hval (F : MonicDegK K n) : (p F).1 = split1K (Q*F.1) := rfl
  have hh := odd_coordinate_uniform hQ hs hQn p Subtype.val Subtype.val_injective
    hval (by rw [hm, card_degreeLTK]; congr 1; omega) D
  let e := Equiv.subtypeEquiv (Equiv.refl (MonicDegK K n))
    (p := fun F => split1K (Q*F.1) = D.1) (q := fun F => p F = D)
    (fun F => by rw [Equiv.refl_apply, ← Subtype.coe_inj, hval])
  let fR : Fintype {i : MonicDegK K n // p i = D} :=
    @Subtype.fintype (MonicDegK K n) (fun i => p i = D)
      (fun i => Classical.propDecidable (p i = D)) (sumMonicFintype n)
  exact (@Fintype.card_congr _ _ _ fR e).trans hh

/-- Exact odd-coordinate distribution when the product degree is odd. -/
theorem odd_coordinate_odd_layer {n m : ℕ} {Q : K[X]} (hQ : Q.Monic)
    (hs : Squarefree Q) (hQn : Q.natDegree ≤ n) (hm : n + Q.natDegree = 2*m+1)
    (D : MonicDegK K m) :
    Fintype.card {F : MonicDegK K n // split1K (Q*F.1) = D.1} =
      qK K ^ ((n+1-Q.natDegree)/2) := by
  let M (F : MonicDegK K n) : MonicDegK K (2*m+1) :=
    ⟨Q*F.1, hQ.mul F.2.1, by
      rw [natDegree_mul hQ.ne_zero (Monic.ne_zero F.2.1), F.2.2, add_comm, hm]⟩
  let p (F : MonicDegK K n) := ((frobSplitEquivOddK (K := K) m) (M F)).2
  have hval (F : MonicDegK K n) : (p F).1 = split1K (Q*F.1) := rfl
  have hh := odd_coordinate_uniform hQ hs hQn p Subtype.val Subtype.val_injective
    hval (by rw [hm, card_monicDegK]; congr 1; omega) D
  let e := Equiv.subtypeEquiv (Equiv.refl (MonicDegK K n))
    (p := fun F => split1K (Q*F.1) = D.1) (q := fun F => p F = D)
    (fun F => by rw [Equiv.refl_apply, ← Subtype.coe_inj, hval])
  let fR : Fintype {i : MonicDegK K n // p i = D} :=
    @Subtype.fintype (MonicDegK K n) (fun i => p i = D)
      (fun i => Classical.propDecidable (p i = D)) (sumMonicFintype n)
  exact (@Fintype.card_congr _ _ _ fR e).trans hh


omit [CharP K 2] in
/-- Lift the estimates on the actual frozen low boxes to the whole fixed
derivative fibre. On each pair of residue/high coordinates the driver
base is exactly the one consumed by the arithmetic-bin theorem. -/
theorem fixed_fibre_from_frozen_boxes {d n : ℕ} (S Q B : K[X]) (c : Fin d → K[X])
    (F : MonicDegK K n) {R : K[X]} (hR : R.Monic) (lo hi : ℕ)
    (hm : (n+1-Q.natDegree)/2 = R.natDegree + ((X^lo : K[X]).natDegree+hi)) (ε : ℝ)
    (h : ∀ (r : degreeLT K R.natDegree) (b : degreeLT K hi),
      |wAvg (fun w : degreeLT K (X^lo : K[X]).natDegree =>
        (muK (linearized 1 (S^2*Q) B c (F.1 + Q *
          (r.1+R*(w.1+X^lo*b.1))^2)) : ℝ))| ≤ ε) :
    |wAvg (fun U : degreeLT K ((n+1-Q.natDegree)/2) =>
      (muK (linearized 1 (S^2*Q) B c (F.1+Q*U.1^2)) : ℝ))| ≤ ε := by
  let f := fun U : K[X] => (muK (linearized 1 (S^2*Q) B c (F.1+Q*U^2)) : ℝ)
  have h0 (m : ℕ) : (0:ℝ) < Fintype.card (degreeLT K m) := by
    rw [card_degreeLTK, Nat.cast_pow]
    exact pow_pos (by exact_mod_cast (Fintype.card_pos (α := K))) _
  have hl (r : degreeLT K R.natDegree) (b : degreeLT K hi) :
      |∑ w : degreeLT K (X^lo : K[X]).natDegree, f (r.1+R*(w.1+X^lo*b.1))| ≤
        (Fintype.card (degreeLT K (X^lo : K[X]).natDegree) : ℝ)*ε := by
    exact (abs_avg_iff_scaled _ ε (h0 _)).mp (h r b)
  have ht := boxFreeze_average_le hR lo hi f ε hl
  change |wAvg (fun U : degreeLT K ((n+1-Q.natDegree)/2) => f U.1)| ≤ ε
  rw [hm]
  exact (abs_avg_iff_scaled _ ε (h0 _)).mpr ht


omit [Fintype K] in
/-- A bad boundary class is genuinely zero pointwise when a square prime
divisor is already present in its representative value. -/
theorem boundary_class_prime_square_zero {d : ℕ} (Q A B F H P : K[X])
    (c : Fin d → K[X]) (hp : Irreducible P) (hpQ : P ∣ Q)
    (h₀ : P^2 ∣ linearized Q A B c F) :
    muK (linearized Q A B c (F+Q^2*H)) = 0 := by
  have h₁ := (pow_dvd_pow_of_dvd hpQ 2).trans (linearized_residue_invariant Q A B (Q^2) c F H)
  have h₂ := dvd_add h₁ h₀
  rw [sub_add_cancel] at h₂
  simp only [muK]
  have hsf : ¬Squarefree (linearized Q A B c (F+Q^2*H)) := by
    intro hf
    apply hp.not_isUnit
    exact hf P (by simpa [pow_two] using h₂)
  exact ite_eq_right hsf

omit [Fintype K] in
/-- A class with a simple common factor is retained and converted to a
square-coefficient family times a fixed sign. The coprimality checks
depend only on the representative quotient, not on the member of its class. -/
theorem boundary_class_transfer {d : ℕ} (g R A B B₀ F H : K[X])
    (c : Fin d → K[X]) (hg : g ≠ 0) (hgR : IsCoprime g R)
    (hgB : IsCoprime g B₀) (hRB : IsCoprime R B₀) (hRs : Squarefree R)
    (h₀ : linearized (g*R) A B c F = g*B₀) :
    muK (linearized (g*R) A B c (F+(g*R)^2*H)) =
      muK (g*R) * muK (linearized 1 (g*R^3*A) (R*B₀)
        (fun j => R*c j*frobIter (j : ℕ) ((g*R)^2)) H) := by
  obtain ⟨W,hW⟩ := linearized_residue_invariant (g*R) A B ((g*R)^2) c F H
  let V := B₀+g*R^2*W
  have hG : linearized (g*R) A B c (F+(g*R)^2*H) = g*V := by
    rw [h₀] at hW
    dsimp only [V]
    linear_combination hW
  have hgV : IsCoprime g V := by
    obtain ⟨a,b,h⟩ := hgB
    refine ⟨a-b*R^2*W,b,?_⟩
    dsimp only [V]
    linear_combination h
  have hRV : IsCoprime R V := by
    obtain ⟨a,b,h⟩ := hRB
    refine ⟨a-b*g*R*W,b,?_⟩
    dsimp only [V]
    linear_combination h
  have hTarget : linearized 1 (g*R^3*A) (R*B₀)
      (fun j => R*c j*frobIter (j : ℕ) ((g*R)^2)) H = R*V := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hg)
    rw [linearized_boundary_class g R A B B₀ c F H h₀,hG]
    ring
  rw [hTarget,hG]
  exact mobius_boundary_transfer g R V hgR hgV hRV hRs



end ActualSum

end SuperPolyChar2.Part51Mobius
