import Char2Chowla.Part27a3ALocalPhaseAnd3StepFq
import Char2Chowla.Part13StickelbergerMod8Unconditional
import SuperPolyChar2.Part50FiniteBridge
import SuperPolyChar2.Part50InfinityBridge

/-!
# Assembly of the absolute Double-Frobenius sign

The global sign here uses the proved Berlekamp–Dalén trace identity. The
infinity term includes its degree carry, and the finite terms include all
prime powers of the odd Frobenius coordinate. Replacement of a local
representative requires equality of absolute traces, not equality in the
coefficient field.
-/

open scoped BigOperators Polynomial
open Polynomial
open Char2Chowla.Part27a1 Char2Chowla.Part27a2A Char2Chowla.Part27a2B
open Char2Chowla.Part27a3A

namespace SuperPolyChar2.Part50SwanBridge

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- The bit used by the proved global infinity factor, excluding the degree sign and
including the degree-dependent carry from Berlekamp–Dalén. -/
noncomputable def infinityTrace (E D : K[X]) : ZMod 2 :=
  let G := E ^ 2 + X * D ^ 2
  trK (resInfK (numPsiK E D) (G * D ^ 2)) +
    (if cnConst G.natDegree = 1 then trK (1 : K) else 0)

/-- An absolute trace ignores Artin–Schreier differences. -/
theorem trK_eq_of_artinSchreier {a b w : K} (h : a = b + (w ^ 2 + w)) :
    trK a = trK b := by
  rw [h, map_add, map_add, trK_sq, CharTwo.add_self_eq_zero, add_zero]

/-- Absolute Möbius sign assembled from the established local trace representatives. -/
theorem muK_eq_infinityTrace_mul_primePowerSigns {E D M W : K[X]} {c : K}
    (hc : c ≠ 0) (hM : M.Monic) (hD : D = C c * M)
    (hG : (E ^ 2 + X * D ^ 2).Monic)
    (hcop : IsCoprime E M) (hW : M ^ 2 ∣ (C c⁻¹ * E) * W - 1) :
    muK (E ^ 2 + X * D ^ 2) =
      Char2Chowla.Part1.signZ2 (((E ^ 2 + X * D ^ 2).natDegree : ZMod 2) +
        infinityTrace E D) *
        ∏ P ∈ irredSuppK M, Char2Chowla.Part1.signZ2
          (trK (phiPK M (C c⁻¹ * E) W P)) := by
  rw [muK_eq_infSignK_mul_phiDFK hc hM hD hG hcop hW, phiDFK_crt_split hM,
    map_sum, prod_signZ2_K]
  simp only [infinityTrace, infSignK, add_assoc]

/-- Local formulas may be substituted at the level of absolute trace bits. -/
theorem muK_eq_sign_of_localTraces {E D M W : K[X]} {c : K}
    (hc : c ≠ 0) (hM : M.Monic) (hD : D = C c * M)
    (hG : (E ^ 2 + X * D ^ 2).Monic)
    (hcop : IsCoprime E M) (hW : M ^ 2 ∣ (C c⁻¹ * E) * W - 1)
    (infinity : ZMod 2) (finite : K[X] → ZMod 2)
    (hinfinity : infinityTrace E D = infinity)
    (hfinite : ∀ P ∈ irredSuppK M, trK (phiPK M (C c⁻¹ * E) W P) = finite P) :
    muK (E ^ 2 + X * D ^ 2) =
      Char2Chowla.Part1.signZ2
        (((E ^ 2 + X * D ^ 2).natDegree : ZMod 2) + infinity +
          ∑ P ∈ irredSuppK M, finite P) := by
  rw [muK_eq_infinityTrace_mul_primePowerSigns hc hM hD hG hcop hW,
    hinfinity, prod_signZ2_K, ← Char2Chowla.Part1.signZ2_add]
  congr 1
  rw [Finset.sum_congr rfl hfinite]

/-- Canonical monic odd-coordinate modulus for the absolute phase. -/
noncomputable def oddModulus (D : K[X]) : K[X] :=
  C D.leadingCoeff⁻¹ * D

omit [Fintype K] [CharP K 2] in
/-- The odd-coordinate modulus is monic when the derivative is nonzero. -/
theorem oddModulus_monic {D : K[X]} (hD : D ≠ 0) : (oddModulus D).Monic := by
  unfold oddModulus
  exact monic_C_mul_of_mul_leadingCoeff_eq_one
    (inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hD))

/-- Canonical inverse needed by the finite factors. -/
noncomputable def oddInverse (E D : K[X]) : K[X] :=
  bezoutCofK (C D.leadingCoeff⁻¹ * E) (oddModulus D ^ 2)

/-- A monic squarefree input with nonzero derivative determines its phase
without external coprimality witnesses or a supplied choice of inverse. -/
theorem muK_eq_canonicalPrimePowerSign {E D : K[X]} (hD : D ≠ 0)
    (hGm : (E ^ 2 + X * D ^ 2).Monic) (hGsf : Squarefree (E ^ 2 + X * D ^ 2)) :
    muK (E ^ 2 + X * D ^ 2) =
      Char2Chowla.Part1.signZ2
        (((E ^ 2 + X * D ^ 2).natDegree : ZMod 2) + infinityTrace E D +
          ∑ P ∈ irredSuppK (oddModulus D),
            trK (phiPK (oddModulus D) (C D.leadingCoeff⁻¹ * E) (oddInverse E D) P)) := by
  have hc : D.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hD
  have hDscale : D = C D.leadingCoeff * oddModulus D := by
    rw [oddModulus, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
  have hcopED := (frobenius_split_squarefree_iff_isCoprime_K E D).mp hGsf
  have hcopM : IsCoprime E (oddModulus D) := by
    obtain ⟨u, v, h⟩ := hcopED
    refine ⟨u, v * C D.leadingCoeff, ?_⟩
    rw [mul_assoc, ← hDscale]
    exact h
  have hcopUnit : IsCoprime (C D.leadingCoeff⁻¹) ((oddModulus D) ^ 2) := by
    refine ⟨C D.leadingCoeff, 0, ?_⟩
    rw [zero_mul, add_zero, ← map_mul, mul_inv_cancel₀ hc, map_one]
  have hInv : (oddModulus D) ^ 2 ∣ (C D.leadingCoeff⁻¹ * E) * oddInverse E D - 1 :=
    bezoutCofK_spec (hcopUnit.mul_left (hcopM.pow_right))
  exact muK_eq_sign_of_localTraces hc (oddModulus_monic hD) hDscale hGm hcopM hInv
    _ _ rfl (fun _ _ => rfl)

omit [Fintype K] [CharP K 2] in
/-- Common scalar multiplication of the Frobenius coordinates multiplies
the input polynomial by a square scalar. -/
theorem scaled_frobCoordinates (c : K) (E D : K[X]) :
    (C c * E) ^ 2 + X * (C c * D) ^ 2 = C (c ^ 2) * (E ^ 2 + X * D ^ 2) := by
  rw [map_pow]
  ring

omit [Fintype K] [CharP K 2] in
/-- The residue numerator and denominator have the same scalar weight. -/
theorem numPsiK_scale (c : K) (E D : K[X]) :
    numPsiK (C c * E) (C c * D) = C (c ^ 4) * numPsiK E D := by
  simp only [numPsiK, derivative_mul, derivative_C, zero_mul, zero_add, map_pow]
  ring

omit [Fintype K] in
/-- The actual infinity trace is unaffected by scalar normalization. -/
theorem infinityTrace_scale {c : K} (hc : c ≠ 0) (E D : K[X]) :
    infinityTrace (C c * E) (C c * D) = infinityTrace E D := by
  have h2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have h4 : c ^ 4 ≠ 0 := pow_ne_zero 4 hc
  have hden :
      (E ^ 2 + X * D ^ 2).natDegree =
        (C (c ^ 2) * (E ^ 2 + X * D ^ 2)).natDegree :=
    (natDegree_C_mul h2).symm
  have hD :
      C (c ^ 2) * (E ^ 2 + X * D ^ 2) * (C c * D) ^ 2 =
        C (c ^ 4) * ((E ^ 2 + X * D ^ 2) * D ^ 2) := by
    simp only [map_pow]
    ring
  dsimp only [infinityTrace]
  rw [numPsiK_scale, scaled_frobCoordinates, ← hden, hD,
    resInfK_C_mul_left, resInfK_C_mul_right h4, ← mul_assoc, mul_inv_cancel₀ h4, one_mul]

/-- The common square-root scaling makes a squarefree Frobenius split monic
and preserves its Möbius value. -/
theorem exists_monic_frobScaling {E D : K[X]} (hGsf : Squarefree (E ^ 2 + X * D ^ 2)) :
    ∃ c : K, c ≠ 0 ∧ ((C c * E) ^ 2 + X * (C c * D) ^ 2).Monic ∧
        Squarefree ((C c * E) ^ 2 + X * (C c * D) ^ 2) ∧
        muK ((C c * E) ^ 2 + X * (C c * D) ^ 2) = muK (E ^ 2 + X * D ^ 2) := by
  let G := E ^ 2 + X * D ^ 2
  have hG : G.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hGsf.ne_zero
  let c := sqrtK G.leadingCoeff⁻¹
  have hc : c ≠ 0 := fun h => (inv_ne_zero hG) ((sqrtK_eq_zero_iff _).mp h)
  have h2 : c ^ 2 = G.leadingCoeff⁻¹ := sq_sqrtK _
  refine ⟨c, hc, ?_⟩
  rw [scaled_frobCoordinates, h2]
  refine ⟨monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hG), ?_, ?_⟩
  · have hu : IsUnit (C G.leadingCoeff⁻¹ : K[X]) :=
      isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hG))
    exact squarefree_mul_of_isCoprime
      ⟨↑hu.unit⁻¹, 0, by simp⟩ hu.squarefree hGsf
  · exact muK_C_mul (inv_ne_zero hG) _

omit [Fintype K] [CharP K 2] in
/-- Common scalar multiplication preserves the ordered monic normalization
of the two Frobenius coordinates. -/
theorem monicCoordinates_scale {c : K} (hc : c ≠ 0) (E D : K[X]) :
    C (C c * D).leadingCoeff⁻¹ * (C c * E) = C D.leadingCoeff⁻¹ * E := by
  rw [leadingCoeff_mul, leadingCoeff_C, mul_inv_rev, ← mul_assoc, ← map_mul,
    mul_assoc, inv_mul_cancel₀ hc, mul_one]

omit [Fintype K] [CharP K 2] in
/-- Common scalar multiplication preserves the canonical odd modulus. -/
theorem oddModulus_scale {c : K} (hc : c ≠ 0) (D : K[X]) :
    oddModulus (C c * D) = oddModulus D :=
  monicCoordinates_scale hc D D

omit [Fintype K] [CharP K 2] in
/-- Common scalar multiplication preserves the canonical inverse. -/
theorem oddInverse_scale {c : K} (hc : c ≠ 0) (E D : K[X]) :
    oddInverse (C c * E) (C c * D) = oddInverse E D := by
  unfold oddInverse
  rw [monicCoordinates_scale hc, oddModulus_scale hc]

/-- The actual sign decomposition, independent of monicity of the input. -/
theorem muK_eq_canonicalPrimePowerSign_of_squarefree {E D : K[X]} (hD : D ≠ 0)
    (hGsf : Squarefree (E ^ 2 + X * D ^ 2)) :
    muK (E ^ 2 + X * D ^ 2) =
      Char2Chowla.Part1.signZ2
        (((E ^ 2 + X * D ^ 2).natDegree : ZMod 2) + infinityTrace E D +
          ∑ P ∈ irredSuppK (oddModulus D),
            trK (phiPK (oddModulus D) (C D.leadingCoeff⁻¹ * E) (oddInverse E D) P)) := by
  obtain ⟨c, hc, hm, hsf, hmu⟩ := exists_monic_frobScaling hGsf
  have hd : C c * D ≠ 0 := mul_ne_zero (C_ne_zero.mpr hc) hD
  have hdeg :
      ((C c * E) ^ 2 + X * (C c * D) ^ 2).natDegree =
        (E ^ 2 + X * D ^ 2).natDegree := by
    rw [scaled_frobCoordinates, natDegree_C_mul (pow_ne_zero 2 hc)]
  have h := muK_eq_canonicalPrimePowerSign hd hm hsf
  rw [hmu, hdeg, infinityTrace_scale hc, oddModulus_scale hc,
    monicCoordinates_scale hc, oddInverse_scale hc] at h
  exact h

/-- The absolute phase bit excludes the degree sign. -/
noncomputable def arithmeticPhase (E D : K[X]) : ZMod 2 :=
  infinityTrace E D +
    ∑ P ∈ irredSuppK (oddModulus D),
      trK (phiPK (oddModulus D) (C D.leadingCoeff⁻¹ * E) (oddInverse E D) P)

theorem muK_eq_arithmeticPhaseSign {E D : K[X]} (hD : D ≠ 0)
    (hGsf : Squarefree (E ^ 2 + X * D ^ 2)) :
    muK (E ^ 2 + X * D ^ 2) =
      Char2Chowla.Part1.signZ2
        (((E ^ 2 + X * D ^ 2).natDegree : ZMod 2) + arithmeticPhase E D) := by
  simpa only [arithmeticPhase, add_assoc] using
    muK_eq_canonicalPrimePowerSign_of_squarefree hD hGsf

private theorem degSign (n : ℕ) :
    (-1 : ℤ) ^ n = Char2Chowla.Part1.signZ2 (n : ZMod 2) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h : ((k + k : ℕ) : ZMod 2) = 0 := by
      rw [Nat.cast_add, CharTwo.add_self_eq_zero]
    rw [h, Char2Chowla.Part1.signZ2_zero, ← two_mul, pow_mul]
    norm_num
  · have h : ((2 * k + 1 : ℕ) : ZMod 2) = 1 := by
      rw [Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide,
        zero_mul, zero_add, Nat.cast_one]
    rw [h, Char2Chowla.Part1.signZ2_one, pow_succ, pow_mul]
    norm_num

private theorem moebius_eq_muK_of_squarefree {L : Type*} [Field L] {G : L[X]}
    (hsf : Squarefree G) :
    UniqueFactorizationMonoid.moebius G = muK G := by
  classical
  rw [hsf.moebius_eq]
  simp only [muK, hsf, ↓reduceIte]
  congr 1
  have hcard : ∀ {s t : Multiset L[X]}, Multiset.Rel Associated s t →
      s.card = t.card := by
    intro s t h
    induction h with
    | zero => rfl
    | cons _ _ ih => simp [ih]
  exact hcard (UniqueFactorizationMonoid.factors_unique
    (fun p hp => UniqueFactorizationMonoid.irreducible_of_factor p hp)
    (fun p hp => UniqueFactorizationMonoid.irreducible_of_normalized_factor p hp)
    ((UniqueFactorizationMonoid.factors_prod hsf.ne_zero).trans
      (UniqueFactorizationMonoid.prod_normalizedFactors hsf.ne_zero).symm))

/-- The actual arithmetic phase recovers the signed discriminant modulo eight
for every monic integer lift of a squarefree binary Frobenius split. -/
theorem signedDisc_mod8_eq_arithmeticPhase {F : ℤ[X]} (hFm : F.Monic)
    {E D : (ZMod 2)[X]} (hD : D ≠ 0)
    (hsplit : F.map (Int.castRingHom (ZMod 2)) = E ^ 2 + X * D ^ 2)
    (hsf : Squarefree (E ^ 2 + X * D ^ 2)) :
    (Char2Chowla.Part13.signedDisc F : ZMod 8) =
      if arithmeticPhase E D = 0 then 1 else 5 := by
  have hsf' : Squarefree (F.map (Int.castRingHom (ZMod 2))) := hsplit ▸ hsf
  have hmod := Char2Chowla.Part13.stickelberger_swan_mod8_unconditional F hFm hsf'
  have hsign := Char2Chowla.Part13.stickelberger_moebius_from_signedDisc_mod8 F hFm hsf'
  have hdeg : F.natDegree = (E ^ 2 + X * D ^ 2).natDegree := by
    rw [← hsplit]
    exact (hFm.natDegree_map _).symm
  rw [hsplit, hdeg] at hsign
  have hmu := moebius_eq_muK_of_squarefree hsf
  rw [hmu, muK_eq_arithmeticPhaseSign hD hsf, degSign, Char2Chowla.Part1.signZ2_add] at hsign
  have hh (a b : ZMod 2) : (Char2Chowla.Part1.signZ2 a *
      Char2Chowla.Part1.signZ2 b) * Char2Chowla.Part1.signZ2 a =
      Char2Chowla.Part1.signZ2 b := by
    rw [← Char2Chowla.Part1.signZ2_add, ← Char2Chowla.Part1.signZ2_add]
    congr 1
    rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]
  rw [hh] at hsign
  unfold Char2Chowla.Part1.signZ2 at hsign
  by_cases hbit : arithmeticPhase E D = 0
  · rw [ite_eq_left hbit]
    by_contra h
    simp [h, hbit] at hsign
  · rw [ite_eq_right hbit]
    have hin : (Char2Chowla.Part13.signedDisc F : ZMod 8) ≠ 1 := by
      intro h
      simp [h, hbit] at hsign
    split_ifs at hmod with hp
    · exact (hin hmod).elim
    · exact hmod

open SuperPolyChar2.Part50FiniteBridge in
/-- The true Möbius sign with each finite term replaced by its explicit
prime-power zero-carry formula. The infinity term remains the genuine
upstream residue until evaluated on reversed coordinates. -/
theorem muK_eq_explicitFiniteSigns {E D : K[X]} (hD : D ≠ 0)
    (hGsf : Squarefree (E ^ 2 + X * D ^ 2)) :
    muK (E ^ 2 + X * D ^ 2) =
      Char2Chowla.Part1.signZ2
        (((E ^ 2 + X * D ^ 2).natDegree : ZMod 2) + infinityTrace E D +
          ∑ P ∈ irredSuppK (oddModulus D),
            finitePrimePowerCRTBit (oddModulus D) (C D.leadingCoeff⁻¹ * E)
              (oddInverse E D) P) := by
  rw [muK_eq_canonicalPrimePowerSign_of_squarefree hD hGsf]
  congr 2
  exact Finset.sum_congr rfl (fun _ hP =>
    (finitePrimePowerCRTBit_eq_phiPK (oddModulus_monic hD) hP).symm)

open SuperPolyChar2.Part50FiniteBridge in
/-- Supply the genuinely evaluated infinity bit to obtain the combined sign. -/
theorem muK_eq_explicitPhase_of_infinityTrace {E D : K[X]} (hD : D ≠ 0)
    (hGsf : Squarefree (E ^ 2 + X * D ^ 2)) {i : ZMod 2}
    (hi : infinityTrace E D = i) :
    muK (E ^ 2 + X * D ^ 2) =
      Char2Chowla.Part1.signZ2
        (((E ^ 2 + X * D ^ 2).natDegree : ZMod 2) + i +
          ∑ P ∈ irredSuppK (oddModulus D),
            finitePrimePowerCRTBit (oddModulus D) (C D.leadingCoeff⁻¹ * E)
              (oddInverse E D) P) := by
  rw [muK_eq_explicitFiniteSigns hD hGsf, hi]

omit [Fintype K] [CharP K 2] in
/-- The zero-derivative squarefree case is a unit and has sign one. -/
theorem muK_square_of_squarefree {E : K[X]} (h : Squarefree (E ^ 2)) :
    muK (E ^ 2) = 1 := by
  classical
  have hE : IsUnit E := h E (by simp [sq])
  have hfac := UniqueFactorizationMonoid.normalizedFactors_of_isUnit (hE.pow 2)
  simp [muK, h, hfac]

open SuperPolyChar2.Part50InfinityBridge in
/-- The wild infinity bit, with the fixed degree carry retained and the
odd-degree reciprocal coordinate correction included. -/
noncomputable def wildInfinityTrace (E D : K[X]) (m d e : ℕ) : ZMod 2 :=
  let G := E ^ 2 + X * D ^ 2
  trK (evenInfinityResidue e E.reverse D.reverse +
    (m : K) * oddInfinityResidue e E.reverse D.reverse +
    (m : K) * (1 + (d : K))) +
    (if cnConst G.natDegree = 1 then trK (1 : K) else 0)

omit [Fintype K] in
open SuperPolyChar2.Part50InfinityBridge in
/-- Exact evaluation of the arithmetic infinity bit at an even degree of the
original polynomial. The parity of the leading Frobenius coordinate is
kept in the coefficient `(m : K)`, so the wild odd case is not discarded. -/
theorem infinityTrace_eq_wildInfinityTrace {E D : K[X]} (m d e : ℕ)
    (hE : E ≠ 0) (hD : D ≠ 0)
    (hm : E.natDegree = m) (hd : D.natDegree = d) (hrel : m = d + e + 1) :
    infinityTrace E D = wildInfinityTrace E D m d e := by
  dsimp only [infinityTrace, wildInfinityTrace]
  rw [swan_infinity_residue_exact E D m d e hE hD hm hd hrel]
  rfl

open SuperPolyChar2.Part50FiniteBridge in
/-- Actual Möbius sign of a squarefree split with even-degree top term:
every finite prime-power residue and the even/odd reciprocal contribution
at infinity appear in their explicit arithmetic forms. -/
theorem muK_eq_explicitSwanPhase {E D : K[X]} (m d e : ℕ)
    (hE : E ≠ 0) (hD : D ≠ 0)
    (hm : E.natDegree = m) (hd : D.natDegree = d) (hrel : m = d + e + 1)
    (hsf : Squarefree (E ^ 2 + X * D ^ 2)) :
    muK (E ^ 2 + X * D ^ 2) =
      Char2Chowla.Part1.signZ2
        (((E ^ 2 + X * D ^ 2).natDegree : ZMod 2) + wildInfinityTrace E D m d e +
          ∑ P ∈ irredSuppK (oddModulus D),
            finitePrimePowerCRTBit (oddModulus D) (C D.leadingCoeff⁻¹ * E)
              (oddInverse E D) P) :=
  muK_eq_explicitPhase_of_infinityTrace hD hsf
    (infinityTrace_eq_wildInfinityTrace m d e hE hD hm hd hrel)

omit [Fintype K] in
/-- At odd degree of the original polynomial the infinity contribution is
constant in the even coordinate, with the usual degree carry. -/
theorem infinityTrace_eq_oddDegree {E D : K[X]} (hD : D ≠ 0)
    (h : E.natDegree ≤ D.natDegree) :
    infinityTrace E D = trK (D.natDegree : K) +
      (if cnConst (E ^ 2 + X * D ^ 2).natDegree = 1 then trK (1 : K) else 0) := by
  by_cases hzero : D.natDegree = 0
  · have hE : E.natDegree = 0 := by omega
    have hd' : D.derivative = 0 := by
      rw [eq_C_of_natDegree_eq_zero hzero, derivative_C]
    have he' : E.derivative = 0 := by
      rw [eq_C_of_natDegree_eq_zero hE, derivative_C]
    simp [infinityTrace, numPsiK, hd', he', hzero]
  · let c := D.leadingCoeff⁻¹
    have hc : c ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hD)
    have hd' : (C c * D).natDegree = D.natDegree := natDegree_C_mul hc
    have he' : (C c * E).natDegree = E.natDegree := natDegree_C_mul hc
    have hdn : (C c * D).Monic := oddModulus_monic hD
    have ho := oddInfResK_eq (by omega) (show (C c * E).natDegree ≤ D.natDegree by omega)
      hdn hd'
    have hdeg : ((C c * E) ^ 2 + X * (C c * D) ^ 2).natDegree =
        (E ^ 2 + X * D ^ 2).natDegree := by
      rw [scaled_frobCoordinates, natDegree_C_mul (pow_ne_zero 2 hc)]
    rw [← infinityTrace_scale hc E D]
    dsimp only [infinityTrace]
    rw [ho, hdeg]

/-- The formula evaluated at either the wild or the regular infinity place. -/
noncomputable def explicitInfinityTrace (E D : K[X]) : ZMod 2 :=
  if D.natDegree < E.natDegree then
    wildInfinityTrace E D E.natDegree D.natDegree (E.natDegree - D.natDegree - 1)
  else
    trK (D.natDegree : K) +
      (if cnConst (E ^ 2 + X * D ^ 2).natDegree = 1 then trK (1 : K) else 0)

omit [Fintype K] in
theorem infinityTrace_eq_explicitInfinityTrace {E D : K[X]} (hD : D ≠ 0) :
    infinityTrace E D = explicitInfinityTrace E D := by
  unfold explicitInfinityTrace
  by_cases h : D.natDegree < E.natDegree
  · rw [ite_eq_left h]
    have hE : E ≠ 0 := by
      intro hz
      rw [hz, natDegree_zero] at h
      omega
    exact infinityTrace_eq_wildInfinityTrace _ _ _ hE hD rfl rfl (by omega)
  · rw [ite_eq_right h]
    exact infinityTrace_eq_oddDegree (E := E) hD (Nat.le_of_not_gt h)

open scoped Classical in
open SuperPolyChar2.Part50FiniteBridge in
/-- Complete phase evaluation, with nonsquarefree polynomials and the
zero-derivative case treated separately, for any characteristic-two finite
coefficient field. -/
theorem muK_eq_explicitSwanPhase_all (E D : K[X]) :
    muK (E ^ 2 + X * D ^ 2) =
      if Squarefree (E ^ 2 + X * D ^ 2) then
        if D = 0 then 1 else
          Char2Chowla.Part1.signZ2
            (((E ^ 2 + X * D ^ 2).natDegree : ZMod 2) + explicitInfinityTrace E D +
              ∑ P ∈ irredSuppK (oddModulus D),
                finitePrimePowerCRTBit (oddModulus D) (C D.leadingCoeff⁻¹ * E)
                  (oddInverse E D) P)
      else 0 := by
  split_ifs with hsf hD
  · subst D
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at hsf ⊢
    exact muK_square_of_squarefree hsf
  · exact muK_eq_explicitPhase_of_infinityTrace hD hsf
      (infinityTrace_eq_explicitInfinityTrace hD)
  · exact muK_of_not_squarefree hsf

end SuperPolyChar2.Part50SwanBridge
