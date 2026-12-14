import SuperPolyChar2.Part50SwanBridge

/-!
# Actual non-monic conductor phases (S104 P1)

Both coordinates must be scaled simultaneously in passing from the
physical conductor to its monic representative. The finite-place cube
has homogeneous numerator and denominator of the same weight, including
the zero-pole rule.
-/
namespace SuperPolyChar2.Part64

open Polynomial Finset UniqueFactorizationMonoid
open Char2Chowla.Part27a1 Char2Chowla.Part27a3A
open SuperPolyChar2.Part50SwanBridge
open scoped Classical

noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

omit [Fintype K] [CharP K 2] in
theorem goldbachEvenRow_factors_scale {c : K} {D : K[X]} (hc : c ≠ 0) (hD : D ≠ 0) :
    normalizedFactors (C c*D) = normalizedFactors D := by
  rw [normalizedFactors_mul (C_ne_zero.mpr hc) hD,
    normalizedFactors_of_isUnit (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)),zero_add]

omit [Fintype K] [CharP K 2] in
theorem goldbachEvenRow_oddModulus_support {D : K[X]} (hD : D ≠ 0) :
    irredSuppK (oddModulus D) = irredSuppK D ∧
      sqfreePartK (oddModulus D) = sqfreePartK D ∧ sqfullPartK (oddModulus D) = sqfullPartK D := by
  have hc : D.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hD)
  have heq := goldbachEvenRow_factors_scale hc hD
  simp [oddModulus,irredSuppK,sqfreePartK,sqfullPartK,multK,heq]

private theorem goldbachEvenRow_cube_scaling {L : Type*} [Field L] {s : L}
    (hs : s ≠ 0) (a b t d : L) :
    (s*b+t*(s*d))^3/((s*d)^2*(s*a+t^2*(s*b))) =
      (b+t*d)^3/(d^2*(a+t^2*b)) := by
  calc
    _ = (s^3*((b+t*d)^3))/(s^3*(d^2*(a+t^2*b))) := by congr 1 <;> ring
    _ = _ := mul_div_mul_left _ _ (pow_ne_zero _ hs)

/-- The one-prime numerator and denominator computed with the actual
non-monic conductor agree with those computed in the simultaneously
normalized finite dictionary. -/
theorem goldbachEvenRow_localPhase_scale (P D E : K[X]) {c : K} (hc : c ≠ 0)
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] :
    localPhiSimpleK P (C c*D) (split0K (C c*E)) (split1K (C c*E)) =
      localPhiSimpleK P D (split0K E) (split1K E) := by
  let s : AdjoinRoot P := AdjoinRoot.mk P (C (sqrtK c))
  have hs : s ≠ 0 :=
    ((isUnit_C.mpr (isUnit_iff_ne_zero.mpr ((sqrtK_eq_zero_iff c).not.mpr hc))).map
      (AdjoinRoot.mk P)).ne_zero
  simp only [localPhiSimpleK,dLocalK,split0K_C_mul,split1K_C_mul,map_mul]
  apply congrArg (trEF2 P)
  exact goldbachEvenRow_cube_scaling hs _ _ _ _

private theorem goldbachEvenRow_chiAux_scale (P D E : K[X]) {c : K} (hc : c ≠ 0)
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] :
    chiMultiPKaux P (C c*D) {0} (splitPairK (C c*E)) =
      chiMultiPKaux P D {0} (splitPairK E) := by
  have hSet : poleSetK P ({0}:Finset K[X]) = ({0}:Finset (AdjoinRoot P)) := by
    simp [poleSetK,etaLocalK]
  have hMul : P ∣ C c*E ↔ P ∣ E := by
    constructor
    · intro hd
      have h := dvd_mul_of_dvd_right hd (C c⁻¹)
      rwa [←mul_assoc,←map_mul,inv_mul_cancel₀ hc,map_one,one_mul] at h
    · exact fun hd => dvd_mul_of_dvd_right hd _
  have hGate : poleCoordK P (splitPairK (C c*E)) ∈ poleSetK P {0} ↔
      poleCoordK P (splitPairK E) ∈ poleSetK P {0} := by
    simp only [hSet,mem_singleton,poleCoordK_eq_zero_iff,frobNormMapK_splitPairK,hMul]
  simp only [chiMultiPKaux,hGate,sum_singleton,split0K_zero,split1K_zero,add_zero]
  simp only [splitPairK]
  rw [goldbachEvenRow_localPhase_scale P D E hc]

/-- Exact equality of finite gates as well as the cubic signs when the
two physical coordinates are scaled by the same unit. -/
theorem goldbachEvenRow_chi_scale (P D E : K[X]) {c : K} (hc : c ≠ 0) :
    chiMultiPK (C c*D) {0} P (splitPairK (C c*E)) =
      chiMultiPK D {0} P (splitPairK E) := by
  by_cases hP : Irreducible P
  · let _ : Fact (Irreducible P) := ⟨hP⟩
    let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
    let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
    simp only [chiMultiPK,dite_eq_left hP]
    exact goldbachEvenRow_chiAux_scale P D E hc
  · simp only [chiMultiPK,dite_eq_right hP]

end
end SuperPolyChar2.Part64
