import SuperPolyChar2.Part56NativeGenericGroup
import SuperPolyChar2.Part56NativeGenericSubstitution
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-! # The actual generic point P−Fr(P) is affine and has the certified x-map -/
namespace SuperPolyChar2.Part56NativeGenericBaseDegree

open WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
open Part56NativeGenericGroup Part56NativeGenericSubstitution
open Part56NativeDegreeAggregate Part56NativeKummerPrimitive
open scoped Classical Polynomial

variable {K L : Type*} [Field K] [Field L] [Fintype K]
  [CharP K 2] [CharP L 2] [Algebra K L] [Algebra (RatFunc K) L]
  [IsScalarTower K (RatFunc K) L]

noncomputable def abscissa : L := (polyToExtension : K[X] →+* L) Polynomial.X

omit [Fintype K] [CharP K 2] [CharP L 2] [Algebra K L] [IsScalarTower K (RatFunc K) L] in
theorem abscissa_eq : (abscissa (K:=K) : L) = algebraMap (RatFunc K) L RatFunc.X := by
  simp [abscissa,polyToExtension,RatFunc.algebraMap_X]

omit [Fintype K] [CharP K 2] [CharP L 2] [Algebra K L] [IsScalarTower K (RatFunc K) L] in
theorem abscissa_ne_zero : (abscissa (K:=K) : L) ≠ 0 := by
  rw [abscissa_eq]
  exact (map_ne_zero (algebraMap (RatFunc K) L)).mpr RatFunc.X_ne_zero

omit [CharP K 2] [CharP L 2] [Algebra K L] [IsScalarTower K (RatFunc K) L] in
theorem abscissa_ne_pow (r : ℕ) (hq : Fintype.card K=2^(r+1)) :
    (abscissa (K:=K) : L) ≠ (abscissa (K:=K))^(2^(r+1)) := by
  let E : K[X] →+* L := polyToExtension
  change E Polynomial.X ≠ (E Polynomial.X)^(2^(r+1))
  rw [←map_pow]
  intro h
  have I : Function.Injective E :=
    (algebraMap (RatFunc K) L).injective.comp (RatFunc.algebraMap_injective K)
  have D : (Polynomial.X : K[X])^(2^(r+1)) - Polynomial.X ≠ 0 := by
    rw [←hq]; exact Polynomial.X_pow_sub_X_ne_zero Fintype.one_lt_card
  exact D (sub_eq_zero.mpr (I h).symm)

/-- A genuine group difference of the two actual generic curve
points. This requires only the Artin–Schreier ordinate in the
extension; the second projective coordinate is 1, not infinity. -/
theorem generic_sub_frob_xRep (c : K) (r : ℕ)
    (hq : Fintype.card K=2^(r+1)) (z : L)
    (hz : z^2+z=(abscissa (K:=K) : L)+algebraMap K L c/(abscissa (K:=K))^2) :
    let P := genericPoint c (abscissa (K:=K)) z (abscissa_ne_zero (K:=K)) hz
    (P-act c (relativeFrob (r+1) hq) P).xRep =
      ![algebraMap (RatFunc K) L (frobRational c r),1] := by
  dsimp only
  let x : L := abscissa (K:=K)
  let W := ordinaryOver (L:=L) c
  let P := genericPoint c x z (abscissa_ne_zero (K:=K)) hz
  have hne : x ≠ x^(2^(r+1)) := abscissa_ne_pow r hq
  have eqc : polyToExtension (Polynomial.C c) = algebraMap K L c := by
    simp [polyToExtension,RatFunc.algebraMap_C,←RatFunc.algebraMap_eq_C,
      ←IsScalarTower.algebraMap_apply K (RatFunc K) L]
  have hsub :
      algebraMap (RatFunc K) L (frobRational c r) =
        W.addX x (x^(2^(r+1)))
          (W.slope x (x^(2^(r+1))) (x*z)
            (W.negY (x^(2^(r+1))) ((x*z)^(2^(r+1))))) := by
    apply generic_frobenius_minus_id c r hq W
      (by simp [W,ordinaryCurve,WeierstrassCurve.baseChange,WeierstrassCurve.map])
      (by simp [W,ordinaryCurve,WeierstrassCurve.baseChange,WeierstrassCurve.map])
      (by simp [W,ordinaryCurve,WeierstrassCurve.baseChange,WeierstrassCurve.map]) z
    simpa only [eqc,abscissa] using hz
  change (P-act c (relativeFrob (r+1) hq) P).xRep = _
  unfold P Part56NativeGenericGroup.genericPoint act
  rw [sub_eq_add_neg,Point.map_some,neg_some]
  simp only [relativeFrob_apply]
  rw [add_of_X_ne hne,xRep_some,hsub]

end SuperPolyChar2.Part56NativeGenericBaseDegree
#print axioms SuperPolyChar2.Part56NativeGenericBaseDegree.generic_sub_frob_xRep