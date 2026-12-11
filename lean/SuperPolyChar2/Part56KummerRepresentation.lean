import SuperPolyChar2.Part56PointKummer

/-! # From actual x-representatives to their canonical rational pairs -/
namespace SuperPolyChar2.Part56PointKummer
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open Part56CanonicalKummer
open scoped Classical WeierstrassCurve
noncomputable section

variable {K L : Type*} [Field K] [Field L] [Algebra (RatFunc K) L]

theorem represents_at_infinity (c : K) (P : Point (targetCurve (L:=L) c))
    (h0 : P.xRep 0=1) (h1 : P.xRep 1=0) :
    Represents c none P := by
  exact ⟨1,one_ne_zero,by simp [pair,h0],by simp [pair,h1]⟩

theorem represents_affine (c : K) (P : Point (targetCurve (L:=L) c))
    (f : RatFunc K) (h0 : P.xRep 0=algebraMap (RatFunc K) L f) (h1 : P.xRep 1=1) :
    Represents c (some f) P := by
  let den : L := liftPoly f.denom
  have dn : den≠0 := by
    simpa [den,liftPoly] using (algebraMap (RatFunc K) L).injective.ne
      (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero f))
  refine ⟨den,dn,?_,by simp [pair,den,h1]⟩
  change liftPoly f.num = den*P.xRep 0
  rw [h0,mul_comm]
  apply (div_eq_iff dn).mp
  have H := congrArg (algebraMap (RatFunc K) L) (RatFunc.num_div_denom f)
  change (algebraMap (RatFunc K) L) ((algebraMap K[X] (RatFunc K)) f.num) /
    (algebraMap (RatFunc K) L) ((algebraMap K[X] (RatFunc K)) f.denom) =
    (algebraMap (RatFunc K) L) f
  simpa only [map_div₀] using H

/-- Coordinates fixed by a field automorphism descend to a rational
Kummer pair when the affine first coordinate is in the given subfield. -/
theorem exists_representation (c : K) (P : Point (targetCurve (L:=L) c))
    (h : ∃ f : RatFunc K, algebraMap (RatFunc K) L f=P.xRep 0) :
    ∃ x : Option (RatFunc K), Represents c x P := by
  cases P with
  | zero => exact ⟨none,represents_at_infinity c _ rfl rfl⟩
  | some x y hp =>
    obtain ⟨f,hf⟩ := h
    exact ⟨some f,represents_affine c _ f hf.symm rfl⟩

end
end SuperPolyChar2.Part56PointKummer
#print axioms SuperPolyChar2.Part56PointKummer.represents_affine
#print axioms SuperPolyChar2.Part56PointKummer.exists_representation
