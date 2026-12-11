import SuperPolyChar2.Part56NativeKummerPrimitive
import Mathlib.FieldTheory.Finite.Basic

/-! # Galois involution and Frobenius on the actual affine point group -/
namespace SuperPolyChar2.Part56NativeGenericGroup

open WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
open Part56NativeKummerPrimitive
open scoped Classical WeierstrassCurve

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable [CharP L 2]

/-- The genuine relative Frobenius endomorphism on scalars:
the 2^r power ring hom fixes K when #K=2^r. -/
def relativeFrob [Fintype K] (r : ℕ) (hq : Fintype.card K=2^r) : L →ₐ[K] L where
  toRingHom := iterateFrobenius L 2 r
  commutes' a := by
    change (algebraMap K L a)^(2^r)=algebraMap K L a
    rw [←map_pow,←hq,FiniteField.pow_card]

theorem relativeFrob_apply [Fintype K] (r : ℕ) (hq : Fintype.card K=2^r) (x : L) :
    relativeFrob (L:=L) r hq x=x^(2^r) := rfl

abbrev ordinaryOver (c : K) : WeierstrassCurve.Affine L :=
  (ordinaryCurve c).baseChange L

/-- A generic Artin–Schreier ordinate gives an actual nonsingular
point on the base-changed ordinary Kloosterman curve. -/
theorem generic_nonsingular (c : K) (x z : L) (hx : x≠0)
    (hz : z^2+z=x+algebraMap K L c/x^2) :
    (ordinaryOver (L:=L) c).Nonsingular x (x*z) := by
  rw [nonsingular_iff',equation_iff]
  have H : x^2*(x+algebraMap K L c/x^2)=x^3+algebraMap K L c := by field_simp
  have E : (x*z)^2+x*(x*z)=x^2*(z^2+z) := by ring
  have two : (2:L)=0 := CharP.cast_eq_zero L 2
  simp [ordinaryOver,ordinaryCurve,WeierstrassCurve.baseChange,WeierstrassCurve.map,
    two,E,hz,H,hx]

noncomputable def genericPoint (c : K) (x z : L) (hx : x≠0)
    (hz : z^2+z=x+algebraMap K L c/x^2) :
    (ordinaryOver (L:=L) c).Point :=
  .some x (x*z) (generic_nonsingular c x z hx hz)

noncomputable def act (c : K) (e : L →ₐ[K] L) :
    (ordinaryOver (L:=L) c).Point →+ (ordinaryOver (L:=L) c).Point :=
  Point.map (W':=ordinaryCurve c) e

omit [CharP L 2] in
theorem act_xRep (c : K) (e : L →ₐ[K] L) (P : (ordinaryOver (L:=L) c).Point) (i : Fin 2) :
    (act c e P).xRep i=e (P.xRep i) := by
  cases P <;> fin_cases i <;> simp [act,Point.map,xRep]

/-- The Artin–Schreier involution fixes x and changes z by one, so it
acts by group negation on the actual generic point. -/
theorem involution_genericPoint (c : K) (σ : L →ₐ[K] L) (x z : L)
    (hx : x≠0) (hz : z^2+z=x+algebraMap K L c/x^2)
    (sx : σ x=x) (sz : σ z=z+1) :
    act c σ (genericPoint c x z hx hz) = -genericPoint c x z hx hz := by
  unfold genericPoint act
  rw [Point.map_some,neg_some,some.injEq]
  refine ⟨sx,?_⟩
  simp [map_mul,sx,sz,negY,ordinaryOver,ordinaryCurve,WeierstrassCurve.baseChange,
    WeierstrassCurve.map,CharTwo.neg_eq,sub_eq_add_neg,mul_add]

/-- Commutation is on group points, not merely on x-coordinates. -/
theorem act_commute_frob [Fintype K] (c : K) (σ : L →ₐ[K] L)
    (r : ℕ) (hq : Fintype.card K=2^r) (P : (ordinaryOver (L:=L) c).Point) :
    act c σ (act c (relativeFrob r hq) P) =
      act c (relativeFrob r hq) (act c σ P) := by
  unfold act
  rw [Point.map_map,Point.map_map]
  have H : σ.comp (relativeFrob r hq) = (relativeFrob r hq).comp σ := by
    ext a
    simp [relativeFrob_apply,map_pow]
  rw [H]

/-- Every actual generic [m]P+[n]Fr(P), including the point at
infinity, has invariant x-representative. -/
theorem generic_xRep_fixed [Fintype K] (c : K) (σ : L →ₐ[K] L)
    (r : ℕ) (hq : Fintype.card K=2^r) (x z : L)
    (hx : x≠0) (hz : z^2+z=x+algebraMap K L c/x^2)
    (sx : σ x=x) (sz : σ z=z+1) (m n : ℤ) (i : Fin 2) :
    let P := genericPoint c x z hx hz
    let Q := m • P + n • act c (relativeFrob r hq) P
    σ (Q.xRep i)=Q.xRep i := by
  dsimp only
  let P := genericPoint c x z hx hz
  let Q := m • P + n • act c (relativeFrob r hq) P
  change σ (Q.xRep i)=Q.xRep i
  have H : act c σ P = -P := involution_genericPoint c σ x z hx hz sx sz
  have Hq : act c σ Q = -Q := by
    dsimp [Q]
    rw [map_add,map_zsmul,map_zsmul,act_commute_frob c σ r hq,H,map_neg,
      zsmul_neg,zsmul_neg,neg_add]
  rw [←act_xRep c σ Q i,Hq,xRep_neg]


/-- The Frobenius group endomorphism's affine x-coordinate on the
generic point is the actual power x^q, not a degree proxy. -/
theorem frobenius_genericPoint_xRep [Fintype K] (c : K) (r : ℕ)
    (hq : Fintype.card K=2^r) (x z : L)
    (hx : x≠0) (hz : z^2+z=x+algebraMap K L c/x^2) :
    (act c (relativeFrob r hq) (genericPoint c x z hx hz)).xRep = ![x^(2^r),1] := by
  funext i
  rw [act_xRep,relativeFrob_apply]
  fin_cases i <;> simp [genericPoint]

end SuperPolyChar2.Part56NativeGenericGroup
#print axioms SuperPolyChar2.Part56NativeGenericGroup.generic_xRep_fixed
#print axioms SuperPolyChar2.Part56NativeGenericGroup.frobenius_genericPoint_xRep
