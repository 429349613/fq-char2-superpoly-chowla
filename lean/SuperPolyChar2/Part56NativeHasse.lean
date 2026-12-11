import SuperPolyChar2.Part56GenericDegreeAssembly
import SuperPolyChar2.Part56KummerRepresentation
import SuperPolyChar2.Part56NativeASInvolution
import SuperPolyChar2.Part56NativeGenericBaseDegree

/-! # Native degree proof of the binary-characteristic Kloosterman bound -/
namespace SuperPolyChar2.Part56NativeHasse
open Polynomial WeierstrassCurve
open Part56KloostermanCurve Part56NativeKummerPrimitive Part56NativeASField
open Part56NativeASInvolution Part56NativeGenericGroup Part56NativeGenericBaseDegree
open Part56PointKummer Part56GenericDegreeAssembly Part56NativeDegreeAggregate
open scoped Classical WeierstrassCurve
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

omit [Fintype K] in
private theorem ordinary_discriminant (c : K) : (ordinaryCurve c).Δ=c := by
  have h2 : (2:K)=0 := CharP.cast_eq_zero _ 2
  have h4 : (4:K)=0 := by linear_combination 2*h2
  simp [ordinaryCurve,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
    WeierstrassCurve.b₆,WeierstrassCurve.b₈,h2,h4,CharTwo.neg_eq,sub_eq_add_neg]

private def transportPoint {L : Type*} [Field L] {W W' : WeierstrassCurve L}
    (e : W=W') : WeierstrassCurve.Affine.Point W ≃+ WeierstrassCurve.Affine.Point W' := by
  cases e
  exact AddEquiv.refl _

private theorem transport_xRep {L : Type*} [Field L] {W W' : WeierstrassCurve L}
    (e : W=W') (P : WeierstrassCurve.Affine.Point W) (i : Fin 2) :
    (transportPoint e P).xRep i=P.xRep i := by
  cases e
  rfl

/-- Sharp Kloosterman bound by the actual Frobenius endomorphism degree,
using the native quadratic function field and Kummer addition. -/
theorem sharp_nonzero (r : ℕ) (hq : Fintype.card K=2^(r+1))
    {a b : K} (ha : a≠0) (hb : b≠0) :
    |(kloosterman a b:ℝ)|≤2*Real.sqrt (Fintype.card K:ℝ) := by
  let c := a*b
  let L := Extension c
  let E : RatFunc K →+* L := algebraMap (RatFunc K) L
  have hc : c≠0 := mul_ne_zero ha hb
  let : (ordinaryCurve c).IsElliptic := ⟨by rw [ordinary_discriminant]; exact isUnit_iff_ne_zero.mpr hc⟩
  let : (targetCurve (L:=L) c).IsElliptic := by
    change (ordinaryCurve _).IsElliptic
    exact ⟨by rw [ordinary_discriminant]
              exact isUnit_iff_ne_zero.mpr (by
                change E (RatFunc.C c) ≠ 0
                intro hzero
                apply hc
                apply RatFunc.C_injective
                simpa using E.injective (hzero.trans E.map_zero.symm))⟩
  let x : L := abscissa (K:=K)
  let z : L := ordinate c
  have hx : x≠0 := abscissa_ne_zero (K:=K)
  have eqx : x=E RatFunc.X := abscissa_eq
  have hz : z^2+z=x+algebraMap K L c/x^2 := by
    have H := root_relation c
    change z^2+z=E (rhs c) at H
    rw [H,eqx]
    unfold rhs
    rw [map_add,map_div₀,map_pow]
    rfl
  let P₀ := genericPoint c x z hx hz
  let Q₀ := act c (relativeFrob (r+1) hq) P₀
  have curve_e : ordinaryOver (L:=L) c = targetCurve (L:=L) c := by
    have h_c : liftPoly (C c) = algebraMap K L c := by
      simp [liftPoly,RatFunc.algebraMap_C,←RatFunc.algebraMap_eq_C,
        ←IsScalarTower.algebraMap_apply K (RatFunc K) L]
    ext <;> simp [ordinaryOver,targetCurve,ordinaryCurve,WeierstrassCurve.baseChange,
      WeierstrassCurve.map,h_c]
  let T := transportPoint curve_e
  let P := T P₀
  let Q := T Q₀
  have transport_comb (m n : ℤ) : m • P+n • Q=T (m • P₀+n • Q₀) := by
    simp [P,Q]
  have coords_comb (m n : ℤ) (i : Fin 2) :
      (m • P+n • Q).xRep i=(m • P₀+n • Q₀).xRep i := by
    rw [transport_comb]
    exact transport_xRep curve_e _ _
  let σ : L →ₐ[K] L := (conjugation c).toAlgHom.restrictScalars K
  have σx : σ x=x := by rw [eqx]; exact (conjugation c).commutes _
  have σz : σ z=z+1 := conjugation_ordinate c
  have all (m n : ℤ) : ∃ v : Option (RatFunc K), Represents c v (m • P+n • Q) := by
    apply exists_representation
    rw [coords_comb]
    apply (conjugation_fixed_iff c _).mp
    exact generic_xRep_fixed c σ (r+1) hq x z hx hz σx σz m n 0
  have e0 : Represents c none ((0:ℤ) • P+(0:ℤ) • Q) := by
    rw [zero_zsmul,zero_zsmul,zero_add]
    exact represents_at_infinity c _ rfl rfl
  have e1 : Represents c (some (algebraMap K[X] (RatFunc K) X)) ((1:ℤ) • P+(0:ℤ) • Q) := by
    rw [one_zsmul,zero_zsmul,add_zero]
    apply represents_affine c _ _
    · rw [show P=T P₀ from rfl,show (T P₀).xRep 0=P₀.xRep 0 from transport_xRep curve_e _ _]
      rfl
    · exact (transport_xRep curve_e P₀ 1).trans rfl
  have eπ : Represents c (some ((algebraMap K[X] (RatFunc K) X)^(2^(r+1) : ℕ))) ((0:ℤ) • P+(1:ℤ) • Q) := by
    rw [zero_zsmul,one_zsmul,zero_add]
    have H := frobenius_genericPoint_xRep c (r+1) hq x z hx hz
    apply represents_affine c _ _
    · have A := congrFun H 0
      change Q₀.xRep 0 = x^(2^(r+1)) at A
      change (T Q₀).xRep 0 = _
      rw [show (T Q₀).xRep 0=Q₀.xRep 0 from transport_xRep curve_e _ _,A,map_pow]
      rfl
    · exact (transport_xRep curve_e Q₀ 1).trans (congrFun H 1)
  have eι : Represents c (some (frobRational c r)) ((1:ℤ) • P+(-1:ℤ) • Q) := by
    rw [one_zsmul,neg_zsmul,one_zsmul,←sub_eq_add_neg]
    have H := generic_sub_frob_xRep c r hq z hz
    have join : P-Q=T (P₀-Q₀) := by simp [P,Q]
    apply represents_affine c _ _
    · rw [join]
      exact (transport_xRep curve_e (P₀-Q₀) 0).trans (congrFun H 0)
    · rw [join]
      exact (transport_xRep curve_e (P₀-Q₀) 1).trans (congrFun H 1)
  let C (m n : ℤ) : Option (RatFunc K) :=
    if m=0 ∧ n=0 then none
    else if m=1 ∧ n=0 then some (algebraMap K[X] (RatFunc K) X)
    else if m=0 ∧ n=1 then some ((algebraMap K[X] (RatFunc K) X)^(2^(r+1) : ℕ))
    else if m=1 ∧ n=(-1:ℤ) then some (frobRational c r)
    else Classical.choose (all m n)
  have rep (m n : ℤ) : Represents c (C m n) (m • P+n • Q) := by
    by_cases h : m=0 ∧ n=0
    · obtain ⟨rfl,rfl⟩ := h; simpa [C] using e0
    by_cases j : m=1 ∧ n=0
    · obtain ⟨rfl,rfl⟩ := j; simpa [C] using e1
    by_cases k : m=0 ∧ n=1
    · obtain ⟨rfl,rfl⟩ := k; simpa [C] using eπ
    by_cases l : m=1 ∧ n=(-1:ℤ)
    · obtain ⟨rfl,rfl⟩ := l; simpa [C] using eι
    simpa [C,h,j,k,l] using Classical.choose_spec (all m n)
  exact sharp_bound_of_generic_coordinates ha hb r hq P Q C rep
    (by simp [C]) (by simp [C]) (by simp [C]) (by norm_num [C,c])

end
end SuperPolyChar2.Part56NativeHasse
#print axioms SuperPolyChar2.Part56NativeHasse.sharp_nonzero
