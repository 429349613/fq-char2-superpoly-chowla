import SuperPolyChar2.Part56CanonicalKummer

/-! # Discharge the Kummer projective identity for actual affine points -/
namespace SuperPolyChar2.Part56PointKummer
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open Part56NativeKummerPrimitive Part56CanonicalKummer
open scoped Classical WeierstrassCurve
noncomputable section
variable {K L : Type*} [Field K] [Field L] [CharP K 2] [CharP L 2]
  [Algebra (RatFunc K) L]

abbrev liftPoly : K[X] →+* L :=
  (algebraMap (RatFunc K) L).comp (algebraMap K[X] (RatFunc K))

abbrev targetCurve (c : K) : WeierstrassCurve L :=
  ordinaryCurve (liftPoly (C c))

/-- The reduced rational pair represents the x-coordinate of an actual
affine curve point up to the usual nonzero projective scale. -/
def Represents (c : K) (x : Option (RatFunc K)) (P : WeierstrassCurve.Affine.Point (targetCurve (L:=L) c)) : Prop :=
  ∃ a : L, a ≠ 0 ∧
    liftPoly (pair x).1 = a*P.xRep 0 ∧
    liftPoly (pair x).2 = a*P.xRep 1

omit [CharP K 2] [CharP L 2] in
private theorem lift_symPair (c : K) (x y : Option (RatFunc K))
    (P Q : WeierstrassCurve.Affine.Point (targetCurve (L:=L) c)) (a b : L)
    (p₀ : liftPoly (pair x).1 = a*P.xRep 0)
    (p₁ : liftPoly (pair x).2 = a*P.xRep 1)
    (q₀ : liftPoly (pair y).1 = b*Q.xRep 0)
    (q₁ : liftPoly (pair y).2 = b*Q.xRep 1) (i : Fin 3) :
    liftPoly (symPair (pair x).1 (pair x).2 (pair y).1 (pair y).2 i) =
      (a*b)*P.sym2x Q i := by
  fin_cases i
  · change liftPoly ((pair x).1*(pair y).1) = (a*b)*P.sym2x Q 0
    rw [map_mul,p₀,q₀,Point.sym2x_eq]
    change (a*P.xRep 0)*(b*Q.xRep 0) = (a*b)*(P.xRep 0*Q.xRep 0)
    ring
  · change liftPoly ((pair x).1*(pair y).2+(pair x).2*(pair y).1) = (a*b)*P.sym2x Q 1
    rw [map_add,map_mul,map_mul,p₀,q₁,p₁,q₀,Point.sym2x_eq]
    change _ = (a*b)*(P.xRep 0*Q.xRep 1+P.xRep 1*Q.xRep 0)
    ring
  · change liftPoly ((pair x).2*(pair y).2) = (a*b)*P.sym2x Q 2
    rw [map_mul,p₁,q₁,Point.sym2x_eq]
    change _ = (a*b)*(P.xRep 1*Q.xRep 1)
    ring

private theorem lift_output (c : K) (v : Fin 3 → K[X]) (x : Fin 3 → L)
    (a : L) (hv : ∀ i, liftPoly (v i)=a*x i) (i : Fin 3) :
    liftPoly (output (ordinaryCurve c) v i) =
      a^2*((targetCurve (L:=L) c).addSubMap i).eval x := by
  rw [ordinary_output]
  have two : (2:L)=0 := CharP.cast_eq_zero _ 2
  have four : (4:L)=0 := by linear_combination 2*two

  have H := hv
  change ∀ i, (algebraMap (RatFunc K) L) ((algebraMap K[X] (RatFunc K)) (v i)) = a*x i at H
  fin_cases i <;> simp [targetCurve,ordinaryCurve,WeierstrassCurve.addSubMap,
    WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈,
    two,four,H,CharTwo.neg_eq,sub_eq_add_neg] <;> ring

/-- The input is just rationality of the four x-coordinates, not a
postulated addition/subtraction identity or an assumed degree formula. -/
theorem degree_of_actual_point_add_sub (c : K) (hc : c ≠ 0)
    [(ordinaryCurve c).IsElliptic] [(targetCurve (L:=L) c).IsElliptic]
    (P Q : WeierstrassCurve.Affine.Point (targetCurve (L:=L) c))
    (x y plus minus : Option (RatFunc K))
    (hP : Represents c x P) (hQ : Represents c y Q)
    (hp : Represents c plus (P+Q)) (hm : Represents c minus (P-Q)) :
    degree plus + degree minus = 2*(degree x + degree y) := by
  obtain ⟨a,an,a₀,a₁⟩ := hP
  obtain ⟨b,bn,b₀,b₁⟩ := hQ
  obtain ⟨p,pn,p₀,p₁⟩ := hp
  obtain ⟨m,mn,m₀,m₁⟩ := hm
  obtain ⟨t,tn,H⟩ := Point.sym2x_add_sub_eq_addSubMap_sym2x P Q
  let s := (a*b)^2*t/(p*m)
  have sn : s≠0 := div_ne_zero (mul_ne_zero (pow_ne_zero _ (mul_ne_zero an bn)) tn)
    (mul_ne_zero pn mn)
  apply degree_add_sub c hc x y plus minus s sn
  intro i
  change liftPoly (output (ordinaryCurve c) (symPair (pair x).1 (pair x).2 (pair y).1 (pair y).2) i) =
    s * liftPoly (symPair (pair plus).1 (pair plus).2 (pair minus).1 (pair minus).2 i)
  rw [lift_output c _ _ (a*b) (lift_symPair c x y P Q a b a₀ a₁ b₀ b₁),
    lift_symPair c plus minus (P+Q) (P-Q) p m p₀ p₁ m₀ m₁]
  have E := congrFun H i
  change t*((P+Q).sym2x (P-Q) i) = _ at E
  rw [←E]
  unfold s
  field_simp [pn,mn]

end
end SuperPolyChar2.Part56PointKummer
#print axioms SuperPolyChar2.Part56PointKummer.degree_of_actual_point_add_sub
