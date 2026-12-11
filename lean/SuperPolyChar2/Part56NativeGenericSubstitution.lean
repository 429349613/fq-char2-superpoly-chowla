import SuperPolyChar2.Part56NativeDegreeAggregate

/-! # The concrete quotient is the generic Frobenius-minus-identity chord -/
namespace SuperPolyChar2.Part56NativeGenericSubstitution

open Polynomial Finset Part56NativeFrobeniusPoles Part56NativeDegreeAggregate
open Part56NativeFrobeniusCoordinate
open WeierstrassCurve.Affine
open scoped Classical

variable {K L : Type*} [Field K] [Field L] [CharP K 2] [CharP L 2]
  [Algebra (RatFunc K) L]

/-- Interpret base polynomial functions at the generic abscissa,
then include them into the chosen extension of K(X). -/
noncomputable def polyToExtension : K[X] →+* L :=
  (algebraMap (RatFunc K) L).comp (algebraMap K[X] (RatFunc K))

omit [CharP K 2] [CharP L 2] [Algebra (RatFunc K) L] in
theorem map_traceNum_eval (e : K[X] →+* L) (c : K) (r : ℕ) :
    e (traceNum c r) = (traceNum (e (C c)) r).eval (e X) := by
  induction r with
  | zero => simp [traceNum]
  | succ r ih =>
    simp only [traceNum,map_add,map_mul,map_pow,eval_add,eval_mul,eval_pow,eval_X,eval_C,ih]

/-- The reduced rational function evaluated in an extension field is
exactly the affine x-coordinate formula for P−Fr(P), where z is
the Artin–Schreier generic ordinate divided by x. The extension is
arbitrary: the formula applies to the generic quadratic field when
that field is constructed, and no choice of z appears on the left. -/
theorem generic_frobenius_minus_id_substitution [DecidableEq L]
    (c : K) (r : ℕ) (W : WeierstrassCurve.Affine L)
    (h1 : W.a₁=1) (h2 : W.a₂=0) (h3 : W.a₃=0)
    (z : L) :
    let e : K[X] →+* L := polyToExtension
    let x := e X
    let Cx := e (C c)
    let q := 2^(r+1)
    z^2+z=x+Cx/x^2 → x+x^q≠0 →
      algebraMap (RatFunc K) L (frobRational c r) =
        W.addX x (x^q) (W.slope x (x^q) (x*z) (W.negY (x^q) ((x*z)^q))) := by
  dsimp only
  let e : K[X] →+* L := polyToExtension
  let x := e X
  let Cx := e (C c)
  let q := 2^(r+1)
  let S := ∑ i ∈ range (r+1), (x+Cx/x^2)^(2^i)
  change z^2+z=x+Cx/x^2 → x+x^q≠0 → _
  intro H hn
  have hx : x ≠ 0 := by
    intro h
    have q0 : q ≠ 0 := by dsimp [q]; positivity
    exact hn (by simp [h,zero_pow q0])
  have A : e (actualA c (r+1))=x^q*(S+1) := by
    rw [actualA,map_add,map_pow,map_traceNum_eval,traceNum_eval_sum _ _ hx]
    change x^q*S+x^q=_
    ring
  have D : e (X*actualD K (r+1))=x+x^q := by
    rw [unsquared_den_eq (K:=K),map_sub,map_pow]
    change x^q-x=x+x^q
    simp [sub_eq_add_neg,CharTwo.neg_eq,add_comm]
  have D' : e (actualD K (r+1))=(x+x^q)/x := by
    apply (eq_div_iff hx).mpr
    rw [←D,map_mul,mul_comm]
  have F := affine_frobenius_minus_id_x W h1 h2 h3 x z Cx (r+1) H hn
  change _ = x^q+Cx/x^2+(x^q*(S+1)/(x+x^q))^2+x^q*(S+1)/(x+x^q) at F
  rw [F]
  rw [frobRational,map_div₀ (algebraMap (RatFunc K) L)]
  change e (rawNum c r)/e (rawDen K r)=_
  rw [rawNum,rawDen,numerator]
  simp only [map_add,map_mul,map_pow]
  rw [D',A]
  change (x^q*(x*((x+x^q)/x))^2+Cx*((x+x^q)/x)^2+
    (x^q*(S+1))^2+x^q*(S+1)*(x*((x+x^q)/x)))/
    ((x*((x+x^q)/x))^2) = _
  have xD : x*((x+x^q)/x)=x+x^q := by field_simp
  rw [xD]
  field_simp


/-- In the actual generic extension, the nonverticality is automatic:
the nonzero polynomial X+X^q remains nonzero in a field extension.
The only generic-point datum required here is an AS ordinate. -/
theorem generic_frobenius_minus_id [Fintype K] [DecidableEq L]
    (c : K) (r : ℕ) (hq : Fintype.card K=2^(r+1))
    (W : WeierstrassCurve.Affine L) (h1 : W.a₁=1) (h2 : W.a₂=0) (h3 : W.a₃=0)
    (z : L) :
    let e : K[X] →+* L := polyToExtension
    let x := e X
    let Cx := e (C c)
    let q := 2^(r+1)
    z^2+z=x+Cx/x^2 →
      algebraMap (RatFunc K) L (frobRational c r) =
        W.addX x (x^q) (W.slope x (x^q) (x*z) (W.negY (x^q) ((x*z)^q))) := by
  dsimp only
  intro hz
  apply generic_frobenius_minus_id_substitution c r W h1 h2 h3 z hz
  let e : K[X] →+* L := polyToExtension
  change e X+(e X)^(2^(r+1))≠0
  have I : Function.Injective e :=
    (algebraMap (RatFunc K) L).injective.comp (RatFunc.algebraMap_injective K)
  have D : (X:K[X])+X^(2^(r+1)) ≠ 0 := by
    have H : (X:K[X])^(Fintype.card K)-X ≠ 0 := X_pow_sub_X_ne_zero Fintype.one_lt_card
    rw [hq,sub_eq_add_neg,CharTwo.neg_eq,add_comm] at H
    exact H
  intro E
  apply D
  apply I
  simpa only [map_add,map_pow,map_zero] using E

end SuperPolyChar2.Part56NativeGenericSubstitution
#print axioms SuperPolyChar2.Part56NativeGenericSubstitution.generic_frobenius_minus_id_substitution
#print axioms SuperPolyChar2.Part56NativeGenericSubstitution.generic_frobenius_minus_id
