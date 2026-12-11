import SuperPolyChar2.Part53FiniteGaussCRT
import SuperPolyChar2.Part53PrincipalGauss

/-! # Exact CRT transport and normalization of the finite shell -/
namespace SuperPolyChar2.Part53GaussShell
open Polynomial Finset Part53FiniteGaussBinary Part53FiniteGaussCRT
open scoped Classical
noncomputable section
abbrev F := ZMod 2

private abbrev ide (A : F[X]) : Ideal F[X] := Ideal.span {A}

def crt {A B : F[X]} (h : IsCoprime A B) :
    AdjoinRoot (A*B) ≃+* AdjoinRoot A × AdjoinRoot B :=
  (Ideal.quotEquivOfEq (Ideal.span_singleton_mul_span_singleton A B).symm).trans
    (Ideal.quotientMulEquivQuotientProd (ide A) (ide B)
      ((Ideal.isCoprime_span_singleton_iff A B).mpr h))

private theorem quot_crt_mk (A B : Ideal F[X]) (h : IsCoprime A B) (x : F[X]) :
    Ideal.quotientMulEquivQuotientProd A B h (Ideal.Quotient.mk (A*B) x) =
      (Ideal.Quotient.mk A x,Ideal.Quotient.mk B x) := by
  apply Prod.ext
  · rw [Ideal.quotientMulEquivQuotientProd_fst]; rfl
  · rw [Ideal.quotientMulEquivQuotientProd_snd]; rfl

set_option maxHeartbeats 600000 in
@[simp] theorem crt_mk {A B : F[X]} (h : IsCoprime A B) (x : F[X]) :
    crt h (AdjoinRoot.mk (A*B) x)=(AdjoinRoot.mk A x,AdjoinRoot.mk B x) :=
  let c := (Ideal.isCoprime_span_singleton_iff A B).mpr h
  (congrArg (Ideal.quotientMulEquivQuotientProd (ide A) (ide B) c)
    (Ideal.quotEquivOfEq_mk (Ideal.span_singleton_mul_span_singleton A B).symm x)).trans
      (quot_crt_mk (ide A) (ide B) c x)

theorem crt_phase {A B : F[X]} (ha : A.Monic) (hb : B.Monic)
    (h : IsCoprime A B) {s t : F[X]} (bez : s*A+t*B=1) (x : AdjoinRoot (A*B)) :
    phase x = phase (AdjoinRoot.mk A t * (crt h x).1) *
      phase (AdjoinRoot.mk B s * (crt h x).2) := by
  obtain ⟨z,rfl⟩ := AdjoinRoot.mk_surjective x
  have E : B*(t*z)+A*(s*z)=z := by linear_combination (z*bez)
  rw [crt_mk,←map_mul,←map_mul]
  simpa only [E] using phase_two_factors ha hb (t*z) (s*z)

def nUnits (R : Type*) [Monoid R] [Fintype R] : ℕ :=
  ((univ : Finset R).filter IsUnit).card

theorem unit_crt {A B : F[X]} (h : IsCoprime A B) (x : AdjoinRoot (A*B)) :
    IsUnit x ↔ IsUnit (crt h x).1 ∧ IsUnit (crt h x).2 := by
  calc
    _ ↔ IsUnit (crt h x) := by
      constructor
      · intro H; exact H.map (crt h).toRingHom
      · intro H
        have G := H.map (crt h).symm.toRingHom
        change IsUnit ((crt h).symm (crt h x)) at G
        rwa [RingEquiv.symm_apply_apply] at G
    _ ↔ _ := Prod.isUnit_iff

theorem nUnits_crt {A B : F[X]} (h : IsCoprime A B)
    [Fintype (AdjoinRoot A)] [Fintype (AdjoinRoot B)] [Fintype (AdjoinRoot (A*B))] :
    nUnits (AdjoinRoot (A*B)) = nUnits (AdjoinRoot A)*nUnits (AdjoinRoot B) := by
  let e := (Equiv.subtypeEquiv (crt h).toEquiv (unit_crt h)).trans
    (Equiv.subtypeProdEquivProd (p:=IsUnit) (q:=IsUnit))
  have K := Fintype.card_congr e
  simpa only [Fintype.card_subtype,Fintype.card_prod,nUnits] using K

def normalized {A : F[X]} [Fintype (AdjoinRoot A)] (w : AdjoinRoot A→ℂ) (a : AdjoinRoot A) : ℂ :=
  (∑ x,if IsUnit x then w x*(phase (a*x):ℂ) else 0)/(nUnits (AdjoinRoot A):ℂ)

/-- Exact CRT product for normalized, unit-supported finite Gauss
coefficients, with both inverse-complement scalings shown. In
particular the weight at a squarefree principal shell may be one. -/
theorem normalized_crt {A B : F[X]} [Fintype (AdjoinRoot A)] [Fintype (AdjoinRoot B)]
    [Fintype (AdjoinRoot (A*B))] (ha : A.Monic) (hb : B.Monic) (h : IsCoprime A B)
    {s t : F[X]} (bez : s*A+t*B=1)
    (v : AdjoinRoot A→ℂ) (w : AdjoinRoot B→ℂ) (a : AdjoinRoot (A*B)) :
    normalized (fun x => v (crt h x).1*w (crt h x).2) a =
      normalized v (AdjoinRoot.mk A t*(crt h a).1) *
      normalized w (AdjoinRoot.mk B s*(crt h a).2) := by
  classical
  let v0 (x : AdjoinRoot A) := if IsUnit x then v x*(phase ((AdjoinRoot.mk A t*(crt h a).1)*x):ℂ) else 0
  let w0 (y : AdjoinRoot B) := if IsUnit y then w y*(phase ((AdjoinRoot.mk B s*(crt h a).2)*y):ℂ) else 0
  have E (x : AdjoinRoot (A*B)) :
      (if IsUnit x then v (crt h x).1*w (crt h x).2*(phase (a*x):ℂ) else 0) =
        v0 (crt h x).1*w0 (crt h x).2 := by
    have U := unit_crt h x
    have P := crt_phase ha hb h bez (a*x)
    simp only [map_mul,Prod.fst_mul,Prod.snd_mul] at P
    rw [←mul_assoc,←mul_assoc] at P
    by_cases h1 : IsUnit (crt h x).1 <;> by_cases h2 : IsUnit (crt h x).2
    · simp only [v0,w0,ite_eq_left h1,ite_eq_left h2,ite_eq_left (U.mpr ⟨h1,h2⟩),P,Complex.ofReal_mul]
      ring
    · have n : ¬IsUnit x := fun z => h2 (U.mp z).2
      simp [v0,w0,h1,h2,n]
    · have n : ¬IsUnit x := fun z => h1 (U.mp z).1
      simp [v0,w0,h1,h2,n]
    · have n : ¬IsUnit x := fun z => h1 (U.mp z).1
      simp [v0,w0,h1,h2,n]
  unfold normalized
  simp_rw [E]
  rw [nUnits_crt h,Nat.cast_mul,div_mul_div_comm]
  congr 1
  let g := fun x : AdjoinRoot A × AdjoinRoot B => v0 x.1*w0 x.2
  have G : (∑ x,g (crt h x))=∑ z,g z := Fintype.sum_equiv (crt h).toEquiv _ _ (fun _=>rfl)
  rw [Fintype.sum_prod_type] at G
  rw [sum_mul]
  simpa only [g,v0,w0,mul_sum] using G

private theorem left_twist_unit {A B : F[X]} {s t : F[X]} (h : s*A+t*B=1) :
    IsUnit (AdjoinRoot.mk A t) := by
  have e := congrArg (AdjoinRoot.mk A) h
  simp only [map_add,map_mul,map_one,AdjoinRoot.mk_self,mul_zero,zero_add] at e
  exact isUnit_iff_dvd_one.mpr ⟨AdjoinRoot.mk A B,e.symm⟩

private theorem right_twist_unit {A B : F[X]} {s t : F[X]} (h : s*A+t*B=1) :
    IsUnit (AdjoinRoot.mk B s) := by
  apply left_twist_unit (A:=B) (B:=A) (t:=s) (s:=t)
  simpa only [add_comm] using h

private theorem principal_one {m : F[X]} [Fintype (AdjoinRoot m)] (a : AdjoinRoot m) :
    normalized (fun _=>1) a =
      (Part53PrincipalGauss.principalTransform a:ℂ)/(nUnits (AdjoinRoot m):ℂ) := by
  unfold normalized Part53PrincipalGauss.principalTransform
  push_cast
  congr 1
  apply sum_congr rfl
  intro x _
  by_cases h : IsUnit x <;> simp [h]

private theorem principal_prime {p : F[X]} [Fintype (AdjoinRoot p)] (pm : p.Monic)
    (pi : Irreducible p) (a : AdjoinRoot p) (au : IsUnit a) :
    ‖normalized (fun _=>1) a‖=(nUnits (AdjoinRoot p):ℝ)⁻¹ := by
  let : Fact (Irreducible p) := ⟨pi⟩
  have an : a≠0 := au.ne_zero
  rw [principal_one,Part53PrincipalGauss.prime_principal pm an]
  simp [div_eq_mul_inv]

set_option linter.concreteInstances false in
private theorem principal_unit_modulus [Fintype (AdjoinRoot (1:F[X]))] (a : AdjoinRoot (1:F[X])) :
    ‖normalized (fun _=>1) a‖=(nUnits (AdjoinRoot (1:F[X])):ℝ)⁻¹ := by
  have allone (x : AdjoinRoot (1:F[X])) : x=1 := by
    obtain ⟨y,rfl⟩ := AdjoinRoot.mk_surjective x
    rw [←map_one (AdjoinRoot.mk (1:F[X]))]
    exact AdjoinRoot.mk_eq_mk.mpr (one_dvd _)
  have all0 : (0:AdjoinRoot (1:F[X]))=1 := allone 0
  have allphase (x : AdjoinRoot (1:F[X])) : phase x=1 :=
    ((allone x).trans all0.symm) ▸ phase_zero (monic_one (R:=F))
  have U : (univ : Finset (AdjoinRoot (1:F[X])))={1} := by
    ext x; simp [allone x]
  have ui (x : AdjoinRoot (1:F[X])) : IsUnit x := (allone x).symm ▸ isUnit_one
  have X : ((univ : Finset (AdjoinRoot (1:F[X]))).filter IsUnit)={1} := by
    rw [filter_true_of_mem (fun x _=>ui x),U]
  unfold normalized nUnits
  rw [X,U]
  simp [allphase,ui]

private theorem principal_product (S : Finset F[X])
    (pr : ∀ p∈S,p.Monic ∧ Irreducible p) :
    ∀ [Fintype (AdjoinRoot (∏ p∈S,p))] (a : AdjoinRoot (∏ p∈S,p)), IsUnit a →
      ‖normalized (fun _=>1) a‖=(nUnits (AdjoinRoot (∏ p∈S,p)):ℝ)⁻¹ := by
  classical
  let prop (M : F[X]) := ∀ [Fintype (AdjoinRoot M)] (a : AdjoinRoot M), IsUnit a →
    ‖normalized (fun _=>1) a‖=(nUnits (AdjoinRoot M):ℝ)⁻¹
  change prop (∏ p∈S,p)
  induction S using Finset.induction_on with
  | empty =>
    rw [prod_empty]
    intro _ a _
    exact principal_unit_modulus a
  | @insert p S hp ih =>
    have pp := pr p (mem_insert_self ..)
    have rest q (hq : q∈S) := pr q (mem_insert_of_mem hq)
    let B := ∏ q∈S,q
    have Bm : B.Monic := monic_prod_of_monic S id (fun q hq => (rest q hq).1)
    have cop : IsCoprime p B := IsCoprime.prod_right (fun q hq=>
      pp.2.coprime_iff_not_dvd.mpr (fun d=>hp
        ((Char2Chowla.Part27a1.monic_prime_dvd_prime_eq pp.1 (rest q hq).1 pp.2.prime
          (rest q hq).2.prime d) ▸ hq)))
    rw [prod_insert hp]
    intro _ a au
    let : Fintype (AdjoinRoot p) := Part46l4.residueFintype pp.1
    let : Fintype (AdjoinRoot B) := Part46l4.residueFintype Bm
    have co := cop
    obtain ⟨s,t,h⟩ := co
    have E := normalized_crt pp.1 Bm cop h (fun _=>1) (fun _=>1) a
    simp only [one_mul] at E
    rw [E,norm_mul,principal_prime pp.1 pp.2 _
      ((left_twist_unit h).mul ((unit_crt cop a).mp au).1),
      ih rest _ ((right_twist_unit h).mul ((unit_crt cop a).mp au).2),
      ←mul_inv]
    rw [nUnits_crt cop,Nat.cast_mul]

/-- A squarefree principal cofactor contributes exactly 1/Phi to the
absolute normalized Gauss amplitude at an additive unit frequency. -/
theorem squarefree_shell_norm {A : F[X]} [Fintype (AdjoinRoot A)]
    (hm : A.Monic) (sf : Squarefree A) (a : AdjoinRoot A) (au : IsUnit a) :
    ‖normalized (fun _=>1) a‖=(nUnits (AdjoinRoot A):ℝ)⁻¹ := by
  classical
  let prop (M : F[X]) := ∀ [Fintype (AdjoinRoot M)] (x : AdjoinRoot M), IsUnit x →
    ‖normalized (fun _=>1) x‖=(nUnits (AdjoinRoot M):ℝ)⁻¹
  have H : prop A := by
    rw [Char2Chowla.Part27b1A.eq_prod_irredSuppK_of_monic_sqf hm sf]
    exact principal_product _ (fun p hp=>⟨Char2Chowla.Part27a1.monic_of_mem_irredSuppK hp,
      Char2Chowla.Part27a1.irreducible_of_mem_irredSuppK hp⟩)
  exact H a au

open Part53FiniteGaussSupport
open Part47c

theorem normalized_residue {m : F[X]} [Fintype (AdjoinRoot m)]
    (chi : PolynomialCharacter m) (a : AdjoinRoot m) :
    normalized (residueCharacter chi) a =
      transform (residueCharacter chi) (fun z => (phase z:ℂ)) a / (nUnits (AdjoinRoot m):ℂ) := by
  unfold normalized transform
  congr 1
  apply sum_congr rfl
  intro x _
  by_cases xu : IsUnit x
  · rw [ite_eq_left xu]
  · rw [ite_eq_right xu]
    obtain ⟨P,rfl⟩ := AdjoinRoot.mk_surjective x
    have h : ¬IsCoprime P m := fun hc=>xu ((Part46l4.unit_mk_iff m P).mpr hc)
    have Z : chi.value P=0 := norm_eq_zero.mp (by rw [chi.norm_eq,ite_eq_right h])
    change 0=val chi (AdjoinRoot.mk m P)*_
    rw [val_mk,Z,zero_mul]

private theorem normalized_unit_norm {m : F[X]} [Fintype (AdjoinRoot m)]
    (chi : PolynomialCharacter m) (a t : AdjoinRoot m) (tu : IsUnit t) :
    ‖normalized (residueCharacter chi) (t*a)‖=‖normalized (residueCharacter chi) a‖ := by
  let f := residueCharacter chi
  have H := unit_reindex f (fun z=>(phase z:ℂ)) a tu.unit
  rw [tu.unit_spec,mul_comm a t] at H
  have N : ‖f t‖=1 := by
    obtain ⟨P,rfl⟩ := AdjoinRoot.mk_surjective t
    change ‖val chi (AdjoinRoot.mk m P)‖=1
    rw [val_mk,chi.norm_eq,ite_eq_left ((Part46l4.unit_mk_iff m P).mp tu)]
  have Z := congrArg norm H
  rw [norm_mul,N,one_mul] at Z
  simp only [normalized_residue,norm_div]
  change ‖transform f (fun z => (phase z:ℂ)) (t*a)‖ / _ =
    ‖transform f (fun z => (phase z:ℂ)) a‖ / _
  rw [Z]

/-- Exact norm formula for a principal squarefree shell on a genuine
finite character. The inverse-complement twist leaves the core norm
unchanged and the shell contributes exactly a reciprocal totient. -/
theorem induced_shell_norm {A B : F[X]} [Fintype (AdjoinRoot A)] [Fintype (AdjoinRoot B)]
    [Fintype (AdjoinRoot (A*B))] (ha : A.Monic) (hb : B.Monic)
    (cop : IsCoprime A B) (sf : Squarefree B) (chi : PolynomialCharacter A)
    (a : AdjoinRoot (A*B)) (au : IsUnit a) :
    ‖normalized (fun x => residueCharacter chi (crt cop x).1) a‖ =
      ‖normalized (residueCharacter chi) (crt cop a).1‖ *
        (nUnits (AdjoinRoot B):ℝ)⁻¹ := by
  have c := cop
  obtain ⟨s,t,bez⟩ := c
  have repr := normalized_crt ha hb cop bez (residueCharacter chi) (fun _=>1) a
  simp only [mul_one] at repr
  rw [repr,norm_mul,normalized_unit_norm chi _ _ (left_twist_unit bez),
    squarefree_shell_norm hb sf _ ((right_twist_unit bez).mul ((unit_crt cop a).mp au).2)]

/-- Exact mass of the induced normalized coefficient on all primitive
rational numerators, at one finite modulus A*B. The shell is
squarefree and coprime; it contributes Phi(B)^(-3) after summing the
Phi(B) admissible frequencies. -/
theorem induced_shell_fourth {A B : F[X]} [Fintype (AdjoinRoot A)] [Fintype (AdjoinRoot B)]
    [Fintype (AdjoinRoot (A*B))] (ha : A.Monic) (hb : B.Monic) (mp : 0 < A.natDegree)
    (cop : IsCoprime A B) (sf : Squarefree B)
    (chi : PolynomialCharacter A) (prim : Part48b.Primitive chi) :
    (∑ a,if IsUnit a then
      ‖normalized (fun x => residueCharacter chi (crt cop x).1) a‖^4 else 0) =
      (Fintype.card (AdjoinRoot A):ℝ)^2/(nUnits (AdjoinRoot A):ℝ)^3 *
        (nUnits (AdjoinRoot B):ℝ)⁻¹^3 := by
  classical
  let f (x : AdjoinRoot A) := ‖normalized (residueCharacter chi) x‖^4
  let q : ℝ := nUnits (AdjoinRoot B)
  let g (y : AdjoinRoot B) : ℝ := if IsUnit y then q⁻¹^4 else 0
  have p : 0<q := by
    have P : 0<nUnits (AdjoinRoot B) := card_pos.mpr ⟨1,mem_filter.mpr ⟨mem_univ _,isUnit_one⟩⟩
    dsimp [q]
    exact_mod_cast P
  have fz (x : AdjoinRoot A) (xn : ¬IsUnit x) : f x=0 := by
    simp [f,normalized_residue,primitive_transform_support ha chi prim _ xn]
  have E (a : AdjoinRoot (A*B)) :
      (if IsUnit a then ‖normalized (fun x => residueCharacter chi (crt cop x).1) a‖^4 else 0)
        = f (crt cop a).1*g (crt cop a).2 := by
    have U := unit_crt cop a
    by_cases au : IsUnit a
    · obtain ⟨h1,h2⟩ := U.mp au
      simp only [ite_eq_left au,induced_shell_norm ha hb cop sf chi a au,g,ite_eq_left h2,mul_pow,f,q]
    · rw [ite_eq_right au]
      by_cases h1 : IsUnit (crt cop a).1
      · have nh2 : ¬IsUnit (crt cop a).2 := fun y=>au (U.mpr ⟨h1,y⟩)
        simp [g,nh2]
      · simp [fz _ h1]
  simp_rw [E]
  let w (z : AdjoinRoot A × AdjoinRoot B) := f z.1*g z.2
  have K : (∑ a,w (crt cop a))=∑ z,w z := Fintype.sum_equiv (crt cop).toEquiv _ _ (fun _=>rfl)
  change (∑ a,w (crt cop a))=_
  rw [K,Fintype.sum_prod_type]
  simp only [w,←mul_sum,←sum_mul]
  have I : (∑ x,f x)=(Fintype.card (AdjoinRoot A):ℝ)^2/(nUnits (AdjoinRoot A):ℝ)^3 := by
    simpa only [f,normalized_residue,nUnits] using
      Part53FiniteGaussBinary.actual_binary_finite_mass ha mp chi prim
  have J : (∑ y,g y)=q⁻¹^3 := by
    unfold g
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    change q*q⁻¹^4=q⁻¹^3
    field_simp
  rw [I,J]

end
end SuperPolyChar2.Part53GaussShell
#print axioms SuperPolyChar2.Part53GaussShell.normalized_crt
#print axioms SuperPolyChar2.Part53GaussShell.squarefree_shell_norm
#print axioms SuperPolyChar2.Part53GaussShell.induced_shell_norm
#print axioms SuperPolyChar2.Part53GaussShell.induced_shell_fourth
