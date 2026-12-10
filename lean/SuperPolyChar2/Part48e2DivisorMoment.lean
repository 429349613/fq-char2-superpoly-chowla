import SuperPolyChar2.Part36b2a1GeneralOffDiagSteps

/-! # The square moment of the actual polynomial divisor count -/

namespace SuperPolyChar2.Part48e
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part29b Part36b1b
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeMonicDegK

private abbrev PairRows (K : Type*) [Field K] [Fintype K] (B : ℕ) :=
  (F : MonicDegK K B) × ((monicDivisorsK F.1) × (monicDivisorsK F.1))

private theorem split_pair (B : ℕ) (w : PairRows K B) :
    ∃ g u v t : K[X], g.Monic ∧ u.Monic ∧ v.Monic ∧ t.Monic ∧
    w.2.1.1=g*u ∧ w.2.2.1=g*v ∧ w.1.1=g*u*v*t := by
  classical
  obtain ⟨fd,x,y⟩ := w
  obtain ⟨xm,z,hF⟩ := (mem_monicDivisorsK fd.2.1.ne_zero).mp x.2
  obtain ⟨ym,b,hG⟩ := (mem_monicDivisorsK fd.2.1.ne_zero).mp y.2
  let g := monicGcdK x.1 y.1
  let u := x.1 /ₘ g
  let v := y.1 /ₘ g
  obtain ⟨gm,um,xg,yg,cop⟩ := Part36b2a.coprime_quotient_by_monicGcdK (b:=y.1) xm
  have vm : v.Monic := Monic.of_mul_monic_left gm (yg ▸ ym)
  have eq : g*(u*z)=g*(v*b) := by
    dsimp only [g,u,v]
    rw [←mul_assoc,←mul_assoc,←xg,←yg,←hF,←hG]
  have dv : v ∣ u*z := ⟨b,mul_left_cancel₀ gm.ne_zero eq⟩
  obtain ⟨t,zt⟩ := cop.symm.dvd_of_dvd_mul_left dv
  have zm : z.Monic := Monic.of_mul_monic_left xm (hF ▸ fd.2.1)
  have tm := Monic.of_mul_monic_left vm (zt ▸ zm)
  refine ⟨g,u,v,t,gm,um,vm,tm,xg,yg,?_⟩
  change fd.1 = g*u*v*t
  calc fd.1 = x.1*z := hF
       _ = (g*u)*(v*t) := congrArg₂ (·*·) xg zt
       _ = _ := by ring

private abbrev DegreeBox (B : ℕ) := Fin (B+1) × Fin (B+1) × Fin (B+1)

private abbrev FactorLayer (K : Type*) [Field K] (B : ℕ) (i : DegreeBox B) :=
  MonicDegK K i.1.val × MonicDegK K i.2.1.val × MonicDegK K i.2.2.val ×
    MonicDegK K (B - (i.1.val+i.2.1.val+i.2.2.val))

private noncomputable def factors (B : ℕ) (w : PairRows K B) :
    (i : DegreeBox B) × FactorLayer K B i := by
  classical
  choose g u v t hm hu hv ht hx hy hF using split_pair (K:=K) B
  have deg := w.1.2.2
  rw [hF,(((hm w).mul (hu w)).mul (hv w)).natDegree_mul (ht w),
    ((hm w).mul (hu w)).natDegree_mul (hv w),(hm w).natDegree_mul (hu w)] at deg
  let i : DegreeBox B := (⟨(g w).natDegree,by omega⟩,⟨(u w).natDegree,by omega⟩,
    ⟨(v w).natDegree,by omega⟩)
  exact ⟨i,⟨g w,hm w,rfl⟩,⟨u w,hu w,rfl⟩,⟨v w,hv w,rfl⟩,⟨t w,ht w,by dsimp [i];omega⟩⟩

private noncomputable def decoded {B : ℕ} (q : (i : DegreeBox B) × FactorLayer K B i) : K[X] × K[X] × K[X] :=
  (q.2.1.1*q.2.2.1.1*q.2.2.2.1.1*q.2.2.2.2.1,
   q.2.1.1*q.2.2.1.1, q.2.1.1*q.2.2.2.1.1)

private theorem factors_decode (B : ℕ) (w : PairRows K B) :
    decoded (factors B w)=(w.1.1,w.2.1.1,w.2.2.1) := by
  classical
  dsimp only [decoded,factors]
  exact Prod.ext (split_pair B w).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.symm
    (Prod.ext (split_pair B w).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.1.symm
      (split_pair B w).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.1.symm)

private theorem factors_injective (B : ℕ) : Function.Injective (factors (K:=K) B) := by
  intro x y eq
  have he := congrArg decoded eq
  rw [factors_decode,factors_decode] at he
  obtain ⟨⟨F,hm⟩,⟨a,ha⟩,⟨b,hb⟩⟩ := x
  obtain ⟨⟨G,gm⟩,⟨c,hc⟩,⟨d,hd⟩⟩ := y
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl,rfl,rfl⟩ := he
  rfl

private abbrev Fitted (B : ℕ) := {i : DegreeBox B // i.1.val+i.2.1.val+i.2.2.val ≤ B}

private theorem factors_fit (B : ℕ) (w : PairRows K B) :
    let i := (factors B w).1
    i.1.val+i.2.1.val+i.2.2.val ≤ B := by
  let x := (factors B w).2
  have hF := congrArg Prod.fst (factors_decode B w)
  change x.1.1*x.2.1.1*x.2.2.1.1*x.2.2.2.1=w.1.1 at hF
  have deg := congrArg Polynomial.natDegree hF
  rw [((x.1.2.1.mul x.2.1.2.1).mul x.2.2.1.2.1).natDegree_mul x.2.2.2.2.1,
    (x.1.2.1.mul x.2.1.2.1).natDegree_mul x.2.2.1.2.1,x.1.2.1.natDegree_mul x.2.1.2.1,
    x.1.2.2,x.2.1.2.2,x.2.2.1.2.2,w.1.2.2] at deg
  dsimp only
  omega

private noncomputable def fittedFactors (B : ℕ) (w : PairRows K B) :
    (i : Fitted B) × FactorLayer K B i.val :=
  ⟨⟨(factors B w).1,factors_fit B w⟩,(factors B w).2⟩

/-- Each pair of monic divisors is determined by four ordered monic
factors with total degree B. There are at most (B+1)^3 degree patterns,
and each admissible pattern has exactly q^B choices of coefficients. -/
theorem divisor_second_moment (B : ℕ) :
    (∑ b : MonicDegK K B, ((monicDivisorsK b.1).card:ℝ)^2) ≤
      ((B+1:ℕ):ℝ)^3*(qK K:ℝ)^B := by
  classical
  let _ : Fintype (PairRows K B) := inferInstanceAs (Fintype (Sigma _))
  have inj : Function.Injective (fittedFactors (K:=K) B) := by
    intro w y he
    apply factors_injective B
    exact congrArg (fun z : (i : Fitted B) × FactorLayer K B i.val =>
      (⟨z.1.val,z.2⟩ : (i : DegreeBox B) × FactorLayer K B i)) he
  have H := Fintype.card_le_of_injective _ inj
  have left : Fintype.card (PairRows K B) = ∑ b : MonicDegK K B, (monicDivisorsK b.1).card^2 := by
    simp [PairRows,Fintype.card_sigma,Fintype.card_prod,pow_two]
  have layer (i : Fitted B) : Fintype.card (FactorLayer K B i.val) = qK K^B := by
    simp only [FactorLayer,Fintype.card_prod,card_monicDegK,←pow_add]
    congr 1
    have fit := i.2
    omega
  rw [left,Fintype.card_sigma] at H
  simp only [layer,sum_const,card_univ,nsmul_eq_mul] at H
  have box : Fintype.card (Fitted B) ≤ (B+1)^3 := by
    apply (Fintype.card_subtype_le _).trans
    simp [DegreeBox,pow_succ,mul_assoc]
  exact_mod_cast H.trans (Nat.mul_le_mul_right _ box)

end SuperPolyChar2.Part48e
