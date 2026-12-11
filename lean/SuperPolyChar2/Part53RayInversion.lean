import SuperPolyChar2.Part53RayTransport
import SuperPolyChar2.Part48f2ElementaryFourier
import SuperPolyChar2.Part53JointPrimitiveMass
import SuperPolyChar2.Part53GaussShell

/-! # Exact multiplicative inversion on the actual joint Hayes ray group -/
namespace SuperPolyChar2.Part53RayInversion
open Finset Polynomial Char2Chowla.Part27a1 Part53RaySeries Part53RayPolynomial
open scoped Classical
noncomputable section
variable {G : Type*} [CommGroup G] [Fintype G] [Fintype (MulChar G ℂ)]

private def unitsEquiv : Gˣ ≃ G where
  toFun := Units.val
  invFun g := ⟨g,g⁻¹,mul_inv_cancel _,inv_mul_cancel _⟩
  left_inv _ := Units.ext rfl
  right_inv _ := rfl

def rayCoefficient (phase : G→ℂ) (chi : MulChar G ℂ) : ℂ :=
  (∑ g, phase g * chi g⁻¹)/(Fintype.card G:ℂ)

theorem inversion (phase : G→ℂ) (x : G) :
    (∑ chi : MulChar G ℂ,rayCoefficient phase chi * chi x)=phase x := by
  have cardU : Nat.card Gˣ=Fintype.card G := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_congr unitsEquiv
  have nz : (Fintype.card G:ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  calc
    _ = (∑ g,phase g * ∑ chi : MulChar G ℂ,chi (g⁻¹*x))/(Fintype.card G:ℂ) := by
      unfold rayCoefficient
      simp_rw [div_mul_eq_mul_div,←sum_div,sum_mul]
      congr 1
      rw [sum_comm]
      apply sum_congr rfl
      intro g _
      rw [mul_sum]
      apply sum_congr rfl
      intro chi _
      rw [map_mul,mul_assoc]
    _ = _ := by
      simp_rw [Part48f2.orthogonal,cardU]
      have E (g : G) : g⁻¹*x=1 ↔ g=x := by
        constructor
        · intro h
          have h' := congrArg (fun y=>g*y) h
          simpa [←mul_assoc] using h'.symm
        · intro h; simp [h]
      simp_rw [E,mul_ite,mul_zero]
      rw [←sum_filter]
      have fs : (univ.filter (fun g : G=>g=x))={x} := by ext g; simp
      rw [fs,sum_singleton]
      exact mul_div_cancel_right₀ _ nz

variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeMonicDegK

/-- Expand the actual finite- and top-coefficient phase in a monic
sum. The zero at nonunits is part of the identity, not an estimate. -/
theorem monic_ray_inversion {M : K[X]} {k n : ℕ} [Fintype (Ray M k)]
    [Fintype (MulChar (Ray M k) ℂ)] (phase : Ray M k→ℂ)
    (W : MonicDegK K n→ℂ) :
    (∑ P,W P*((point M k n P).elim 0 phase)) =
      ∑ chi : MulChar (Ray M k) ℂ,rayCoefficient phase chi *
        (∑ P,W P*((point M k n P).elim 0 chi)) := by
  rw [show (∑ P : MonicDegK K n,W P*((point M k n P).elim 0 phase)) =
    ∑ P : MonicDegK K n,∑ chi : MulChar (Ray M k) ℂ,
      W P*(rayCoefficient phase chi*((point M k n P).elim 0 chi)) by
        apply sum_congr rfl
        intro P _
        rw [←mul_sum]
        cases pt : point M k n P with
        | none => simp
        | some g => simpa using congrArg (fun z:ℂ=>W P*z) (inversion phase g).symm]
  rw [sum_comm]
  apply sum_congr rfl
  intro chi _
  rw [mul_sum]
  apply sum_congr rfl
  intro P _
  ring

/-- The coefficient in the inversion is exactly a product of its
finite and infinity coefficients when the phase is split. -/
theorem rayCoefficient_prod {G H : Type*} [CommGroup G] [CommGroup H] [Fintype G] [Fintype H]
    (f : G→ℂ) (h : H→ℂ) (chi : MulChar (G×H) ℂ) :
    rayCoefficient (fun g : G×H=> f g.1*h g.2) chi =
      ((∑ x, f x*chi (x⁻¹,1))/(Fintype.card G:ℂ)) *
      ((∑ y, h y*chi (1,y⁻¹))/(Fintype.card H:ℂ)) := by
  unfold rayCoefficient
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,div_mul_div_comm]
  congr 1
  rw [sum_mul]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  change f x*h y*chi (x⁻¹,y⁻¹)=f x*chi (x⁻¹,1)*(h y*chi (1,y⁻¹))
  rw [show chi (x⁻¹,y⁻¹)=chi (x⁻¹,1)*chi (1,y⁻¹) from
    Part53JointPrimitiveMass.split_character chi.toMonoidHom _ _]
  ring

abbrev B := ZMod 2
open Part53FiniteGaussSupport Part53GaussShell
open Part53HayesActualMass (U)

/-- The finite restriction of the inverse ray character, extended by
zero at nonunits prior to evaluating the normalized residue sum. -/
def finiteInverse {M : B[X]} [Fintype (AdjoinRoot M)] {k : ℕ}
    (chi : MulChar (Ray M k) ℂ) : Part47c.PolynomialCharacter M :=
  let f : (AdjoinRoot M)ˣ →* ℂ :=
    (chi.toMonoidHom.comp (MonoidHom.inl (Units (AdjoinRoot M)) (U k))).comp invMonoidHom
  Part46l4.liftCharacter M (MulChar.ofUnitHom f.toHomUnits)

def infinityInverse {M : B[X]} {k : ℕ} (chi : MulChar (Ray M k) ℂ) : U k→*ℂ :=
  (chi.toMonoidHom.comp (MonoidHom.inr (AdjoinRoot M)ˣ (U k))).comp invMonoidHom

theorem finiteInverse_unit {M : B[X]} [Fintype (AdjoinRoot M)] {k : ℕ}
    (chi : MulChar (Ray M k) ℂ) (u : (AdjoinRoot M)ˣ) :
    residueCharacter (finiteInverse chi) (u:AdjoinRoot M)=chi (u⁻¹,1) := by
  obtain ⟨P,hP⟩ := AdjoinRoot.mk_surjective (u:AdjoinRoot M)
  conv_lhs => rw [←hP]
  change val (finiteInverse chi) (AdjoinRoot.mk M P)=_
  rw [val_mk]
  change MulChar.ofUnitHom _ (AdjoinRoot.mk M P)=_
  rw [hP,MulChar.ofUnitHom_coe]
  rfl

/-- At binary mixed modes, the general ray coefficient is precisely
the two actual Gauss coefficients used in the fourth-mass proof. -/
theorem mixed_binary_coefficient {M : B[X]} [Fintype (AdjoinRoot M)] {k : ℕ}
    (chi : MulChar (Ray M k) ℂ) (a : AdjoinRoot M) (beta : ℕ→B) :
    letI : Fintype (U k) := Fintype.ofEquiv (Part53HayesBinary.Digits k)
      (Part53HayesCoordinates.fullBinaryDigits k).symm
    rayCoefficient (fun g : Ray M k =>
      (Part53FiniteGaussBinary.phase (a*(g.1 : AdjoinRoot M)):ℂ) *
      Part53HayesExpansion.phase Part53HayesActualMass.sign beta g.2) chi =
        normalized (residueCharacter (finiteInverse chi)) a *
          Part53HayesActualMass.coeff (infinityInverse chi) beta := by
  let : Fintype (U k) := Fintype.ofEquiv (Part53HayesBinary.Digits k)
    (Part53HayesCoordinates.fullBinaryDigits k).symm
  let f (u : (AdjoinRoot M)ˣ) : ℂ := (Part53FiniteGaussBinary.phase (a*(u:AdjoinRoot M)):ℂ)
  let h (u : U k) := Part53HayesExpansion.phase Part53HayesActualMass.sign beta u
  change rayCoefficient (fun g : (AdjoinRoot M)ˣ × U k => f g.1*h g.2) chi = _
  rw [rayCoefficient_prod f h chi]
  congr 1
  · let e : (AdjoinRoot M)ˣ ≃ {x : AdjoinRoot M // IsUnit x} :=
      ⟨fun u => ⟨u,u.isUnit⟩,fun x => x.2.unit,
        fun u => Units.ext u.isUnit.unit_spec,fun x=>Subtype.ext x.2.unit_spec⟩
    have count : Fintype.card (AdjoinRoot M)ˣ=nUnits (AdjoinRoot M) := by
      rw [Fintype.card_congr e,Fintype.card_subtype,nUnits]
    rw [count]
    unfold normalized
    rw [←sum_filter]
    congr 1
    rw [Finset.sum_subtype (p:=(IsUnit : AdjoinRoot M→Prop)) (univ.filter IsUnit)
      (fun _ => by simp) (fun x => residueCharacter (finiteInverse chi) x *
        (Part53FiniteGaussBinary.phase (a*x):ℂ))]
    apply Fintype.sum_equiv e
    intro u
    simp only [f, show (e u).val=(u:AdjoinRoot M) from rfl, finiteInverse_unit,mul_comm]

end
end SuperPolyChar2.Part53RayInversion
#print axioms SuperPolyChar2.Part53RayInversion.monic_ray_inversion
#print axioms SuperPolyChar2.Part53RayInversion.rayCoefficient_prod
#print axioms SuperPolyChar2.Part53RayInversion.mixed_binary_coefficient

