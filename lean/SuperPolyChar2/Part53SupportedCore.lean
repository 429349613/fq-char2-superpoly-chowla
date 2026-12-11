import SuperPolyChar2.Part53MixedBandBridge
import SuperPolyChar2.Part53CoreIdentity
import SuperPolyChar2.Part53ConductorSupport

/-! # Primitive inverse core of an actual supported binary mixed coefficient -/
namespace SuperPolyChar2.Part53SupportedCore
open Polynomial Part47c Part53RaySeries Part53RayTransport Part53RayInversion
open Part53GaussShell Part53FiniteGaussSupport Part53CoreIdentity
open Part53HayesActualMass (U)
open scoped Classical
noncomputable section
abbrev F := ZMod 2

private def unitsVal (R : Type*) [Monoid R] : Rˣ →* R :=
  ⟨⟨Units.val,rfl⟩,fun _ _=>rfl⟩

def coreRay {A : F[X]} {k : ℕ} (psi : PolynomialCharacter A) (xi : U k→*ℂ) :
    Ray A k→*ℂ :=
  ((residueCharacter psi).comp
    ((unitsVal (AdjoinRoot A)).comp (MonoidHom.fst _ _))) *
    (xi.comp (MonoidHom.snd _ _))

theorem core_realizes {A : F[X]} {k : ℕ} (psi : PolynomialCharacter A) (xi : U k→*ℂ) :
    FiniteRealizes (coreRay psi xi) psi := by
  intro P u hP
  change residueCharacter psi (u:AdjoinRoot A)*xi 1=psi.value P
  rw [map_one,mul_one,hP]
  exact val_mk psi P

private theorem infinity_refl {k : ℕ} (u : U k) : infinityUnits (Nat.le_refl k) u=u := by
  apply Subtype.ext
  apply Units.ext
  change infinityReduce (Nat.le_refl k) (u.val : Part53HayesUnits.Trunc F k) =
    (u.val : Part53HayesUnits.Trunc F k)
  obtain ⟨P,hP⟩ := AdjoinRoot.mk_surjective (u.val : Part53HayesUnits.Trunc F k)
  rw [←hP,infinityReduce_mk]

theorem core_pulls_inverse {A M : F[X]} [Fintype (AdjoinRoot M)] {k : ℕ} (d : A∣M)
    (psi : PolynomialCharacter A) (chi : MulChar (Ray M k) ℂ)
    (ind : ∀ P : F[X], IsCoprime P M → (finiteInverse chi).value P=psi.value P) :
    pull d (Nat.le_refl k) (coreRay psi (infinityInverse chi)) =
      chi.toMonoidHom.comp invMonoidHom := by
  ext g
  obtain ⟨u,v⟩ := g
  change residueCharacter psi (reduce d (u:AdjoinRoot M)) *
    infinityInverse chi (infinityUnits (Nat.le_refl k) v)=chi (u⁻¹,v⁻¹)
  rw [infinity_refl]
  obtain ⟨P,hP⟩ := AdjoinRoot.mk_surjective (u:AdjoinRoot M)
  have cop := (Part46l4.unit_mk_iff M P).mp (hP ▸ u.isUnit)
  have pf : residueCharacter psi (reduce d (u:AdjoinRoot M))=chi (u⁻¹,1) := by
    rw [←hP,reduce_mk,show residueCharacter psi (AdjoinRoot.mk A P)=psi.value P from val_mk psi P,
      ←ind P cop,←val_mk, hP]
    exact finiteInverse_unit chi u
  rw [pf]
  exact (Part53JointPrimitiveMass.split_character chi.toMonoidHom _ _).symm

/-- A nonzero coefficient at a unit numerator and exact infinity
depth yields a primitive inverse core, squarefree complementary
shell, and equality of the actual ray under reduction. -/
theorem supported_primitive_core {M : F[X]} {k : ℕ} (hm : M.Monic)
    (chi : MulChar (Ray M k) ℂ) (a : AdjoinRoot M)
    (b : Part53HayesBinary.Digits k) (au : IsUnit a)
    (last : ∀ _hk : 0<k, Part53HayesActualMass.digitWeight b k=1)
    (nz : Part53MixedBandBridge.selectedCoefficient hm chi a b≠0) :
    ∃ A B : F[X], (∃ d : A∣M, M=A*B ∧ A.Monic ∧ B.Monic ∧ IsCoprime A B ∧ Squarefree B ∧
      ∃ psi : PolynomialCharacter A, Part48b.Primitive psi ∧
        PrimitiveHeight (coreRay psi (infinityInverse chi)) ∧
        FiniteRealizes (coreRay psi (infinityInverse chi)) psi ∧
        pull d (Nat.le_refl k) (coreRay psi (infinityInverse chi)) =
          chi.toMonoidHom.comp invMonoidHom) := by
  let : Fintype (AdjoinRoot M) := Part46l4.residueFintype hm
  have N : normalized (residueCharacter (finiteInverse chi)) a *
      Part53HayesActualMass.coeff (infinityInverse chi) (Part53HayesActualMass.digitWeight b) ≠ 0 := by
    rw [←mixed_binary_coefficient]
    exact nz
  obtain ⟨A,B,e,ha,hb,cop,sf,psi,prim,ind⟩ :=
    Part53ConductorSupport.extract_conductor hm (finiteInverse chi) au (left_ne_zero_of_mul N)
  let d : A∣M := e ▸ dvd_mul_right A B
  refine ⟨A,B,d,e,ha,hb,cop,sf,psi,prim,?_,core_realizes psi _,core_pulls_inverse d psi chi ind⟩
  by_cases hk : 0<k
  · apply primitiveHeight_of_lastDigit hk
    have L := Part53HayesActualMass.last_digit_selection hk (infinityInverse chi) _
      (right_ne_zero_of_mul N)
    change residueCharacter psi (1:AdjoinRoot A) *
      infinityInverse chi (Part53HayesActualMass.lastDigit k hk) ≠ 1
    rw [map_one,one_mul,L,last hk]
    norm_num [Part53HayesActualMass.sign,Char2Chowla.Part1.signZ2_one]
  · intro j hj
    omega

theorem rayReduce_comp {A M C : F[X]} (d : A∣M) (e : M∣C)
    {k l r : ℕ} (kl : k≤l) (lr : l≤r) :
    (rayReduce d kl).comp (rayReduce e lr) = rayReduce (d.trans e) (kl.trans lr) := by
  apply MonoidHom.ext
  intro g
  obtain ⟨u,v⟩ := g
  apply Prod.ext
  · apply Units.ext
    change reduce d (reduce e (u:AdjoinRoot C))=reduce (d.trans e) (u:AdjoinRoot C)
    obtain ⟨P,hP⟩ := AdjoinRoot.mk_surjective (u:AdjoinRoot C)
    rw [←hP,reduce_mk,reduce_mk,reduce_mk]
  · apply Subtype.ext
    apply Units.ext
    change infinityReduce kl (infinityReduce lr (v.val:Part53HayesUnits.Trunc F r)) =
      infinityReduce (kl.trans lr) (v.val:Part53HayesUnits.Trunc F r)
    obtain ⟨P,hP⟩ := AdjoinRoot.mk_surjective (v.val:Part53HayesUnits.Trunc F r)
    rw [←hP,infinityReduce_mk,infinityReduce_mk,infinityReduce_mk]

theorem pull_comp {A M C : F[X]} (d : A∣M) (e : M∣C)
    {k l r : ℕ} (kl : k≤l) (lr : l≤r) (chi : Ray A k→*ℂ) :
    pull e lr (pull d kl chi) = pull (d.trans e) (kl.trans lr) chi := by
  unfold pull
  rw [MonoidHom.comp_assoc,rayReduce_comp]

/-- Once the two contributing rays agree on a common modulus, their
actual supported primitive inverse cores agree, not just their mass. -/
theorem supported_cores_agree {A B M N C : F[X]} {k j l : ℕ}
    (ha : A.Monic) (hb : B.Monic) (hc : C.Monic)
    (am : A∣M) (bn : B∣N) (mc : M∣C) (nc : N∣C)
    (kl : k≤l) (jl : j≤l)
    (chi : MulChar (Ray M k) ℂ) (eta : MulChar (Ray N j) ℂ)
    (psi : PolynomialCharacter A) (phi : PolynomialCharacter B)
    (pp : Part48b.Primitive psi) (pf : Part48b.Primitive phi)
    (hp : PrimitiveHeight (coreRay psi (infinityInverse chi)))
    (hf : PrimitiveHeight (coreRay phi (infinityInverse eta)))
    (eqp : pull am (Nat.le_refl k) (coreRay psi (infinityInverse chi)) =
      chi.toMonoidHom.comp invMonoidHom)
    (eqf : pull bn (Nat.le_refl j) (coreRay phi (infinityInverse eta)) =
      eta.toMonoidHom.comp invMonoidHom)
    (agree : pull mc kl chi.toMonoidHom = pull nc jl eta.toMonoidHom) :
    A=B ∧ k=j ∧ HEq psi phi ∧ HEq (coreRay psi (infinityInverse chi)) (coreRay phi (infinityInverse eta)) := by
  apply primitive_core_identity ha hb hc (am.trans mc) (bn.trans nc) kl jl _ _ psi phi
    (core_realizes psi _) (core_realizes phi _) pp pf hp hf
  have lP := pull_comp am mc (Nat.le_refl k) kl (coreRay psi (infinityInverse chi))
  have lF := pull_comp bn nc (Nat.le_refl j) jl (coreRay phi (infinityInverse eta))
  rw [eqp] at lP
  rw [eqf] at lF
  rw [←lP,←lF]
  ext g
  change chi ((rayReduce mc kl g)⁻¹)=eta ((rayReduce nc jl g)⁻¹)
  rw [←map_inv,←map_inv]
  exact congrArg (fun m : Ray C l→*ℂ=>m g⁻¹) agree

end
end SuperPolyChar2.Part53SupportedCore
#print axioms SuperPolyChar2.Part53SupportedCore.supported_primitive_core
#print axioms SuperPolyChar2.Part53SupportedCore.supported_cores_agree

