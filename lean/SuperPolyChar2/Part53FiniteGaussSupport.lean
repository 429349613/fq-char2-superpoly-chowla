import SuperPolyChar2.Part48bPrimitiveOrthogonality
import SuperPolyChar2.Part46l4FourierAP

/-! # Exact finite Gauss support for primitive polynomial characters -/
namespace SuperPolyChar2.Part53FiniteGaussSupport
open Polynomial Finset Part47c Part48b
open scoped Classical
noncomputable section
variable {K : Type*} [Field K]

private def rep {m : K[X]} (x : AdjoinRoot m) : K[X] :=
  Classical.choose (AdjoinRoot.mk_surjective x)
private theorem rep_mk {m : K[X]} (x : AdjoinRoot m) : AdjoinRoot.mk m (rep x)=x :=
  Classical.choose_spec (AdjoinRoot.mk_surjective x)

def val {m : K[X]} (chi : PolynomialCharacter m) (x : AdjoinRoot m) : ℂ := chi.value (rep x)

@[simp] theorem val_mk {m : K[X]} (chi : PolynomialCharacter m) (a : K[X]) :
    val chi (AdjoinRoot.mk m a)=chi.value a :=
  chi.periodic _ _ (AdjoinRoot.mk_eq_mk.mp (rep_mk _))

def residueCharacter {m : K[X]} (chi : PolynomialCharacter m) : AdjoinRoot m →* ℂ where
  toFun := val chi
  map_one' := by rw [←map_one (AdjoinRoot.mk m),val_mk,map_one]
  map_mul' x y := by
    obtain ⟨a,rfl⟩ := AdjoinRoot.mk_surjective x
    obtain ⟨b,rfl⟩ := AdjoinRoot.mk_surjective y
    rw [←map_mul,val_mk,val_mk,val_mk,map_mul]

/-- In a proper nonunit frequency a genuine primitive polynomial
character is nontrivial on a unit stabilizing that frequency. -/
theorem primitive_stabilizer {m : K[X]} (hm : m.Monic)
    (chi : PolynomialCharacter m) (prim : Primitive chi) {x : AdjoinRoot m}
    (nx : ¬IsUnit x) :
    ∃ e : (AdjoinRoot m)ˣ, x*(e:AdjoinRoot m)=x ∧ residueCharacter chi e≠1 := by
  obtain ⟨a,rfl⟩ := AdjoinRoot.mk_surjective x
  have cop : ¬IsCoprime a m := fun h => nx ((Part46l4.unit_mk_iff m a).mpr h)
  have H : ∃ p : K[X], Irreducible p ∧ p∣a ∧ p∣m := by
    by_contra! no
    apply cop
    apply isCoprime_of_irreducible_dvd (fun e => hm.ne_zero e.2)
    exact no
  obtain ⟨p,pi,⟨u,au⟩,⟨d,md⟩⟩ := H
  have dn : d≠0 := fun z => hm.ne_zero (by rw [md,z,mul_zero])
  have dlt : d.natDegree<m.natDegree := by
    rw [md,natDegree_mul pi.ne_zero dn]
    have pp := pi.natDegree_pos
    omega
  obtain ⟨w,wc,⟨j,wj⟩,wn⟩ := prim d (dvd_iff_exists_eq_mul_left.mpr ⟨p,md⟩)
    (fun h => (not_le.mpr dlt) (natDegree_le_of_dvd h dn))
  have wu := (Part46l4.unit_mk_iff m w).mpr wc
  refine ⟨wu.unit,?_ ,?_⟩
  · rw [wu.unit_spec,←map_mul,AdjoinRoot.mk_eq_mk]
    refine ⟨u*j,?_⟩
    calc
      a*w-a=a*(w-1) := by ring
      _=m*(u*j) := by rw [au,wj,md]; ring
  · change val chi (wu.unit:AdjoinRoot m)≠1
    rw [wu.unit_spec,val_mk]
    exact wn

section Fourier
variable {R : Type*} [CommRing R] [Fintype R]

def transform (f : R →* ℂ) (psi : R→ℂ) (x : R) : ℂ := ∑ y,f y*psi (x*y)

theorem unit_reindex (f : R →* ℂ) (psi : R→ℂ) (x : R) (u : Rˣ) :
    f (u:R) * transform f psi (x*u)=transform f psi x := by
  unfold transform
  rw [mul_sum]
  let e := Units.mulLeft u
  trans (∑ y,f (e y)*psi (x*(e y)))
  · apply sum_congr rfl
    intro y _
    change f (u:R)*(f y*psi ((x*u)*y))=f ((u:R)*y)*psi (x*((u:R)*y))
    rw [map_mul,mul_assoc x]
    ring
  · exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem transform_vanish (f : R →* ℂ) (psi : R→ℂ) {x : R} (u : Rˣ)
    (fix : x*(u:R)=x) (nontriv : f (u:R)≠1) : transform f psi x=0 := by
  have r := unit_reindex f psi x u
  rw [fix] at r
  have H : (f (u:R)-1)*transform f psi x=0 := by rw [sub_mul,one_mul,r,sub_self]
  exact (mul_eq_zero.mp H).resolve_left (sub_ne_zero.mpr nontriv)

end Fourier

/-- This assertion concerns the actual finite ray term, not an abstract
multiplicative sieve row. It holds for any additive phase: nonunit
frequencies are killed by the conductor stabilizer. -/
theorem primitive_transform_support {m : K[X]} [Fintype (AdjoinRoot m)] (hm : m.Monic)
    (chi : PolynomialCharacter m) (prim : Primitive chi) (psi : AdjoinRoot m→ℂ)
    {x : AdjoinRoot m} (nx : ¬IsUnit x) :
    transform (residueCharacter chi) psi x=0 := by
  obtain ⟨u,E,H⟩ := primitive_stabilizer hm chi prim nx
  exact transform_vanish _ _ u E H

end
end SuperPolyChar2.Part53FiniteGaussSupport
#print axioms SuperPolyChar2.Part53FiniteGaussSupport.primitive_transform_support