import SuperPolyChar2.Part46l4FourierAP
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # Finite character inversion using explicit complex roots of unity

The character duality theorem requires a primitive root for the exponent
of the finite unit group. The root exp(2πi/n) supplies it. Cyclicity of the
group of roots follows from the integral-domain theorem.
-/
namespace SuperPolyChar2.Part48f2

open Finset Polynomial
open scoped Classical

theorem orthogonal {R : Type*} [CommMonoid R] [Fintype R] [Fintype (MulChar R ℂ)]
    (a : R) : (∑ χ : MulChar R ℂ, χ a) = if a=1 then (Nat.card Rˣ : ℂ) else 0 := by
  classical
  let : NeZero (Monoid.exponent Rˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  let : HasEnoughRootsOfUnity ℂ (Monoid.exponent Rˣ) :=
    HasEnoughRootsOfUnity.of_card_le (Complex.card_rootsOfUnity _).ge
  by_cases ha : a=1
  · subst a
    simp only [ite_true,map_one,sum_const,card_univ,nsmul_eq_mul,mul_one,←Nat.card_eq_fintype_card]
    exact_mod_cast MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity R ℂ
  · rw [ite_eq_right ha]
    obtain ⟨χ,hχ⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity R ℂ ha
    refine eq_zero_of_mul_eq_self_left hχ ?_
    simp only [mul_sum,←MulChar.mul_apply]
    exact Fintype.sum_bijective _ (Group.mulLeft_bijective χ) _ _ fun _ => rfl

/-- Fourier inversion at a reduced residue class, with the full unit-group
normalization and the explicit-root version of character orthogonality. -/
theorem class_fourier {K : Type*} [Field K] {m a : K[X]} [Fintype (AdjoinRoot m)]
    [Fintype (MulChar (AdjoinRoot m) ℂ)] (ha : IsCoprime a m) (p : K[X]) :
    let u := ((Part46l4.unit_mk_iff m a).mpr ha).unit
    ∑ χ : MulChar (AdjoinRoot m) ℂ, χ (↑(u⁻¹) : AdjoinRoot m) * χ (AdjoinRoot.mk m p) =
      if m ∣ p-a then (Nat.card (AdjoinRoot m)ˣ : ℂ) else 0 := by
  classical
  intro u
  have hua : (u : AdjoinRoot m) = AdjoinRoot.mk m a := ((Part46l4.unit_mk_iff m a).mpr ha).unit_spec
  have iff' : (↑(u⁻¹) : AdjoinRoot m)*AdjoinRoot.mk m p=1 ↔ m∣p-a := by
    rw [←AdjoinRoot.mk_eq_mk,←hua]
    constructor
    · intro h
      have h' := congrArg (fun x : AdjoinRoot m => (u : AdjoinRoot m)*x) h
      simpa [←mul_assoc] using h'
    · rintro h
      rw [h];simp
  simp_rw [←map_mul]
  rw [orthogonal,propext iff']

end SuperPolyChar2.Part48f2
