import SuperPolyChar2.Part56StepanovTheorem
import Mathlib.RingTheory.AdjoinRoot

/-! # Rescaling the actual three-pole Stepanov phase -/
namespace SuperPolyChar2.Part56StepanovRescale
open Finset Polynomial Char2Chowla.Part1 Char2Chowla.Part27a1
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable def unscaled (a b c h : K) : ℤ :=
  ∑ x ∈ univ.filter (fun x => x ≠ 0 ∧ x ≠ h),
    signZ2 (trK (a/x+b/(x+h)+c*x))

theorem unscaled_eq (a b c h : K) (hh : h ≠ 0) :
    unscaled a b c h = Part56ThreePoleSymmetry.threeSum (a/h) (b/h) (c*h) := by
  unfold unscaled Part56ThreePoleSymmetry.threeSum
  symm
  have hp (u : K) : h*u=h ↔ u=1 := by
    simpa only [mul_one] using (mul_right_inj' hh : h*u=h*1 ↔ u=1)
  refine sum_bij (fun u _ => h*u) ?_ ?_ ?_ ?_
  · intro u hu
    obtain ⟨u0,u1⟩ := (mem_filter.mp hu).2
    exact mem_filter.mpr ⟨mem_univ _,mul_ne_zero hh u0,fun H => u1 ((hp u).mp H)⟩
  · intro u _ v _ H
    exact (mul_right_inj' hh).mp H
  · intro x hx
    obtain ⟨x0,xh⟩ := (mem_filter.mp hx).2
    have E : h*(x/h)=x := by rw [mul_comm,div_mul_cancel₀ _ hh]
    refine ⟨x/h,mem_filter.mpr ⟨mem_univ _,div_ne_zero x0 hh,?_⟩,E⟩
    intro H
    exact xh (E.symm.trans ((hp _).mpr H))
  · intro u _
    have E : h*u+h=h*(u+1) := by ring
    rw [E, div_div,div_div]
    congr 3; ring

theorem unscaled_bound (a b c h : K) (hh : h ≠ 0) (hc : c ≠ 0) :
    |(unscaled a b c h : ℝ)| ≤ 30*Real.sqrt (Fintype.card K : ℝ) := by
  rw [unscaled_eq a b c h hh]
  exact Part56StepanovTheorem.three_pole_stepanov _ _ _ (mul_ne_zero hc hh)

theorem prime_quotient_bound {P : (ZMod 2)[X]} [Fact (Irreducible P)]
    [Fintype (AdjoinRoot P)] [CharP (AdjoinRoot P) 2]
    (a b c h : AdjoinRoot P) (hh : h ≠ 0) (hc : c ≠ 0) :
    |(unscaled a b c h : ℝ)| ≤ 30*Real.sqrt (Fintype.card (AdjoinRoot P) : ℝ) :=
  unscaled_bound a b c h hh hc

end SuperPolyChar2.Part56StepanovRescale
#print axioms SuperPolyChar2.Part56StepanovRescale.prime_quotient_bound


