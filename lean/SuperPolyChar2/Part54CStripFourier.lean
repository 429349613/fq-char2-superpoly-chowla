import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Exact finite Fourier completion on a unit hyperbola -/
namespace SuperPolyChar2.Part54CStripFourier
open Finset
open scoped Classical
noncomputable section

variable {R : Type*} [CommRing R] [Fintype R] [Fintype Rˣ]

def transform (ψ f : R → ℝ) (k : R) : ℝ :=
  ∑ x : R, f x * ψ (k*x)

def complete (ψ : R → ℝ) (c : Rˣ) (k l : R) : ℝ :=
  ∑ u : Rˣ, ψ (k*(u:R) + l*(↑(c*u⁻¹):R))

omit [Fintype Rˣ] in
theorem inverse (ψ f : R → ℝ) (two : (2:R)=0)
    (add : ∀ x y, ψ (x+y)=ψ x*ψ y)
    (orth : ∀ x : R, (∑ k : R, ψ (k*x)) = if x=0 then (Fintype.card R:ℝ) else 0)
    (u : R) :
    (∑ k : R, transform ψ f k * ψ (k*u)) = (Fintype.card R:ℝ)*f u := by
  unfold transform
  simp_rw [sum_mul, mul_assoc, ←add, ←mul_add]
  rw [sum_comm]
  simp_rw [←mul_sum,orth]
  have h (x : R) : x+u=0 ↔ x=u := by
    have H : u+u=0 := by rw [←two_mul,two,zero_mul]
    constructor
    · intro E
      apply add_right_cancel (b:=u)
      rw [E,H]
    · rintro rfl
      exact H
  simp_rw [h,mul_ite,mul_zero]
  rw [sum_ite_eq' _ _]
  simp [mul_comm]

/-- A choice of two indicator functions f,g specializes this weighted
identity to box counts. It keeps the complete kernel and its exact scaling. -/
theorem completion (ψ f g : R → ℝ) (c : Rˣ) (two : (2:R)=0)
    (add : ∀ x y, ψ (x+y)=ψ x*ψ y)
    (orth : ∀ x : R, (∑ k : R, ψ (k*x)) = if x=0 then (Fintype.card R:ℝ) else 0) :
    (∑ u : Rˣ, f (u:R)*g (↑(c*u⁻¹):R)) =
      (∑ k : R, ∑ l : R, transform ψ f k * transform ψ g l * complete ψ c k l) /
        (Fintype.card R:ℝ)^2 := by
  have card_pos : (0:ℝ) < Fintype.card R :=
    by exact_mod_cast Fintype.card_pos (α:=R)
  apply (eq_div_iff (ne_of_gt (pow_pos card_pos 2))).mpr
  unfold complete
  simp_rw [mul_sum]
  rw [sum_comm]
  have reindex :
      (∑ l : R, ∑ k : R, ∑ u : Rˣ,
        transform ψ f k * transform ψ g l * ψ (k*(u:R) + l*(↑(c*u⁻¹):R))) =
      ∑ u : Rˣ, ∑ k : R, ∑ l : R,
        transform ψ f k * transform ψ g l * ψ (k*(u:R) + l*(↑(c*u⁻¹):R)) := by
    rw [sum_comm]
    simp_rw [sum_comm (γ:=Rˣ)]
  rw [reindex,sum_mul]
  apply sum_congr rfl
  intro u _
  simp_rw [add]
  have E (k l : R) : transform ψ f k * transform ψ g l *
      (ψ (k*(u:R)) * ψ (l*(↑(c*u⁻¹):R))) =
      (transform ψ f k * ψ (k*(u:R))) *
      (transform ψ g l * ψ (l*(↑(c*u⁻¹):R))) := by ring
  simp_rw [E,←mul_sum,←sum_mul]
  rw [inverse ψ f two add orth,inverse ψ g two add orth]
  ring

end
end SuperPolyChar2.Part54CStripFourier
#print axioms SuperPolyChar2.Part54CStripFourier.completion
