import SuperPolyChar2.Part55FourTerm
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # The u=3 Chen–Möbius normalization of the two-prime asymptotic -/
namespace SuperPolyChar2.Part53TwinU3
open Filter
open scoped Topology

/-- Substituting the Dickman and Buchstab values at 2 and 3 leaves coefficient one.
This scalar normalization is separate from proving the rough asymptotics. -/
theorem u3_identity :
    ((1+Real.log 2) - (-(1-Real.log 2)))/2 = 1 := by ring

/-- The pointwise-in-sequence version of the u=3 transfer. A sequence of
shifts for which the two rough asymptotics and the square error hold
inherits the two-prime asymptotic with the same positive normalizer. -/
theorem twin_of_rough_limits (T S Q : ℕ → ℕ) (M : ℕ → ℤ) (scale : ℕ → ℝ)
    (id : ∀ᶠ n in atTop, 2*(T n:ℤ)=(S n:ℤ)-(Q n:ℤ)-M n)
    (rough : Tendsto (fun n => (S n:ℝ)/scale n) atTop (𝓝 (1+Real.log 2)))
    (signed : Tendsto (fun n => (M n:ℝ)/scale n) atTop (𝓝 (-(1-Real.log 2))))
    (squares : Tendsto (fun n => (Q n:ℝ)/scale n) atTop (𝓝 0)) :
    Tendsto (fun n => (T n:ℝ)/scale n) atTop (𝓝 1) := by
  have L := ((rough.sub squares).sub signed).div_const 2
  simp only [sub_zero,u3_identity] at L
  apply L.congr'
  filter_upwards [id] with n h
  have r : 2*(T n:ℝ)=(S n:ℝ)-(Q n:ℝ)-(M n:ℝ) := by exact_mod_cast h
  change ((S n:ℝ)/scale n-(Q n:ℝ)/scale n-(M n:ℝ)/scale n)/2=(T n:ℝ)/scale n
  rw [←sub_div,←sub_div,←r]
  ring

end SuperPolyChar2.Part53TwinU3
#print axioms SuperPolyChar2.Part53TwinU3.twin_of_rough_limits