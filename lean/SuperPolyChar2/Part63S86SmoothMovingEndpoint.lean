import SuperPolyChar2.Part63MovingActualSingular
import SuperPolyChar2.Part63S86SmoothCollarAlgebra
import SuperPolyChar2.Part63S86SmoothCollarLimit
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Actual smooth compact weight and the S86 endpoint. The arithmetic
compact estimate and stratified L² estimate remain explicit obligations. -/

namespace SuperPolyChar2.Part63

open Polynomial Filter Char2Chowla.Part27a1
open scoped Classical Topology
noncomputable section

def s86SmoothDegreeWeight (x : ℝ) (n d : ℕ) : ℝ :=
  halfWeight n d * Real.smoothTransition ((1/2 - (d:ℝ)/n)*x - 1)

theorem s86SmoothDegreeWeight_eq_half_of_far (x : ℝ) (n d : ℕ)
    (hd : 2 ≤ (1/2 - (d:ℝ)/n)*x) :
    s86SmoothDegreeWeight x n d = halfWeight n d := by
  rw [s86SmoothDegreeWeight, Real.smoothTransition.one_of_one_le (by linarith only [hd]),
    mul_one]

theorem s86SmoothDegreeWeight_zero_of_near (x : ℝ) (n d : ℕ)
    (hd : (1/2 - (d:ℝ)/n)*x ≤ 1) :
    s86SmoothDegreeWeight x n d = 0 := by
  rw [s86SmoothDegreeWeight, Real.smoothTransition.zero_of_nonpos (by linarith only [hd]),
    mul_zero]

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

def s86MovingCompact (x : ℝ) (n : ℕ) (h : K[X]) : ℝ :=
  movingGatedBracket n h (movingSmoothWeight n (s86SmoothDegreeWeight x n))
    (movingSmoothWeight n (s86SmoothDegreeWeight x n))

def s86MovingScale (n : ℕ) (h : K[X]) : ℝ :=
  (qK K : ℝ)^n * movingSingular h

structure S86MovingEstimates (K : Type*) [Field K] [Fintype K] [CharP K 2] : Prop where
  compact : ∀ x, 20000 < x → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∀ h : K[X], MovingPrimePower.Admissible n h →
      dist (s86MovingCompact x n h / s86MovingScale n h) 1 < ε
  collar : ∃ C : ℝ, ∀ x, 20000 < x → ∀ᶠ n : ℕ in atTop,
    ∀ h : K[X], MovingPrimePower.Admissible n h →
      dist (MovingPrimePower.gated n h / s86MovingScale n h)
        (s86MovingCompact x n h / s86MovingScale n h) ≤ C * smoothCollarRate x

theorem S86MovingEstimates.gated_limit (H : S86MovingEstimates K) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ h : K[X],
      MovingPrimePower.Admissible n h →
      dist (MovingPrimePower.gated n h / s86MovingScale n h) 1 < ε := by
  obtain ⟨C,hC⟩ := H.collar
  exact uniform_from_smooth_compact_collar H.compact hC

theorem moving_eventually_pairs_of_s86 (H : S86MovingEstimates K) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ h : K[X], MovingPrimePower.Admissible n h →
      ∃ P Q : K[X], P.Monic ∧ P.natDegree = n ∧ Irreducible P ∧
        Q.Monic ∧ Q.natDegree = n ∧ Irreducible Q ∧ P ≠ Q ∧ Q = P+h ∧ P+Q = h :=
  MovingPrimePower.eventually_pairs_of_gated (c := (1:ℝ)/9) (by norm_num)
    (Eventually.of_forall (fun _ _ hh => movingSingular_ge_ninth hh.2.2))
    H.gated_limit

end
end SuperPolyChar2.Part63