import SuperPolyChar2.Part63S86SmoothMovingEndpoint

/-! Arithmetic-facing compact expansion for the actual smooth weight.
The signed cofactor pair remains an analysis obligation (LA/CRT/Brun). -/

namespace SuperPolyChar2.Part63
open Polynomial Finset Char2Chowla.Part27a1
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K]

def movingSmoothDivisor (n : ℕ) (w : ℕ → ℝ) (f : K[X]) : ℝ :=
  ∑ d ∈ range (n+1), w d * movingMuRow d f

def movingSmoothCofactor (n : ℕ) (w : ℕ → ℝ) (f : K[X]) : ℝ :=
  ∑ d ∈ range (n+1), w d * movingMuRow (n-d) f

theorem movingSmoothWeight_eq_sub (n : ℕ) (w : ℕ → ℝ) (f : K[X]) :
    movingSmoothWeight n w f = movingSmoothDivisor n w f - movingSmoothCofactor n w f := by
  simp only [movingSmoothWeight, movingSmoothDivisor, movingSmoothCofactor,
    mul_sub, sum_sub_distrib]

theorem s86MovingCompact_four (x : ℝ) (n : ℕ) (h : K[X]) :
    let w := s86SmoothDegreeWeight x n
    s86MovingCompact x n h =
      movingGatedBracket n h (movingSmoothDivisor n w) (movingSmoothDivisor n w) -
      movingGatedBracket n h (movingSmoothDivisor n w) (movingSmoothCofactor n w) -
      movingGatedBracket n h (movingSmoothCofactor n w) (movingSmoothDivisor n w) +
      movingGatedBracket n h (movingSmoothCofactor n w) (movingSmoothCofactor n w) := by
  dsimp only
  have he : movingSmoothWeight (K := K) n (s86SmoothDegreeWeight x n) = fun f =>
      movingSmoothDivisor n (s86SmoothDegreeWeight x n) f -
        movingSmoothCofactor n (s86SmoothDegreeWeight x n) f :=
    funext (movingSmoothWeight_eq_sub n _)
  unfold s86MovingCompact
  rw [he, movingBracket_sub_sub]

theorem s86MovingCompact_three [CharP K 2] (x : ℝ) (n : ℕ)
    {h : K[X]} (hd : h.degree < n) :
    let w := s86SmoothDegreeWeight x n
    s86MovingCompact x n h =
      movingGatedBracket n h (movingSmoothDivisor n w) (movingSmoothDivisor n w) -
      2 * movingGatedBracket n h (movingSmoothDivisor n w) (movingSmoothCofactor n w) +
      movingGatedBracket n h (movingSmoothCofactor n w) (movingSmoothCofactor n w) := by
  dsimp only
  rw [s86MovingCompact_four]
  rw [movingGatedBracket_comm hd
    (movingSmoothCofactor n (s86SmoothDegreeWeight x n))
    (movingSmoothDivisor n (s86SmoothDegreeWeight x n))]
  ring

end
end SuperPolyChar2.Part63