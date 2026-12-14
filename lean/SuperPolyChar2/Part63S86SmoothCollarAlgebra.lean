import SuperPolyChar2.Part63MovingCompactAssembly

/-! Finite algebra for the S86-approved smooth collar. Neither the
stratified L² bound nor Fourier decay is asserted by these identities. -/

namespace SuperPolyChar2.Part63

open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K]

def movingSmoothWeight (n : ℕ) (w : ℕ → ℝ) (f : K[X]) : ℝ :=
  ∑ d ∈ range (n+1), w d * (movingMuRow d f - movingMuRow (n-d) f)

def movingSmoothCollar (n : ℕ) (w : ℕ → ℝ) (f : K[X]) : ℝ :=
  movingSmoothWeight n (fun d => halfWeight n d - w d) f

theorem movingSmoothWeight_complement {n : ℕ} (hn : 0 < n) {f : K[X]}
    (hf : f ∈ Part46f.monics K n) (w : ℕ → ℝ) :
    movingLambda f = movingSmoothWeight n w f + movingSmoothCollar n w f := by
  rw [moving_mangoldt_half_complement hn hf]
  unfold movingSmoothCollar movingSmoothWeight
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  ring

omit [Fintype K] in
theorem smooth_sieve_local_merge {P F h : K[X]} (hp : ¬ P ∣ h) (a b : ℝ) :
    (1 - (if P ∣ F then a else 0)) * (1 - (if P ∣ F+h then b else 0)) =
      1 - ((if P ∣ F then a else 0) + (if P ∣ F+h then b else 0)) := by
  by_cases h1 : P ∣ F <;> by_cases h2 : P ∣ F+h
  · exfalso
    have hd := dvd_sub h2 h1
    exact hp (by simpa using hd)
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

/-- Retaining the S85 truncation of n/2000 leaves an explicit residue
degree margin in the smooth outer shell (S86 P1). -/
theorem smooth_outer_shell_margin {δ : ℝ} (hδ : δ < 1/20000) :
    (1:ℝ)/2 + 2*δ + 4993/10000 + 1/2000 < 9999/10000 := by
  linarith only [hδ]

end
end SuperPolyChar2.Part63