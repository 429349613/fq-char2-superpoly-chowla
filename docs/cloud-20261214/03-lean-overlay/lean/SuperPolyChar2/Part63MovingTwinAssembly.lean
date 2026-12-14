import SuperPolyChar2.Part63MovingMangoldt
import SuperPolyChar2.Part63MovingPrimePower
import SuperPolyChar2.Part63LimitAssembly

/-! The genuine moving-target endpoint with two separately stated analytic
obligations. Neither the compact bound nor the collar bound is asserted. -/
namespace SuperPolyChar2.Part63
open Polynomial Finset Filter Char2Chowla.Part27a1
open scoped Classical Topology
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

def movingCompactWeight (n cutoff : ℕ) (f : K[X]) : ℝ :=
  ∑ d ∈ (range (n+1)).filter (fun d => d ≤ cutoff),
    halfWeight n d * (movingMuRow d f - movingMuRow (n-d) f)

def movingCompact (n cutoff : ℕ) (h : K[X]) : ℝ :=
  movingGatedBracket n h (movingCompactWeight n cutoff) (movingCompactWeight n cutoff)

omit [CharP K 2] in
theorem moving_gated_eq_actual (n : ℕ) (h : K[X]) :
    MovingPrimePower.gated n h = movingGatedBracket n h movingLambda movingLambda := by
  rw [MovingPrimePower.gated_as_sum]
  rfl

/-- Both limits are uniform in the actual admissible target. Index k chooses
a compact band independently of n and h; only then may its degree cutoff
cut k n vary with n. -/
structure MovingAnalyticObligations (s : ℕ → K[X] → ℝ) (cut : ℕ → ℕ → ℕ) : Prop where
  compact : ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∀ h, MovingPrimePower.Admissible n h →
      dist (movingCompact n (cut k n) h / ((qK K : ℝ)^n * s n h)) 1 < ε
  collar : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ᶠ n : ℕ in atTop,
    ∀ h, MovingPrimePower.Admissible n h →
      dist (MovingPrimePower.gated n h / ((qK K : ℝ)^n * s n h))
        (movingCompact n (cut k n) h / ((qK K : ℝ)^n * s n h)) < ε

omit [CharP K 2] in
theorem MovingAnalyticObligations.gated_limit
    {s : ℕ → K[X] → ℝ} {cut : ℕ → ℕ → ℕ} (H : MovingAnalyticObligations s cut) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ h, MovingPrimePower.Admissible n h →
      dist (MovingPrimePower.gated n h / ((qK K : ℝ)^n * s n h)) 1 < ε :=
  uniform_of_compact_collar H.compact H.collar

theorem moving_uniform_twin_count_of_bands
    {c : ℝ} {s : ℕ → K[X] → ℝ} {cut : ℕ → ℕ → ℕ}
    (hc : 0 < c)
    (hs : ∀ᶠ n : ℕ in atTop, ∀ h, MovingPrimePower.Admissible n h → c ≤ s n h)
    (H : MovingAnalyticObligations s cut) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ h, MovingPrimePower.Admissible n h →
      dist ((n:ℝ)^2 * (MovingPrimePower.twins n h).card /
        ((qK K : ℝ)^n * s n h)) 1 < ε :=
  MovingPrimePower.uniform_twins_of_gated hc hs H.gated_limit

theorem moving_eventually_pairs_of_bands
    {c : ℝ} {s : ℕ → K[X] → ℝ} {cut : ℕ → ℕ → ℕ}
    (hc : 0 < c)
    (hs : ∀ᶠ n : ℕ in atTop, ∀ h, MovingPrimePower.Admissible n h → c ≤ s n h)
    (H : MovingAnalyticObligations s cut) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ h : K[X], MovingPrimePower.Admissible n h →
      ∃ P Q : K[X], P.Monic ∧ P.natDegree = n ∧ Irreducible P ∧
        Q.Monic ∧ Q.natDegree = n ∧ Irreducible Q ∧ P ≠ Q ∧ Q = P+h ∧ P+Q = h :=
  MovingPrimePower.eventually_pairs_of_gated hc hs H.gated_limit

end
end SuperPolyChar2.Part63
