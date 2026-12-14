import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! The uniform moving-target limit uses a single cutoff (then a single
degree threshold), not a cutoff or a limit chosen for each target. -/
namespace SuperPolyChar2.Part63
open Filter
open scoped Topology

theorem tendsto_of_compact_collar {M : ℕ → ℝ} {compact : ℕ → ℕ → ℝ} {c : ℝ}
    (hcompact : ∀ k : ℕ, Tendsto (compact k) atTop (𝓝 c))
    (hcollar : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ,
      ∀ᶠ n : ℕ in atTop, dist (M n) (compact k n) < ε) :
    Tendsto M atTop (𝓝 c) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k,hk⟩ := hcollar (ε/2) (by linarith)
  have hl := Metric.tendsto_nhds.mp (hcompact k) (ε/2) (by linarith)
  filter_upwards [hk,hl] with n hn hn'
  have hh := dist_triangle (M n) (compact k n) c
  linarith

/-- For any varying set of admissible targets, combine two genuinely uniform
estimates without selecting a cutoff depending on the target or the degree. -/
theorem uniform_of_compact_collar {H : Type*} {admissible : ℕ → H → Prop}
    {M : ℕ → H → ℝ} {compact : ℕ → ℕ → H → ℝ} {c : ℝ}
    (hcompact : ∀ k : ℕ, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop, ∀ h, admissible n h → dist (compact k n h) c < ε)
    (hcollar : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ,
      ∀ᶠ n : ℕ in atTop, ∀ h, admissible n h → dist (M n h) (compact k n h) < ε) :
    ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop, ∀ h, admissible n h → dist (M n h) c < ε := by
  intro ε hε
  obtain ⟨k,hk⟩ := hcollar (ε/2) (by linarith)
  have hl := hcompact k (ε/2) (by linarith)
  filter_upwards [hk,hl] with n hn hn' h hadm
  have ht := dist_triangle (M n h) (compact k n h) c
  linarith only [ht, hn h hadm, hn' h hadm]

theorem uniform_count_positive {H : Type*} {admissible : ℕ → H → Prop}
    {count : ℕ → H → ℕ} {scale : ℕ → H → ℝ}
    (hclose : ∀ᶠ n : ℕ in atTop, ∀ h, admissible n h →
      dist ((count n h : ℝ)*scale n h) 1 < 1/2) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ h, admissible n h → 0 < count n h := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hclose
  refine ⟨N, fun n hn h hh => Nat.pos_of_ne_zero ?_⟩
  intro hc
  have hf := hN n hn h hh
  rw [hc, Nat.cast_zero, zero_mul, dist_comm, Real.dist_eq] at hf
  norm_num at hf

end SuperPolyChar2.Part63
