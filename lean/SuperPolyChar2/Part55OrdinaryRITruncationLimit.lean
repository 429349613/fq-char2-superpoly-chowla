import Mathlib.Topology.Instances.Real.Lemmas

/-! # Pass from finite-depth approximations to the exact sequence limit -/
namespace SuperPolyChar2.Part55OrdinaryRITruncationLimit
open Filter
open scoped Topology

theorem tendsto_of_truncations {X : Type*} [PseudoMetricSpace X]
    {f : ℕ → X} {g : ℕ → ℕ → X} {a : ℕ → X} {L : X}
    {e₁ e₂ : ℕ → ℝ}
    (row : ∀ k, Tendsto (g k) atTop (𝓝 (a k)))
    (h₁ : Tendsto e₁ atTop (𝓝 0))
    (h₂ : Tendsto e₂ atTop (𝓝 0))
    (ferr : ∀ k, ∀ᶠ n in atTop, dist (f n) (g k n) ≤ e₁ k)
    (aerr : ∀ k, dist (a k) L ≤ e₂ k) :
    Tendsto f atTop (𝓝 L) := by
  apply Metric.tendsto_nhds.mpr
  intro ε E
  have ep : 0<ε/3 := by linarith
  have bound {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) :
      ∀ᶠ k in atTop, e k < ε/3 := by
    filter_upwards [Metric.tendsto_nhds.mp he _ ep] with k hk
    rw [Real.dist_eq,sub_zero] at hk
    exact (abs_lt.mp hk).2
  have F₁ := bound h₁
  have F₂ := bound h₂
  obtain ⟨k,hk₁,hk₂⟩ := (F₁.and F₂).exists
  filter_upwards [Metric.tendsto_nhds.mp (row k) _ ep,ferr k] with n hn fn
  have D := dist_triangle (f n) (g k n) L
  have A := dist_triangle (g k n) (a k) L
  linarith only [D,A,hn,fn,aerr k,hk₁,hk₂]

end SuperPolyChar2.Part55OrdinaryRITruncationLimit

#print axioms SuperPolyChar2.Part55OrdinaryRITruncationLimit.tendsto_of_truncations
