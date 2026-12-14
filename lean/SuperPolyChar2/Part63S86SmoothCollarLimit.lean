import SuperPolyChar2.Part63LimitAssembly
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The S86 exponent and the uniform limiting step for the smooth cutoff.
Write x = 1/δ. The input is the S86 rate log(x)/x^(3/2−√2), not the
quadratic estimate in the former sharp collar. -/

namespace SuperPolyChar2.Part63

open Filter
open scoped Topology

noncomputable def smoothCollarExponent : ℝ := 3/2 - Real.sqrt 2

theorem smoothCollarExponent_pos : 0 < smoothCollarExponent := by
  unfold smoothCollarExponent
  by_contra! hh
  have hprod : 0 ≤ (Real.sqrt 2 - 3/2) * (Real.sqrt 2 + 3/2) := by
    apply mul_nonneg
    · linarith only [hh]
    · positivity
  nlinarith only [hprod, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

noncomputable def smoothCollarRate (x : ℝ) : ℝ := Real.log x / x ^ smoothCollarExponent

theorem smoothCollarRate_tendsto : Tendsto smoothCollarRate atTop (𝓝 0) :=
  (isLittleO_log_rpow_atTop smoothCollarExponent_pos).tendsto_div_nhds_zero

/-- Work directly with a real smooth cutoff: choose x once, before n and h.
For x>20000 we have δ=1/x<5e-5, so S85 may keep t₀=floor(n/2000). -/
theorem uniform_from_smooth_compact_collar {H : Type*} {admissible : ℕ → H → Prop}
    {M : ℕ → H → ℝ} {compact : ℝ → ℕ → H → ℝ} {c C : ℝ}
    (hcompact : ∀ x, 20000 < x → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop, ∀ h, admissible n h → dist (compact x n h) c < ε)
    (hcollar : ∀ x, 20000 < x → ∀ᶠ n : ℕ in atTop, ∀ h, admissible n h →
      dist (M n h) (compact x n h) ≤ C * smoothCollarRate x) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ h, admissible n h → dist (M n h) c < ε := by
  intro ε hε
  have hc : Tendsto (fun x => C * smoothCollarRate x) atTop (𝓝 (0:ℝ)) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul smoothCollarRate_tendsto
  obtain ⟨y, hy⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp hc (ε/2) (by linarith only [hε]))
  let x := max 20001 y
  have hx : (20000:ℝ) < x := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hb := hy x (le_max_right _ _)
  rw [Real.dist_eq, sub_zero] at hb
  have hsmall : C * smoothCollarRate x < ε/2 := (le_abs_self _).trans_lt hb
  filter_upwards [hcompact x hx (ε/2) (by linarith only [hε]), hcollar x hx] with n ha hb' h hh
  have ht := dist_triangle (M n h) (compact x n h) c
  linarith only [ht, ha h hh, hb' h hh, hsmall]

end SuperPolyChar2.Part63