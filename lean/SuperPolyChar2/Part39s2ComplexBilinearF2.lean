import SuperPolyChar2.Part39sComplexWeights
import SuperPolyChar2.Part39qBilinearChowla

/-! # The linear Möbius bilinear estimate with complex coefficients -/

namespace SuperPolyChar2.Part39s

open Polynomial Finset Filter
open Char2Chowla.Part27a1 Char2Chowla.Part27b2D
open SuperPolyChar2.Part39a SuperPolyChar2.Part39d SuperPolyChar2.Part39q
open scoped Classical Topology

private abbrev F := ZMod 2
noncomputable local instance part39s2ComplexBilinearF2Inst1 (n : ℕ) : Fintype (MonicDegK F n) := fintypeMonicDegK F n

/-- The shifted Möbius bilinear sum normalized by the number of monic pairs. -/
noncomputable def complexBilinearMuOne (A B : ℕ) (α β : F[X] → ℂ) : ℂ :=
  (∑ a : MonicDegK F A, ∑ b : MonicDegK F B, α a.1 * β b.1 * (muK (a.1*b.1+1) : ℂ)) /
    ((2 : ℂ)^A * (2 : ℂ)^B)

private noncomputable def extendWeight {n : ℕ} (f : MonicDegK F n → ℝ) (z : F[X]) : ℝ :=
  if hz : z.Monic ∧ z.natDegree = n then f ⟨z, hz⟩ else 0

private theorem extendWeight_apply {n : ℕ} (f : MonicDegK F n → ℝ) (x : MonicDegK F n) :
    extendWeight f x.1 = f x := by simp [extendWeight, x.2]

private theorem abs_extendWeight {n : ℕ} {f : MonicDegK F n → ℝ} (hf : ∀ x, |f x| ≤ 1)
    (z : F[X]) : |extendWeight f z| ≤ 1 := by
  unfold extendWeight
  split_ifs with hz
  · exact hf ⟨z, hz⟩
  · norm_num

private theorem complex_bound_of_real_bound {A B : ℕ} {E : ℝ}
    (h : ∀ f g : F[X] → ℝ, (∀ a, |f a| ≤ 1) → (∀ b, |g b| ≤ 1) →
      |bilinearMuOne A B f g| ≤ E)
    (α β : F[X] → ℂ) (hα : ∀ x, ‖α x‖ ≤ 1) (hβ : ∀ x, ‖β x‖ ≤ 1) :
    ‖complexBilinearMuOne A B α β‖ ≤ 4 * E := by
  let K (x : MonicDegK F A) (y : MonicDegK F B) : ℝ := muK (x.1*y.1+1)
  have hq : qK F = 2 := by decide
  have hb (f : MonicDegK F A → ℝ) (hf : ∀ x, |f x| ≤ 1)
      (g : MonicDegK F B → ℝ) (hg : ∀ y, |g y| ≤ 1) :
      |wAvg (fun x => f x * wAvg (fun y => g y * K x y))| ≤ E := by
    have he := h (extendWeight f) (extendWeight g) (abs_extendWeight hf) (abs_extendWeight hg)
    simpa only [bilinearMuOne, extendWeight_apply, wAvg, card_monicDegK, hq, Nat.cast_pow,
      Nat.cast_ofNat, ← mul_div_assoc, Finset.mul_sum, ← Finset.sum_div, ← mul_assoc,
      div_div, mul_comm ((2 : ℝ) ^ B) ((2 : ℝ) ^ A), K] using he
  have he := complex_bilinear_le_four K hb (fun x => α x.1) (fun y => β y.1)
    (fun x => hα x.1) (fun y => hβ y.1)
  rw [complex_bilinear_eq_sum] at he
  simpa only [complexBilinearMuOne, card_monicDegK, hq, Nat.cast_pow, Nat.cast_ofNat,
    K, Complex.ofReal_intCast] using he

/-- Uniform quantitative linear-band estimate for arbitrary complex weights. -/
theorem complexBilinearMuOne_linear_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ A : ℕ in atTop, ∀ B ≤ A/1000,
      ∀ α β : F[X] → ℂ, (∀ a, ‖α a‖ ≤ 1) → (∀ b, ‖β b‖ ≤ 1) →
      ‖complexBilinearMuOne A B α β‖ ^ 2 ≤ 16 * (Real.exp (-c * Real.sqrt A) +
        (1/2:ℝ)^B + 4 * (1/2:ℝ)^(4*witnessRadius 2 A+1)) := by
  obtain ⟨c,hc,hreal⟩ := bilinearMuOne_linear_bound
  refine ⟨c,hc,?_⟩
  filter_upwards [hreal] with A ha B hB α β hα hβ
  let E := Real.exp (-c * Real.sqrt A) + (1/2:ℝ)^B + 4 * (1/2:ℝ)^(4*witnessRadius 2 A+1)
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hreal' (f g : F[X] → ℝ) (hf : ∀ x, |f x| ≤ 1) (hg : ∀ x, |g x| ≤ 1) :
      |bilinearMuOne A B f g| ≤ Real.sqrt E :=
    Real.le_sqrt_of_sq_le (ha B hB f g hf hg)
  have hs := complex_bound_of_real_bound hreal' α β hα hβ
  calc ‖complexBilinearMuOne A B α β‖ ^ 2 ≤ (4 * Real.sqrt E) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hs _
    _ = 16 * E := by rw [mul_pow, Real.sq_sqrt hE]; norm_num

/-- Cancellation throughout the growing part of the linear band, uniformly in
both complex weights, which may be chosen separately in every degree. -/
theorem complexBilinearMuOne_linear_F2 (B : ℕ → ℕ) (hB : Tendsto B atTop atTop)
    (hband : ∀ᶠ A : ℕ in atTop, B A ≤ A/1000) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ A : ℕ in atTop, ∀ α β : F[X] → ℂ,
      (∀ a, ‖α a‖ ≤ 1) → (∀ b, ‖β b‖ ≤ 1) → ‖complexBilinearMuOne A (B A) α β‖ < ε := by
  have hreal := bilinearMuOne_linear_F2 B hB hband (ε := ε / 8) (by positivity)
  filter_upwards [hreal] with A ha α β hα hβ
  have hs := complex_bound_of_real_bound (A := A) (B := B A) (E := ε / 8)
    (fun f g hf hg => (ha f g hf hg).le) α β hα hβ
  linarith

end SuperPolyChar2.Part39s
