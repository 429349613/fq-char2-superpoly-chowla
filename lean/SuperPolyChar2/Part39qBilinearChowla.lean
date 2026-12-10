import SuperPolyChar2.Part39mLinearWitnessClosure
import SuperPolyChar2.Part39oBilinearTransfer

/-! # A positive linear band for the shifted Möbius bilinear form over the binary field -/

namespace SuperPolyChar2.Part39q

open Polynomial Finset Filter
open Char2Chowla.Part27a1 Char2Chowla.Part27b2D
open SuperPolyChar2.Part32d SuperPolyChar2.Part39a SuperPolyChar2.Part39d
open SuperPolyChar2.Part39m SuperPolyChar2.Part39o SuperPolyChar2.Part37b
open scoped Classical Topology

local notation "BinaryField" => ZMod 2
noncomputable local instance part39qBilinearChowlaInst1 (n : ℕ) : Fintype (MonicDegK BinaryField n) := fintypeMonicDegK BinaryField n
noncomputable local instance part39qBilinearChowlaInst2 (n : ℕ) : Fintype (degreeLT BinaryField n) := fintypeDegreeLTK BinaryField n

/-- Normalized sum over the two full sets of monic polynomials. -/
noncomputable def bilinearMuOne (A B : ℕ) (α β : BinaryField[X] → ℝ) : ℝ :=
  (∑ a : MonicDegK BinaryField A, ∑ b : MonicDegK BinaryField B, α a.1 * β b.1 * (muK (a.1*b.1+1) : ℝ)) /
    ((2:ℝ)^A * (2:ℝ)^B)

private theorem bilinearMuOne_eq (A B : ℕ) (α β : BinaryField[X] → ℝ) :
    bilinearMuOne A B α β = wAvg (fun x : degreeLT BinaryField A =>
      α (monicOfDegLT A x).1 * wAvg (fun b : MonicDegK BinaryField B =>
        β b.1 * (muK (b.1 * (monicOfDegLT A x).1 + 1) : ℝ))) := by
  have hcard := Fintype.card_congr (monicOfDegLT (K := BinaryField) A)
  simp only [wAvg, hcard, card_monicDegK, Nat.cast_pow]
  have hq : qK BinaryField = 2 := by decide
  rw [show (qK BinaryField : ℝ) = 2 by exact_mod_cast hq]
  have he := (monicOfDegLT (K := BinaryField) A).sum_comp (fun a =>
    ∑ b : MonicDegK BinaryField B, α a.1 * (β b.1 * (muK (b.1*a.1 + 1) : ℝ)))
  simp only [← mul_div_assoc, Finset.mul_sum, ← Finset.sum_div, div_div]
  rw [he, mul_comm ((2:ℝ)^B) ((2:ℝ)^A)]
  unfold bilinearMuOne
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [mul_comm a.1 b.1,mul_assoc]

/-- A bound uniform in all short degrees up to a linear fraction and in both real weights. -/
theorem bilinearMuOne_linear_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ A : ℕ in atTop, ∀ B ≤ A/1000,
      ∀ α β : BinaryField[X] → ℝ, (∀ a, |α a| ≤ 1) → (∀ b, |β b| ≤ 1) →
      |bilinearMuOne A B α β|^2 ≤ Real.exp (-c * Real.sqrt A) + (1/2:ℝ)^B +
        4 * (1/2:ℝ)^(4*witnessRadius 2 A+1) := by
  obtain ⟨c,hc,hmain⟩ := retained_pair_sqrt_F2
  refine ⟨c,hc,?_⟩
  filter_upwards [hmain] with A hpair B hB α β hα hβ
  let _ : Nonempty (MonicDegK BinaryField B) := ⟨(monicOfDegLT B) 0⟩
  let J := 4 * witnessRadius 2 A + 1
  let bad (b : MonicDegK BinaryField B) := ∃ s : BinaryField[X], s.Monic ∧ J ≤ s.natDegree ∧ s^2 ∣ b.1
  let kernel (x : degreeLT BinaryField A) (b : MonicDegK BinaryField B) : ℝ :=
    muK (b.1 * (monicOfDegLT A x).1 + 1)
  have hkernel (x : degreeLT BinaryField A) (b : MonicDegK BinaryField B) : |kernel x b| ≤ 1 := by
    dsimp [kernel]; exact_mod_cast abs_muK_le_one _
  have hoff (i j : MonicDegK BinaryField B) (hne : i ≠ j) (hi : ¬ bad i) (hj : ¬ bad j) :
      |wAvg (fun x => kernel x i * kernel x j)| ≤ Real.exp (-c * Real.sqrt A) := by
    let b : Fin 2 → BinaryField[X] := ![i.1,j.1]
    have hb : ∀ s, (b s).Monic := by intro s; fin_cases s <;> first | exact i.2.1 | exact j.2.1
    have hd : ∀ s, (b s).natDegree ≤ B := by intro s; fin_cases s <;> first | exact i.2.2.le | exact j.2.2.le
    have hret : ∀ s, ¬ ∃ d : BinaryField[X], d.Monic ∧ J ≤ d.natDegree ∧ d^2 ∣ b s := by
      intro s; fin_cases s <;> first | exact hi | exact hj
    simpa [kernel,b,Fin.prod_univ_two] using hpair B hB b hb hd (fun heq => hne (Subtype.ext heq)) hret
  have hs := bilinear_sq_le kernel (fun x => α (monicOfDegLT A x).1) (fun b => β b.1)
    hkernel (fun _ => hα _) (fun _ => hβ _) bad (Real.exp_nonneg _) hoff
  have hq : qK BinaryField = 2 := by decide
  have hdr := density_large_square_divisor_le (K := BinaryField) B J
  have hr : ((univ.filter bad).card : ℝ) / (2:ℝ)^B ≤ 2 * (1/2:ℝ)^J := by
    rw [hq] at hdr
    norm_num at hdr ⊢
    linarith only [hdr]
  rw [bilinearMuOne_eq]
  simp only [card_monicDegK,hq,Nat.cast_pow,Nat.cast_ofNat] at hs
  refine hs.trans ?_
  rw [div_pow,one_pow]
  change _ ≤ _ + 4 * (1/2:ℝ)^J
  linarith only [show 2 * ((univ.filter bad).card : ℝ) / (2:ℝ)^B ≤
      4 * (1/2:ℝ)^J by rw [mul_div_assoc]; linarith only [hr]]

/-- For every growing short degree in the indicated band the cancellation is uniform
in the two weights, even when both vary with the total degree. -/
theorem bilinearMuOne_linear_F2 (B : ℕ → ℕ) (hB : Tendsto B atTop atTop)
    (hband : ∀ᶠ A : ℕ in atTop, B A ≤ A/1000) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ A : ℕ in atTop, ∀ α β : BinaryField[X] → ℝ,
      (∀ a, |α a| ≤ 1) → (∀ b, |β b| ≤ 1) → |bilinearMuOne A (B A) α β| < ε := by
  obtain ⟨c,hc,hmain⟩ := bilinearMuOne_linear_bound
  have hr : Tendsto (fun A => 4*witnessRadius 2 A+1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [witnessRadius_eventually 2 k] with A hA
    have := hA.1
    omega
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1)
  have he : Tendsto (fun A : ℕ => Real.exp (-c * Real.sqrt A)) atTop (𝓝 0) := by
    have hs := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Function.comp_def,neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (hs.const_mul_atTop hc)
  have htot := (he.add (hp.comp hB)).add ((hp.comp hr).const_mul 4)
  simp only [add_zero, mul_zero] at htot
  filter_upwards [hmain,hband,htot.eventually_lt_const (sq_pos_of_pos hε)] with A ha hba heps
  intro α β hα hβ
  have hs := (ha (B A) hba α β hα hβ).trans_lt heps
  exact (sq_lt_sq₀ (abs_nonneg _) hε.le).mp hs

end SuperPolyChar2.Part39q
