import Mathlib

/-! # Pairwise witness moments and correlation on a finite probability space -/

open scoped BigOperators
open Finset

namespace SuperPolyChar2.Part39a

/-- Uniform average over a finite sample space. -/
noncomputable def wAvg {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card α

variable {α ι : Type*} [Fintype α] [Fintype ι]

private theorem mean_const [Nonempty α] (c : ℝ) : wAvg (fun _ : α => c) = c := by
  have hp : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  simp [wAvg, nsmul_eq_mul, hp.ne']

private theorem mean_add (f g : α → ℝ) :
    wAvg (fun x => f x + g x) = wAvg f + wAvg g := by
  simp [wAvg, Finset.sum_add_distrib, add_div]

private theorem mean_sub (f g : α → ℝ) :
    wAvg (fun x => f x - g x) = wAvg f - wAvg g := by
  simp [wAvg, Finset.sum_sub_distrib, sub_div]

private theorem mean_scale (c : ℝ) (f : α → ℝ) :
    wAvg (fun x => c * f x) = c * wAvg f := by
  unfold wAvg
  rw [← Finset.mul_sum]
  ring

private theorem mean_sum (g : ι → α → ℝ) :
    wAvg (fun x => ∑ i, g i x) = ∑ i, wAvg (g i) := by
  unfold wAvg
  rw [Finset.sum_comm, Finset.sum_div]

variable [Nonempty α]

private theorem mean_sq_corr_le (f R : α → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    |wAvg (fun x => R x * f x)| ≤ Real.sqrt (wAvg (fun x => R x ^ 2)) := by
  classical
  have hp : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hf' : ∑ x, (f x) ^ 2 ≤ (Fintype.card α : ℝ) := by
    calc
      _ ≤ ∑ _x : α, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
        rw [← sq_abs]
        nlinarith [hf x, abs_nonneg (f x)]
      _ = _ := by simp
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α) R f
  have hcs' := hcs.trans (mul_le_mul_of_nonneg_left hf'
    (Finset.sum_nonneg fun x _ => sq_nonneg (R x)))
  have hs : (wAvg (fun x => R x * f x)) ^ 2 ≤ wAvg (fun x => R x ^ 2) := by
    unfold wAvg
    rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hp) hp]
    nlinarith only [mul_le_mul_of_nonneg_right hcs' hp.le]
  have hn : 0 ≤ wAvg (fun x => R x ^ 2) := le_trans (sq_nonneg _) hs
  nlinarith only [hs, sq_abs (wAvg (fun x => R x * f x)),
    Real.sq_sqrt hn, Real.sqrt_nonneg (wAvg (fun x => R x ^ 2))]

omit [Fintype ι] in
private theorem centered_moment (Y : ι → α → ℝ) {u : ℝ}
    (hm : ∀ i, wAvg (Y i) = u) (i j : ι) :
    wAvg (fun x => (Y i x - u) * (Y j x - u)) =
      wAvg (fun x => Y i x * Y j x) - u ^ 2 := by
  have he : (fun x => (Y i x - u) * (Y j x - u)) =
      (fun x => ((Y i x * Y j x - u * Y i x) - u * Y j x) + u ^ 2) := by
    funext x
    ring
  rw [he, mean_add, mean_sub, mean_sub, mean_scale, mean_scale, mean_const, hm i, hm j]
  ring

/-- The variance of the unnormalized sum is at most the sum of diagonal second
moments when the off-diagonal mixed moments factor. -/
theorem witness_sum_variance (Y : ι → α → ℝ) {u V : ℝ}
    (hm : ∀ i, wAvg (Y i) = u)
    (hmix : ∀ i j, i ≠ j → wAvg (fun x => Y i x * Y j x) = u ^ 2)
    (hdiag : ∀ i, wAvg (fun x => Y i x ^ 2) ≤ V) :
    wAvg (fun x => (∑ i, (Y i x - u)) ^ 2) ≤ (Fintype.card ι : ℝ) * V := by
  classical
  have he : (fun x => (∑ i, (Y i x - u)) ^ 2) =
      (fun x => ∑ i, ∑ j, (Y i x - u) * (Y j x - u)) := by
    funext x
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  rw [he, mean_sum]
  calc
    _ ≤ ∑ _i : ι, V := Finset.sum_le_sum fun i _ => by
      rw [mean_sum, Finset.sum_eq_single i, centered_moment Y hm i i]
      · have hd := hdiag i
        simp only [sq] at hd
        linarith only [hd, sq_nonneg u]
      · intro j _ hji
        rw [centered_moment Y hm, hmix i j (Ne.symm hji), sub_self]
      · simp
    _ = _ := by simp [nsmul_eq_mul]

/-- Transfer cancellation from weighted correlations when the normalized sum of
witnesses is close to one in mean square. No joint moments beyond pairs are needed. -/
theorem abs_mean_le_of_witness_moments [Nonempty ι]
    (Y : ι → α → ℝ) (f : α → ℝ) {u V B : ℝ} (hu : 0 < u)
    (hm : ∀ i, wAvg (Y i) = u)
    (hmix : ∀ i j, i ≠ j → wAvg (fun x => Y i x * Y j x) = u ^ 2)
    (hdiag : ∀ i, wAvg (fun x => Y i x ^ 2) ≤ V)
    (hf : ∀ x, |f x| ≤ 1)
    (hweighted : ∀ i, |wAvg (fun x => Y i x * f x)| ≤ B) :
    |wAvg f| ≤ B / u + Real.sqrt (V / ((Fintype.card ι : ℝ) * u ^ 2)) := by
  classical
  let N : ℝ := Fintype.card ι
  have hN : 0 < N := by dsimp [N]; exact_mod_cast Fintype.card_pos (α := ι)
  have hNu : 0 < N * u := mul_pos hN hu
  let R : α → ℝ := fun x => (N*u)⁻¹ * ∑ i, (Y i x - u)
  have hvar : wAvg (fun x => R x ^ 2) ≤ V / (N * u ^ 2) := by
    simp only [R, mul_pow]
    rw [mean_scale]
    have hb := mul_le_mul_of_nonneg_left (witness_sum_variance Y hm hmix hdiag)
      (sq_nonneg ((N*u)⁻¹))
    refine hb.trans_eq ?_
    change ((N*u)⁻¹)^2 * (N*V) = V / (N*u^2)
    field_simp
  have herr := (mean_sq_corr_le f R hf).trans (Real.sqrt_le_sqrt hvar)
  have he : (fun x => (N*u)⁻¹ * ∑ i, Y i x * f x) = (fun x => f x + R x * f x) := by
    funext x
    simp only [R, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Finset.sum_mul]
    change _ = f x + ((N*u)⁻¹ * ((∑ i, Y i x) - N*u)) * f x
    field_simp
    ring
  have hb : |∑ i, wAvg (fun x => Y i x * f x)| ≤ N * B := by
    calc
      _ ≤ ∑ i, |wAvg (fun x => Y i x * f x)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : ι, B := Finset.sum_le_sum fun i _ => hweighted i
      _ = _ := by simp [N, nsmul_eq_mul]
  have hsum : |wAvg f + wAvg (fun x => R x * f x)| ≤ B / u := by
    rw [← mean_add, ← he, mean_scale, mean_sum, abs_mul, abs_of_pos (inv_pos.mpr hNu)]
    refine (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hNu.le)).trans_eq ?_
    field_simp
  calc
    |wAvg f| = |(wAvg f + wAvg (fun x => R x * f x)) - wAvg (fun x => R x * f x)| := by
      congr 1
      ring
    _ ≤ _ := (abs_sub _ _).trans (add_le_add hsum herr)

end SuperPolyChar2.Part39a
