import SuperPolyChar2.Part45nSquarefullCount
import SuperPolyChar2.Part46h1MarkedSwap

/-! # Repeated prime factors in a pair of monic multipliers

A square divisor of each multiplier detects at least one third of its
squarefull degree. Counting the two witnesses together keeps the full
saving from the sum of their degrees over every finite field.
-/

namespace SuperPolyChar2.Part59

open Polynomial Finset Part46f Part46h1
open Char2Chowla.Part27a1 Char2Chowla.Part27a3A Char2Chowla.Part27b1A
open Char2Chowla.Part27b2A
open scoped Classical

attribute [local instance] fintypeMonicDegK

variable {K : Type*} [Field K]

/-- Total degree of the repeated prime factors, with their full multiplicities. -/
noncomputable def rho (M : K[X]) : ℕ := (sqfullPartK M).natDegree

theorem rho_eq_sum (M : K[X]) :
    rho M = ∑ P ∈ (irredSuppK M).filter (fun P => 2 ≤ multK M P),
      multK M P * P.natDegree := by
  unfold rho sqfullPartK
  rw [natDegree_prod_of_monic _ _ (fun _ hP =>
    (monic_of_mem_irredSuppK (mem_filter.mp hP).1).pow _)]
  exact sum_congr rfl (fun _ hP =>
    (monic_of_mem_irredSuppK (mem_filter.mp hP).1).natDegree_pow _)

/-- If the squarefull part is a²b³, take the square divisor (ab)². -/
theorem rho_square_witness {M : K[X]} (hM : M.Monic) :
    ∃ D R : K[X], D.Monic ∧ R.Monic ∧ M = D ^ 2 * R ∧ rho M ≤ 3 * D.natDegree := by
  obtain ⟨a, b, ha, hb, h⟩ := Part45n.square_cube_representation M
  refine ⟨a * b, sqfreePartK M * b, ha.mul hb, (sqfreePartK_monic M).mul hb, ?_, ?_⟩
  · exact (monic_eq_sqfreePartK_mul_sqfullPartK hM).trans (by rw [h]; ring)
  · rw [rho, h, (ha.pow 2).natDegree_mul (hb.pow 3), ha.natDegree_pow, hb.natDegree_pow,
      ha.natDegree_mul hb]
    omega

/-- The ordered pair consists of a degree-k multiplier Q and a degree-b multiplier B. -/
noncomputable def badMultipliers (K : Type*) [Field K] [Fintype K] (n k b : ℕ) :
    Finset (K[X] × K[X]) :=
  ((monics K k) ×ˢ (monics K b)).filter fun p => n < 1000 * (rho p.1 + rho p.2)

private noncomputable def squareLayer (K : Type*) [Field K] [Fintype K] (k i : ℕ) :
    Finset K[X] :=
  ((monics K i) ×ˢ (monics K (k - 2 * i))).image fun p => p.1 ^ 2 * p.2

private theorem squareLayer_card (K : Type*) [Field K] [Fintype K] {k i : ℕ}
    (hi : 2 * i ≤ k) : (squareLayer K k i).card ≤ qK K ^ (k - i) := by
  have hc (d : ℕ) : (monics K d).card = qK K ^ d := by
    rw [monics, card_image_of_injective _ Subtype.val_injective, card_univ, card_monicDegK]
  unfold squareLayer
  apply card_image_le.trans
  rw [card_product, hc, hc, ← pow_add, show i + (k - 2 * i) = k - i by omega]

private theorem squareLayer_cover [Fintype K] {k : ℕ} {M : K[X]} (hm : M ∈ monics K k) :
    ∃ i, 2 * i ≤ k ∧ rho M ≤ 3 * i ∧ M ∈ squareLayer K k i := by
  obtain ⟨hM, hd⟩ := mem_monic_layer.mp hm
  obtain ⟨D, R, hD, hR, he, hr⟩ := rho_square_witness hM
  rw [he, (hD.pow 2).natDegree_mul hR, hD.natDegree_pow] at hd
  refine ⟨D.natDegree, by omega, hr, mem_image.mpr ⟨(D, R), ?_, he.symm⟩⟩
  have hdR : R.natDegree = k - 2 * D.natDegree := by omega
  exact mem_product.mpr ⟨mem_monic_layer.mpr ⟨hD, rfl⟩, mem_monic_layer.mpr ⟨hR, hdR⟩⟩

/-- Integer form including the strict cutoff and the degree-zero layers. -/
theorem badMultipliers_card_nat (K : Type*) [Field K] [Fintype K] (n k b : ℕ) :
    (badMultipliers K n k b).card * qK K ^ (n / 3000 + 1) ≤
      (k + 1) * (b + 1) * qK K ^ (k + b) := by
  let I := ((range (k + 1)) ×ˢ (range (b + 1))).filter fun ij =>
    2 * ij.1 ≤ k ∧ 2 * ij.2 ≤ b ∧ n < 3000 * (ij.1 + ij.2)
  let S (ij : ℕ × ℕ) := (squareLayer K k ij.1) ×ˢ (squareLayer K b ij.2)
  have cover : badMultipliers K n k b ⊆ I.biUnion S := by
    intro p hp
    obtain ⟨hm, hr⟩ := mem_filter.mp hp
    obtain ⟨hQ, hB⟩ := mem_product.mp hm
    obtain ⟨i, hi, hri, hsi⟩ := squareLayer_cover hQ
    obtain ⟨j, hj, hrj, hsj⟩ := squareLayer_cover hB
    refine mem_biUnion.mpr ⟨(i, j), mem_filter.mpr ⟨?_, ?_⟩, mem_product.mpr ⟨hsi, hsj⟩⟩
    · exact mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩
    · exact ⟨hi, hj, by omega⟩
  have hI : I.card ≤ (k + 1) * (b + 1) := by
    apply (card_filter_le _ _).trans
    rw [card_product, card_range, card_range]
  calc
    _ ≤ (∑ ij ∈ I, (S ij).card) * qK K ^ (n / 3000 + 1) :=
      Nat.mul_le_mul_right _ ((card_le_card cover).trans card_biUnion_le)
    _ ≤ ∑ _ ∈ I, qK K ^ (k + b) := by
      rw [sum_mul]
      apply sum_le_sum
      intro ij hij
      obtain ⟨hi, hj, he⟩ := (mem_filter.mp hij).2
      dsimp only [S]
      rw [card_product]
      apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul (squareLayer_card K hi)
        (squareLayer_card K hj))).trans
      rw [← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right Fintype.card_pos (by omega)
    _ ≤ _ := by
      rw [sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ hI

/-- Real-exponent form of the joint repeated-factor tail. -/
theorem badMultipliers_card (K : Type*) [Field K] [Fintype K] (n k b : ℕ) :
    ((badMultipliers K n k b).card : ℝ) ≤
      ((k + 1 : ℕ) : ℝ) * ((b + 1 : ℕ) : ℝ) *
        (qK K : ℝ) ^ ((k : ℝ) + b - (n : ℝ) / 3000) := by
  have hq1 : (1 : ℝ) ≤ qK K := by
    exact_mod_cast (show 1 ≤ qK K from Fintype.card_pos)
  have hq : (0 : ℝ) < qK K := lt_of_lt_of_le zero_lt_one hq1
  have hn : (n : ℝ) < 3000 * ((n / 3000 + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show n < 3000 * (n / 3000 + 1) by omega)
  have h : ((badMultipliers K n k b).card : ℝ) ≤
      ((k + 1 : ℕ) : ℝ) * ((b + 1 : ℕ) : ℝ) * (qK K : ℝ) ^ (k + b) /
        (qK K : ℝ) ^ (n / 3000 + 1) := by
    apply (le_div_iff₀ (pow_pos hq (n / 3000 + 1))).mpr
    exact_mod_cast badMultipliers_card_nat K n k b
  apply h.trans
  rw [mul_div_assoc, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_sub hq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le hq1
  rw [Nat.cast_add]
  linarith

end SuperPolyChar2.Part59
