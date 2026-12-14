import SuperPolyChar2.Part58WallFinite
import SuperPolyChar2.Part63CollarAlgebra

/-! # All-polynomial complementary-degree von Mangoldt decomposition -/
namespace SuperPolyChar2.Part63
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open SuperPolyChar2.Part58 Part36b1b Part46f Part46h1
open scoped Classical
noncomputable section

def muRow (i : ℕ) (f : R) : ℝ :=
  ∑ a ∈ monics (ZMod 2) i, if a ∣ f then (muK a : ℝ) else 0

theorem row_eq_muRow (n i : ℕ) (f : R) :
    row n i f = ((n : ℝ) - i) * muRow i f := by
  unfold row muRow
  rw [mul_sum]
  apply sum_congr rfl
  intro a ha
  have had := (mem_monic_layer.mp ha).2
  by_cases hd : a ∣ f
  · simp [hd, w, had, mul_comm]
  · simp [hd]

theorem muRow_sum_eq {n : ℕ} {f : R} (hf : f ∈ monics (ZMod 2) n) :
    (∑ i ∈ range (n+1), muRow i f) = ∑ a ∈ monicDivisorsK f, (muK a : ℝ) := by
  classical
  have hdeg := (mem_monic_layer.mp hf).2
  have hs : ∀ a ∈ monicDegLeFinsetK (ZMod 2) n, a.natDegree ∈ range (n+1) := by
    intro a ha
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_monicDegLeFinsetK.mp ha).2)
  have hfilter : (monicDegLeFinsetK (ZMod 2) n).filter (· ∣ f) = monicDivisorsK f := by
    unfold monicDivisorsK
    rw [hdeg]
  rw [← hfilter, sum_filter, ← sum_fiberwise_of_maps_to hs]
  apply sum_congr rfl
  intro i hi
  have e : (monicDegLeFinsetK (ZMod 2) n).filter (fun a => a.natDegree = i) =
      monics (ZMod 2) i := by
    ext a
    simp only [mem_filter, mem_monicDegLeFinsetK, mem_monic_layer]
    have hi' := mem_range.mp hi
    constructor
    · exact fun p => ⟨p.1.1,p.2⟩
    · exact fun p => ⟨⟨p.1,by omega⟩,p.2⟩
  rw [e,muRow]

theorem muRow_sum_zero {n : ℕ} (hn : 0 < n) {f : R}
    (hf : f ∈ monics (ZMod 2) n) :
    (∑ i ∈ range (n+1), muRow i f) = 0 := by
  obtain ⟨fm,fd⟩ := mem_monic_layer.mp hf
  have hne : f ≠ 1 := by
    intro he
    rw [he, natDegree_one] at fd
    omega
  rw [muRow_sum_eq hf, ← Int.cast_sum, Part47j.monic_divisor_mobius fm]
  simp [hne]

theorem mangoldt_half_complement {n : ℕ} (hn : 0 < n) {f : R}
    (hf : f ∈ monics (ZMod 2) n) :
    Lambda f =
      ∑ d ∈ range (n+1), halfWeight n d * (muRow d f - muRow (n-d) f) := by
  rw [sum_halfWeight_complement, Lambda_rows hf]
  simp only [row_eq_muRow]
  have h : (∑ i ∈ range (n+1), ((n : ℝ) / 2) * muRow i f) = 0 := by
    rw [← mul_sum, muRow_sum_zero hn hf, mul_zero]
  calc
    _ = ∑ i ∈ range (n+1), (((n : ℝ)/2 - i) * muRow i f +
          ((n : ℝ)/2) * muRow i f) := by
      apply sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [sum_add_distrib, h, add_zero]

/-- Use the same short-degree weighting on the divisor and its cofactor. -/
def shortDivisor (n : ℕ) (f : R) : ℝ :=
  ∑ d ∈ range (n+1), halfWeight n d * muRow d f

def shortCofactor (n : ℕ) (f : R) : ℝ :=
  ∑ d ∈ range (n+1), halfWeight n d * muRow (n-d) f

theorem Lambda_eq_short_sub_cofactor {n : ℕ} (hn : 0 < n) {f : R}
    (hf : f ∈ monics (ZMod 2) n) :
    Lambda f = shortDivisor n f - shortCofactor n f := by
  rw [mangoldt_half_complement hn hf]
  simp only [shortDivisor, shortCofactor, mul_sub, sum_sub_distrib]

/-- Exact signed two-sided expansion against the actual fixed translate. -/
theorem bracket_Lambda_eq_four_terms {n : ℕ} (hn : 2 < n) :
    bracket n Lambda Lambda =
      bracket n (shortDivisor n) (shortDivisor n) -
      bracket n (shortDivisor n) (shortCofactor n) -
      bracket n (shortCofactor n) (shortDivisor n) +
      bracket n (shortCofactor n) (shortCofactor n) := by
  have hn' : 0 < n := by omega
  unfold bracket
  rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro f hf
  rw [Lambda_eq_short_sub_cofactor hn' hf,
      Lambda_eq_short_sub_cofactor hn' (shift_mem hn hf)]
  ring

end
end SuperPolyChar2.Part63
