import SuperPolyChar2.Part60Defs

/-!
# Exact switching with two marked divisors

The marked weight stays on C and D in both orders of summation. In
characteristic two, adding h recovers F from B C = F + h, and conversely
recovers B C from Q D = F.
-/

namespace SuperPolyChar2.Part60

open Polynomial Finset Part46f Part46h1 Part59 Part53AdditiveVaughanArithmetic
open Char2Chowla.Part27a1
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K]

private theorem shifted_product_mem {h B C : K[X]} {n j : ℕ}
    (hh : h.natDegree < n) (hj : j ≤ n) (hB : B ∈ monics K (n-j)) (hC : C ∈ monics K j) :
    B*C+h ∈ monics K n := by
  obtain ⟨bm, bd⟩ := mem_monic_layer.mp hB
  obtain ⟨cm, cd⟩ := mem_monic_layer.mp hC
  have fd : (B * C).natDegree = n := by
    rw [bm.natDegree_mul cm, bd, cd, Nat.sub_add_cancel hj]
  have lt : h.natDegree < (B * C).natDegree := by omega
  exact mem_monic_layer.mpr ⟨(bm.mul cm).add_of_left (degree_lt_degree lt),
    (natDegree_add_eq_left_of_natDegree_lt lt).trans fd⟩

variable [CharP K 2]

omit [Fintype K] in
private theorem shift_involution (F h : K[X]) : F+h+h = F := by
  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]

omit [Fintype K] in
private theorem shift_iff (F G h : K[X]) : F = G+h ↔ G = F+h := by
  constructor
  · intro e
    rw [e, shift_involution]
  · intro e
    rw [e, shift_involution]

private theorem marked_weight_sum {h B C D : K[X]} {n j d k : ℕ}
    (hh : h.natDegree < n) (hj : j ≤ n) (hk : k+d = n)
    (hB : B ∈ monics K (n-j)) (hC : C ∈ monics K j) (hD : D ∈ monics K d) :
    (muK D : ℝ) * (if IsCoprime (B*C) h ∧ D ∣ B*C+h then (muK C : ℝ) else 0) =
      ∑ Q ∈ monics K k, if B*C = Q*D+h then
        (if IsCoprime B h then monicSign h C D true else 0) else 0 := by
  let w := if IsCoprime B h then monicSign h C D true else 0
  calc
    _ = if D ∣ B*C+h then w else 0 := by
      by_cases hu : IsCoprime B h <;> by_cases hv : IsCoprime C h <;>
        simp [w, monicSign, IsCoprime.mul_left_iff, hu, hv, mul_comm]
    _ = _ := by
      rw [add_unique_cofactor (shifted_product_mem hh hj hB hC) hD, show n-d = k by omega]
      apply sum_congr rfl
      intro Q _
      exact if_congr (shift_iff (Q*D) (B*C) h) rfl rfl

/-- Recover the unmarked quotient Q uniquely, then group by Q and B. -/
theorem dual_block {h : K[X]} {n j d : ℕ}
    (hh : h.natDegree < n) (hj : j ≤ n) (hd : d ≤ n) :
    markedBlock h n j d =
      ∑ Q ∈ monics K (n-d), ∑ B ∈ monics K (n-j), dualRow h j d Q B := by
  unfold markedBlock markedRow dualRow
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro B hB
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro C hC
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl (fun D hD => marked_weight_sum hh hj (Nat.sub_add_cancel hd) hB hC hD)

private theorem progression_complements {h C : K[X]} {n j : ℕ}
    (hh : h.natDegree < n) (hj : j ≤ n) (hC : C ∈ monics K j) :
    unitProgression h C n = ∑ B ∈ monics K (n-j),
      if IsCoprime (B*C) h then (mangoldt (B*C+h) : ℝ) else 0 := by
  let w : K[X] → ℝ := fun F => if IsCoprime F h then (mangoldt F : ℝ) else 0
  calc
    _ = ∑ F ∈ (monics K n).filter (fun F => C ∣ F+h), w F := by
      rw [unitProgression, sum_filter]
      apply sum_congr rfl
      intro F _
      by_cases hc : C ∣ F+h <;> simp [w, hc]
    _ = _ := by
      obtain ⟨cm, cd⟩ := mem_monic_layer.mp hC
      symm
      refine sum_bij (fun B _ => B*C+h) ?_ ?_ ?_ ?_
      · intro B hB
        exact mem_filter.mpr ⟨shifted_product_mem hh hj hB hC,
          by rw [shift_involution]; exact dvd_mul_left ..⟩
      · intro B _ B' _ he
        exact mul_right_cancel₀ cm.ne_zero (add_right_cancel he)
      · intro F hF
        obtain ⟨hf, B, hb⟩ := mem_filter.mp hF
        obtain ⟨fm, fd⟩ := mem_monic_layer.mp hf
        have lt : h.natDegree < F.natDegree := by omega
        have gm := fm.add_of_left (degree_lt_degree lt)
        have gd := (natDegree_add_eq_left_of_natDegree_lt lt).trans fd
        have bm := Monic.of_mul_monic_left cm (hb ▸ gm)
        rw [hb, cm.natDegree_mul bm] at gd
        exact ⟨B, mem_monic_layer.mpr ⟨bm, by omega⟩,
          by rw [mul_comm B C, ← hb, shift_involution]⟩
      · intro B _
        have cop : IsCoprime (B*C+h) h ↔ IsCoprime (B*C) h := by
          simpa using IsCoprime.add_mul_left_left_iff (x := B*C) (y := h) (z := (1 : K[X]))
        simp only [w, cop]

private theorem sum_positive_degrees {n : ℕ} {f : ℕ → ℝ} (hf : f 0 = 0) :
    (∑ d ∈ range (n+1), f d) = ∑ d ∈ Icc 1 n, f d := by
  symm
  apply sum_subset
  · intro d hd
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hd).2)
  · intro d hd h0
    rw [mem_range] at hd
    rw [mem_Icc] at h0
    rw [show d = 0 by omega, hf]

omit [CharP K 2] in
private theorem marked_full_product {h B C : K[X]} {n j : ℕ}
    (hh : h.natDegree < n) (hj : j ≤ n)
    (hB : B ∈ monics K (n-j)) (hC : C ∈ monics K j) :
    -(j : ℝ) * (muK C : ℝ) *
        (if IsCoprime (B*C) h then (mangoldt (B*C+h) : ℝ) else 0) =
      ∑ d ∈ Icc 1 n, ∑ D ∈ monics K d,
        (j : ℝ) * d * ((muK D : ℝ) *
          (if IsCoprime (B*C) h ∧ D ∣ B*C+h then (muK C : ℝ) else 0)) := by
  by_cases hu : IsCoprime (B*C) h
  · rw [ite_eq_left hu, mangoldt_divisor_layers (shifted_product_mem hh hj hB hC)]
    simp only [mul_sum]
    rw [sum_positive_degrees (by simp)]
    apply sum_congr rfl
    intro d _
    apply sum_congr rfl
    intro D _
    by_cases hd : D ∣ B*C+h <;> simp [hu, hd]
    ring
  · simp [hu]

/-- Both divisor degrees are retained, without splitting at the middle. -/
theorem marked_degree_sum {h : K[X]} {n j : ℕ} (hh : h.natDegree < n) (hj : j ≤ n) :
    (∑ C ∈ monics K j, -(j : ℝ) * (muK C : ℝ) * unitProgression h C n) =
      ∑ d ∈ Icc 1 n, (j : ℝ) * d * markedBlock h n j d := by
  unfold markedBlock markedRow
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  conv_rhs => enter [2, B, 2, d]; rw [sum_comm]
  conv_rhs => enter [2, B]; rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro C hC
  rw [progression_complements hh hj hC, mul_sum]
  exact sum_congr rfl (fun B hB => marked_full_product hh hj hB hC)

/-- The marked long range is exactly the complement of the short progressions. -/
theorem marked_switch {h : K[X]} {n : ℕ} (hh : h.natDegree < n) :
    unitCorrelation h n = shortContribution h n (7*n/10) + markedLong h n := by
  rw [unitCorrelation_eq hh (show 7*n/10 ≤ n by omega), longContribution, markedLong]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [← degreeBlock_sum hh j, marked_degree_sum hh (mem_Ioc.mp hj).2]

end
end SuperPolyChar2.Part60
