import Char2Chowla.Part27a1FrobSplitAndMobiusFq

/-! # An upper bound for the three-prime remainder near degree n/3 -/

namespace SuperPolyChar2.Part46b

open Finset Char2Chowla.Part27a1
variable (K : Type*) [Field K] [Fintype K] [CharP K 2]

/-- Number of ordered triples of monic irreducibles with each degree at
least z and total degree 3z+g. Repetitions are included. -/
noncomputable def orderedTriprimes (z g : ℕ) : ℕ :=
  ∑ i ∈ range (g + 1), ∑ j ∈ range (g - i + 1),
    Iq K (z + i) * Iq K (z + j) * Iq K (z + (g - i - j))

/-- A uniform integer bound, including g = 0. The two factors of g+1
come from the two free degrees before the third degree is determined. -/
theorem ordered_triprime_bound {z : ℕ} (hz : 1 ≤ z) (g : ℕ) :
    z ^ 3 * orderedTriprimes K z g ≤ (g + 1) ^ 2 * qK K ^ (3 * z + g) := by
  have single (u : ℕ) : z * Iq K (z + u) ≤ qK K ^ (z + u) :=
    (Nat.mul_le_mul_right _ (Nat.le_add_right z u)).trans (Iq_upper_bound (K := K) (by omega))
  have summand {i j : ℕ} (hi : i ≤ g) (hj : j ≤ g - i) :
      z ^ 3 * (Iq K (z+i) * Iq K (z+j) * Iq K (z+(g-i-j))) ≤ qK K ^ (3*z+g) := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul (single i) (single j)) (single (g-i-j))
    rw [← pow_add, ← pow_add, show z+i+(z+j)+(z+(g-i-j)) = 3*z+g by omega] at h
    simpa only [pow_succ, pow_zero, one_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
  unfold orderedTriprimes
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ range (g + 1), (g + 1) * qK K ^ (3*z+g) := by
      apply sum_le_sum
      intro i hi
      have hi' := mem_range.mp hi
      rw [Finset.mul_sum]
      calc
        _ ≤ ∑ _j ∈ range (g-i+1), qK K ^ (3*z+g) :=
          sum_le_sum fun j hj => summand (by omega) (by have := mem_range.mp hj; omega)
        _ = (g-i+1) * qK K ^ (3*z+g) := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by simp [pow_two, Nat.mul_assoc]

/-- Prime-count normalization. Dividing through gives a quadratic loss in
(g+1)/n for z comparable to n, with no prime distribution input in progressions. -/
theorem ordered_triprime_prime_normalization {z : ℕ} (hz : 1 ≤ z) (g : ℕ) :
    z ^ 3 * orderedTriprimes K z g ≤
      (g + 1) ^ 2 * (2 * ((3*z+g) * Iq K (3*z+g))) :=
  (ordered_triprime_bound K hz g).trans
    (Nat.mul_le_mul_left _ (Iq_lower_bound (K := K) (by omega)))

/-- For a lower cutoff of at least n/4, the relative error in prime-count
normalization is at most 128 ((g+1)/n)^2. All quantities are integers here
so that the endpoint, degree rounding, and small degrees are explicit. -/
theorem ordered_triprime_quadratic {n z g : ℕ} (hz : 1 ≤ z)
    (hn : n = 3*z+g) (hband : n ≤ 4*z) :
    n^2 * orderedTriprimes K z g ≤ 128 * (g+1)^2 * Iq K n := by
  have hc := ordered_triprime_prime_normalization K hz g
  rw [← hn] at hc
  have hcube := Nat.pow_le_pow_left hband 3
  have h₁ := Nat.mul_le_mul_right (orderedTriprimes K z g) hcube
  have h₂ := Nat.mul_le_mul_left 64 hc
  have h₃ : n * (n^2 * orderedTriprimes K z g) ≤ n * (128 * (g+1)^2 * Iq K n) := by
    calc
      _ = n^3 * orderedTriprimes K z g := by ring
      _ ≤ (4*z)^3 * orderedTriprimes K z g := h₁
      _ = 64 * (z^3 * orderedTriprimes K z g) := by ring
      _ ≤ _ := by convert h₂ using 1; ring
  exact Nat.le_of_mul_le_mul_left h₃ (by omega)

end SuperPolyChar2.Part46b
