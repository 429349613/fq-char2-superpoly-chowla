import SuperPolyChar2.Part46dSemiprimeStrip
import SuperPolyChar2.Part34a1SquareDivisorReduction

/-! # Finite signed reduction from primes to distinct triprimes

The identity retains the weighted sieve sum, the balanced semiprime strip and
the residual term for every degree. All sums are over monic polynomials.
-/

namespace SuperPolyChar2.Part46f

open Finset Polynomial SuperPolyChar2.Part46a SuperPolyChar2.Part46d
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical

variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeMonicDegK

noncomputable def monics (K : Type*) [Field K] [Fintype K] (n : ℕ) : Finset K[X] :=
  (univ : Finset (MonicDegK K n)).image Subtype.val

private theorem mem_monics {n : ℕ} {F : K[X]} : F ∈ monics K n ↔ F.Monic ∧ F.natDegree = n := by
  classical
  simp [monics, MonicDegK]

/-- Each product is counted once, regardless of the ordering of its three factors. -/
noncomputable def fullTriprimes (K : Type*) [Field K] [Fintype K] (n z y : ℕ) : Finset K[X] :=
  (monics K n).filter (FullTriple z y)

noncomputable def sieveSum (f : K[X] → ℤ) (h : K[X]) (n z y : ℕ) : ℤ :=
  ∑ F ∈ monics K n, weight z y F * f (F+h)

private theorem filter_strip (n y : ℕ) :
    (monics K n).filter (Strip y) = stripPolynomials K n y := by
  ext F
  simp only [mem_filter, mem_monics, mem_stripPolynomials, and_assoc]

/-- Signed form of the polynomial Buchstab identity. The coefficient of a
distinct triprime with three eligible factors is exactly two. -/
theorem signed_prime_reduction (f : K[X] → ℤ) (h : K[X]) {n z y : ℕ}
    (hz : z ≤ y) (hy : y < n) (hn : n < 3*(y+1)) :
    (∑ P ∈ monicIrredFinsetK K n, f (P+h)) =
      sieveSum f h n z y + 2 * ∑ F ∈ fullTriprimes K n z y, f (F+h) -
      (∑ F ∈ stripPolynomials K n y, f (F+h)) +
      ∑ F ∈ monics K n, (remainder z y F : ℤ) * f (F+h) := by
  classical
  have he : (monics K n).filter Irreducible = monicIrredFinsetK K n := rfl
  rw [← he, ← filter_strip, fullTriprimes, sieveSum, sum_filter, sum_filter, sum_filter,
    mul_sum, ← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro F hF
  have hdeg := (mem_monics.mp hF).2
  rw [buchstab_pointwise hz (hdeg ▸ hy) (hdeg ▸ hn)]
  split_ifs <;> ring

/-- Absolute error from discarding the strip and the residual, for any
integer-valued arithmetic function bounded in absolute value by one. -/
theorem signed_reduction_error (f : K[X] → ℤ) (hf : ∀ F, |f F| ≤ 1) (h : K[X])
    {n z y : ℕ} (hz : z ≤ y) (hy : y < n) (hn : n < 3*(y+1)) :
    |(∑ P ∈ monicIrredFinsetK K n, f (P+h)) -
      (sieveSum f h n z y + 2 * ∑ F ∈ fullTriprimes K n z y, f (F+h))| ≤
      ((stripPolynomials K n y).card : ℤ) + ∑ F ∈ monics K n, (remainder z y F : ℤ) := by
  rw [signed_prime_reduction f h hz hy hn]
  let S := ∑ F ∈ stripPolynomials K n y, f (F+h)
  let R := ∑ F ∈ monics K n, (remainder z y F : ℤ) * f (F+h)
  have hstrip : |S| ≤ ((stripPolynomials K n y).card : ℤ) :=
    (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun F _ => hf (F+h))).trans_eq (by simp))
  have hrem : |R| ≤ ∑ F ∈ monics K n, (remainder z y F : ℤ) := by
    apply (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
    intro F _
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    simpa using mul_le_mul_of_nonneg_left (hf (F+h)) (Nat.cast_nonneg (remainder z y F))
  change |(_ - S + R) - _| ≤ _
  have hab : |R-S| ≤ |R| + |S| := abs_sub _ _
  have heq : ∀ x : ℤ, x - S + R - x = R-S := by intro x; ring
  rw [heq]
  linarith

/-- Both arithmetic functions satisfy the finite signed reduction error bound. -/
theorem mobius_liouville_reduction [CharP K 2] (h : K[X]) {n z y : ℕ}
    (hz : z ≤ y) (hy : y < n) (hn : n < 3*(y+1)) :
    ∀ f ∈ ([muK, SuperPolyChar2.Part34.lamK] : List (K[X] → ℤ)),
      |(∑ P ∈ monicIrredFinsetK K n, f (P+h)) -
        (sieveSum f h n z y + 2 * ∑ F ∈ fullTriprimes K n z y, f (F+h))| ≤
        ((stripPolynomials K n y).card : ℤ) + ∑ F ∈ monics K n, (remainder z y F : ℤ) := by
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact signed_reduction_error _ abs_muK_le_one h hz hy hn
  · exact signed_reduction_error _ SuperPolyChar2.Part34.abs_lamK_le_one h hz hy hn

end SuperPolyChar2.Part46f
