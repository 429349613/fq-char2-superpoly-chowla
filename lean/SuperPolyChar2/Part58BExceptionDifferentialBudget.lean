import SuperPolyChar2.Part58BExceptionDifferentialRows
import SuperPolyChar2.Part58BExceptionCoverage
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Exact transfer of the binary row count to the coverage exponent -/
namespace SuperPolyChar2.Part58BExceptionDifferential
open Polynomial Finset Part58BExceptionCoverage
noncomputable section

private theorem half_gap (x a : ℕ) :
    min (x : ℝ) ((a : ℝ)/2) ≤ ((min x (a/2) : ℕ) : ℝ) + 1/2 := by
  rcases le_total x (a/2) with h | h
  · rw [min_eq_left h]
    linarith [min_le_left (x : ℝ) ((a : ℝ)/2)]
  · rw [min_eq_right h]
    have he : (a : ℝ) ≤ 2*((a/2 : ℕ) : ℝ)+1 := by
      exact_mod_cast (show a ≤ 2*(a/2)+1 by omega)
    linarith [min_le_right (x : ℝ) ((a : ℝ)/2)]

/-- At fixed square-root degree e all rounding and branch costs
together fit in six bits. -/
theorem block_kernel {h : (ZMod 2)[X]} {n i j x e : ℕ}
    (hh : h ≠ 0) (hdeg : h.natDegree ≤ 2) (hl : h.natDegree < x)
    (hij : i ≤ j) (hn : i+j ≤ n) (he : 2*e ≤ i) :
    (blockCount h n i j x e : ℝ) / 2^n ≤
      (2:ℝ) ^ (kernel n (j-i : ℕ) x + 6) := by
  let v := j-i
  let U := n+x - min v (2*x) + v/4 + 5
  let D := n+x - min x ((n-v)/2) - min x (v/2) + 3
  let k := kernel n v x
  have hv : v ≤ n := by unfold v; omega
  have hU : (U : ℝ) ≤ (n:ℝ)+k+5 := by
    have hid : (U : ℝ) + min (v:ℝ) (2*x) = (n:ℝ) + x + ((v/4 : ℕ) : ℝ) + 5 := by
      exact_mod_cast (show U + min v (2*x) = n+x+v/4+5 by unfold U; omega)
    have hq : 4*((v/4 : ℕ) : ℝ) ≤ (v:ℝ) := by exact_mod_cast (show 4*(v/4) ≤ v by omega)
    have hle : (x:ℝ) - min (v:ℝ) (2*x) + (v:ℝ)/4 ≤ k := le_max_left _ _
    linarith
  have hD : (D : ℝ) ≤ (n:ℝ)+k+5 := by
    have hid : (D : ℝ) + ((min x ((n-v)/2) : ℕ) : ℝ) + ((min x (v/2) : ℕ) : ℝ) =
        (n:ℝ)+x+3 := by
      exact_mod_cast (show D + min x ((n-v)/2) + min x (v/2) = n+x+3 by unfold D; omega)
    have ha := half_gap x (n-v)
    rw [Nat.cast_sub hv] at ha
    have hle : (x:ℝ) - min (x:ℝ) (((n:ℝ)-v)/2) - min (x:ℝ) ((v:ℝ)/2) ≤ k :=
      le_max_right _ _
    linarith [half_gap x v]
  have hb : (blockCount h n i j x e : ℝ) ≤ (2:ℝ)^U + (2:ℝ)^D := by
    exact_mod_cast binary_block_bound hh hdeg hl hij hn he
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 2^n)).mpr
  apply hb.trans
  rw [← Real.rpow_natCast (2:ℝ) U, ← Real.rpow_natCast (2:ℝ) D,
      ← Real.rpow_natCast (2:ℝ) n]
  apply (add_le_add (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hU)
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hD)).trans
  change _ ≤ (2:ℝ)^(k+6) * (2:ℝ)^(n:ℝ)
  rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2),
    show k+6+(n:ℝ) = (n:ℝ)+k+5+1 by ring, Real.rpow_add (by norm_num : (0:ℝ) < 2) _ 1,
    Real.rpow_one, mul_two]

/-- Sum over every square-root degree, with no sparsity loss in the
exponent. This is the differentiated alternative, not all exceptions. -/
theorem all_squares_kernel {h : (ZMod 2)[X]} {n i j x : ℕ}
    (hh : h ≠ 0) (hdeg : h.natDegree ≤ 2) (hl : h.natDegree < x)
    (hij : i ≤ j) (hn : i+j ≤ n) :
    (∑ e ∈ range (i/2+1), (blockCount h n i j x e : ℝ)) / 2^n ≤
      ((i/2+1 : ℕ) : ℝ) * (2:ℝ) ^ (kernel n (j-i : ℕ) x + 6) := by
  rw [sum_div]
  apply (sum_le_sum (s := range (i/2+1))
    (fun e hmem => block_kernel (e := e) hh hdeg hl hij hn
      (by have := mem_range.mp hmem; omega))).trans
  rw [sum_const, card_range, nsmul_eq_mul]

#print axioms block_kernel
#print axioms all_squares_kernel
end
end SuperPolyChar2.Part58BExceptionDifferential
