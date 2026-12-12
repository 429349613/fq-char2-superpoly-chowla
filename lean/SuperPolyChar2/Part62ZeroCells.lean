import SuperPolyChar2.Part62Kernel
import SuperPolyChar2.Part62ZeroCoeff
import SuperPolyChar2.Part62ZeroMass

/-!
# Separation of the zero term at fixed sieve factors

The same ambient set of possible common divisors works for all four cells.
The resulting coefficient multiplies a product of two differences of rates.
-/

namespace SuperPolyChar2.Part62

open Polynomial Finset Part36b1b Part46f Part46h1
open Char2Chowla.Part27a1 Char2Chowla.Part27a3A
open scoped Classical Topology

noncomputable section
attribute [local instance] fintypeMonicDegK fintypeDegreeLTK

private theorem zero_pair_sum (N : ℕ) (D E : Pol) {Z Y B C : Pol} {t v T : ℕ}
    (hz : Z.Monic) (hy : Y.Monic) (hb : B ∈ monics K t) (hc : C ∈ monics K v)
    (ht : Z.natDegree + t ≤ T) :
    zPair N D E (Z*B) (Y*C) =
      ∑ A ∈ monicDegLeFinsetK K T,
        (2 : ℝ)^N * zeroCoeff (shift*(D+E)) A *
          (zeroMask A D Z B / 2^(Z.natDegree+t)) *
          (zeroMask A E Y C / 2^(Y.natDegree+v)) := by
  obtain ⟨bm, bd⟩ := mem_monic_layer.mp hb
  obtain ⟨cm, cd⟩ := mem_monic_layer.mp hc
  have hdeg : (Z*B).natDegree ≤ T := by rw [hz.natDegree_mul bm, bd]; exact ht
  by_cases hu : D ∣ Z*B
  · simp [zPair, zeroMask, hu]
  by_cases hw : E ∣ Y*C
  · simp [zPair, zeroMask, hw]
  calc
    _ = (2 : ℝ)^N / (2^(Z.natDegree+t) * 2^(Y.natDegree+v)) *
        (if gcd (Z*B) (Y*C) ∣ shift*(D+E) then (2 : ℝ)^(gcd (Z*B) (Y*C)).natDegree else 0) := by
      rw [zPair, hz.natDegree_mul bm, hy.natDegree_mul cm, bd, cd]
      simp only [hu, hw, not_false_eq_true, true_and, mul_ite, mul_zero]
    _ = _ := by
      rw [← zeroCoeff_common (shift*(D+E)) (Y*C) (hz.mul bm) hdeg, mul_sum]
      apply sum_congr rfl
      intro A _
      by_cases hp : A ∣ Z*B <;> by_cases hq : A ∣ Y*C <;>
        simp [zeroMask, hu, hw, hp, hq]
      ring

/-- A single cell expanded at every common divisor up to a common cutoff. -/
theorem zero_cell_sum (N i j : ℕ) (D E : Pol) {U V R S : Pol} {T : ℕ}
    (hz : (U*V).Monic) (hy : (R*S).Monic)
    (ht : (U*V).natDegree + (i-U.natDegree) ≤ T) :
    zCell N i j D E U V R S =
      ∑ A ∈ monicDegLeFinsetK K T,
        (2 : ℝ)^N * zeroCoeff (shift*(D+E)) A *
          zeroRate A D (U*V) (i-U.natDegree) * zeroRate A E (R*S) (j-R.natDegree) := by
  unfold zCell
  calc
    _ = ∑ B ∈ monics K (i-U.natDegree), ∑ C ∈ monics K (j-R.natDegree),
          ∑ A ∈ monicDegLeFinsetK K T,
            (2 : ℝ)^N * zeroCoeff (shift*(D+E)) A *
              (zeroMask A D (U*V) B / 2^((U*V).natDegree+(i-U.natDegree))) *
              (zeroMask A E (R*S) C / 2^((R*S).natDegree+(j-R.natDegree))) :=
      sum_congr rfl (fun _ hb => sum_congr rfl (fun _ hc => zero_pair_sum N D E hz hy hb hc ht))
    _ = _ := by
      conv_lhs => enter [2, B]; rw [sum_comm]
      rw [sum_comm]
      apply sum_congr rfl
      intro A _
      rw [zeroRate, zeroRate, sum_div, sum_div]
      conv_rhs => enter [1]; rw [mul_sum]
      conv_rhs => rw [sum_mul]
      simp only [mul_sum]

/-- The four zero cells factor exactly into two differences at the same
common divisor, including all repetitions in the sieve factors. -/
theorem zero_four_sum (N : ℕ) {m l : ℕ} (hl : l ≤ m) (D E : Pol) {U V R S : Pol}
    (hz : (U*V).Monic) (hy : (R*S).Monic) :
    four m l (fun i j => zCell N i j D E U V R S) =
      ∑ A ∈ monicDegLeFinsetK K ((U*V).natDegree+m),
        (2 : ℝ)^N * zeroCoeff (shift*(D+E)) A *
          (zeroRate A D (U*V) (m-U.natDegree) - zeroRate A D (U*V) (l-U.natDegree)) *
          (zeroRate A E (R*S) (m-R.natDegree) - zeroRate A E (R*S) (l-R.natDegree)) := by
  have hm : (U*V).natDegree + (m-U.natDegree) ≤ (U*V).natDegree+m := by omega
  have hs : (U*V).natDegree + (l-U.natDegree) ≤ (U*V).natDegree+m := by omega
  rw [four, zero_cell_sum N m m D E hz hy hm, zero_cell_sum N m l D E hz hy hm,
    zero_cell_sum N l m D E hz hy hs, zero_cell_sum N l l D E hz hy hs,
    ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

end
end SuperPolyChar2.Part62
