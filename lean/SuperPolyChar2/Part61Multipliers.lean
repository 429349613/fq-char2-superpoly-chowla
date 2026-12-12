import SuperPolyChar2.Part59Long
import SuperPolyChar2.Part60Dual

/-!
# Complementary multipliers for the two long marked divisors

The exceptional set is the joint square-divisor tail at the rescaled
integer cutoff. Its contribution includes one factor of q for rounding.
-/

namespace SuperPolyChar2.Part61

open Polynomial Finset Part46f Part46h1 Part59 Part60 Char2Chowla.Part27a1
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K]

/-- The change of variables needs only the degree bounds and three
free coefficients, independently of how the two marked degrees compare. -/
theorem graph_origin {h Q B : K[X]} {n j d : ℕ}
    (hj : j ≤ n) (hd : d ≤ n) (hl : 3 ≤ j+d-n) (hh : h.natDegree ≤ 2)
    (hQ : Q ∈ monics K (n-d)) (hB : B ∈ monics K (n-j)) (ha : admissible h Q B) :
    ∃ C₀ Z₀ : K[X], C₀.degree < Q.degree ∧
      Z₀.natDegree ≤ max (B.natDegree - 1) (2 - Q.natDegree) ∧
      B * C₀ = Q * Z₀ + h ∧
      dualRow h j d Q B = signSum h Q B C₀ Z₀ (j+d-n) true := by
  obtain ⟨qm, qd⟩ := mem_monic_layer.mp hQ
  obtain ⟨bm, bd⟩ := mem_monic_layer.mp hB
  obtain ⟨C₀, Z₀, hc, hz, he⟩ := fixedOrigin_exists bm qm ha.1 hh
  refine ⟨C₀, Z₀, hc, hz, he, ?_⟩
  have hC : Q.natDegree + (j+d-n) = j := by omega
  have hD : B.natDegree + (j+d-n) = d := by omega
  have hs := sum_fixedPairs_ite bm qm ha.1 hc hz he hl (fun C D => monicSign h C D true)
  rw [hC, hD] at hs
  simpa only [dualRow, ite_eq_left ha.2.1, signSum] using hs

private theorem graph_multiplier_bound {q A : ℝ} {n k b L : ℕ} (hq : 1 ≤ q)
    (he : k+b+L=n) (hA : 0 ≤ A) :
    q^(k+b) * (A * ((n:ℝ)+1) * q^L * (q^(-(1:ℝ)/80000))^n) +
      (((k+1:ℕ):ℝ) * ((b+1:ℕ):ℝ) * q^((k:ℝ)+b-((n/10:ℕ):ℝ)/3000)) * q^L ≤
    (A+q) * ((n:ℝ)+1)^2 * q^n * (q^(-(1:ℝ)/80000))^n := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have he' : (k:ℝ)+b+L = (n:ℝ) := by exact_mod_cast he
  have hdiv : (n:ℝ) ≤ 10 * ((n/10:ℕ):ℝ) + 9 := by
    exact_mod_cast (show n ≤ 10 * (n/10) + 9 by omega)
  let t := (q^(-(1:ℝ)/80000))^n
  have ht : 0 ≤ t := by unfold t; positivity
  have hpow : q^((k:ℝ)+b-((n/10:ℕ):ℝ)/3000) * q^L ≤ q * q^n * t := by
    calc
      _ ≤ q^((n:ℝ)+1+(-(1:ℝ)/80000)*n) := by
        rw [← Real.rpow_natCast q L, ← Real.rpow_add hq0]
        apply Real.rpow_le_rpow_of_exponent_le hq
        linarith [Nat.cast_nonneg (α := ℝ) n]
      _ = _ := by
        rw [Real.rpow_add hq0, Real.rpow_add hq0, Real.rpow_natCast, Real.rpow_one,
          Real.rpow_mul_natCast hq0.le]
        unfold t
        ring
  have hn : (n:ℝ)+1 ≤ ((n:ℝ)+1)^2 := by
    rw [sq]
    exact le_mul_of_one_le_right (by positivity) (by simp)
  have hkb : ((k+1:ℕ):ℝ) * ((b+1:ℕ):ℝ) ≤ ((n:ℝ)+1)^2 := by
    rw [sq]
    exact_mod_cast Nat.mul_le_mul (show k+1 ≤ n+1 by omega) (show b+1 ≤ n+1 by omega)
  calc
    _ = A * ((n:ℝ)+1) * (q^(k+b) * q^L) * t +
        ((k+1:ℕ):ℝ) * ((b+1:ℕ):ℝ) * (q^((k:ℝ)+b-((n/10:ℕ):ℝ)/3000) * q^L) := by
      unfold t
      ring
    _ ≤ A * ((n:ℝ)+1)^2 * q^n * t + ((n:ℝ)+1)^2 * (q * q^n * t) := by
      rw [← pow_add, he]
      exact add_le_add (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn hA) (by positivity)) ht)
        (mul_le_mul hkb hpow (by positivity) (by positivity))
    _ = _ := by unfold t; ring

/-- Sum a uniform estimate on the good rows and the full degree bound
on the joint exceptional set. No coprimality of the summation indices
is needed here. -/
theorem sum_graph_rows {n k b L : ℕ} {A : ℝ} (he : k+b+L=n) (hA : 0 ≤ A)
    (f : K[X] → K[X] → ℝ)
    (allRows : ∀ Q ∈ monics K k, ∀ B ∈ monics K b, |f Q B| ≤ (qK K:ℝ)^L)
    (good : ∀ Q ∈ monics K k, ∀ B ∈ monics K b, 10000*(rho Q + rho B) ≤ n →
      |f Q B| ≤ A*((n:ℝ)+1)*(qK K:ℝ)^L*((qK K:ℝ)^(-(1:ℝ)/80000))^n) :
    |∑ Q ∈ monics K k, ∑ B ∈ monics K b, f Q B| ≤
      (A+(qK K:ℝ))*((n:ℝ)+1)^2*(qK K:ℝ)^n*((qK K:ℝ)^(-(1:ℝ)/80000))^n := by
  let T := (monics K k) ×ˢ (monics K b)
  let V := A*((n:ℝ)+1)*(qK K:ℝ)^L*((qK K:ℝ)^(-(1:ℝ)/80000))^n
  have hV : 0 ≤ V := by unfold V; positivity
  have hrow (p : K[X] × K[X]) (hp : p ∈ T) :
      |f p.1 p.2| ≤ V + if n/10 < 1000 * (rho p.1 + rho p.2) then (qK K:ℝ)^L else 0 := by
    obtain ⟨hQ, hB⟩ := mem_product.mp hp
    split
    · exact (allRows _ hQ _ hB).trans (le_add_of_nonneg_left hV)
    · rw [add_zero]
      exact good _ hQ _ hB (by omega)
  have hc : (T.card:ℝ) = (qK K:ℝ)^(k+b) := by
    simp only [T, card_product, monics_size, Nat.cast_mul, Nat.cast_pow, pow_add]
  rw [← sum_product (f := fun p : K[X] × K[X] => f p.1 p.2)]
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum hrow).trans
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, hc]
  have hq : (1:ℝ) ≤ qK K := by exact_mod_cast (Fintype.card_pos : 1 ≤ qK K)
  refine (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (badMultipliers_card K (n/10) k b) (by positivity))).trans ?_
  exact graph_multiplier_bound hq he hA

end
end SuperPolyChar2.Part61
