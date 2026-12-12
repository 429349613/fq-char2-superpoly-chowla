import SuperPolyChar2.Part62ZeroCells

/-!
# Cancellation and the geometric tail of the zero-frequency cross term

The common-divisor terms with short modulus have exactly stable frequencies
in both intervals. Each remaining degree costs a single inverse power of
two after summing over the monic divisors in that degree.
-/

namespace SuperPolyChar2.Part62

open Polynomial Finset Part36b1b Part46f Part46h1
open Char2Chowla.Part27a1 Char2Chowla.Part27a3A
open scoped Classical Topology

noncomputable section
attribute [local instance] fintypeMonicDegK fintypeDegreeLTK

private theorem zero_geometric_tail (T c : ℕ) :
    (∑ r ∈ range (T+1), if c < r then (1 : ℝ) / 2^r else 0) ≤ 1 / 2^c := by
  by_cases h : T ≤ c
  · rw [sum_eq_zero (fun r hr => ite_eq_right (show ¬ c < r by
      have := mem_range.mp hr
      omega))]
    positivity
  have he : (range (T+1)).filter (fun r => c < r) = Ico (c+1) (T+1) := by
    ext r
    rw [mem_filter, mem_range, mem_Ico]
    omega
  rw [← sum_filter, he]
  simp_rw [← one_div_pow]
  rw [geom_sum_Ico (by norm_num : (1/2 : ℝ) ≠ 1) (show c+1 ≤ T+1 by omega),
    pow_succ (1/2 : ℝ) c]
  calc
    _ = (1/2 : ℝ)^c - 2*(1/2 : ℝ)^(T+1) := by ring
    _ ≤ _ := sub_le_self _ (by positivity)

private theorem zero_weighted_tail {C : ℝ} (hc : 0 ≤ C) (T c : ℕ) (w : Pol → ℝ)
    (hs : ∀ A, A.Monic → A.natDegree ≤ c → w A = 0)
    (hw : ∀ A, A.Monic →
      |w A| ≤ C * (1 / (2 : ℝ)^A.natDegree) * (1 / (2 : ℝ)^A.natDegree)) :
    |∑ A ∈ monicDegLeFinsetK K T, w A| ≤ C * (1 / (2 : ℝ)^c) := by
  rw [zero_sum_layers]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ r ∈ range (T+1), C * (if c < r then (1 : ℝ)/2^r else 0) := by
      apply sum_le_sum
      intro r _
      by_cases h : c < r
      · rw [ite_eq_left h]
        apply (abs_sum_le_sum_abs ..).trans
        calc
          _ ≤ ∑ _A ∈ monics K r, C * (1 / (2 : ℝ)^r) * (1 / (2 : ℝ)^r) := by
            apply sum_le_sum
            intro A hA
            obtain ⟨am, ad⟩ := mem_monic_layer.mp hA
            simpa only [ad] using hw A am
          _ = _ := by
            rw [sum_const, nsmul_eq_mul, zero_monics_card, Nat.cast_pow, Nat.cast_ofNat]
            field_simp
      · have hzero : ∑ A ∈ monics K r, w A = 0 := by
          apply sum_eq_zero
          intro A hA
          obtain ⟨am, ad⟩ := mem_monic_layer.mp hA
          exact hs A am (by omega)
        rw [hzero, abs_zero, ite_eq_right h, mul_zero]
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (zero_geometric_tail T c) hc

/-- The same two divisor conditions can be imposed on both layers even
when their moduli overlap. Only complete periods of length deg(A D) and
deg(A E) enter the cancellation. -/
theorem zero_four_bound {N m l c : ℕ} {D E U V R S : Pol}
    (hl : l ≤ m) (hD : D.Monic) (hE : E.Monic) (hne : shift*(D+E) ≠ 0)
    (hU : U.Monic) (hV : V.Monic) (hR : R.Monic) (hS : S.Monic)
    (h₁ : c + D.natDegree + (U*V).natDegree ≤ l)
    (h₂ : c + E.natDegree + (R*S).natDegree ≤ l) :
    |four m l (fun i j => zCell N i j D E U V R S)| ≤
      (2 : ℝ)^N * (2 : ℝ)^(2*(shift*(D+E)).natDegree+1) * (1 / 2^c) := by
  have hz := hU.mul hV
  have hy := hR.mul hS
  rw [zero_four_sum N hl D E hz hy]
  apply zero_weighted_tail (by positivity)
  · intro A ha hd
    rw [hU.natDegree_mul hV] at h₁
    rw [hR.natDegree_mul hS] at h₂
    have hleft : zeroRate A D (U*V) (m-U.natDegree) =
        zeroRate A D (U*V) (l-U.natDegree) := zeroRate_stable _ ha hD (by omega) (by omega)
    have hright : zeroRate A E (R*S) (m-R.natDegree) =
        zeroRate A E (R*S) (l-R.natDegree) := zeroRate_stable _ ha hE (by omega) (by omega)
    rw [hleft, hright, sub_self, mul_zero, zero_mul]
  · intro A ha
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2^N)]
    apply mul_le_mul _ (zeroRate_diff_le E _ _ ha hy) (abs_nonneg _) (by positivity)
    apply mul_le_mul _ (zeroRate_diff_le D _ _ ha hz) (abs_nonneg _) (by positivity)
    exact mul_le_mul_of_nonneg_left (zeroCoeff_bound hne ha) (by positivity)

private theorem zero_shift_degree : shift.natDegree = 2 := by
  unfold shift
  rw [natDegree_add_eq_left_of_natDegree_lt (by simp : (X : Pol).natDegree <
    (X^2 : Pol).natDegree), natDegree_X_pow]

/-- The zero-frequency bound uses distinct monic multipliers.
It holds without any primality assumption on the two multipliers. -/
theorem zero_cross {n m d : ℕ} {D E U V R S : Pol}
    (hn : 1000000 ≤ n) (hH : n/10 ≤ m) (hd : 100000*d ≤ n)
    (hD : D.Monic) (hdD : D.natDegree = d) (hE : E.Monic) (hdE : E.natDegree = d)
    (hne : D ≠ E)
    (hU : U.Monic) (hu : 100000*U.natDegree ≤ n)
    (hV : V.Monic) (hv : 100000*V.natDegree ≤ n)
    (hR : R.Monic) (hr : 100000*R.natDegree ≤ n)
    (hS : S.Monic) (hs : 100000*S.natDegree ≤ n) :
    |four m (n/10) (fun i j => zCell (n-d) i j D E U V R S)| ≤
      (2 : ℝ)^(n-d) / 2^(n/100) := by
  have sh : shift ≠ 0 := by
    intro h
    have hdeg := zero_shift_degree
    rw [h, natDegree_zero] at hdeg
    contradiction
  have hsum : D+E ≠ 0 := by
    intro h
    have eq : D = -E := eq_neg_of_add_eq_zero_left h
    exact hne (eq.trans (CharTwo.neg_eq E))
  have hJ := mul_ne_zero sh hsum
  have jd : (shift*(D+E)).natDegree ≤ 2+d := by
    rw [natDegree_mul sh hsum, zero_shift_degree]
    exact Nat.add_le_add_left ((natDegree_add_le D E).trans (by omega)) _
  have h₁ : n/20 + D.natDegree + (U*V).natDegree ≤ n/10 := by
    rw [hU.natDegree_mul hV]
    omega
  have h₂ : n/20 + E.natDegree + (R*S).natDegree ≤ n/10 := by
    rw [hR.natDegree_mul hS]
    omega
  apply (zero_four_bound (N := n-d) hH hD hE hJ hU hV hR hS h₁ h₂).trans
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), mul_assoc, ← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)

end
end SuperPolyChar2.Part62
