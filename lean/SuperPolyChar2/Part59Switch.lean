import SuperPolyChar2.Part59Arithmetic

/-!
# Divisor switching for the unit-restricted correlation

First expand the shifted von Mangoldt weight. For each long divisor C,
expand the other weight against the progression condition and orient the
factorization F = Q Z by its shorter side. When the degrees agree the
first orientation already contains every divisor of that degree.
-/

namespace SuperPolyChar2.Part59

open Polynomial Finset Part36b1b Part46f Part46h1 Part47j
open Part53AdditiveVaughanArithmetic Char2Chowla.Part27a1
open scoped Classical

noncomputable section
variable {K : Type*} [Field K] [Fintype K]

/-- The divisor weight is the negative degree of the divisor times its
Möbius function. The constant polynomial is included. -/
theorem mangoldt_negative_degree {F : K[X]} (hm : F.Monic) :
    mangoldt F = Part53AdditiveVaughanArithmetic.convolution
      (fun D => -(D.natDegree : ℤ) * muK D) (fun _ => 1) F := by
  let O : K[X] → ℤ := fun _ => 1
  have pos : mangoldt F = Part53AdditiveVaughanArithmetic.convolution muK
      (fun D => (D.natDegree : ℤ)) F := by
    have he : Part53AdditiveVaughanArithmetic.convolution
        (Part53AdditiveVaughanArithmetic.convolution muK O) mangoldt F = mangoldt F := by
      rw [← convolution_unit_left mangoldt hm]
      unfold Part53AdditiveVaughanArithmetic.convolution
      apply sum_congr rfl
      intro D hD
      have dm := ((mem_monicDivisorsK hm.ne_zero).mp hD).1
      exact congrArg (fun x : ℤ => x * mangoldt (F /ₘ D)) (convolution_mobius_one dm)
    rw [← he, convolution_assoc _ _ _ hm]
    unfold Part53AdditiveVaughanArithmetic.convolution
    apply sum_congr rfl
    intro D hD
    obtain ⟨dm, E, eq⟩ := (mem_monicDivisorsK hm.ne_zero).mp hD
    have em := Monic.of_mul_monic_left dm (eq ▸ hm)
    rw [eq, mul_divByMonic_cancel_left _ dm]
    exact congrArg (fun x : ℤ => muK D * x)
      ((convolution_comm O mangoldt em).trans (convolution_mangoldt_one em))
  have hz : (∑ D ∈ monicDivisorsK F, muK D) * (F.natDegree : ℤ) = 0 := by
    rw [monic_divisor_mobius hm]
    by_cases h : F = 1 <;> simp [h]
  rw [pos]
  unfold Part53AdditiveVaughanArithmetic.convolution
  conv_lhs => rw [← sub_zero (∑ D ∈ monicDivisorsK F, muK D * ((F /ₘ D).natDegree : ℤ)),
    ← hz, sum_mul, ← sum_sub_distrib]
  apply sum_congr rfl
  intro D hD
  obtain ⟨dm, E, eq⟩ := (mem_monicDivisorsK hm.ne_zero).mp hD
  have em := Monic.of_mul_monic_left dm (eq ▸ hm)
  rw [eq, mul_divByMonic_cancel_left _ dm, dm.natDegree_mul em, Nat.cast_add]
  ring

theorem mangoldt_divisor_layers {n : ℕ} {F : K[X]} (hF : F ∈ monics K n) :
    (mangoldt F : ℝ) = ∑ j ∈ range (n+1), ∑ D ∈ monics K j,
      if D ∣ F then -(j : ℝ) * (muK D : ℝ) else 0 := by
  obtain ⟨hm, hd⟩ := mem_monic_layer.mp hF
  have maps (D : K[X]) (hD : D ∈ monicDivisorsK F) : D.natDegree ∈ range (n+1) := by
    have le := natDegree_le_of_dvd ((mem_monicDivisorsK hm.ne_zero).mp hD).2 hm.ne_zero
    exact mem_range.mpr (by omega)
  rw [mangoldt_negative_degree hm, Part53AdditiveVaughanArithmetic.convolution, Int.cast_sum,
    ← sum_fiberwise_of_maps_to maps]
  apply sum_congr rfl
  intro j _
  have layer : (monicDivisorsK F).filter (fun D => D.natDegree = j) =
      (monics K j).filter (· ∣ F) := by
    ext D
    simp only [mem_filter, mem_monicDivisorsK hm.ne_zero, mem_monic_layer]
    exact and_right_comm
  rw [← sum_filter, layer]
  apply sum_congr rfl
  intro D hD
  rw [(mem_monic_layer.mp (mem_filter.mp hD).1).2]
  simp

private theorem split_initial_segment {J n : ℕ} (hJ : J ≤ n) (A : ℕ → ℝ) :
    ∑ j ∈ range (n+1), A j = (∑ j ∈ range (J+1), A j) + ∑ j ∈ Ioc J n, A j := by
  have lo : (range (n+1)).filter (· ≤ J) = range (J+1) := by
    ext j
    simp only [mem_filter, mem_range]
    omega
  have hi : (range (n+1)).filter (fun j => ¬ j ≤ J) = Ioc J n := by
    ext j
    simp only [mem_filter, mem_range, mem_Ioc]
    omega
  rw [← lo, ← hi]
  exact (sum_filter_add_sum_filter_not _ _ _).symm

/-- Reflect only the degrees strictly above half. -/
theorem sum_split_degree_half (n : ℕ) (A : ℕ → ℝ) :
    ∑ k ∈ range (n+1), A k =
      ∑ k ∈ range (n/2+1), (A k + if 2*k < n then A (n-k) else 0) := by
  rw [split_initial_segment (show n/2 ≤ n by omega), sum_add_distrib, ← sum_filter]
  congr 1
  refine sum_bij' (fun k _ => n-k) (fun k _ => n-k) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [mem_filter, mem_range, mem_Ioc] at *
    omega
  · intro k hk
    simp only [mem_filter, mem_range, mem_Ioc] at *
    omega
  · intro k hk
    simp only [mem_Ioc] at hk
    omega
  · intro k hk
    simp only [mem_filter, mem_range] at hk
    omega
  · intro k hk
    rw [Nat.sub_sub_self (mem_Ioc.mp hk).2]

/-- Switching works with an arbitrary real weight on the whole polynomial. -/
theorem mangoldt_half_layers (n : ℕ) (φ : K[X] → ℝ) :
    (∑ F ∈ monics K n, (mangoldt F : ℝ) * φ F) =
      ∑ k ∈ range (n/2+1), ∑ Q ∈ monics K k, ∑ Z ∈ monics K (n-k),
        -((k : ℝ) * (muK Q : ℝ) +
          if 2*k < n then ((n-k : ℕ) : ℝ) * (muK Z : ℝ) else 0) * φ (Q * Z) := by
  let a : K[X] → ℤ := fun D => -(D.natDegree : ℤ) * muK D
  let O : K[X] → ℤ := fun _ => 1
  have he :
      (∑ F ∈ monics K n, (mangoldt F : ℝ) * φ F) =
      ∑ k ∈ range (n+1), ∑ Q ∈ monics K k, ∑ Z ∈ monics K (n-k),
        -(k : ℝ) * (muK Q : ℝ) * φ (Q*Z) := by
    calc
      _ = ∑ F ∈ monics K n, (Part53AdditiveVaughanArithmetic.convolution a O F : ℝ) * φ F := by
        apply sum_congr rfl
        intro F hF
        rw [mangoldt_negative_degree (mem_monic_layer.mp hF).1]
      _ = _ := by
        rw [phase_layer_convolution]
        apply sum_congr rfl
        intro k _
        apply sum_congr rfl
        intro Q hQ
        simp [a, O, (mem_monic_layer.mp hQ).2]
  rw [he, sum_split_degree_half]
  apply sum_congr rfl
  intro k hk
  by_cases hk' : 2*k < n
  · have kn : k ≤ n := by omega
    rw [ite_eq_left hk', Nat.sub_sub_self kn]
    conv_lhs => rhs; rw [sum_comm]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro Q _
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro Z _
    rw [ite_eq_left hk', mul_comm Z Q]
    ring
  · simp only [ite_eq_right hk', add_zero, neg_mul]

private theorem correlation_divisor_layers {h : K[X]} {n : ℕ} (hh : h.natDegree < n) :
    unitCorrelation h n =
      ∑ j ∈ range (n+1), ∑ C ∈ monics K j, -(j:ℝ) * (muK C : ℝ) * unitProgression h C n := by
  unfold unitCorrelation unitProgression
  simp only [mul_sum]
  symm
  conv_lhs => enter [2, j]; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro F hF
  obtain ⟨fm, fd⟩ := mem_monic_layer.mp hF
  have hs : h.natDegree < F.natDegree := by omega
  have shifted : F+h ∈ monics K n := mem_monic_layer.mpr
    ⟨fm.add_of_left (degree_lt_degree hs), (natDegree_add_eq_left_of_natDegree_lt hs).trans fd⟩
  by_cases hu : IsCoprime F h
  · rw [ite_eq_left hu, mangoldt_divisor_layers shifted]
    simp only [hu, true_and, mul_sum]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro C _
    split_ifs <;> ring
  · simp [hu]

theorem add_unique_cofactor {F C : K[X]} {n j : ℕ}
    (hF : F ∈ monics K n) (hC : C ∈ monics K j) (w : ℝ) :
    (if C ∣ F then w else 0) =
      ∑ B ∈ monics K (n-j), if B*C = F then w else 0 := by
  obtain ⟨cm, cd⟩ := mem_monic_layer.mp hC
  by_cases hc : C ∣ F
  · rw [ite_eq_left hc]
    obtain ⟨B, hb⟩ := hc
    obtain ⟨fm, fd⟩ := mem_monic_layer.mp hF
    have bm := Monic.of_mul_monic_left cm (hb ▸ fm)
    have eq : B*C = F := by rw [hb, mul_comm]
    have mem : B ∈ monics K (n-j) := by
      rw [hb, cm.natDegree_mul bm] at fd
      exact mem_monic_layer.mpr ⟨bm, by omega⟩
    rw [sum_eq_single_of_mem B mem, ite_eq_left eq]
    intro D _ hd
    exact ite_eq_right (fun he => hd (mul_right_cancel₀ cm.ne_zero (he.trans eq.symm)))
  · rw [ite_eq_right hc]
    symm
    apply sum_eq_zero
    intro B _
    exact ite_eq_right (fun he => hc ⟨B, he.symm.trans (mul_comm B C)⟩)

private theorem progression_switch {h C : K[X]} {n j : ℕ}
    (hh : h.natDegree < n) (hC : C ∈ monics K j) :
    -(j : ℝ) * (muK C : ℝ) * unitProgression h C n =
      ∑ k ∈ range (n/2+1), ∑ Q ∈ monics K k, ∑ Z ∈ monics K (n-k),
        ∑ B ∈ monics K (n-j),
          if B*C = Q*Z + h then pairWeight h n j k Q C Z else 0 := by
  let φ : K[X] → ℝ := fun F => if IsCoprime F h ∧ C ∣ F+h then 1 else 0
  have he : unitProgression h C n = ∑ F ∈ monics K n, (mangoldt F : ℝ) * φ F := by
    simp only [unitProgression, φ, mul_ite, mul_one, mul_zero]
  rw [he, mangoldt_half_layers]
  simp only [mul_sum]
  apply sum_congr rfl
  intro k hk
  apply sum_congr rfl
  intro Q hQ
  apply sum_congr rfl
  intro Z hZ
  obtain ⟨qm, qd⟩ := mem_monic_layer.mp hQ
  obtain ⟨zm, zd⟩ := mem_monic_layer.mp hZ
  have fd : (Q * Z).natDegree = n := by
    rw [qm.natDegree_mul zm, qd, zd]
    have := mem_range.mp hk
    omega
  have lt : h.natDegree < (Q * Z).natDegree := by omega
  have shifted : Q*Z+h ∈ monics K n := mem_monic_layer.mpr
    ⟨(qm.mul zm).add_of_left (degree_lt_degree lt),
      (natDegree_add_eq_left_of_natDegree_lt lt).trans fd⟩
  rw [← add_unique_cofactor shifted hC]
  by_cases hu : IsCoprime (Q*Z) h
  · by_cases hc : C ∣ Q*Z+h <;> simp [φ, pairWeight, hu, hc]
    ring
  · simp [φ, pairWeight, hu]

/-- Exact equality for a single degree of the shifted divisor. -/
theorem degreeBlock_sum {h : K[X]} {n : ℕ} (hh : h.natDegree < n) (j : ℕ) :
    (∑ C ∈ monics K j, -(j : ℝ) * (muK C : ℝ) * unitProgression h C n) =
    ∑ k ∈ range (n/2+1), degreeBlock h n j k := by
  rw [sum_congr rfl (fun C hC => progression_switch hh hC), sum_comm]
  unfold degreeBlock relativeRow
  apply sum_congr rfl
  intro k _
  rw [sum_comm]
  apply sum_congr rfl
  intro Q _
  conv_lhs => enter [2, C]; rw [sum_comm]
  rw [sum_comm]

/-- The short progression range and both orientations of the long range
recover the full unit-restricted two-point von Mangoldt correlation. -/
theorem unitCorrelation_eq [CharP K 2] {h : K[X]} {n J : ℕ}
    (hh : h.natDegree < n) (hJ : J ≤ n) :
    unitCorrelation h n = shortContribution h n J + longContribution h n J := by
  rw [correlation_divisor_layers hh, split_initial_segment hJ, shortContribution, longContribution]
  congr 1
  exact sum_congr rfl (fun j _ => degreeBlock_sum hh j)

end

end SuperPolyChar2.Part59
