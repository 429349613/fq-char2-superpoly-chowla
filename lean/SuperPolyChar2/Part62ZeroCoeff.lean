import SuperPolyChar2.Part62Base
import SuperPolyChar2.Part53AdditiveVaughanArithmetic

/-!
# The common-divisor expansion of the zero frequency

Möbius inversion on all monic divisors includes prime powers. Its
coefficients have a bound in terms of the shift determinant alone.
-/

namespace SuperPolyChar2.Part62

open Polynomial Finset Part36b1b Part46f Part46h1
open Char2Chowla.Part27a1 Char2Chowla.Part27a3A
open scoped Classical Topology

noncomputable section
attribute [local instance] fintypeMonicDegK fintypeDegreeLTK

open Part53AdditiveVaughanArithmetic
open Part53AdditiveVaughanArithmetic renaming convolution → zeroConv

private def zeroKernel (J R : Pol) : ℤ :=
  if R ∣ J then (2 : ℤ)^R.natDegree else 0

/-- The coefficient at the common divisor A. -/
def zeroCoeff (J A : Pol) : ℝ :=
  (zeroConv (zeroKernel J) muK A : ℝ)

theorem zeroCoeff_divisor_sum (J : Pol) {G : Pol} (hm : G.Monic) :
    (∑ A ∈ monicDivisorsK G, zeroCoeff J A) =
      if G ∣ J then (2 : ℝ)^G.natDegree else 0 := by
  let O : Pol → ℤ := fun _ => 1
  have h : zeroConv (zeroConv (zeroKernel J) muK) O G = zeroKernel J G := by
    rw [convolution_assoc _ _ _ hm, convolution_comm _ _ hm,
      ← convolution_unit_left (zeroKernel J) hm]
    unfold zeroConv
    apply sum_congr rfl
    intro A hA
    have am := ((mem_monicDivisorsK hm.ne_zero).mp hA).1
    exact congrArg (fun x : ℤ => x * zeroKernel J (G /ₘ A)) (convolution_mobius_one am)
  have he := congrArg (fun x : ℤ => (x : ℝ)) h
  simpa only [zeroCoeff, zeroConv, O, mul_one, Int.cast_sum, zeroKernel, apply_ite
    (fun x : ℤ => (x : ℝ)), Int.cast_pow, Int.cast_ofNat, Int.cast_zero] using he

/-- Extend the two divisibility conditions to a common finite ambient set. -/
theorem zeroCoeff_common (J : Pol) {P : Pol} (Q : Pol) (hp : P.Monic)
    {t : ℕ} (ht : P.natDegree ≤ t) :
    (∑ A ∈ monicDegLeFinsetK K t, if A ∣ P ∧ A ∣ Q then zeroCoeff J A else 0) =
      if gcd P Q ∣ J then (2 : ℝ)^(gcd P Q).natDegree else 0 := by
  have gn : gcd P Q ≠ 0 := ne_zero_of_dvd_ne_zero hp.ne_zero (gcd_dvd_left P Q)
  have gm : (gcd P Q).Monic :=
    (normalize_eq_self_iff_monic gn).mp (_root_.normalize_gcd _ _)
  have eq : (monicDegLeFinsetK K t).filter (fun A => A ∣ P ∧ A ∣ Q) =
      monicDivisorsK (gcd P Q) := by
    ext A
    rw [mem_filter, mem_monicDegLeFinsetK, mem_monicDivisorsK gn, _root_.dvd_gcd_iff]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h =>
      ⟨⟨h.1, (natDegree_le_of_dvd h.2.1 hp.ne_zero).trans ht⟩, h.2⟩⟩
  rw [← sum_filter, eq, zeroCoeff_divisor_sum J gm]

theorem zero_sum_layers {F : Type*} [Field F] [Fintype F] (t : ℕ) (f : F[X] → ℝ) :
    (∑ A ∈ monicDegLeFinsetK F t, f A) =
      ∑ r ∈ range (t+1), ∑ A ∈ monics F r, f A := by
  change (∑ A ∈ (range (t+1)).biUnion (monics F), f A) = _
  rw [sum_biUnion]
  intro i _ j _ hne
  apply disjoint_left.mpr
  intro A hi hj
  exact hne ((mem_monic_layer.mp hi).2.symm.trans (mem_monic_layer.mp hj).2)

theorem zero_monics_card (r : ℕ) : (monics K r).card = 2^r := by
  have hc (F : Type) [Field F] [Fintype F] : (monics F r).card = qK F ^ r := by
    rw [monics, card_image_of_injective _ Subtype.val_injective, card_univ, card_monicDegK]
  simpa only [qK, K, ZMod.card] using hc K

theorem zero_divisor_card (J : Pol) :
    ((monicDivisorsK J).card : ℝ) ≤ (2 : ℝ)^(J.natDegree+1) := by
  have hsub : monicDivisorsK J ⊆ monicDegLeFinsetK K J.natDegree := filter_subset _ _
  have he := zero_sum_layers J.natDegree (fun _ : Pol => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one, zero_monics_card, Nat.cast_pow,
    Nat.cast_ofNat] at he
  apply (Nat.cast_le.mpr (card_le_card hsub)).trans
  rw [he, geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
  norm_num

/-- Only monic divisors of the nonzero determinant can appear here. -/
theorem zeroCoeff_bound {J A : Pol} (hn : J ≠ 0) (ha : A.Monic) :
    |zeroCoeff J A| ≤ (2 : ℝ)^(2*J.natDegree+1) := by
  let S := (monicDivisorsK A).filter (· ∣ J)
  have sub : S ⊆ monicDivisorsK J := by
    intro R hR
    obtain ⟨hr, hj⟩ := mem_filter.mp hR
    exact (mem_monicDivisorsK hn).mpr ⟨((mem_monicDivisorsK ha.ne_zero).mp hr).1, hj⟩
  have eq : zeroCoeff J A = ∑ R ∈ S, (2 : ℝ)^R.natDegree * (muK (A /ₘ R) : ℝ) := by
    unfold S
    rw [zeroCoeff, zeroConv, Int.cast_sum, sum_filter]
    apply sum_congr rfl
    intro R _
    by_cases h : R ∣ J <;> simp [zeroKernel, h]
  rw [eq]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _R ∈ S, (2 : ℝ)^J.natDegree := by
      apply sum_le_sum
      intro R hR
      have le := natDegree_le_of_dvd (mem_filter.mp hR).2 hn
      have hmu : |(muK (A /ₘ R) : ℝ)| ≤ 1 := by exact_mod_cast abs_muK_le_one (A /ₘ R)
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ)^R.natDegree)]
      exact (mul_le_of_le_one_right (by positivity) hmu).trans (pow_le_pow_right₀ (by norm_num) le)
    _ ≤ (2 : ℝ)^(J.natDegree+1) * 2^J.natDegree := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        ((Nat.cast_le.mpr (card_le_card sub)).trans (zero_divisor_card J)) (by positivity)
    _ = _ := by rw [← pow_add, show J.natDegree+1+J.natDegree = 2*J.natDegree+1 by omega]

end
end SuperPolyChar2.Part62
