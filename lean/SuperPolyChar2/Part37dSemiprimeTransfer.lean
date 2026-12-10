import SuperPolyChar2.Part33cSemiprimeChowlaAndGoldbach
import SuperPolyChar2.Part36cSemiprimeLiouville

/-! # Semiprime transfer for arbitrary off-diagonal savings

The normalization uses the full populations of irreducibles in both degrees.
The subset of short factors on which the off-diagonal estimate holds is explicit.
-/
namespace SuperPolyChar2.Part37d

open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27a3A Char2Chowla.Part27b1A
open Char2Chowla.Part27b1 Char2Chowla.Part27b2A Char2Chowla.Part27b2C
open Char2Chowla.Part29b Char2Chowla.Part29c1 SuperPolyChar2.Part32b
open SuperPolyChar2.Part33a SuperPolyChar2.Part33b SuperPolyChar2.Part36a
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable local instance (L : Type*) [Field L] [Fintype L] (n : ℕ) :
    Fintype (MonicDegK L n) := fintypeMonicDegK L n

/-- Exact prime-density loss for a bounded real kernel on ordered pairs of primes. -/
theorem cs_semiprime_avg_sq_le {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (S : Finset K[X]) (hS : S ⊆ monicIrredFinsetK K B)
    (f : K[X] → K[X] → ℝ) (hf : ∀ a q, |f a q| ≤ 1) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hoff : ∀ q ∈ S, ∀ v ∈ S, q ≠ v →
      |(∑ a : MonicDegK K A, f a.1 q * f a.1 v) / (qK K : ℝ)^A| ≤ Δ) :
    ((∑ p ∈ monicIrredFinsetK K A, ∑ q ∈ S, f p q) /
      ((Iq K A : ℝ) * (Iq K B : ℝ)))^2 ≤
      (qK K : ℝ)^A / Iq K A * (1 / (Iq K B : ℝ) + Δ) := by
  classical
  have hq : 0 < (qK K : ℝ)^A := pow_pos (qK_cast_pos (K := K)) _
  have hI (n : ℕ) (hn : 1 ≤ n) : (0:ℝ) < Iq K n := by
    have hh := Iq_lower_bound (K := K) hn
    have hp : (qK K : ℝ)^n ≤ 2 * (n:ℝ) * Iq K n := by
      exact_mod_cast (show qK K ^ n ≤ 2*n*Iq K n by linarith)
    by_contra! hx
    rw [le_antisymm hx (Nat.cast_nonneg _), mul_zero] at hp
    exact (not_le.mpr (pow_pos (qK_cast_pos (K := K)) n)) hp
  have hIA := hI A hA
  have hIB := hI B hB
  let G (p : K[X]) := ∑ q ∈ S, f p q
  have hsub : monicIrredFinsetK K A ⊆ univ.image (Subtype.val : MonicDegK K A → K[X]) := by
    intro p hp
    obtain ⟨hm, _, hd⟩ := mem_monicIrredFinsetK_iff.mp hp
    exact mem_image.mpr ⟨⟨p, hm, hd⟩, mem_univ _, rfl⟩
  have hcs : (∑ p ∈ monicIrredFinsetK K A, G p)^2 ≤
      (Iq K A : ℝ) * ∑ a : MonicDegK K A, (G a.1)^2 := by
    have hc := Finset.sum_mul_sq_le_sq_mul_sq (monicIrredFinsetK K A) (fun _ => (1:ℝ)) G
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hc
    apply hc.trans
    apply mul_le_mul_of_nonneg_left _ hIA.le
    have hh := sum_le_sum_of_subset_of_nonneg (f := fun p => (G p)^2) hsub (fun _ _ _ => sq_nonneg _)
    rwa [sum_image (fun _ _ _ _ heq => Subtype.ext heq)] at hh
  let C (q v : K[X]) := ∑ a : MonicDegK K A, f a.1 q * f a.1 v
  have hex : (∑ a : MonicDegK K A, (G a.1)^2) = ∑ q ∈ S, ∑ v ∈ S, C q v := by
    unfold G C
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  have hcv (q : K[X]) (hqS : q ∈ S) (v : K[X]) (hvS : v ∈ S) :
      C q v ≤ (qK K : ℝ)^A * ((if q = v then 1 else 0) + Δ) := by
    by_cases h : q = v
    · subst v
      simp only [ite_true]
      have hc : C q q ≤ ∑ _a : MonicDegK K A, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro a _
        have h1 := (abs_le.mp (hf a.1 q))
        nlinarith only [mul_nonneg (sub_nonneg.mpr h1.2) (by linarith [h1.1] : 0 ≤ 1 + f a.1 q)]
      rw [sum_const, card_univ, card_monicDegK, nsmul_eq_mul, mul_one, Nat.cast_pow] at hc
      nlinarith only [hc, mul_nonneg hq.le hΔ]
    · rw [ite_eq_right h, zero_add]
      have hc := (le_abs_self _).trans (hoff q hqS v hvS h)
      exact (div_le_iff₀ hq).mp hc |>.trans_eq (mul_comm _ _)
  have hsreal : (S.card : ℝ) ≤ (Iq K B : ℝ) := by exact_mod_cast Finset.card_le_card hS
  have he : (∑ a : MonicDegK K A, (G a.1)^2) ≤
      (qK K : ℝ)^A * ((Iq K B : ℝ) + (Iq K B : ℝ)^2 * Δ) := by
    rw [hex]
    calc
      _ ≤ ∑ q ∈ S, ∑ v ∈ S, (qK K : ℝ)^A * ((if q = v then 1 else 0) + Δ) :=
        sum_le_sum fun q hqS => sum_le_sum fun v hvS => hcv q hqS v hvS
      _ = (qK K : ℝ)^A * ((S.card : ℝ) + (S.card : ℝ)^2 * Δ) := by
        simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
        simp [nsmul_eq_mul, Finset.sum_ite_eq, sq]
        ring_nf
        simp
      _ ≤ _ := by gcongr
  have H := hcs.trans (mul_le_mul_of_nonneg_left he hIA.le)
  rw [div_pow, div_le_iff₀ (sq_pos_of_pos (mul_pos hIA hIB))]
  apply H.trans_eq
  field_simp

/-- Uniform off-diagonal saving with the explicit (A,B) prime-density costs. -/
theorem cs_semiprime_avg_le_gen {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (S : Finset K[X]) (hS : S ⊆ monicIrredFinsetK K B)
    (f : K[X] → K[X] → ℝ) (hf : ∀ a q, |f a q| ≤ 1) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hoff : ∀ q ∈ S, ∀ v ∈ S, q ≠ v →
      |(∑ a : MonicDegK K A, f a.1 q * f a.1 v) / (qK K : ℝ)^A| ≤ Δ) :
    |(∑ p ∈ monicIrredFinsetK K A, ∑ q ∈ S, f p q) /
      ((Iq K A : ℝ) * (Iq K B : ℝ))| ≤
      Real.sqrt (2 * (A : ℝ) * (2 * (B : ℝ) / (qK K : ℝ)^B + Δ)) := by
  have H := cs_semiprime_avg_sq_le hA hB S hS f hf hΔ hoff
  have hp (n : ℕ) (hn : 1 ≤ n) : (qK K : ℝ)^n ≤ 2 * (n:ℝ) * Iq K n := by
    have hh := Iq_lower_bound (K := K) hn
    exact_mod_cast (show qK K ^ n ≤ 2*n*Iq K n by linarith)
  have hi (n : ℕ) (hn : 1 ≤ n) : 0 < (Iq K n : ℝ) := by
    by_contra! hh
    have hh0 := le_antisymm hh (Nat.cast_nonneg _)
    have hx := hp n hn
    rw [hh0, mul_zero] at hx
    exact (not_le.mpr (pow_pos (qK_cast_pos (K := K)) n)) hx
  have hA' := (div_le_iff₀ (hi A hA)).mpr (hp A hA)
  have hB' : 1 / (Iq K B : ℝ) ≤ 2 * (B : ℝ) / (qK K : ℝ)^B := by
    rw [div_le_div_iff₀ (hi B hB) (pow_pos (qK_cast_pos (K := K)) _), one_mul]
    exact hp B hB
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (H.trans
    (mul_le_mul hA' (by linarith only [hB']) (by positivity) (by positivity)))

/-- Restore the short primes dividing a nonzero moving shift at cost at most
`2 deg N / q^B`, without a restriction on the degree of the shift. -/
theorem cs_semiprime_moving_le {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (N : K[X]) (hN : N ≠ 0) (f : K[X] → K[X] → ℝ) (hf : ∀ a q, |f a q| ≤ 1)
    {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hoff : ∀ q ∈ monicIrredFinsetK K B, ∀ v ∈ monicIrredFinsetK K B,
      ¬ q ∣ N → ¬ v ∣ N → q ≠ v →
      |(∑ a : MonicDegK K A, f a.1 q * f a.1 v) / (qK K : ℝ)^A| ≤ Δ) :
    |(∑ p ∈ monicIrredFinsetK K A, ∑ q ∈ monicIrredFinsetK K B, f p q) /
      ((Iq K A : ℝ) * (Iq K B : ℝ))| ≤
      Real.sqrt (2 * (A : ℝ) * (2 * (B : ℝ) / (qK K : ℝ)^B + Δ)) +
        2 * (N.natDegree : ℝ) / (qK K : ℝ)^B := by
  classical
  let IA := monicIrredFinsetK K A
  let IB := monicIrredFinsetK K B
  let bad := IB.filter (fun q => q ∣ N)
  let good := IB.filter (fun q => ¬ q ∣ N)
  let mass (S : Finset K[X]) := (∑ p ∈ IA, ∑ q ∈ S, f p q) /
      ((Iq K A : ℝ) * (Iq K B : ℝ))
  have hs : mass IB = mass good + mass bad := by
    unfold mass
    rw [← add_div, ← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro p _
    rw [add_comm, Finset.sum_filter_add_sum_filter_not]
  have hg := cs_semiprime_avg_le_gen hA hB good (Finset.filter_subset _ _) f hf hΔ
    (fun q hq v hv => hoff q (mem_filter.mp hq).1 v (mem_filter.mp hv).1
      (mem_filter.mp hq).2 (mem_filter.mp hv).2)
  have hIA : (IA.card : ℝ) = Iq K A := rfl
  have hlo : (qK K : ℝ)^B ≤ 2*(B:ℝ)*Iq K B := by
    have := Iq_lower_bound (K := K) hB
    exact_mod_cast (show qK K^B ≤ 2*B*Iq K B by linarith)
  have hpos := pow_pos (qK_cast_pos (K := K)) B
  have hib : (0:ℝ) < Iq K B := by
    by_contra! h
    rw [le_antisymm h (Nat.cast_nonneg _), mul_zero] at hlo
    linarith only [hpos,hlo]
  have hn : bad.card * B ≤ N.natDegree :=
    (Nat.mul_le_mul_right B (card_irred_dvd_le hN hB)).trans (Nat.div_mul_le_self _ _)
  have hb : |mass bad| ≤ 2 * (N.natDegree : ℝ) / (qK K : ℝ)^B := by
    have hnum : |∑ p ∈ IA, ∑ q ∈ bad, f p q| ≤ (Iq K A : ℝ) * bad.card := by
      calc _ ≤ ∑ p ∈ IA, ∑ q ∈ bad, (1 : ℝ) := (abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun p _ => (abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun q _ => hf p q))
           _ = _ := by simp [nsmul_eq_mul,hIA]
    unfold mass
    rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ (Iq K A : ℝ) * Iq K B by positivity)]
    calc _ ≤ ((Iq K A : ℝ) * bad.card) / ((Iq K A : ℝ) * (Iq K B : ℝ)) :=
          div_le_div_of_nonneg_right hnum (by positivity)
         _ ≤ (bad.card : ℝ) / (Iq K B : ℝ) := by
           by_cases ha : (Iq K A : ℝ) = 0
           · simp [ha]; positivity
           · rw [mul_div_mul_left _ _ ha]
         _ ≤ 2 * (N.natDegree:ℝ) / (qK K:ℝ)^B := by
           rw [div_le_div_iff₀ hib hpos]
           calc _ ≤ (bad.card : ℝ) * (2*(B:ℝ)*Iq K B) :=
                  mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg _)
                _ = 2*((bad.card:ℝ)*B)*Iq K B := by ring
                _ ≤ 2*(N.natDegree:ℝ)*Iq K B := by
                  have hreal : (bad.card : ℝ) * B ≤ (N.natDegree : ℝ) := by exact_mod_cast hn
                  gcongr
  change |mass IB| ≤ _
  rw [hs]
  exact (abs_add_le _ _).trans (add_le_add hg hb)

/-- Use either Möbius or Liouville with any finite tuple of polynomial shifts. -/
theorem semiprime_shift_product_transfer {A B k : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (S : Finset K[X]) (hS : S ⊆ monicIrredFinsetK K B)
    (h : Fin k → K[X]) (g : K[X] → ℤ) (hg : ∀ z, |g z| ≤ 1) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hoff : ∀ q ∈ S, ∀ v ∈ S, q ≠ v →
      |(∑ a : MonicDegK K A, ∏ i, ((g (a.1*q+h i) * g (a.1*v+h i) : ℤ) : ℝ)) /
        (qK K : ℝ)^A| ≤ Δ) :
    |(∑ p ∈ monicIrredFinsetK K A, ∑ q ∈ S, ∏ i, (g (p*q+h i) : ℝ)) /
      ((Iq K A : ℝ) * (Iq K B : ℝ))| ≤
      Real.sqrt (2 * (A : ℝ) * (2 * (B : ℝ)/(qK K : ℝ)^B + Δ)) := by
  refine cs_semiprime_avg_le_gen hA hB S hS (fun p q => ∏ i, (g (p*q+h i):ℝ)) ?_ hΔ ?_
  · intro p q
    rw [Finset.abs_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => by
      exact_mod_cast hg (p*q+h i))).trans_eq Finset.prod_const_one
  · intro q hq v hv hne
    simpa only [Int.cast_mul, Finset.prod_mul_distrib] using hoff q hq v hv hne

/-- Uniform moving-shift transfer in the normalization used by the Möbius and
Liouville correlation estimates. -/
theorem semiprime_moving_phase_transfer {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (N : K[X]) (hN : N ≠ 0) (g : K[X] → ℤ) (hg : ∀ z, |g z| ≤ 1)
    {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hoff : ∀ q ∈ monicIrredFinsetK K B, ∀ v ∈ monicIrredFinsetK K B,
      ¬ q ∣ N → ¬ v ∣ N → q ≠ v →
        |(1 / (qK K : ℝ)^A) * ∑ a : MonicDegK K A,
          ((g (a.1*q+N) * g (a.1*v+N) : ℤ) : ℝ)| ≤ Δ) :
    |(1 / ((Iq K A : ℝ) * (Iq K B : ℝ))) *
      ∑ p ∈ monicIrredFinsetK K A, ∑ q ∈ monicIrredFinsetK K B, (g (N+p*q):ℝ)| ≤
      Real.sqrt (2 * (A : ℝ) * (2 * (B : ℝ) / (qK K : ℝ)^B + Δ)) +
        2 * (N.natDegree : ℝ) / (qK K : ℝ)^B := by
  rw [one_div_mul_eq_div]
  apply cs_semiprime_moving_le hA hB N hN (fun p q => (g (N+p*q):ℝ))
    (fun p q => by exact_mod_cast hg (N+p*q)) hΔ
  intro q hq v hv hnq hnv hne
  simpa only [one_div_mul_eq_div, Int.cast_mul, add_comm N] using
    hoff q hq v hv hnq hnv hne

end SuperPolyChar2.Part37d
