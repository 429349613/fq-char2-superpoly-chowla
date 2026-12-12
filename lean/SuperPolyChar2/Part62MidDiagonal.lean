import SuperPolyChar2.Part62Base

/-!
# The joint diagonal of the truncated divisor contrast

The two sieve factors stay inside each row until the diagonal is taken.
This uses a sixth moment on the shifted monic layer.
-/

namespace SuperPolyChar2.Part62

open Polynomial Finset Filter UniqueFactorizationMonoid
open Part46a Part46f Part46h1 Part36b1b Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical Topology
noncomputable section

private theorem mid_nat_card (L : Type*) [Field L] [Fintype L] (n : ℕ) :
    (monics L n).card = qK L ^ n := by
  let _ : Fintype (MonicDegK L n) := fintypeMonicDegK L n
  rw [monics, card_image_of_injective _ Subtype.val_injective, card_univ, card_monicDegK]

theorem mid_card (n : ℕ) : ((monics K n).card : ℝ) = (2:ℝ)^n := by
  rw [mid_nat_card]
  simp [qK, K, ZMod.card]

theorem mid_prime_card (n : ℕ) : ((monicIrredFinsetK K n).card : ℝ) ≤ (2:ℝ)^n := by
  rw [← mid_card]
  exact_mod_cast (card_filter_le (monics K n) Irreducible)

theorem mid_band_card {L : Type*} [Field L] (F : L[X]) (a b : ℕ) :
    (band a b F).card ≤ F.natDegree := by
  have hp : ∀ x ∈ (normalizedFactors F).map natDegree, 1 ≤ x := by
    intro x hx
    obtain ⟨P,hP,rfl⟩ := Multiset.mem_map.mp hx
    exact (irreducible_of_normalized_factor P hP).natDegree_pos
  have h := Multiset.card_nsmul_le_sum hp
  simp only [Multiset.card_map, nsmul_eq_mul, Nat.cast_id, mul_one,
    sum_natDegree_normalizedFactors] at h
  exact (card_filter_le ..).trans ((Multiset.toFinset_card_le _).trans h)

/-- The distinct subsets contributing to the truncated sieve give distinct
monic divisors, with no restriction on their degrees beyond divisibility. -/
theorem mid_approx_le (n : ℕ) {F : Pol} (hf : F ≠ 0) : |approx n F| ≤ divs F := by
  let S := (Part46i.supports K (screen n) (depth n)).filter (fun U => (∏ p ∈ U, p) ∣ F)
  have hc : S.card ≤ (monicDivisorsK F).card := by
    apply card_le_card_of_injOn (fun U => ∏ p ∈ U, p)
    · intro U hu
      obtain ⟨hU,hd⟩ := mem_filter.mp hu
      exact (mem_monicDivisorsK hf).mpr ⟨(Part46i.modulus_spec K hU).1, hd⟩
    · intro U hu V hv he
      exact Part46i.modulus_injective K (mem_filter.mp hu).1 (mem_filter.mp hv).1 he
  rw [approx, Part46i.rough_weight_eq_moduli, ← sum_filter]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ = (S.card : ℝ) := by simp [S]
    _ ≤ divs F := by unfold divs; exact_mod_cast hc

private theorem mid_divs_mono {B G : Pol} (hb : B ≠ 0) (hg : G ≠ 0) (hd : B ∣ G) :
    divs B ≤ divs G := by
  unfold divs
  apply Nat.cast_le.mpr
  apply card_le_card
  intro A hA
  obtain ⟨hm,ha⟩ := (mem_monicDivisorsK hb).mp hA
  exact (mem_monicDivisorsK hg).mpr ⟨hm, ha.trans hd⟩

private theorem mid_layer_bound (n j : ℕ) {G : Pol} (hg : G ≠ 0) :
    |layerSum j (approx n) G| ≤ divs G ^ 3 := by
  let S := (monics K j).filter (· ∣ G)
  have hc : (S.card : ℝ) ≤ divs G := by
    unfold divs
    apply Nat.cast_le.mpr
    apply card_le_card
    intro B hB
    obtain ⟨hb,hd⟩ := mem_filter.mp hB
    exact (mem_monicDivisorsK hg).mpr ⟨(mem_monic_layer.mp hb).1, hd⟩
  have h0 : 0 ≤ divs G := Nat.cast_nonneg _
  rw [layerSum, ← sum_filter]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _B ∈ S, divs G ^ 2 := by
      apply sum_le_sum
      intro B hB
      obtain ⟨hb, hd⟩ := mem_filter.mp hB
      have hb0 := (mem_monic_layer.mp hb).1.ne_zero
      have he : B * (G / B) = G := by
        obtain ⟨A,ha⟩ := hd
        rw [ha, mul_div_cancel_left₀ A hb0]
      have ha0 : G / B ≠ 0 := by
        intro h
        rw [h, mul_zero] at he
        exact hg he.symm
      have ha : G / B ∣ G := ⟨B, he.symm.trans (mul_comm ..)⟩
      rw [abs_mul, sq]
      exact mul_le_mul ((mid_approx_le n hb0).trans (mid_divs_mono hb0 hg hd))
        ((mid_approx_le n ha0).trans (mid_divs_mono ha0 hg ha)) (abs_nonneg _) h0
    _ ≤ divs G ^ 3 := by
      rw [sum_const, nsmul_eq_mul, pow_succ' (divs G) 2]
      exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)

theorem mid_contrast_bound (n m : ℕ) {G : Pol} (hg : G ≠ 0) :
    |contrast n m G| ≤ 2 * divs G ^ 3 := by
  rw [contrast, two_mul]
  exact (abs_sub ..).trans (add_le_add (mid_layer_bound n m hg) (mid_layer_bound n (low n) hg))

private theorem mid_shift_mem {F : Pol} {n : ℕ} (hn : 2 < n) (hF : F ∈ monics K n) :
    F + shift ∈ monics K n := by
  obtain ⟨hm,hd⟩ := mem_monic_layer.mp hF
  have h : shift.natDegree < F.natDegree := by
    rw [hd]
    exact (natDegree_add_le ((X : Pol)^2) X).trans_lt (by simp; exact hn)
  exact mem_monic_layer.mpr ⟨hm.add_of_left (degree_lt_degree h),
    (natDegree_add_eq_left_of_natDegree_lt h).trans hd⟩

private theorem mid_shift_moment {n : ℕ} (hn : 2 < n) :
    (∑ F ∈ monics K n, divs (F+shift)^6) = ∑ G ∈ monics K n, divs G^6 := by
  have h (F : Pol) : F + shift + shift = F := by
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  exact sum_bij' (fun F _ => F+shift) (fun G _ => G+shift)
    (fun _ hF => mid_shift_mem hn hF) (fun _ hF => mid_shift_mem hn hF)
    (fun F _ => h F) (fun F _ => h F) (fun _ _ => rfl)

private theorem mid_diagonal_identity {L : Type*} [Field L] [Fintype L] {n d : ℕ}
    (hd : d ≤ n) (g : L[X] → ℝ) :
    (∑ D ∈ monicIrredFinsetK L d, ∑ A ∈ monics L (n-d), g (D*A)) =
      ∑ F ∈ monics L n, ((band d d F).card : ℝ) * g F := by
  have hs := marked_swap (K := L) (n := n) (lo := d) (fun D A => g (D*A)) hd
  rw [Icc_self, sum_singleton] at hs
  rw [← hs]
  apply sum_congr rfl
  intro F hF
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro D hD
  obtain ⟨hi,_,A,hA⟩ := (Polynomial.mem_normalizedFactors_iff
    (mem_monic_layer.mp hF).1.ne_zero).mp (Multiset.mem_toFinset.mp (mem_filter.mp hD).1)
  rw [hA, mul_div_cancel_left₀ A hi.ne_zero]

/-- The diagonal counts distinct prime divisors of degree d in the unshifted
polynomial. Its multiplicity is at most n, even on nonsquarefree inputs. -/
theorem mid_diag_le {n d : ℕ} (hn : 2 < n) (hd : d ≤ n) (m : ℕ)
    (hmom : (∑ G ∈ monics K n, divs G^6) ≤ (2:ℝ)^n * ((n:ℝ)+1)^63) :
    (∑ D ∈ monicIrredFinsetK K d, ∑ A ∈ monics K (n-d),
      contrast n m (D*A+shift)^2) ≤ 4*((n:ℝ)+1)^64*(2:ℝ)^n := by
  rw [mid_diagonal_identity hd (fun F => contrast n m (F+shift)^2)]
  calc
    _ ≤ ∑ F ∈ monics K n, (4*((n:ℝ)+1)) * divs (F+shift)^6 := by
      apply sum_le_sum
      intro F hF
      have fd := (mem_monic_layer.mp hF).2
      have hsize : ((band d d F).card : ℝ) ≤ (n:ℝ)+1 := by
        exact_mod_cast (show (band d d F).card ≤ n+1 by
          have := mid_band_card F d d
          omega)
      have ht := mid_contrast_bound n m (mem_monic_layer.mp (mid_shift_mem hn hF)).1.ne_zero
      rw [← sq_abs (contrast n m (F+shift))]
      exact (mul_le_mul hsize (pow_le_pow_left₀ (abs_nonneg _) ht 2)
        (sq_nonneg _) (by positivity)).trans_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum, mid_shift_moment hn]
      exact (mul_le_mul_of_nonneg_left hmom (show 0 ≤ 4*((n:ℝ)+1) by positivity)).trans_eq
        (by ring)

end
end SuperPolyChar2.Part62
