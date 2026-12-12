import SuperPolyChar2.Part62Schedule

/-!
# Expanding the two sieve weights on a monic divisor layer

Divisibility of the complementary factor by V is kept after extracting U.
Thus a prime in both moduli is required twice in the original polynomial.
-/

namespace SuperPolyChar2.Part62

open Polynomial Finset Filter UniqueFactorizationMonoid
open Part46a Part46f Part46h1 Part36b1b Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical Topology
noncomputable section

def screenSupports (n : ℕ) := Part46i.supports K (screen n) (depth n)

def screenMod (U : Finset Pol) : Pol := ∏ p ∈ U, p

def screenSign (U : Finset Pol) : ℝ := (-1:ℝ)^U.card

theorem screen_mod_spec {n : ℕ} (hr : RangeData n) {U : Finset Pol}
    (hu : U ∈ screenSupports n) :
    (screenMod U).Monic ∧ 100000 * (screenMod U).natDegree ≤ n := by
  obtain ⟨hm,hd,_⟩ := Part46i.modulus_spec K (show U ∈
    Part46i.supports K (screen n) (depth n) from hu)
  have ht : (screenMod U).natDegree ≤ depth n * screen n :=
    hd.trans (Nat.mul_le_mul (Nat.sub_le ..) (Nat.sub_le ..))
  have := hr.len
  exact ⟨hm, by omega⟩

theorem screen_supports_card {n : ℕ} (hr : RangeData n) :
    ((screenSupports n).card : ℝ) ≤ (2:ℝ)^(n/100000+1) := by
  have hc : (screenSupports n).card ≤ (monicDegLeFinsetK K (n/100000)).card := by
    apply card_le_card_of_injOn screenMod
    · intro U hU
      obtain ⟨hm,hd⟩ := screen_mod_spec hr hU
      exact mem_monicDegLeFinsetK.mpr ⟨hm, by omega⟩
    · exact Part46i.modulus_injective K
  apply (Nat.cast_le.mpr hc).trans
  have ht := Part47e.small_moduli_count (K := K) (n/100000)
  rw [pow_succ', show (2:ℝ) = (qK K:ℝ) by simp [qK, K, ZMod.card]]
  exact ht

private theorem screen_approx (n : ℕ) (G : Pol) :
    approx n G = ∑ U ∈ screenSupports n, if screenMod U ∣ G then screenSign U else 0 :=
  Part46i.rough_weight_eq_moduli K (screen n) (depth n) G

private theorem screen_product (n : ℕ) (B G : Pol) :
    (if B ∣ G then approx n B * approx n (G/B) else 0) =
    ∑ U ∈ screenSupports n, ∑ V ∈ screenSupports n,
      if B ∣ G ∧ screenMod U ∣ B ∧ screenMod V ∣ G/B
      then screenSign U * screenSign V else 0 := by
  by_cases h : B ∣ G
  · rw [ite_eq_left h, screen_approx, screen_approx, sum_mul]
    apply sum_congr rfl
    intro U _
    rw [mul_sum]
    apply sum_congr rfl
    intro V _
    simp only [h, true_and]
    split_ifs <;> simp_all
  · simp [h]

private theorem screen_divisor_iff {U V G B : Pol} (hb : B ≠ 0) :
    B ∣ G ∧ U ∣ B ∧ V ∣ G/B ↔ U ∣ B ∧ B*V ∣ G := by
  constructor
  · rintro ⟨⟨A,rfl⟩,hu,hv⟩
    rw [mul_div_cancel_left₀ A hb] at hv
    exact ⟨hu, mul_dvd_mul_left B hv⟩
  · rintro ⟨hu,A,rfl⟩
    rw [mul_assoc, mul_div_cancel_left₀ (V*A) hb]
    exact ⟨dvd_mul_right .., hu, dvd_mul_right ..⟩

/-- Reindex a screened divisor by its monic quotient. This keeps the full
product U*V even if the two sieve supports intersect. -/
private theorem screen_extract {j : ℕ} {U : Pol} (hu : U.Monic)
    (hd : U.natDegree ≤ j) (V G : Pol) (a : ℝ) :
    (∑ B ∈ monics K j, if B ∣ G ∧ U ∣ B ∧ V ∣ G/B then a else 0) =
    a * ∑ X ∈ monics K (j-U.natDegree), if U*V*X ∣ G then (1:ℝ) else 0 := by
  have hm {X : Pol} (hX : X ∈ monics K (j-U.natDegree)) :
      U*X ∈ monics K j := by
    obtain ⟨xm,xd⟩ := mem_monic_layer.mp hX
    exact mem_monic_layer.mpr ⟨hu.mul xm, by rw [hu.natDegree_mul xm, xd, Nat.add_sub_of_le hd]⟩
  rw [← sum_filter, ← sum_filter, mul_sum]
  symm
  refine sum_bij (fun X _ => U*X) ?_ ?_ ?_ ?_
  · intro X hX
    obtain ⟨hx,hg⟩ := mem_filter.mp hX
    have hux := hm hx
    exact mem_filter.mpr ⟨hux, (screen_divisor_iff (mem_monic_layer.mp hux).1.ne_zero).mpr
      ⟨dvd_mul_right .., by rw [mul_right_comm]; exact hg⟩⟩
  · intro X _ Y _ he
    exact mul_left_cancel₀ hu.ne_zero he
  · intro B hB
    obtain ⟨hb,hg⟩ := mem_filter.mp hB
    obtain ⟨bm,bd⟩ := mem_monic_layer.mp hb
    obtain ⟨⟨X,hX⟩,hdiv⟩ := (screen_divisor_iff bm.ne_zero).mp hg
    have xm := Monic.of_mul_monic_left hu (hX ▸ bm)
    rw [hX, hu.natDegree_mul xm] at bd
    refine ⟨X, mem_filter.mpr ⟨mem_monic_layer.mpr ⟨xm, by omega⟩, ?_⟩, hX.symm⟩
    rw [hX, mul_right_comm] at hdiv
    exact hdiv
  · intro X _
    exact mul_one _

/-- Expansion on both sides of the same divisor layer. -/
theorem screen_layer_expand {n j : ℕ} (hr : RangeData n) (hj : low n ≤ j) (G : Pol) :
    layerSum j (approx n) G =
      ∑ U ∈ screenSupports n, ∑ V ∈ screenSupports n,
        (screenSign U * screenSign V) *
          ∑ X ∈ monics K (j-(screenMod U).natDegree),
            if screenMod U * screenMod V * X ∣ G then (1:ℝ) else 0 := by
  unfold layerSum
  simp_rw [screen_product]
  rw [sum_comm]
  apply sum_congr rfl
  intro U hU
  obtain ⟨hm,hd⟩ := screen_mod_spec hr hU
  have hle : (screenMod U).natDegree ≤ j := by unfold low at hj; omega
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => screen_extract hm hle _ _ _

end
end SuperPolyChar2.Part62
