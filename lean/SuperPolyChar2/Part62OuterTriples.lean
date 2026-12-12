import SuperPolyChar2.Part62Base
import SuperPolyChar2.Part47dPrimeRemainder

/-!
# The signed contribution from rough products of three primes

We leave the sum over the semiprime strip signed. Both the three-distinct-
prime term and the residual term of the finite Buchstab identity are
supported on products of three primes, allowing repetitions.
-/

namespace SuperPolyChar2.Part62

open Polynomial Finset Filter UniqueFactorizationMonoid
open Part46a Part46b Part46d Part46f Part46h1 Part47d Char2Chowla.Part27a1
open scoped Classical Topology
noncomputable section

local instance triplesDecidableEqK : DecidableEq K := fun a b => Classical.propDecidable (a = b)

private theorem all_in_band {F : Pol} {z y : ℕ}
    (hc : (normalizedFactors F).card ≤ (band z y F).card) :
    band z y F = (normalizedFactors F).toFinset :=
  eq_of_subset_of_card_le (filter_subset _ _) ((Multiset.toFinset_card_le _).trans hc)

private theorem remainder_support {F : Pol} {n z y g : ℕ}
    (hm : F.Monic) (hd : F.natDegree = n) (hn : n = 3*z+g) (h4 : n < 4*z)
    (h2 : 2*y < n) (hr : 0 < remainder z y F) :
    F ∈ tripleSupport K z g := by
  unfold remainder at hr
  split at hr
  · rename_i h
    have bound : (normalizedFactors F).card * z ≤ n := by
      have lo : ∀ r ∈ (normalizedFactors F).map natDegree, z ≤ r := by
        intro r hmem
        obtain ⟨P,hp,rfl⟩ := Multiset.mem_map.mp hmem
        exact h.1 P hp
      simpa only [Multiset.card_map,nsmul_eq_mul,Nat.cast_id,sum_natDegree_normalizedFactors,
        hd] using Multiset.card_nsmul_le_sum lo
    have few : (normalizedFactors F).card < 4 := by
      by_contra! hmany
      have := Nat.mul_le_mul_right z hmany
      omega
    have lower : (band z y F).card ≤ (normalizedFactors F).card :=
      (card_filter_le _ _).trans (Multiset.toFinset_card_le _)
    refine rough_three_mem hm (hd.trans hn) h.1 ?_
    by_contra hnot
    have he : (normalizedFactors F).card = 2 := by omega
    have hall := all_in_band (F:=F) (z:=z) (y:=y) (by omega)
    obtain ⟨P,Q,hpq⟩ := Multiset.card_eq_two.mp he
    have hi (T : Pol) (ht : T ∈ normalizedFactors F) : T.natDegree ≤ y := by
      have hb : T ∈ band z y F := by rw [hall]; exact Multiset.mem_toFinset.mpr ht
      exact (mem_filter.mp hb).2.2
    have hp := hi P (by simp [hpq])
    have hq := hi Q (by simp [hpq])
    have sum := sum_natDegree_normalizedFactors F
    simp [hpq,hd] at sum
    omega
  · omega

private theorem full_in_support {n z g y : ℕ} (hn : n = 3*z+g) :
    fullTriprimes K n z y ⊆ tripleSupport K z g := by
  intro F hF
  obtain ⟨hmon,hcard,hband⟩ := mem_filter.mp hF
  obtain ⟨hm,hd⟩ := mem_monic_layer.mp hmon
  have hall := all_in_band (F:=F) (z:=z) (y:=y) (hcard.trans hband.symm).le
  refine rough_three_mem hm (hd.trans hn) ?_ hcard
  intro P hP
  have hb : P ∈ band z y F := by rw [hall]; exact Multiset.mem_toFinset.mpr hP
  exact (mem_filter.mp hb).2.1

private theorem remainder_sum_bound {f : Pol → ℤ} (hf : ∀ F, |(f F : ℝ)| ≤ 1)
    {n z y g : ℕ} (hn : n = 3*z+g) (h4 : n < 4*z) (h2 : 2*y < n) :
    |∑ F ∈ monics K n, (remainder z y F : ℝ) * (f (F+shift) : ℝ)| ≤
      (orderedTriprimes K z g : ℝ) := by
  let U := tripleSupport K z g
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ F ∈ monics K n, if F ∈ U then (1:ℝ) else 0 := by
      apply sum_le_sum
      intro F hF
      obtain ⟨hm,hd⟩ := mem_monic_layer.mp hF
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      apply (mul_le_of_le_one_right (Nat.cast_nonneg _) (hf _)).trans
      split
      · exact_mod_cast remainder_le_one (F:=F) (z:=z) (y:=y) (by omega)
      · rename_i hnU
        have hz : remainder z y F = 0 :=
          Nat.eq_zero_of_not_pos fun hpos => hnU (remainder_support hm hd hn h4 h2 hpos)
        simp [hz]
    _ ≤ _ := by
      rw [sum_boole]
      have hs : (monics K n).filter (· ∈ U) ⊆ U := fun _ h => (mem_filter.mp h).2
      exact_mod_cast (card_le_card hs).trans (triple_support_card z g)

/-- Signed reduction with no absolute-value estimate on individual
semiprimes in the balanced strip. -/
theorem outer_prime_reduction {f : Pol → ℤ} (hf : ∀ F, |(f F : ℝ)| ≤ 1)
    {n z y g : ℕ} (hzy : z ≤ y) (hn : n = 3*z+g) (h4 : n < 4*z)
    (h2 : 2*y < n) (h3 : n < 3*(y+1)) :
    |((∑ P ∈ monicIrredFinsetK K n, f (P+shift) : ℤ) : ℝ)| ≤
      |(sieveSum f shift n z y : ℝ)| +
      |∑ F ∈ stripPolynomials K n y, (f (F+shift) : ℝ)| +
      3 * (orderedTriprimes K z g : ℝ) := by
  have hfull : |∑ F ∈ fullTriprimes K n z y, (f (F+shift) : ℝ)| ≤
      (orderedTriprimes K z g : ℝ) := by
    apply (abs_sum_le_sum_abs ..).trans
    apply (sum_le_sum (fun F _ => hf (F+shift))).trans
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast (card_le_card (full_in_support (y:=y) hn)).trans (triple_support_card z g)
  have hrem := remainder_sum_bound hf hn h4 h2
  rw [signed_prime_reduction f shift hzy (by omega) h3]
  push_cast
  apply (abs_add_le ..).trans
  apply (add_le_add (abs_sub ..) hrem).trans
  apply (add_le_add_left (add_le_add_left (abs_add_le ..) _) _).trans
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [hfull]

end
end SuperPolyChar2.Part62
