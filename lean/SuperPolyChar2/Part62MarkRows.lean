import SuperPolyChar2.Part62Base

/-!
# Positive least-prime marks on a product of two degree layers

A short prime divides the first factor. Its cofactor and the second
factor form one long polynomial. The long weight counts each eligible
monic divisor once, even when the two factors share a prime.
-/

namespace SuperPolyChar2.Part62

open Polynomial Finset Filter UniqueFactorizationMonoid Part36b1b
open Part46a Part46f Part46g Part46h Part46h1 Part49a Part49b
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical Topology
noncomputable section

theorem mark_sign_bound {f : Pol → ℤ} (hf : SignFn f) (x : Pol) : |f x| ≤ 1 := by
  rcases hf with rfl | rfl
  · exact abs_muK_le_one x
  · exact Part34.abs_lamK_le_one x

theorem mark_cofactor_bound (d : ℕ) (x : Pol) : |cofactorWeight d x| ≤ 1 := by
  rw [abs_of_nonneg (cofactorWeight_mem_unit d x).1]
  exact (cofactorWeight_mem_unit d x).2

private theorem mark_band_subset {L : Type*} [Field L] [Fintype L] (s y : ℕ) {x : L[X]}
    (hx : x.Monic) : band s y x ⊆ monicDivisorsK x := by
  intro p hp
  obtain ⟨_, pm, pd⟩ := (Polynomial.mem_normalizedFactors_iff hx.ne_zero).mp
    (Multiset.mem_toFinset.mp (mem_filter.mp hp).1)
  exact (mem_monicDivisorsK hx.ne_zero).mpr ⟨pm, pd⟩

theorem mark_band_bound (s y d : ℕ) {x : Pol} (hx : x.Monic) :
    |markedCofactorWeight s y d x| ≤ divs x := by
  have sub := mark_band_subset s y hx
  unfold markedCofactorWeight
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _p ∈ band s y x, (1 : ℝ) := sum_le_sum fun _ _ => mark_cofactor_bound d _
    _ = ((band s y x).card : ℝ) := by simp
    _ ≤ _ := by unfold divs; exact_mod_cast card_le_card sub

private theorem mark_rough_iff {L : Type*} [Field L] {j : ℕ} (hj : 0 < j) {x : L[X]}
    (hm : x.Monic) (hd : x.natDegree = j) : Rough (j/2+1) x ↔ Irreducible x := by
  constructor
  · intro hr
    have lower : (normalizedFactors x).card * (j/2+1) ≤ x.natDegree := by
      have mem : ∀ i ∈ (normalizedFactors x).map natDegree, j/2+1 ≤ i := by
        intro i hi
        obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hi
        exact hr p hp
      simpa only [Multiset.card_map, nsmul_eq_mul, Nat.cast_id,
        sum_natDegree_normalizedFactors] using Multiset.card_nsmul_le_sum mem
    have hn : (normalizedFactors x).card ≠ 0 := by
      intro h
      have hh := sum_natDegree_normalizedFactors x
      rw [Multiset.card_eq_zero.mp h] at hh
      simp only [Multiset.map_zero, Multiset.sum_zero, hd] at hh
      omega
    have eq : (normalizedFactors x).card = 1 := by
      by_contra bad
      have htwo := Nat.mul_le_mul_right (j/2+1) (show 2 ≤ (normalizedFactors x).card by omega)
      omega
    obtain ⟨p, hp⟩ := Multiset.card_eq_one.mp eq
    have prod := prod_normalizedFactors hm.ne_zero
    rw [hp, Multiset.prod_singleton] at prod
    have hp' : p ∈ normalizedFactors x := by rw [hp]; exact Multiset.mem_singleton.mpr rfl
    exact prod.irreducible_iff.mp (irreducible_of_normalized_factor p hp')
  · intro hi p hp
    rw [normalizedFactors_irreducible hi, Multiset.mem_singleton] at hp
    rw [hp, natDegree_normalize, hd]
    omega

/-- Above half the degree, roughness on a positive layer agrees with primality. -/
theorem mark_half_prime {j : ℕ} (hj : 0 < j) {x : Pol} (hx : x ∈ monics K j) :
    rwgt (j/2+1) x = pwgt x := by
  obtain ⟨hm, hd⟩ := mem_monic_layer.mp hx
  simp only [rwgt, pwgt, mark_rough_iff hj hm hd]

/-- The long variable consists of a cofactor of specified degree and an
independent complementary factor. -/
def markLong (e : ℕ) (u v : Pol → ℝ) (L : Pol) : ℝ :=
  ∑ A ∈ (monics K e).filter (· ∣ L), u A * v (L/A)

theorem markLong_le (e : ℕ) {u v : Pol → ℝ} (hu : ∀ a, |u a| ≤ 1)
    (hv : ∀ a, |v a| ≤ 1) {L : Pol} (hl : L.Monic) :
    |markLong e u v L| ≤ divs L := by
  have sub : (monics K e).filter (· ∣ L) ⊆ monicDivisorsK L := by
    intro a h
    obtain ⟨ha, hd⟩ := mem_filter.mp h
    exact (mem_monicDivisorsK hl.ne_zero).mpr ⟨(mem_monic_layer.mp ha).1, hd⟩
  unfold markLong
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _A ∈ (monics K e).filter (· ∣ L), (1 : ℝ) := by
      apply sum_le_sum
      intro A _
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hv _)).trans (hu A)
    _ = (((monics K e).filter (· ∣ L)).card : ℝ) := by simp
    _ ≤ _ := by unfold divs; exact_mod_cast card_le_card sub

/-- Recover the two freely varying factors from the divisor weight. -/
theorem markLong_sum {e k N : ℕ} (he : e+k=N) (u v φ : Pol → ℝ) :
    (∑ L ∈ monics K N, markLong e u v L * φ L) =
    ∑ A ∈ monics K e, ∑ C ∈ monics K k, u A * v C * φ (A*C) := by
  simp only [markLong, sum_mul, sum_filter, ite_mul, zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro A ha
  obtain ⟨am, ad⟩ := mem_monic_layer.mp ha
  rw [← sum_filter]
  symm
  refine sum_bij (fun C _ => A*C) ?_ ?_ ?_ ?_
  · intro C hc
    obtain ⟨cm, cd⟩ := mem_monic_layer.mp hc
    exact mem_filter.mpr ⟨mem_monic_layer.mpr ⟨am.mul cm, by
      rw [am.natDegree_mul cm, ad, cd, he]⟩, dvd_mul_right ..⟩
  · exact fun _ _ _ _ h => mul_left_cancel₀ am.ne_zero h
  · intro L hl
    obtain ⟨hL, C, hC⟩ := mem_filter.mp hl
    obtain ⟨lm, ld⟩ := mem_monic_layer.mp hL
    have cm : C.Monic := am.of_mul_monic_left (hC ▸ lm)
    rw [hC, am.natDegree_mul cm, ad] at ld
    exact ⟨C, mem_monic_layer.mpr ⟨cm, by omega⟩, hC.symm⟩
  · intro C _
    rw [mul_div_cancel_left₀ _ am.ne_zero]

theorem mark_reindex (f : Pol → ℤ) (v : Pol → ℝ) {n j d : ℕ}
    (hd : d ≤ j) (hj : j ≤ n) :
    (∑ C ∈ monics K (n-j), v C *
      weightedPrimeSum (fun X => (f (X*C+shift) : ℝ)) j d) =
      realPrimeLayer f shift n d (markLong (j-d) (cofactorWeight d) v) := by
  unfold realPrimeLayer weightedPrimeSum
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro P _
  rw [sum_comm, markLong_sum (e := j-d) (k := n-j) (by omega : j-d+(n-j)=n-d)]
  apply sum_congr rfl
  intro A _
  apply sum_congr rfl
  intro C _
  rw [mul_assoc P A C]
  ring

end
end SuperPolyChar2.Part62
