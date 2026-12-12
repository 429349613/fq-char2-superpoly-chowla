import SuperPolyChar2.Part62LocalResidues
import SuperPolyChar2.Part62LocalBonferroni
import SuperPolyChar2.Part59Rows

/-!
# Conditional sieving on one factor

For a fixed rough B, the second forbidden residue is distinct from zero
at every prime in the middle band. The same construction also handles
the ordinary rough count by setting the band cutoff equal to the screen.
-/

namespace SuperPolyChar2.Part62

open Polynomial Finset Filter Part46a Part46f Part46h1 Part46i Part55SwitchProfile
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical Topology
noncomputable section

/-- Indicator of avoiding every local obstruction. -/
def localSurvivor (S b : ℕ) (B A : Pol) : ℝ :=
  ∏ p ∈ allPlaces K S, (1 - localBad b B p A)

/-- The corresponding product of local densities. -/
def localEuler (S b : ℕ) : ℝ :=
  ∏ p ∈ allPlaces K S, (1 - localProb b p)

private theorem local_shift_degree : shift.natDegree = 2 := by
  unfold shift
  have hl : (X : Pol).natDegree < (X^2 : Pol).natDegree := by
    rw [natDegree_X, natDegree_pow, natDegree_X]
    decide
  rw [natDegree_add_eq_left_of_natDegree_lt hl, natDegree_pow, natDegree_X, mul_one]

theorem local_bad_bounds {b : ℕ} (hb : 3 ≤ b) (B p A : Pol) :
    0 ≤ localBad b B p A ∧ localBad b B p A ≤ 1 := by
  by_cases ht : b ≤ p.natDegree
  · have hp : ¬ p ∣ shift := by
      intro h
      have hs : shift ≠ 0 := by
        intro he
        have h₀ := local_shift_degree
        rw [he, natDegree_zero] at h₀
        contradiction
      have := natDegree_le_of_dvd h hs
      rw [local_shift_degree] at this
      omega
    by_cases h : p ∣ A
    · have h' : ¬ p ∣ B*A+shift := fun d =>
        hp ((dvd_add_right (dvd_mul_of_dvd_right h B)).mp d)
      simp [localBad,h',h]
    · simp only [localBad,localTag,ht,h,ite_true,ite_false]
      split <;> norm_num
  · simp only [localBad, localTag, ite_eq_right ht, zero_mul, zero_add]
    split <;> norm_num

theorem local_prob_nonneg (b : ℕ) (p : Pol) : 0 ≤ localProb b p := by
  unfold localProb localTag residueRecip
  split <;> positivity

theorem local_prob_le {S : ℕ} {p : Pol} (hp : p ∈ allPlaces K S) (b : ℕ) :
    localProb b p ≤ 1 := by
  have hd := (mem_allPlaces.mp hp).2.1.natDegree_pos
  have h2 : (2:ℝ) ≤ (qK K:ℝ)^p.natDegree := by
    rw [local_q, Nat.cast_ofNat]
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show 1 ≤ p.natDegree from hd)
  have h : residueRecip p ≤ 1/2 := by
    unfold residueRecip
    rw [one_div]
    exact inv_anti₀ (by norm_num) h2
  unfold localProb localTag
  split <;> linarith

theorem local_euler_nonneg (S b : ℕ) : 0 ≤ localEuler S b :=
  prod_nonneg fun _ hp => sub_nonneg.mpr (local_prob_le hp b)

private theorem local_band_mem {F : Type*} [Field F] {A p : F[X]} {l d : ℕ}
    (ha : A ≠ 0) (hm : p.Monic) (hi : Irreducible p) (hd : p ∣ A)
    (hl : l ≤ p.natDegree) (hu : p.natDegree ≤ d) : p ∈ band l d A :=
  mem_filter.mpr ⟨Multiset.mem_toFinset.mpr
    ((Polynomial.mem_normalizedFactors_iff ha).mpr ⟨hi,hm,hd⟩),hl,hu⟩

private theorem local_rough_avoid {F : Type*} [Field F] [Fintype F] [CharP F 2]
    {S : ℕ} {B p : F[X]} (hB : B ≠ 0)
    (hr : Rough S B) (hp : p ∈ allPlaces F S) : ¬p ∣ B := by
  obtain ⟨hm,hi,hd⟩ := mem_allPlaces.mp hp
  exact fun h => hd.not_ge (hr p ((Polynomial.mem_normalizedFactors_iff hB).mpr ⟨hi,hm,h⟩))

private theorem local_survivor_nonneg {S b : ℕ} (hb : 3 ≤ b) (B A : Pol) :
    0 ≤ localSurvivor S b B A :=
  prod_nonneg fun p _ => sub_nonneg.mpr (local_bad_bounds hb B p A).2

/-- With an empty middle interval, the local test covers the rough factor. -/
theorem local_single_le {S : ℕ} (hS : 3 ≤ S) {B : Pol} (hB : B ≠ 0) :
    rwgt S B ≤ localSurvivor S S 1 B := by
  unfold rwgt
  split
  · rename_i hr
    exact le_of_eq (prod_eq_one fun p hp => by
      have hd := (mem_allPlaces.mp hp).2.2
      simp [localBad,localTag,hd.not_ge,local_rough_avoid hB hr hp]).symm
  · exact local_survivor_nonneg hS 1 B

/-- The middle-prime test is on B A + h, while the two ordinary
roughness conditions are on the factors themselves. -/
theorem local_pair_le {n : ℕ} (hb : 3 ≤ cut n) {B A : Pol} (hA : A ≠ 0)
    (hF : B*A+shift ≠ 0) :
    (if bare n (B*A+shift) then rwgt (screen n) A else 0) ≤
      localSurvivor (screen n) (cut n) B A := by
  by_cases he : bare n (B*A+shift)
  · rw [ite_eq_left he, rwgt]
    split
    · rename_i hr
      apply le_of_eq
      symm
      apply prod_eq_one
      intro p hp
      have hz := local_rough_avoid hA hr hp
      by_cases ht : cut n ≤ p.natDegree
      · have hbad : ¬p ∣ B*A+shift := by
          intro hd
          obtain ⟨hm,hi,hl⟩ := mem_allPlaces.mp hp
          have hm' : p ∈ band (cut n) (screen n - 1) (B*A+shift) :=
            local_band_mem hF hm hi hd ht (by omega)
          unfold bare at he
          rw [he] at hm'
          exact notMem_empty _ hm'
        simp [localBad,hbad,hz]
      · simp [localBad,localTag,ht,hz]
    · exact local_survivor_nonneg hb B A
  · rw [ite_eq_right he]
    exact local_survivor_nonneg hb B A

theorem local_product_nonzero {n j : ℕ} (hn : 3 ≤ n) (hj : j ≤ n)
    {B A : Pol} (hB : B ∈ monics K j) (hA : A ∈ monics K (n-j)) :
    B*A+shift ≠ 0 := by
  obtain ⟨bm,bd⟩ := mem_monic_layer.mp hB
  obtain ⟨am,ad⟩ := mem_monic_layer.mp hA
  have hd : (B*A).natDegree = n := by
    rw [natDegree_mul bm.ne_zero am.ne_zero,bd,ad,Nat.add_sub_of_le hj]
  have hlt : shift.natDegree < (B*A).natDegree := by rw [hd,local_shift_degree]; omega
  have hdeg := natDegree_add_eq_left_of_natDegree_lt hlt
  intro hz
  rw [hz,natDegree_zero,hd] at hdeg
  omega

theorem local_prob_mass {S n : ℕ} (hs : 1 ≤ S) (hsn : S ≤ n) (b : ℕ) :
    (∑ p ∈ allPlaces K S, localProb b p) ≤ 3 * (1+Real.log n) := by
  have he : allPlaces K S = sievePrimes K S := by
    ext p
    rw [mem_allPlaces, sievePrimes, mem_smoothPrimesK_iff]
    simp only [Nat.le_sub_one_iff_lt hs]
  calc
    _ ≤ ∑ p ∈ allPlaces K S, 3 * residueRecip p := by
      apply sum_le_sum
      intro p _
      have h : 0 ≤ residueRecip p := by unfold residueRecip; positivity
      unfold localProb localTag
      split <;> linarith
    _ = 3 * primeMass K S := by rw [← mul_sum,he]; rfl
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine (prime_mass_le_log K hs).trans ?_
      have hx : Real.log S ≤ Real.log n :=
        Real.log_le_log (by exact_mod_cast hs) (by exact_mod_cast hsn)
      linarith

/-- The conditional count is uniform in the fixed rough multiplier.
The moment assumption is paid by the shorter of the two degree boxes. -/
theorem local_box_sieve {S n N b k : ℕ} (hs : 1 ≤ S) (hsn : S ≤ n)
    (hb : 3 ≤ b) (hk : k*S ≤ N) {B : Pol} (hB : B ≠ 0) (hr : Rough S B) :
    (∑ A ∈ monics K N, localSurvivor S b B A) ≤
      (2:ℝ)^N * (localEuler S b + (3 * (1+Real.log n))^k / k.factorial) := by
  have hcard : ((monics K N).card : ℝ) = (2:ℝ)^N := by
    rw [Part59.monics_size, local_q, Nat.cast_pow, Nat.cast_ofNat]
  have hsieve := local_sieve_upper (allPlaces K S) (monics K N)
    (localBad b B) (localProb b)
    (fun p hp => ⟨local_prob_nonneg b p,local_prob_le hp b⟩) (local_prob_nonneg b)
    (fun p _ A _ => local_bad_bounds hb B p A) k (by
      intro U hU hu
      rw [hcard]
      exact local_moment b hU (fun p hp =>
        ((mem_allPlaces.mp (hU hp)).2.1.coprime_iff_not_dvd.mpr
          (local_rough_avoid hB hr (hU hp))).symm) ((Nat.mul_le_mul_right S hu).trans hk))
  rw [hcard] at hsieve
  apply hsieve.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (sum_nonneg fun p _ => local_prob_nonneg b p)
      (local_prob_mass hs hsn b) k) (by positivity))

end
end SuperPolyChar2.Part62
