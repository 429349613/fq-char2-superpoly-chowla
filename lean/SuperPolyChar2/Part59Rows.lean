import SuperPolyChar2.Part59Arithmetic
import SuperPolyChar2.Part59Exceptions
import SuperPolyChar2.Part59Parametrization
import SuperPolyChar2.Part59TraceBudget

/-!
# Relative sign estimates on the actual multiplier rows

The only external input to the good-row estimate is `SignProfiles`. It
specifies a support condition, coefficient bounds and a weight inequality
for one or two Möbius factors on the full affine parameter space. The
divisor parametrization and the exceptional-row bounds use no such input.
-/
namespace SuperPolyChar2.Part59
open Polynomial Finset Part46f Part46h1 Char2Chowla.Part27a1
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K]

def monicSign (h C Z : K[X]) (both : Bool) : ℝ :=
  if IsCoprime C h then (muK C : ℝ) * (if both then (muK Z : ℝ) else 1) else 0

def signSum (h Q B C₀ Z₀ : K[X]) (L : ℕ) (both : Bool) : ℝ :=
  ∑ v ∈ monics K L, monicSign h (C₀ + Q*v) (Z₀ + B*v) both

def admissible (h Q B : K[X]) : Prop :=
  IsCoprime B Q ∧ IsCoprime B h ∧ IsCoprime Q h

structure LongDegrees (n j k : ℕ) : Prop where
  size : 41 ≤ n
  lower : 18*n/25 < j
  upper : j ≤ n
  half : k ≤ n/2

theorem LongDegrees.free {n j k : ℕ} (d : LongDegrees n j k) :
    k ≤ j ∧ 3 ≤ j-k ∧ 11*n ≤ 50*(j-k) ∧ n-k = (n-j)+(j-k) := by
  rcases d with ⟨_, _, _, _⟩
  omega

def HasSignProfile (q : ℝ) (ν R L r : ℕ) (x : ℝ) : Prop :=
  ∃ b : ℕ → ℕ, Profile ν R L r b ∧
    |x| ≤ ∑ i ∈ range (L + 1), (b i : ℝ) * Real.sqrt q ^ (2 * L - i)

/-- Explicit interface to the geometric estimates. The two signs are
required separately, with their respective total polynomial degrees. -/
def SignProfiles (h : K[X]) : Prop :=
  ∀ ⦃n j k : ℕ⦄, LongDegrees n j k →
    ∀ ⦃Q B : K[X]⦄, Q ∈ monics K k → B ∈ monics K (n-j) →
      admissible h Q B → 1000 * (rho Q + rho B) ≤ n →
    ∀ ⦃C₀ Z₀ : K[X]⦄, C₀.degree < Q.degree →
      Z₀.natDegree ≤ max (B.natDegree - 1) (2 - Q.natDegree) →
      B * C₀ = Q * Z₀ + h →
      HasSignProfile (qK K) 2 j (j-k) (rho Q + rho B) (signSum h Q B C₀ Z₀ (j-k) false) ∧
      HasSignProfile (qK K) 4 (n+(j-k)) (j-k) (rho Q + rho B) (signSum h Q B C₀ Z₀ (j-k) true)

omit [Fintype K] in
theorem admissible_of_unit {h Q B C Z : K[X]} (he : B*C = Q*Z+h)
    (hu : IsCoprime (Q*Z) h) : admissible h Q B := by
  have hc : IsCoprime (B*C) h := by
    rw [he]
    simpa using (IsCoprime.add_mul_left_left_iff (z := (1:K[X]))).mpr hu
  have hq := hu.of_mul_left_left
  have hbc : IsCoprime (B*C) Q := by
    rw [he, IsCoprime.mul_add_left_left_iff]
    exact hq.symm
  exact ⟨hbc.of_mul_left_left, hc.of_mul_left_left, hq⟩

theorem relativeRow_zero {n j k : ℕ} {h Q B : K[X]} (ha : ¬admissible h Q B) :
    relativeRow h n j k Q B = 0 := by
  apply sum_eq_zero
  intro C _
  apply sum_eq_zero
  intro Z _
  split
  · rename_i he
    exact ite_eq_right (fun hu => ha (admissible_of_unit he hu))
  · rfl

/-- A row has exactly two orientations with the second term removed at a tie. -/
theorem relativeRow_eq {n j k : ℕ} {h Q B C₀ Z₀ : K[X]} (d : LongDegrees n j k)
    (hQ : Q ∈ monics K k) (hB : B ∈ monics K (n-j)) (ha : admissible h Q B)
    (hc : C₀.degree < Q.degree)
    (hz : Z₀.natDegree ≤ max (B.natDegree - 1) (2 - Q.natDegree))
    (he : B*C₀ = Q*Z₀ + h) :
    relativeRow h n j k Q B =
      ((j:ℝ)*k*(muK Q:ℝ)) * signSum h Q B C₀ Z₀ (j-k) false +
      (if 2*k < n then (j:ℝ)*((n-k:ℕ):ℝ) else 0) * signSum h Q B C₀ Z₀ (j-k) true := by
  obtain ⟨qm, qd⟩ := mem_monic_layer.mp hQ
  obtain ⟨bm, bd⟩ := mem_monic_layer.mp hB
  obtain ⟨kj, hl, _, hl'⟩ := d.free
  obtain ⟨hbq, hbh, hqh⟩ := ha
  have eh := sum_fixedPairs_ite bm qm hbq hc hz he hl (pairWeight h n j k Q)
  rw [qd, bd, Nat.add_sub_of_le kj, ← hl'] at eh
  rw [relativeRow, eh, signSum, signSum, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  have eq : B*(C₀ + Q*v) = Q*(Z₀ + B*v) + h := by
    rw [mul_add,he,mul_add]
    ring
  have hv := (fixedPair_coprime hbh hqh eq).2.2
  unfold pairWeight monicSign
  rw [IsCoprime.mul_left_iff, and_iff_right hqh, ← hv]
  simp only [Bool.false_eq_true, ↓reduceIte]
  split_ifs <;> ring

theorem monics_size (K : Type*) [Field K] [Fintype K] (d : ℕ) :
    (monics K d).card = qK K ^ d := by
  let _ : Fintype (MonicDegK K d) := fintypeMonicDegK K d
  rw [monics,card_image_of_injective _ Subtype.val_injective,card_univ,card_monicDegK]

omit [Fintype K] in
private theorem abs_mu (F : K[X]) : |(muK F:ℝ)| ≤ 1 := by
  exact_mod_cast abs_muK_le_one F

theorem signSum_trivial (h Q B C₀ Z₀ : K[X]) (L : ℕ) (both : Bool) :
    |signSum h Q B C₀ Z₀ L both| ≤ (qK K:ℝ)^L := by
  unfold signSum
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _v ∈ monics K L, (1:ℝ) := by
      apply sum_le_sum
      intro v _
      unfold monicSign
      split
      · rw [abs_mul]
        split
        · exact (mul_le_mul (abs_mu _) (abs_mu _) (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
        · rw [abs_one, mul_one]; exact abs_mu _
      · simp
    _ = _ := by rw [sum_const, nsmul_eq_mul, monics_size, Nat.cast_pow, mul_one]

theorem HasSignProfile.bound {q x : ℝ} {ν R L r n : ℕ} (hx : HasSignProfile q ν R L r x)
    (hq : 16384 ≤ q) (hν : ν ≤ R) (hL : 11 * n ≤ 50 * L)
    (hR : R ≤ n + L) (hr : 1000 * r ≤ n) :
    |x| ≤ (L + 1 : ℝ) * q ^ ((L:ℝ) + 1 - 3 * (n:ℝ) / 10000) := by
  obtain ⟨b, hb, h⟩ := hx
  exact h.trans (hb.weighted_le.trans (traceBudget_le hq hν hL hR hr))

omit [Fintype K] in
private theorem two_weights {n j k : ℕ} (d : LongDegrees n j k)
    {U x y : ℝ} (Q : K[X]) (hx : |x| ≤ U) (hy : |y| ≤ U) :
    |((j:ℝ)*k*(muK Q:ℝ)) * x +
      (if 2*k < n then (j:ℝ)*((n-k:ℕ):ℝ) else 0) * y| ≤ 2 * (n:ℝ)^2 * U := by
  have hj : (j:ℝ) ≤ n := by exact_mod_cast d.upper
  have hk : (k:ℝ) ≤ n := by exact_mod_cast (show k ≤ n by have := d.half; omega)
  have hk' : ((n-k:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n k
  have h1 : |(j:ℝ) * k * (muK Q:ℝ)| ≤ (n:ℝ)^2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (j:ℝ)*k), sq]
    exact (mul_le_mul (mul_le_mul hj hk (by positivity) (by positivity)) (abs_mu Q)
      (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  have h2 : |if 2*k < n then (j:ℝ)*((n-k:ℕ):ℝ) else 0| ≤ (n:ℝ)^2 := by
    split
    · rw [abs_of_nonneg (by positivity), sq]
      exact mul_le_mul hj hk' (by positivity) (by positivity)
    · rw [abs_zero]; positivity
  rw [two_mul ((n:ℝ)^2),add_mul]
  apply (abs_add_le ..).trans
  rw [abs_mul _ x, abs_mul _ y]
  exact add_le_add (mul_le_mul h1 hx (abs_nonneg _) (by positivity))
    (mul_le_mul h2 hy (abs_nonneg _) (by positivity))

theorem relativeRow_trivial {n j k : ℕ} {h Q B : K[X]} (d : LongDegrees n j k)
    (hh : h.natDegree ≤ 2) (hQ : Q ∈ monics K k) (hB : B ∈ monics K (n-j)) :
    |relativeRow h n j k Q B| ≤ 2 * (n:ℝ)^2 * (qK K:ℝ)^(j-k) := by
  by_cases ha : admissible h Q B
  · obtain ⟨C₀,Z₀,hc,hz,he⟩ := fixedOrigin_exists (mem_monic_layer.mp hB).1
      (mem_monic_layer.mp hQ).1 ha.1 hh
    rw [relativeRow_eq d hQ hB ha hc hz he]
    exact two_weights d Q (signSum_trivial ..) (signSum_trivial ..)
  · rw [relativeRow_zero ha, abs_zero]; positivity

theorem relativeRow_bound {n j k : ℕ} {h Q B : K[X]} (d : LongDegrees n j k)
    (hh : h.natDegree ≤ 2) (hq : 16384 ≤ qK K) (profiles : SignProfiles h)
    (hQ : Q ∈ monics K k) (hB : B ∈ monics K (n-j)) (hr : 1000 * (rho Q + rho B) ≤ n) :
    |relativeRow h n j k Q B| ≤ 2 * (n:ℝ)^2 *
      ((((j-k:ℕ):ℝ) + 1) * (qK K:ℝ) ^ (((j-k:ℕ):ℝ) + 1 - 3 * (n:ℝ) / 10000)) := by
  by_cases ha : admissible h Q B
  · obtain ⟨C₀,Z₀,hc,hz,he⟩ := fixedOrigin_exists (mem_monic_layer.mp hB).1
      (mem_monic_layer.mp hQ).1 ha.1 hh
    rw [relativeRow_eq d hQ hB ha hc hz he]
    have hqr : (16384:ℝ) ≤ qK K := by exact_mod_cast hq
    obtain ⟨hs,ht⟩ := profiles d hQ hB ha hr hc hz he
    have hj := d.upper
    have hn := d.size
    have hl := d.free.2.2.1
    exact two_weights d Q (hs.bound hqr (by omega) hl (by omega) hr)
      (ht.bound hqr (by omega) hl (by omega) hr)
  · rw [relativeRow_zero ha, abs_zero]; positivity

end

end SuperPolyChar2.Part59
