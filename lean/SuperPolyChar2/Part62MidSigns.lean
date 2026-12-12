import SuperPolyChar2.Part62MidDiagonal

/-!
# Fractional marking on the shifted sign side

Distribute the sign equally among all distinct prime divisors in the band.
After fixing the degree of the marked prime, each fresh prime has the same
cofactor weight. The discrepancy is confined to primes dividing the cofactor.
-/

namespace SuperPolyChar2.Part62

open Polynomial Finset Filter UniqueFactorizationMonoid
open Part46a Part46f Part46h1 Part36b1b Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical Topology
noncomputable section

/-- One share of the original sign for a particular marked factor. -/
def midShare (f : Pol → ℤ) (n : ℕ) (D A : Pol) : ℝ :=
  (f (D*A) : ℝ) / ((band (cut n) (screen n - 1) (D*A)).card : ℝ)

/-- The common negative weight on the long variable. -/
def midAlpha (f : Pol → ℤ) (n : ℕ) (A : Pol) : ℝ :=
  -(f A : ℝ) / (((band (cut n) (screen n - 1) A).card : ℝ) + 1)

private theorem mid_swap_generic {L : Type*} [Field L] [Fintype L] {n lo hi : ℕ}
    (hhi : hi ≤ n) (f : L[X] → ℤ) (w : L[X] → ℝ) :
    (∑ F ∈ monics L n, if band lo hi F = ∅ then (0:ℝ) else (f F:ℝ) * w F) =
      ∑ d ∈ Icc lo hi, ∑ D ∈ monicIrredFinsetK L d, ∑ A ∈ monics L (n-d),
        (f (D*A):ℝ) / ((band lo hi (D*A)).card:ℝ) * w (D*A) := by
  rw [← marked_swap (fun D A =>
    (f (D*A):ℝ) / ((band lo hi (D*A)).card:ℝ) * w (D*A)) hhi]
  apply sum_congr rfl
  intro F hF
  by_cases hz : band lo hi F = ∅
  · simp [hz]
  rw [ite_eq_right hz]
  have hcard : ((band lo hi F).card:ℝ) ≠ 0 := by
    exact_mod_cast mt card_eq_zero.mp hz
  calc
    _ = ∑ _D ∈ band lo hi F, (f F:ℝ) / ((band lo hi F).card:ℝ) * w F := by
      rw [sum_const, nsmul_eq_mul]
      field_simp
    _ = _ := by
      apply sum_congr rfl
      intro D hD
      obtain ⟨hi,_,A,hA⟩ := (Polynomial.mem_normalizedFactors_iff
        (mem_monic_layer.mp hF).1.ne_zero).mp (Multiset.mem_toFinset.mp (mem_filter.mp hD).1)
      rw [hA, mul_div_cancel_left₀ A hi.ne_zero]

theorem mid_swap (f : Pol → ℤ) (n m : ℕ) (hhi : screen n - 1 ≤ n) :
    (∑ F ∈ monics K n,
      if bare n F then (0:ℝ) else (f F:ℝ) * contrast n m (F+shift)) =
      ∑ d ∈ Icc (cut n) (screen n - 1), ∑ D ∈ monicIrredFinsetK K d,
        ∑ A ∈ monics K (n-d), midShare f n D A * contrast n m (D*A+shift) := by
  unfold midShare
  rw [← mid_swap_generic (lo := cut n) hhi f (fun F => contrast n m (F+shift))]
  apply sum_congr rfl
  intro F _
  unfold bare
  split_ifs <;> rfl

private theorem mid_band_insert {L : Type*} [Field L] {D A : L[X]} {lo hi : ℕ}
    (hd : D.Monic) (hp : Irreducible D) (ha : A ≠ 0) (hlo : lo ≤ D.natDegree)
    (hhi : D.natDegree ≤ hi) (hfree : ¬ D ∣ A) :
    (band lo hi (D*A)).card = (band lo hi A).card + 1 := by
  have hz : D ∉ band lo hi A := by
    intro h
    exact hfree (dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp (mem_filter.mp h).1))
  have hi' : band lo hi (D*A) = insert D (band lo hi A) := by
    ext P
    simp only [band, mem_filter, Multiset.mem_toFinset, normalizedFactors_mul hd.ne_zero ha,
      normalizedFactors_irreducible hp, Multiset.mem_add, Multiset.mem_singleton,
      hd.normalize_eq_self, mem_insert]
    constructor
    · rintro ⟨h, ht⟩
      exact h.imp id (fun hp => ⟨hp, ht⟩)
    · rintro (rfl | ⟨hp, ht⟩)
      · exact ⟨Or.inl rfl, hlo, hhi⟩
      · exact ⟨Or.inr hp, ht⟩
  rw [hi', card_insert_of_notMem hz]

private theorem mid_band_exact {L : Type*} [Field L] [Fintype L] {A : L[X]} (ha : A ≠ 0)
    (d : ℕ) : (monicIrredFinsetK L d).filter (· ∣ A) = band d d A := by
  ext P
  simp only [band, mem_filter, mem_monicIrredFinsetK, Multiset.mem_toFinset,
    Polynomial.mem_normalizedFactors_iff ha]
  constructor
  · rintro ⟨⟨hm,hd,hi⟩,hp⟩
    exact ⟨⟨hi,hm,hp⟩, hd.ge, hd.le⟩
  · rintro ⟨⟨hi,hm,hp⟩,h₁,h₂⟩
    exact ⟨⟨hm,le_antisymm h₂ h₁,hi⟩,hp⟩

private theorem mid_fresh_sign {f : Pol → ℤ} (hf : SignFn f) {D A : Pol}
    (hp : Irreducible D) (hn : ¬ D ∣ A) : f (D*A) = -f A := by
  rcases hf with rfl | rfl
  · rw [muK_mul_coprime (hp.coprime_iff_not_dvd.mpr hn), muK_irreducible hp, neg_one_mul]
  · rw [lambdaK_mul, lambdaK_eq_muK_of_squarefree hp.squarefree, muK_irreducible hp, neg_one_mul]

theorem mid_fresh_eq {f : Pol → ℤ} (hf : SignFn f) {n d : ℕ}
    (hd : d ∈ Icc (cut n) (screen n - 1)) {D A : Pol}
    (hD : D ∈ monicIrredFinsetK K d) (ha : A ≠ 0) (hn : ¬ D ∣ A) :
    midShare f n D A = midAlpha f n A := by
  obtain ⟨hm,he,hp⟩ := mem_monicIrredFinsetK.mp hD
  obtain ⟨hl,hu⟩ := mem_Icc.mp hd
  rw [midShare, midAlpha, mid_fresh_sign hf hp hn, Int.cast_neg,
    mid_band_insert hm hp ha (hl.trans he.ge) (he.le.trans hu) hn, Nat.cast_add, Nat.cast_one]

theorem mid_alpha_bound {f : Pol → ℤ} (hf : ∀ A, |(f A:ℝ)| ≤ 1) (n : ℕ) (A : Pol) :
    |midAlpha f n A| ≤ 1 := by
  rw [midAlpha, abs_div, abs_neg, abs_of_pos (by positivity : 0 <
    ((band (cut n) (screen n - 1) A).card:ℝ) + 1), div_le_one (by positivity)]
  exact (hf A).trans (le_add_of_nonneg_left (by positivity))

private theorem mid_share_bound {f : Pol → ℤ} (hf : ∀ A, |(f A:ℝ)| ≤ 1) (n : ℕ) (D A : Pol) :
    |midShare f n D A| ≤ 1 := by
  let r := (band (cut n) (screen n - 1) (D*A)).card
  change |(f (D*A):ℝ) / (r:ℝ)| ≤ 1
  by_cases h : r = 0
  · simp [h]
  have hr : (1:ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg r : (0:ℝ) ≤ r), div_le_one (by positivity)]
  exact (hf _).trans hr

/-- For a fixed cofactor A, the exceptional primes are among the distinct
divisors of A. Their squared discrepancy has a polynomial aggregate bound. -/
theorem mid_mark_error {f : Pol → ℤ} (hf : SignFn f) (habs : ∀ A, |(f A:ℝ)| ≤ 1)
    {n d : ℕ} (hd : d ∈ Icc (cut n) (screen n - 1)) :
    (∑ D ∈ monicIrredFinsetK K d, ∑ A ∈ monics K (n-d),
      (midShare f n D A - midAlpha f n A)^2) ≤ 4*((n:ℝ)+1)*(2:ℝ)^(n-d) := by
  rw [sum_comm]
  calc
    _ ≤ ∑ _A ∈ monics K (n-d), 4*((n:ℝ)+1) := by
      apply sum_le_sum
      intro A hA
      obtain ⟨hm,he⟩ := mem_monic_layer.mp hA
      calc
        _ ≤ ∑ D ∈ monicIrredFinsetK K d, if D ∣ A then (4:ℝ) else 0 := by
          apply sum_le_sum
          intro D hD
          by_cases hx : D ∣ A
          · rw [ite_eq_left hx, ← sq_abs]
            have h := (abs_sub (midShare f n D A) (midAlpha f n A)).trans
              (add_le_add (mid_share_bound habs n D A) (mid_alpha_bound habs n A))
            exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans_eq (by norm_num)
          · rw [ite_eq_right hx, mid_fresh_eq hf hd hD hm.ne_zero hx, sub_self]
            norm_num
        _ ≤ _ := by
          rw [← sum_filter, mid_band_exact hm.ne_zero, sum_const, nsmul_eq_mul, mul_comm]
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact_mod_cast (show (band d d A).card ≤ n+1 by
            have := mid_band_card A d d
            omega)
    _ = _ := by rw [sum_const, nsmul_eq_mul, mid_card, mul_comm]

end
end SuperPolyChar2.Part62
