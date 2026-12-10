import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Tactic.Push

/-! # Pointwise two-step Buchstab weights on polynomials

The band counts distinct irreducible divisors, whereas the number of factors
of a polynomial counts multiplicity. Keeping both counts resolves the boundary
cases of the triprime correction.
-/

namespace SuperPolyChar2.Part46a

open Polynomial UniqueFactorizationMonoid
open scoped Classical

variable {K : Type*} [Field K]

/-- Every irreducible factor, counted with multiplicity, has degree at least z. -/
def Rough (z : ℕ) (F : K[X]) : Prop :=
  ∀ P ∈ normalizedFactors F, z ≤ P.natDegree

/-- Distinct irreducibles dividing F with degree between the two cutoffs. -/
noncomputable def band (z y : ℕ) (F : K[X]) : Finset K[X] :=
  (normalizedFactors F).toFinset.filter (fun P => z ≤ P.natDegree ∧ P.natDegree ≤ y)

/-- The coefficient A(F)-B(F). When F is rough, deleting one factor from the
band preserves roughness. A factor below z survives deletion of any band prime. -/
noncomputable def weight (z y : ℕ) (F : K[X]) : ℤ :=
  if Rough z F then 1 - ((band z y F).card : ℤ) else 0

/-- Dividing out an eligible prime does not change whether a polynomial is rough. -/
theorem rough_div_band_iff {F P : K[X]} {z y : ℕ} (hF : F ≠ 0)
    (hP : P ∈ band z y F) : Rough z (F / P) ↔ Rough z F := by
  classical
  obtain ⟨hmem, hz, _⟩ := Finset.mem_filter.mp hP
  have hfac := Multiset.mem_toFinset.mp hmem
  have hir := irreducible_of_normalized_factor P hfac
  obtain ⟨Q,hQ⟩ := dvd_of_mem_normalizedFactors hfac
  have hQ0 : Q ≠ 0 := by intro h; simp [hQ,h] at hF
  rw [hQ, mul_div_cancel_left₀ Q hir.ne_zero]
  simp only [Rough, normalizedFactors_mul hir.ne_zero hQ0,
    normalizedFactors_irreducible hir, Multiset.mem_add, Multiset.mem_singleton]
  constructor
  · intro h R hR
    rcases hR with rfl | hr
    · simpa only [natDegree_normalize] using hz
    · exact h R hr
  · intro h R hr
    exact h R (Or.inr hr)

/-- The signed weight agrees with the definition that tests each cofactor F/P. -/
theorem weight_eq_difference {F : K[X]} (hF : F ≠ 0) (z y : ℕ) :
    weight z y F = (if Rough z F then 1 else 0) -
      (((band z y F).filter (fun P => Rough z (F / P))).card : ℤ) := by
  classical
  by_cases h : Rough z F
  · have he : (band z y F).filter (fun P => Rough z (F / P)) = band z y F :=
      Finset.filter_eq_self.mpr fun _ hp => (rough_div_band_iff hF hp).mpr h
    simp [weight,h,he]
  · have he : (band z y F).filter (fun P => Rough z (F / P)) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun _ hp hq => h ((rough_div_band_iff hF hp).mp hq)
    simp [weight,h,he]

/-- Semiprimes for which both factors lie above the upper cutoff. -/
def Strip (y : ℕ) (F : K[X]) : Prop :=
  (normalizedFactors F).card = 2 ∧ Rough (y + 1) F

/-- Products of three distinct irreducibles all lying in the band. -/
def FullTriple (z y : ℕ) (F : K[X]) : Prop :=
  (normalizedFactors F).card = 3 ∧ (band z y F).card = 3

/-- The residual multiplicity of eligible divisors after extracting the
contribution of the full triples. It also records ties and four-factor terms. -/
noncomputable def remainder (z y : ℕ) (F : K[X]) : ℕ :=
  if Rough z F ∧ ¬ FullTriple z y F then (band z y F).card - 1 else 0

private theorem factor_count_one {F : K[X]} (hF : F ≠ 0) :
    (normalizedFactors F).card = 1 ↔ Irreducible F := by
  constructor
  · intro h
    obtain ⟨P,hP⟩ := Multiset.card_eq_one.mp h
    have hp : P ∈ normalizedFactors F := by simp [hP]
    have hprod := prod_normalizedFactors hF
    rw [hP, Multiset.prod_singleton] at hprod
    exact hprod.irreducible_iff.mp (irreducible_of_normalized_factor P hp)
  · intro h
    simp [normalizedFactors_irreducible h]

private theorem count_times_lower_bound {F : K[X]} {z : ℕ} (h : Rough z F) :
    (normalizedFactors F).card * z ≤ F.natDegree := by
  classical
  have hmem : ∀ x ∈ (normalizedFactors F).map natDegree, z ≤ x := by
    intro x hx
    obtain ⟨P,hP,rfl⟩ := Multiset.mem_map.mp hx
    exact h P hP
  simpa only [Multiset.card_map, nsmul_eq_mul, Nat.cast_id, sum_natDegree_normalizedFactors]
    using Multiset.card_nsmul_le_sum hmem

private theorem band_empty_iff {F : K[X]} {z y : ℕ} (h : Rough z F) :
    (band z y F).card = 0 ↔ Rough (y+1) F := by
  classical
  rw [Finset.card_eq_zero, band, Finset.filter_eq_empty_iff]
  constructor
  · intro he P hP
    have hn := he (Multiset.mem_toFinset.mpr hP)
    have hz := h P hP
    omega
  · intro hy P hP hp
    have := hy P (Multiset.mem_toFinset.mp hP)
    omega

private theorem card_pos_of_degree_pos {F : K[X]} (h : 0 < F.natDegree) :
    0 < (normalizedFactors F).card := by
  classical
  by_contra! hn
  have he := Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
  have hs := sum_natDegree_normalizedFactors F
  rw [he] at hs
  simp at hs
  omega

private theorem fullTriple_rough {F : K[X]} {z y : ℕ} (h : FullTriple z y F) :
    Rough z F := by
  classical
  have hle : (normalizedFactors F).toFinset.card ≤ (normalizedFactors F).card :=
    Multiset.toFinset_card_le _
  have he : band z y F = (normalizedFactors F).toFinset := by
    apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
    change (normalizedFactors F).toFinset.card ≤ (band z y F).card
    exact hle.trans (h.1.trans h.2.symm).le
  intro P hP
  have hp : P ∈ band z y F := he ▸ Multiset.mem_toFinset.mpr hP
  exact (Finset.mem_filter.mp hp).2.1

/-- Exact two-step identity for positive-degree polynomials. The upper cutoff
ensures that every rough composite with at least three factors has a factor
of degree at most y. The explicit remainder is nonnegative. -/
theorem buchstab_pointwise {F : K[X]} {z y : ℕ} (hzy : z ≤ y)
    (hy : y < F.natDegree) (hn : F.natDegree < 3 * (y+1)) :
    weight z y F =
      (if Irreducible F then 1 else 0) + (if Strip y F then 1 else 0) -
      2 * (if FullTriple z y F then 1 else 0) - (remainder z y F : ℤ) := by
  classical
  have hp : 0 < F.natDegree := Nat.zero_lt_of_lt hy
  have hF : F ≠ 0 := by rintro rfl; simp at hp
  have hpos := card_pos_of_degree_pos hp
  have h1 := factor_count_one hF
  by_cases hir : Irreducible F
  · have hr : Rough (y+1) F := by
      intro P hP
      rw [normalizedFactors_irreducible hir, Multiset.mem_singleton] at hP
      simpa [hP, natDegree_normalize] using hy
    have hrough : Rough z F := fun P hP => (by omega : z ≤ y+1).trans (hr P hP)
    have he := (band_empty_iff hrough).mpr hr
    have hcard := h1.mpr hir
    simp [weight, hrough, he, hir, Strip, FullTriple, hcard, remainder]
  · by_cases hrough : Rough z F
    · by_cases he : (band z y F).card = 0
      · have hr := (band_empty_iff hrough).mp he
        have hle := count_times_lower_bound hr
        have hlt : (normalizedFactors F).card < 3 := by
          by_contra! hh
          have := Nat.mul_le_mul_right (y+1) hh
          omega
        have hnotone : (normalizedFactors F).card ≠ 1 := fun h => hir (h1.mp h)
        have hcard : (normalizedFactors F).card = 2 := by omega
        simp [weight, hrough, he, hir, Strip, FullTriple, hcard, hr, remainder]
      · have hs : ¬ Strip y F := fun h => he ((band_empty_iff hrough).mpr h.2)
        by_cases ht : FullTriple z y F
        · simp [weight, hrough, ht, hs, hir, remainder, ht.2]
        · simp [weight, hrough, ht, hs, hir, remainder]
          omega
    · have hs : ¬ Strip y F := fun h => hrough (fun P hP =>
          (by omega : z ≤ y+1).trans (h.2 P hP))
      have ht : ¬ FullTriple z y F := fun h => hrough (fullTriple_rough h)
      simp [weight, remainder, hrough, hir, hs, ht]

/-- If four rough factors cannot fit, the residual coefficient is at most one.
A rough cubic product with three distinct band factors is already accounted
for by the separate full-triple term. -/
theorem remainder_le_one {F : K[X]} {z y : ℕ} (hn : F.natDegree < 4*z) :
    remainder z y F ≤ 1 := by
  classical
  unfold remainder
  split
  · rename_i h
    have hmul := count_times_lower_bound h.1
    have hlt : (normalizedFactors F).card < 4 := by
      by_contra! hh
      have := Nat.mul_le_mul_right z hh
      omega
    have hcard : (band z y F).card ≤ (normalizedFactors F).card :=
      (Finset.card_filter_le _ _).trans (Multiset.toFinset_card_le _)
    have hnot : ¬ ((normalizedFactors F).card = 3 ∧ (band z y F).card = 3) := h.2
    omega
  · omega

/-- The prime-plus-strip upper envelope follows pointwise. -/
theorem buchstab_upper {F : K[X]} {z y : ℕ} (hzy : z ≤ y)
    (hy : y < F.natDegree) (hn : F.natDegree < 3 * (y+1)) :
    weight z y F ≤ (if Irreducible F then 1 else 0) + (if Strip y F then 1 else 0) := by
  classical
  rw [buchstab_pointwise hzy hy hn]
  split <;> omega

end SuperPolyChar2.Part46a
