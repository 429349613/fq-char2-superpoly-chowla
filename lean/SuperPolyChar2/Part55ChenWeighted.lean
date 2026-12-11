/-
Copyright Visio-Vanitas.
SPDX-License-Identifier: Apache-2.0
Adapted from ZeroZ0ChenWeightedLiouville.lean in goldbach-sieve-parity-toolkit.
-/
import SuperPolyChar2.Part55FourTerm

namespace SuperPolyChar2.Part55Chen
open scoped BigOperators Classical
open Finset

/-- The signed weight is computed with multiplicity, not squarefree Möbius. -/
def liouvilleR (omega : ℕ) : ℝ := (-1 : ℝ)^omega

noncomputable def weighted (lower : ℝ) {ι : Type*} (band : Finset ι) (upper : ι → ℝ) : ℝ :=
  lower - (1 / 2 : ℝ) * ∑ p ∈ band, upper p

theorem weight_pointwise {ι : Type*} (band : Finset ι) (upper : ι → ℝ)
    (m : ℕ) (rough repeatInBand : Prop) (lower : ℝ)
    (hLower : lower ≤ if rough then 1 else 0)
    (hUpperNonneg : ∀ p ∈ band, 0 ≤ upper p)
    (hUpperRough : rough → ∀ p ∈ band, 1 ≤ upper p)
    (hRepeat : repeatInBand → 1 ≤ band.card)
    (hGeometry : rough → ¬ repeatInBand → m ≤ band.card + 2) :
    weighted lower band upper * (1 - liouvilleR m) ≤
      2 * (if rough ∧ m = 1 then 1 else 0) +
      (if rough ∧ m = 3 ∧ band.card = 1 ∧ ¬ repeatInBand then 1 else 0) +
      (if rough ∧ repeatInBand then 1 else 0) := by
  have hrhs : 0 ≤ (2 : ℝ) * (if rough ∧ m = 1 then 1 else 0) +
      (if rough ∧ m = 3 ∧ band.card = 1 ∧ ¬ repeatInBand then 1 else 0) +
      (if rough ∧ repeatInBand then 1 else 0) := by split_ifs <;> norm_num
  obtain ⟨k, hk⟩ | ⟨k, hk⟩ := Nat.even_or_odd m
  · have h : liouvilleR m = 1 := by simp [liouvilleR, hk, ← two_mul, pow_mul]
    rw [h, sub_self, mul_zero]
    exact hrhs
  · have h : liouvilleR m = -1 := by
      have hk' : m = 2*k+1 := by omega
      simp [liouvilleR, hk', pow_add, pow_mul]
    rw [h]
    by_cases hR : rough
    · have hS : (band.card : ℝ) ≤ ∑ p ∈ band, upper p := by
        calc
          (band.card : ℝ) = ∑ _p ∈ band, (1 : ℝ) := by simp
          _ ≤ _ := sum_le_sum (hUpperRough hR)
      have hW : weighted lower band upper ≤ 1 - (band.card : ℝ)/2 := by
        simp only [hR, ↓reduceIte] at hLower
        unfold weighted
        linarith
      by_cases h1 : m = 1
      · have hC : (0:ℝ) ≤ band.card := Nat.cast_nonneg _
        rw [ite_eq_left (And.intro hR h1)]
        split_ifs <;> linarith
      · by_cases hRep : repeatInBand
        · have hC : (1:ℝ) ≤ band.card := by exact_mod_cast hRepeat hRep
          simp only [hR, hRep, h1, and_false, ↓reduceIte, and_self]
          split_ifs <;> linarith
        · have hG := hGeometry hR hRep
          by_cases hC : 2 ≤ band.card
          · have hC' : (2:ℝ) ≤ band.card := by exact_mod_cast hC
            exact le_trans (by linarith) hrhs
          · have h3 : m = 3 := by omega
            have hB : band.card = 1 := by omega
            have hC' : (band.card:ℝ) = 1 := by exact_mod_cast hB
            rw [ite_eq_right (fun a => h1 a.2),
              ite_eq_left (show rough ∧ m = 3 ∧ band.card = 1 ∧ ¬ repeatInBand from ⟨hR,h3,hB,hRep⟩),
              ite_eq_right (fun a => hRep a.2)]
            linarith
    · have hS := sum_nonneg hUpperNonneg
      simp only [hR, ↓reduceIte] at hLower
      unfold weighted
      exact le_trans (by linarith) hrhs

theorem band_geometry {α : Type*} [DecidableEq α] (s : Multiset α) (deg : α → ℕ) (y : ℕ)
    (hn : (s.map deg).sum < 3*y)
    (hnodup : (s.filter fun p => deg p < y).Nodup) :
    s.card ≤ (s.filter fun p => deg p < y).toFinset.card + 2 := by
  classical
  let L := s.filter fun p => deg p < y
  let H := s.filter fun p => ¬deg p < y
  have hh (p) (hp : p ∈ H) : y ≤ deg p :=
    Nat.le_of_not_gt ((Multiset.mem_filter.mp hp).2)
  have countSum (u : Multiset α) (hu : ∀ p ∈ u, y ≤ deg p) :
      u.card * y ≤ (u.map deg).sum := by
    induction u using Multiset.induction_on with
    | empty => simp
    | cons a t ih =>
      have ha := hu a (Multiset.mem_cons_self _ _)
      have ht := ih fun p hp => hu p (Multiset.mem_cons_of_mem hp)
      simpa only [Multiset.card_cons, Nat.add_mul, one_mul, Multiset.map_cons,
        Multiset.sum_cons, add_comm] using Nat.add_le_add ha ht
  have hsp : L + H = s := Multiset.filter_add_not _ _
  have h1 : H.card * y ≤ (H.map deg).sum := countSum H hh
  have h2 : (H.map deg).sum ≤ (s.map deg).sum := by
    rw [← hsp, Multiset.map_add, Multiset.sum_add]
    exact Nat.le_add_left _ _
  have hH : H.card ≤ 2 := by
    by_contra! ht
    have bad := Nat.mul_le_mul_right y (show 3 ≤ H.card by omega)
    omega
  have hC : L.card + H.card = s.card := by
    rw [← Multiset.card_add, hsp]
  rw [Multiset.toFinset_card_of_nodup hnodup]
  change s.card ≤ L.card + 2
  omega

open Polynomial UniqueFactorizationMonoid Char2Chowla.Part27a1
open SuperPolyChar2.FrobObstruction

noncomputable def polyBand {K : Type*} [Field K] (z y : ℕ) (F : K[X]) :=
  ((normalizedFactors F).filter fun p => z ≤ p.natDegree ∧ p.natDegree < y).toFinset

def roughFactors {K : Type*} [Field K] (z : ℕ) (F : K[X]) : Prop :=
  ∀ p ∈ normalizedFactors F, z ≤ p.natDegree

noncomputable def polyLiouvilleR {K : Type*} [Field K] (F : K[X]) : ℝ :=
  liouvilleR (normalizedFactors F).card

theorem polynomial_pointwise {K : Type*} [Field K] [Fintype K]
    {F : K[X]} (hF : F.Monic) {z y : ℕ} (hy : F.natDegree < 3*y)
    (lower : ℝ) (upper : K[X] → ℝ)
    (hLower : lower ≤ if roughFactors z F then 1 else 0)
    (hUpper : ∀ p ∈ polyBand z y F, 0 ≤ upper p)
    (hUpperR : roughFactors z F → ∀ p ∈ polyBand z y F, 1 ≤ upper p) :
    weighted lower (polyBand z y F) upper * (1-polyLiouvilleR F) ≤
      2 * (if Irreducible F then 1 else 0) +
      (if roughFactors z F ∧ (normalizedFactors F).card = 3 ∧
        (polyBand z y F).card = 1 ∧ ((normalizedFactors F).filter
          fun p => z ≤ p.natDegree ∧ p.natDegree < y).Nodup then 1 else 0) +
      (if roughFactors z F ∧ ¬((normalizedFactors F).filter
          fun p => z ≤ p.natDegree ∧ p.natDegree < y).Nodup then 1 else 0) := by
  classical
  let m := (normalizedFactors F).card
  let L := (normalizedFactors F).filter fun p => z ≤ p.natDegree ∧ p.natDegree < y
  have hdeg : ((normalizedFactors F).map natDegree).sum = F.natDegree := by
    have hp := prod_normalizedFactors_monic hF
    have helper (s : Multiset K[X]) (hm : ∀ p ∈ s, Monic p) :
        s.prod.natDegree = (s.map natDegree).sum := by
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        have ha := hm a (Multiset.mem_cons_self a s)
        have hs := fun p hp => hm p (Multiset.mem_cons_of_mem hp)
        have hsm : s.prod.Monic := by
          simpa using Polynomial.monic_multiset_prod_of_monic s id
            (fun c hc => hs c hc)
        rw [Multiset.prod_cons, Polynomial.natDegree_mul ha.ne_zero hsm.ne_zero,
          Multiset.map_cons, Multiset.sum_cons, ih hs]
    rw [← helper _ (fun Q hQ => monic_of_mem_irredSuppK (Multiset.mem_toFinset.mpr hQ)), hp]
  have hrs : ¬L.Nodup → 1 ≤ (polyBand z y F).card := by
    intro h
    by_contra! hq
    have emp : L.toFinset = ∅ := Finset.card_eq_zero.mp (by
      change L.toFinset.card < 1 at hq
      omega)
    have lemp : L = 0 := by simpa using emp
    exact h (by simp [lemp])
  have hg (hr : roughFactors z F) (h : ¬¬L.Nodup) : m ≤ (polyBand z y F).card + 2 := by
    have heq : L = (normalizedFactors F).filter (fun p => p.natDegree < y) := by
      apply Multiset.filter_congr
      intro p hp
      exact and_iff_right (hr p hp)
    have hnodup := not_not.mp h
    rw [heq] at hnodup
    change m ≤ L.toFinset.card + 2
    rw [heq]
    exact band_geometry (normalizedFactors F) natDegree y (hdeg ▸ hy) hnodup
  have hp : roughFactors z F ∧ m=1 → Irreducible F := by
    intro HM
    obtain ⟨Q,eq⟩ := Multiset.card_eq_one.mp HM.2
    have qirr := irreducible_of_normalized_factor Q
      (by rw [eq]; exact Multiset.mem_singleton_self Q)
    have eqF := prod_normalizedFactors_monic hF
    rw [eq,Multiset.prod_singleton] at eqF
    exact eqF ▸ qirr
  have hW := weight_pointwise (polyBand z y F) upper m (roughFactors z F) (¬L.Nodup)
    lower hLower hUpper hUpperR hrs hg
  simp only [not_not] at hW
  exact hW.trans (by
    by_cases hR : roughFactors z F <;> by_cases hN : L.Nodup <;>
      by_cases hm : m = 1 <;> by_cases h3 : m=3 <;>
      by_cases hb : (polyBand z y F).card=1 <;>
      by_cases hi : Irreducible F
    all_goals first
      | exact False.elim (hi (hp ⟨hR,hm⟩))
      | simp [hR,hN,hm,h3,hb,hi,m,L] at *
)

/-- Finite summation of the pointwise bound, with the signed term displayed separately. -/
theorem weighted_sum_gate {β : Type*} (S : Finset β)
    (w sign target triple repeats : β → ℝ)
    (point : ∀ x ∈ S, w x * (1-sign x) ≤ 2*target x+triple x+repeats x) :
    (∑ x ∈ S, w x) - (∑ x ∈ S, w x * sign x) ≤
      2*(∑ x ∈ S, target x) + (∑ x ∈ S, triple x) + (∑ x ∈ S, repeats x) := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x hx => by simpa [mul_sub] using point x hx

noncomputable def tripleStar {K : Type*} [Field K] (z y : ℕ) (F : K[X]) : Prop :=
  roughFactors z F ∧ (normalizedFactors F).card = 3 ∧ (polyBand z y F).card = 1 ∧
    ((normalizedFactors F).filter fun p => z ≤ p.natDegree ∧ p.natDegree < y).Nodup

def repeatBand {K : Type*} [Field K] (z y : ℕ) (F : K[X]) : Prop :=
  roughFactors z F ∧ ¬((normalizedFactors F).filter
    fun p => z ≤ p.natDegree ∧ p.natDegree < y).Nodup

theorem shifted_prime_sum {K : Type*} [Field K] [Fintype K]
    {n z y : ℕ} (hy : n < 3*y) {h : K[X]} (hh : h.natDegree<n)
    (lower : K[X] → ℝ) (upper : K[X] → K[X] → ℝ)
    (hLower : ∀ P ∈ monicIrredFinsetK K n,
      lower P ≤ if roughFactors z (P+h) then 1 else 0)
    (hUpper : ∀ P ∈ monicIrredFinsetK K n, ∀ p ∈ polyBand z y (P+h), 0 ≤ upper P p)
    (hUpperR : ∀ P ∈ monicIrredFinsetK K n, roughFactors z (P+h) →
      ∀ p ∈ polyBand z y (P+h), 1 ≤ upper P p) :
    let S := monicIrredFinsetK K n
    let w := fun P => weighted (lower P) (polyBand z y (P+h)) (upper P)
    (∑ P ∈ S, w P) - (∑ P ∈ S, w P * polyLiouvilleR (P+h)) ≤
      2*(∑ P ∈ S, if Irreducible (P+h) then 1 else 0) +
      (∑ P ∈ S, if tripleStar z y (P+h) then 1 else 0) +
      (∑ P ∈ S, if repeatBand z y (P+h) then 1 else 0) := by
  intro S w
  apply weighted_sum_gate
  intro P hP
  obtain ⟨hm,hd,_⟩ := mem_monicIrredFinsetK.mp hP
  have hlt : h.degree < P.degree := by
    rw [Polynomial.degree_eq_natDegree hm.ne_zero, hd]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hh)
  have hp : (P+h).Monic := hm.add_of_left hlt
  have hd' : (P+h).natDegree < 3*y := by
    simpa only [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, hd] using hy
  have hW := polynomial_pointwise hp hd' (lower P) (upper P)
    (hLower P hP) (hUpper P hP) (hUpperR P hP)
  by_cases ht : tripleStar z y (P+h) <;> by_cases hr : repeatBand z y (P+h) <;>
    have ht' := ht <;> have hr' := hr <;>
    simp only [tripleStar, repeatBand] at ht' hr' <;>
    simpa [w, tripleStar, repeatBand, ht', hr'] using hW

/-- The fixed-target gate with the signed estimate, switched upper bound,
    and squareful bound kept separate. -/
theorem positive_target_of_four_budgets
    {target ordinary signed switched repeats low signUpper switchUpper repeatUpper : ℝ}
    (balance : ordinary - signed ≤ 2*target + switched + repeats)
    (hOrd : low ≤ ordinary) (hSign : signed ≤ signUpper)
    (hSwitch : switched ≤ switchUpper) (hRepeat : repeats ≤ repeatUpper)
    (hMargin : signUpper + switchUpper + repeatUpper < low) :
    0 < target := by linarith

#print axioms weight_pointwise
#print axioms band_geometry
#print axioms polynomial_pointwise
#print axioms weighted_sum_gate
#print axioms shifted_prime_sum
#print axioms positive_target_of_four_budgets

end SuperPolyChar2.Part55Chen









