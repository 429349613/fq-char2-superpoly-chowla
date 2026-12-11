import Char2Chowla.Part27b2ABinPackAndRankinFq
import SuperPolyChar2.Part33bRankinGcdAndDegDrop

/-!
# Frontier 10A: elementary bad-fibre bounds

Counts exceptional factor degrees by prime-power incidence on the uniform monic layer.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SuperPolyChar2.Part51BadFibres

open Polynomial Finset
open scoped Classical
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable local instance (m : ℕ) : Fintype (MonicDegK K m) := fintypeMonicDegK K m

/-- Probability of a predicate in the uniform monic layer. -/
noncomputable def probability (m : ℕ) (p : MonicDegK K m → Prop) : ℝ :=
  ((univ.filter p).card : ℝ) / (qK K : ℝ)^m

omit [CharP K 2] in
private theorem chance_dvd_monic (m : ℕ) {A : K[X]} (hA : A.Monic) :
    probability m (fun f => A ∣ f.val) ≤ ((qK K : ℝ)⁻¹)^A.natDegree := by
  unfold probability
  change ((dvdFinsetK K m A).card : ℝ) / _ ≤ _
  rw [card_monicDegK_dvd m hA]
  split_ifs with h
  · rw [Nat.cast_pow, inv_pow, ← one_div]
    have hq : (0 : ℝ) < qK K := by exact_mod_cast Fintype.card_pos (α := K)
    apply le_of_eq
    apply (div_eq_div_iff (pow_pos hq _).ne' (pow_pos hq _).ne').mpr
    rw [←pow_add, Nat.sub_add_cancel h, one_mul]
  · rw [Nat.cast_zero, zero_div]
    positivity


omit [CharP K 2] in
private theorem probability_union (m : ℕ) {ι : Type*} (s : Finset ι)
    (p : ι → MonicDegK K m → Prop) :
    probability m (fun f => ∃ i ∈ s, p i f) ≤ ∑ i ∈ s, probability m (p i) := by
  classical
  unfold probability
  rw [← sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← Nat.cast_sum]
  apply Nat.cast_le.mpr
  refine (card_le_card (t := s.biUnion (fun i => (univ : Finset (MonicDegK K m)).filter (p i))) ?_).trans card_biUnion_le
  intro f hf
  simp only [mem_filter, mem_univ, true_and] at hf
  obtain ⟨i, hi, hif⟩ := hf
  exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ _,hif⟩⟩

omit [CharP K 2] in
private theorem probability_le_of_imp (m : ℕ) {p r : MonicDegK K m → Prop}
    (h : ∀ f, p f → r f) : probability m p ≤ probability m r := by
  unfold probability
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast card_le_card (fun f hf => mem_filter.mpr ⟨mem_univ _, h f (mem_filter.mp hf).2⟩)

/-- Bad 1: explicit reciprocal-degree bound on the large-factor band
    for uniform monic polynomials. -/
theorem bad1_large_prime_band (m a : ℕ) (ha : 1 ≤ a) :
    probability m (fun f => ∃ P : K[X], P.Monic ∧ Irreducible P ∧ P ∣ f.val ∧ a ≤ P.natDegree) ≤
      ∑ k ∈ Icc a m, (1 : ℝ)/k := by
  classical
  calc
    _ ≤ probability m (fun f => ∃ k ∈ Icc a m, ∃ P ∈ monicIrredFinsetK K k, P ∣ f.val) := by
      apply probability_le_of_imp
      rintro f ⟨P,hPm,hPi,hPd,hPa⟩
      have hb := (natDegree_le_of_dvd hPd f.2.1.ne_zero).trans_eq f.2.2
      exact ⟨P.natDegree,mem_Icc.mpr ⟨hPa,hb⟩,P,
        mem_monicIrredFinsetK_iff.mpr ⟨hPm,hPi,rfl⟩,hPd⟩
    _ ≤ ∑ k ∈ Icc a m, probability m (fun f => ∃ P ∈ monicIrredFinsetK K k, P ∣ f.val) :=
      probability_union m _ _
    _ ≤ _ := by
      apply sum_le_sum; intro k hk
      have hk1 := ha.trans (mem_Icc.mp hk).1
      have hq : (0 : ℝ) < qK K := by exact_mod_cast Fintype.card_pos (α := K)
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
      calc
        _ ≤ ∑ P ∈ monicIrredFinsetK K k, probability m (fun f => P ∣ f.val) :=
          probability_union m _ _
        _ ≤ ∑ _P ∈ monicIrredFinsetK K k, ((qK K : ℝ)⁻¹)^k := by
          apply sum_le_sum; intro P hP
          obtain ⟨hPm,_,rfl⟩ := mem_monicIrredFinsetK_iff.mp hP
          exact chance_dvd_monic m hPm
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul, inv_pow, ← div_eq_mul_inv]
          apply (div_le_div_iff₀ (pow_pos hq _) hk0).mpr
          rw [one_mul, mul_comm, ← Nat.cast_mul, ← Nat.cast_pow]
          exact_mod_cast Iq_upper_bound (K := K) hk1

/-- The squarefull component of Bad 3 on the uniform monic layer. -/
theorem bad3_squarefull (m H : ℕ) :
    probability (K := K) m (fun f => H < (sqfullPartK f.val).natDegree) ≤
      (1 - (qK K : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2 * (qK K : ℝ) ^ (-(H : ℝ) / 2) :=
by
  unfold probability
  convert sqfull_monicDegK_tail (K := K) m H using 3
  congr 1
  apply Finset.filter_congr_decidable


private noncomputable def smallSimpleWeight (m L : ℕ) (f : MonicDegK K m) : ℝ :=
  ∑ k ∈ Icc 1 L, ∑ P ∈ monicIrredFinsetK K k, if P ∣ f.val then (k : ℝ) else 0

omit [CharP K 2] in
private theorem smallSimpleWeight_nonneg (m L : ℕ) (f : MonicDegK K m) :
     0 ≤ smallSimpleWeight m L f := by
  unfold smallSimpleWeight
  exact sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => by split_ifs <;> positivity))

private theorem average_smallSimpleWeight_le (m L : ℕ) :
    ((∑ f : MonicDegK K m, smallSimpleWeight m L f) / (qK K : ℝ)^m) ≤ L := by
  classical
  unfold smallSimpleWeight
  rw [sum_comm, sum_div]
  calc
    _ ≤ ∑ _k ∈ Icc 1 L, (1 : ℝ) := by
      apply sum_le_sum
      intro k hk
      have hk1 := (mem_Icc.mp hk).1
      have hq : (0 : ℝ) < qK K := by exact_mod_cast Fintype.card_pos (α := K)
      rw [sum_comm, sum_div]
      calc
        _ = ∑ P ∈ monicIrredFinsetK K k,
            (k : ℝ) * probability m (fun f => P ∣ f.val) := by
          apply sum_congr rfl; intro P _
          unfold probability
          rw [← sum_filter, sum_const, nsmul_eq_mul]
          ring
        _ ≤ ∑ _P ∈ monicIrredFinsetK K k, (k : ℝ) * ((qK K : ℝ)⁻¹)^k := by
          apply sum_le_sum; intro P hp
          obtain ⟨hPm,_,rfl⟩ := mem_monicIrredFinsetK_iff.mp hp
          exact mul_le_mul_of_nonneg_left (chance_dvd_monic m hPm) (by positivity)
        _ ≤ 1 := by
          rw [sum_const, nsmul_eq_mul, ← mul_assoc, inv_pow, ← div_eq_mul_inv]
          apply (div_le_iff₀ (pow_pos hq _)).mpr
          rw [one_mul, mul_comm, ←Nat.cast_mul, ←Nat.cast_pow]
          exact_mod_cast Iq_upper_bound (K := K) hk1
    _ = _ := by simp

omit [CharP K 2] in
private theorem simple_degree_le_smallSimpleWeight (m L : ℕ) (f : MonicDegK K m)
    (hf : ∀ P ∈ irredSuppK f.val, P.natDegree ≤ L) :
    ((sqfreePartK f.val).natDegree : ℝ) ≤ smallSimpleWeight m L f := by
  classical
  have he : (sqfreePartK f.val).natDegree =
      ∑ P ∈ (irredSuppK f.val).filter (fun P => multK f.val P = 1), P.natDegree := by
    unfold sqfreePartK
    exact natDegree_prod_of_monic _ _ (fun P hp => monic_of_mem_irredSuppK (mem_filter.mp hp).1)
  rw [he, Nat.cast_sum]
  unfold smallSimpleWeight
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := (irredSuppK f.val).filter (fun P => multK f.val P = 1))
    (t := Icc 1 L) (g := fun P : K[X] => P.natDegree)]
  · apply sum_le_sum
    intro k hk
    have hs : (((irredSuppK f.val).filter (fun P => multK f.val P = 1)).filter
      (fun P => P.natDegree = k)) ⊆ monicIrredFinsetK K k := by
      intro P hp
      have hP := (mem_filter.mp (mem_filter.mp hp).1).1
      exact mem_monicIrredFinsetK_iff.mpr ⟨monic_of_mem_irredSuppK hP,
        irreducible_of_mem_irredSuppK hP,(mem_filter.mp hp).2⟩
    calc
      _ = ∑ P ∈ ((irredSuppK f.val).filter (fun P => multK f.val P = 1)).filter
          (fun P => P.natDegree = k), if P ∣ f.val then (k : ℝ) else 0 := by
        apply sum_congr rfl
        intro P hP
        have hp := (mem_filter.mp (mem_filter.mp hP).1).1
        have hd := ((mem_irredSuppK_iff f.2.1.ne_zero).mp hp).2.2
        rw [ite_eq_left hd, (mem_filter.mp hP).2]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by split_ifs <;> positivity)
  · intro P hP
    have hp := (mem_filter.mp hP).1
    exact mem_Icc.mpr ⟨Irreducible.natDegree_pos (irreducible_of_mem_irredSuppK hp), hf P hp⟩

/-- Bad 2: conditional on squarefull degree at most `H`, the smooth event
    consumes at least `m-H` degrees of simple primes. -/
theorem bad2_smooth_outside_squarefull (m L H : ℕ) (hHm : H < m) :
    probability (K := K) m
      (fun f => (∀ P ∈ irredSuppK f.val, P.natDegree ≤ L) ∧
        (sqfullPartK f.val).natDegree ≤ H) ≤ (L : ℝ)/(m-H : ℕ) := by
  classical
  let p (f : MonicDegK K m) := (∀ P ∈ irredSuppK f.val, P.natDegree ≤ L) ∧
        (sqfullPartK f.val).natDegree ≤ H
  have hp : ∀ f : MonicDegK K m, p f → ((m-H : ℕ) : ℝ) ≤ smallSimpleWeight m L f := by
    intro f hf
    have hd := congrArg Polynomial.natDegree (monic_eq_sqfreePartK_mul_sqfullPartK f.2.1)
    rw [Polynomial.natDegree_mul (sqfreePartK_monic f.val).ne_zero
      (sqfullPartK_monic f.val).ne_zero, f.2.2] at hd
    have he : (m-H : ℕ) ≤ (sqfreePartK f.val).natDegree := by
      have hh := hf.2
      omega
    exact (Nat.cast_le.mpr he).trans (simple_degree_le_smallSimpleWeight m L f hf.1)
  have hh : (0 : ℝ) < (m-H : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hHm
  rw [le_div_iff₀ hh]
  calc
    _ = (∑ f : MonicDegK K m, if p f then ((m-H : ℕ) : ℝ) else 0) /
          (qK K : ℝ)^m := by
      change probability m p * _ = _
      unfold probability
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      rw [div_mul_eq_mul_div]
      congr 4
      apply Finset.filter_congr_decidable
    _ ≤ (∑ f : MonicDegK K m, smallSimpleWeight m L f) / (qK K : ℝ)^m := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply sum_le_sum
      intro f _
      split_ifs with hf
      · exact hp f hf
      · exact smallSimpleWeight_nonneg _ _ _
    _ ≤ _ := average_smallSimpleWeight_le m L

/-- Bad 3 degree drop for an affine bounded-degree box, including zero. -/
theorem bad3_affine_degree_drop {m B ρ : ℕ} (hρ : ρ ≤ m)
    {Q C : K[X]} (hQm : Q.Monic) (hQB : Q.natDegree = B) :
    letI : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
    (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
      (fun z => Q * z.val + C = 0 ∨ (Q * z.val + C).natDegree < m + B - ρ)).card : ℝ) /
      (qK K : ℝ)^m ≤ (qK K : ℝ) ^ (-(ρ : ℤ)) := by
  exact SuperPolyChar2.Part33b.density_degDrop_apModQ_le (C := C) hρ hQm hQB

/-- A one-term upper bound for the Bad 1 harmonic band. -/
theorem bad1_large_prime_band_width (m a : ℕ) (ha : 1 ≤ a) :
    probability (K := K) m
      (fun f => ∃ P : K[X], P.Monic ∧ Irreducible P ∧ P ∣ f.val ∧ a ≤ P.natDegree) ≤
      ((m + 1 - a : ℕ) : ℝ) / a := by
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  apply (bad1_large_prime_band m a ha).trans
  calc
    _ ≤ ∑ _k ∈ Icc a m, (1 : ℝ)/a := by
      apply sum_le_sum; intro k hk
      have hak : (a : ℝ) ≤ k := by exact_mod_cast (mem_Icc.mp hk).1
      exact one_div_le_one_div_of_le ha0 hak
    _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.card_Icc]; ring

end SuperPolyChar2.Part51BadFibres
