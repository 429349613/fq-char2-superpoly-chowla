import SuperPolyChar2.Part39bWitnessCRT
import SuperPolyChar2.Part32d1bAxisVdCMaster

/-! # Prime-factor witnesses of prescribed, distinct degrees -/

namespace SuperPolyChar2.Part39f

open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27a2A Char2Chowla.Part27a2B
open Char2Chowla.Part27a3A Char2Chowla.Part27b1A Char2Chowla.Part27b2A
open Char2Chowla.Part27b2C Char2Chowla.Part27b2D Char2Chowla.Part29c1
open SuperPolyChar2.Part32a SuperPolyChar2.Part32b SuperPolyChar2.Part32c
open SuperPolyChar2.Part32d SuperPolyChar2.Part39b
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {k : ℕ}

/-- All tuples of monic primes with given component degrees. -/
noncomputable def primeTuples (K : Type*) [Field K] [Fintype K] (t : Fin k → ℕ) :=
  Fintype.piFinset (fun i => monicIrredFinsetK K (t i))

omit [CharP K 2] in
theorem primeTuple_spec {t : Fin k → ℕ} {p : Fin k → K[X]}
    (hp : p ∈ primeTuples K t) (i : Fin k) :
    (p i).Monic ∧ Irreducible (p i) ∧ (p i).natDegree = t i :=
  mem_monicIrredFinsetK_iff.mp ((Fintype.mem_piFinset.mp hp) i)

omit [CharP K 2] in
theorem primeTuple_degree {t : Fin k → ℕ} {p : Fin k → K[X]} (hp : p ∈ primeTuples K t) :
    (∏ i, p i).natDegree = ∑ i, t i := by
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => (primeTuple_spec hp i).1)]
  exact Finset.sum_congr rfl fun i _ => (primeTuple_spec hp i).2.2

omit [CharP K 2] in
theorem primeTuple_coprime {t : Fin k → ℕ} (ht : Function.Injective t)
    {p : Fin k → K[X]} (hp : p ∈ primeTuples K t) :
    Pairwise fun i j => IsCoprime (p i) (p j) := by
  intro i j hne
  obtain ⟨hm, hi, hd⟩ := primeTuple_spec hp i
  obtain ⟨hm', hi', hd'⟩ := primeTuple_spec hp j
  apply hi.coprime_iff_not_dvd.mpr
  intro hdiv
  have heq := monic_prime_dvd_prime_eq hm hm'
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp hi)
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp hi') hdiv
  exact hne (ht (hd.symm.trans ((congrArg Polynomial.natDegree heq).trans hd')))

theorem primeTuple_axis_unit {t : Fin k → ℕ} {r : ℕ} (hsep : ∀ i, 2*r < t i)
    {p : Fin k → K[X]} (hp : p ∈ primeTuples K t)
    {π τ : K[X]} (hπ : π ∈ monicIrredFinsetK K r) (hτ : τ ∈ monicIrredFinsetK K r)
    (hne : π ≠ τ) (i : Fin k) : IsCoprime (p i) (axisDet π τ) := by
  obtain ⟨hm, hi, hd⟩ := mem_monicIrredFinsetK_iff.mp hπ
  obtain ⟨hm', hi', hd'⟩ := mem_monicIrredFinsetK_iff.mp hτ
  obtain ⟨_, hpi, hpd⟩ := primeTuple_spec hp i
  apply hpi.coprime_iff_not_dvd.mpr
  intro hdiv
  have hbound := (Polynomial.natDegree_le_of_dvd hdiv
    (axisDet_ne_zero_of_monic_irred_ne hm hi hm' hi' hne)).trans
      (axisDet_natDegree_le hd.le hd'.le)
  exact (not_le_of_gt (hsep i)) (hpd ▸ hbound)

/-- The weight is also a function on the list of conductors, as required to pull it
through a conditional average on the marked axis. -/
noncomputable def conductorWeight (t : Fin k → ℕ) (D : Fin k → K[X]) : ℝ :=
  ∑ p ∈ primeTuples K t, if ∀ i, p i ∣ D i then 1 else 0

omit [CharP K 2] in
theorem conductorWeight_eq_card (t : Fin k → ℕ) (D : Fin k → K[X]) :
    conductorWeight t D = (Fintype.piFinset (fun i =>
      (monicIrredFinsetK K (t i)).filter (· ∣ D i))).card := by
  classical
  rw [conductorWeight, Finset.sum_boole]
  norm_cast
  congr 1
  ext p
  simp only [Finset.mem_filter, primeTuples, Fintype.mem_piFinset]
  constructor
  · exact fun h i => ⟨h.1 i, h.2 i⟩
  · exact fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩

omit [CharP K 2] in
theorem conductorWeight_has_marker {t : Fin k → ℕ} {D : Fin k → K[X]}
    (hw : conductorWeight t D ≠ 0) (i : Fin k) :
    ∃ P : K[X], P.Monic ∧ Irreducible P ∧ P ∣ D i ∧ P.natDegree = t i := by
  classical
  rw [conductorWeight_eq_card] at hw
  have hc : (Fintype.piFinset (fun i => (monicIrredFinsetK K (t i)).filter (· ∣ D i))).Nonempty :=
    Finset.card_pos.mp (Nat.pos_of_ne_zero (fun hz => hw (by rw [hz]; norm_num)))
  obtain ⟨p, hp⟩ := hc
  obtain ⟨hmem, hdiv⟩ := Finset.mem_filter.mp (Fintype.mem_piFinset.mp hp i)
  obtain ⟨hm, hi, hd⟩ := mem_monicIrredFinsetK_iff.mp hmem
  exact ⟨p i, hm, hi, hdiv, hd⟩

omit [CharP K 2] in
theorem abs_conductorWeight_le {t : Fin k → ℕ} {D : Fin k → K[X]} {d : ℕ}
    (hm : ∀ i, (D i).Monic) (hd : ∀ i, (D i).natDegree ≤ d) :
    |conductorWeight t D| ≤ (d : ℝ)^k := by
  classical
  rw [conductorWeight_eq_card, abs_of_nonneg (by positivity), Fintype.card_piFinset]
  have hcard (i : Fin k) : ((monicIrredFinsetK K (t i)).filter (· ∣ D i)).card ≤ d := by
    let S := (monicIrredFinsetK K (t i)).filter (· ∣ D i)
    have hprod : (∏ P ∈ S, P) ∣ D i := (prod_monic_primes_dvd_iff_K
      (fun P hP => (mem_monicIrredFinsetK_iff.mp (Finset.mem_filter.mp hP).1).1)
      (fun P hP => UniqueFactorizationMonoid.irreducible_iff_prime.mp
        (mem_monicIrredFinsetK_iff.mp (Finset.mem_filter.mp hP).1).2.1) (D i)).mpr
        (fun P hP => (Finset.mem_filter.mp hP).2)
    have hsum := Polynomial.natDegree_le_of_dvd hprod (hm i).ne_zero
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun P hP =>
      (mem_monicIrredFinsetK_iff.mp (Finset.mem_filter.mp hP).1).1)] at hsum
    calc S.card = ∑ _P ∈ S, 1 := by simp
         _ ≤ ∑ P ∈ S, P.natDegree := Finset.sum_le_sum fun P hP =>
           (mem_monicIrredFinsetK_iff.mp (Finset.mem_filter.mp hP).1).2.1.natDegree_pos
         _ ≤ d := hsum.trans (hd i)
  exact_mod_cast (Finset.prod_le_prod (s := Finset.univ) (fun i _ => hcard i)).trans_eq
    (by simp : (∏ _i : Fin k, d) = d^k)

theorem abs_primeWitness_le {t : Fin k → ℕ} {n r d : ℕ} {π : K[X]}
    (hπ : π ∈ monicIrredFinsetK K r) (hodd : n+r=2*d+1)
    (h : Fin k → K[X]) (hhlt : ∀ i, (h i).natDegree < n) (F : MonicDegK K n) :
    |witnessCount (primeTuples K t) π h F.1| ≤ (d : ℝ)^k := by
  obtain ⟨hm, _, hd⟩ := mem_monicIrredFinsetK_iff.mp hπ
  have hD (i : Fin k) : (axisD π (F.1+h i)).Monic ∧
      (axisD π (F.1+h i)).natDegree = d := by
    obtain ⟨hfm,hfd⟩ := monic_add_shift_of_lt F.2.1 F.2.2 (hhlt i)
    have hmul : (π * (F.1 + h i)).natDegree = 2*d+1 := by
      rw [Polynomial.natDegree_mul hm.ne_zero hfm.ne_zero,hd,hfd,Nat.add_comm]
      exact hodd
    have hD := axisD_monic_and_deg_of_odd_prod hm hfm hmul
    exact ⟨hD.1, hD.2.1⟩
  exact abs_conductorWeight_le (t := t) (fun i => (hD i).1) (fun i => (hD i).2.le)

theorem primeTuple_density_lb {t : Fin k → ℕ} {n : ℕ}
    (ht : ∀ i, 1 ≤ t i) (hn : ∀ i, t i ≤ n) :
    (qK K)^(∑ i, t i) ≤ (2*n)^k * (primeTuples K t).card := by
  have hl (i : Fin k) : qK K ^ t i ≤ (2*n) * Iq K (t i) := by
    have := Iq_lower_bound (K := K) (ht i)
    calc _ ≤ 2 * (t i * Iq K (t i)) := this
         _ ≤ 2 * (n * Iq K (t i)) := by gcongr; exact hn i
         _ = _ := by ring
  have he := Finset.prod_le_prod (s := Finset.univ) (fun i _ => hl i)
  simpa [primeTuples, Fintype.card_piFinset, Finset.prod_pow_eq_pow_sum,
    Finset.prod_mul_distrib, Iq] using he

end SuperPolyChar2.Part39f
