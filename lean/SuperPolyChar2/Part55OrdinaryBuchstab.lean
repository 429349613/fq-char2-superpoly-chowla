/-
Copyright Visio-Vanitas.
SPDX-License-Identifier: Apache-2.0
The disjoint decomposition is adapted from the abstract Buchstab identity
in goldbach-proofs; here neither the rows nor the sieve labels are integers.
-/
import SuperPolyChar2.Part55OrdinaryProfile

/-! # Exact ordered Buchstab expansion for squarefree polynomial sieve labels -/
namespace SuperPolyChar2.Part55OrdinaryBuchstab

open Finset Polynomial
open scoped Classical

noncomputable def sieveCount {ι α : Type*} (I : Finset ι) (a : ι → ℝ)
    (hit : α → ι → Prop) (P : Finset α) : ℝ :=
  ∑ x ∈ I.filter (fun x => ∀ p ∈ P, ¬ hit p x), a x

/-- Disjoint first-hit expansion. The ordering is on the sieve labels, not
their degrees, so distinct labels of the same degree are not identified. -/
theorem buchstab_identity {ι α : Type*} [LinearOrder α] (I : Finset ι) (a : ι → ℝ) (Q P : Finset α) (hit : α → ι → Prop)
    (hQP : Q ⊆ P) (hord : ∀ p ∈ P \ Q, ∀ q ∈ Q, q < p) :
    sieveCount I a hit P =
      sieveCount I a hit Q -
        ∑ p ∈ P \ Q, sieveCount (I.filter (fun n => hit p n)) a hit (P.filter (fun q => q < p)) := by
  let A : Finset ι := I.filter (fun n => ∀ q ∈ Q, ¬ hit q n)
  let B : Finset ι := I.filter (fun n => ∀ p ∈ P, ¬ hit p n)
  let C : α → Finset ι := fun p =>
    (I.filter (fun n => hit p n)).filter (fun n => ∀ q ∈ P.filter (fun q => q < p), ¬ hit q n)
  have hBA : B ⊆ A := by
    intro n hn
    rw [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, fun q hq => hn.2 q (hQP hq)⟩
  have hsdiff : A \ B = (P \ Q).biUnion C := by
    ext n
    simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_filter, A, B, C]
    constructor
    · rintro ⟨⟨hnI, hnQ⟩, hnB⟩
      have hex : ∃ p ∈ P, hit p n := by
        by_contra hnone
        push Not at hnone
        exact hnB ⟨hnI, hnone⟩
      rcases hex with ⟨p₀, hp₀P, hp₀n⟩
      have hp₀Q : p₀ ∉ Q := fun hq => hnQ p₀ hq hp₀n
      let D : Finset α := (P \ Q).filter (fun p => hit p n)
      have hDne : D.Nonempty :=
        ⟨p₀, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hp₀P, hp₀Q⟩, hp₀n⟩⟩
      let p : α := D.min' hDne
      have hpD : p ∈ D := D.min'_mem hDne
      have hpPQ_sdiff : p ∈ P \ Q := (Finset.mem_filter.mp hpD).1
      have hpPQ : p ∈ P ∧ p ∉ Q := Finset.mem_sdiff.mp hpPQ_sdiff
      have hpn : hit p n := (Finset.mem_filter.mp hpD).2
      refine ⟨p, hpPQ, ⟨hnI, hpn⟩, ?_⟩
      intro q ⟨hqP, hqp⟩
      by_cases hqQ : q ∈ Q
      · exact hnQ q hqQ
      · intro hqn
        have hqD : q ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hqP, hqQ⟩, hqn⟩
        have hpleq : p ≤ q := D.min'_le q hqD
        exact (not_lt_of_ge hpleq hqp)
    · rintro ⟨p, hpPQ, ⟨hnI, hpn⟩, hlt⟩
      have hpPQ_sdiff : p ∈ P \ Q := Finset.mem_sdiff.mpr hpPQ
      refine ⟨⟨hnI, fun q hqQ => ?_⟩, fun ⟨_, hnP⟩ => hnP p hpPQ.1 hpn⟩
      exact hlt q ⟨hQP hqQ, hord p hpPQ_sdiff q hqQ⟩
  have hdisj : ((P \ Q : Finset α) : Set α).PairwiseDisjoint C := by
    intro p₁ hp₁ p₂ hp₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n hn₁ hn₂
    simp only [Finset.mem_filter, C] at hn₁ hn₂
    rcases lt_or_gt_of_ne hne with h12 | h21
    · have hp₁P : p₁ ∈ P := (Finset.mem_sdiff.mp hp₁).1
      exact hn₂.2 p₁ ⟨hp₁P, h12⟩ hn₁.1.2
    · have hp₂P : p₂ ∈ P := (Finset.mem_sdiff.mp hp₂).1
      exact hn₁.2 p₂ ⟨hp₂P, h21⟩ hn₂.1.2
  have hsum_A : sieveCount I a hit Q = ∑ n ∈ B, a n + ∑ n ∈ A \ B, a n := by
    change ∑ n ∈ A, a n = ∑ n ∈ B, a n + ∑ n ∈ A \ B, a n
    rw [add_comm, Finset.sum_sdiff hBA]
  have hsum_sdiff : ∑ n ∈ A \ B, a n = ∑ p ∈ P \ Q, ∑ n ∈ C p, a n := by
    rw [hsdiff, Finset.sum_biUnion hdisj]
  have hsum_B : ∑ n ∈ B, a n = sieveCount I a hit P := rfl
  have hsum_C : ∀ p, ∑ n ∈ C p, a n =
      sieveCount (I.filter (fun n => hit p n)) a hit (P.filter (fun q => q < p)) := fun _ => rfl
  rw [hsum_sdiff] at hsum_A
  simp only [hsum_B, hsum_C] at hsum_A
  linarith

/-- For actual polynomial sieve places indexed without collisions, a hit
at label i means divisibility by the corresponding monic prime. -/
theorem polynomial_buchstab {K α : Type*} [Field K] [LinearOrder α]
    (label : α → K[X]) (I : Finset K[X]) (a : K[X] → ℝ)
    (Q P : Finset α) (inc : Q ⊆ P)
    (prec : ∀ p ∈ P \ Q, ∀ q ∈ Q, q < p) :
    sieveCount I a (fun i x => label i ∣ x) P =
      sieveCount I a (fun i x => label i ∣ x) Q -
        ∑ p ∈ P \ Q, sieveCount (I.filter (fun x => label p ∣ x)) a
          (fun i x => label i ∣ x) (P.filter (fun q => q < p)) :=
  buchstab_identity I a Q P (fun i x => label i ∣ x) inc prec

end SuperPolyChar2.Part55OrdinaryBuchstab

#print axioms SuperPolyChar2.Part55OrdinaryBuchstab.buchstab_identity
#print axioms SuperPolyChar2.Part55OrdinaryBuchstab.polynomial_buchstab
