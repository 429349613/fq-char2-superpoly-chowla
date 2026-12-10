import SuperPolyChar2.Part39cWitnessFibre

/-! # Degree budgets for the explicit bins on marked conductors -/

namespace SuperPolyChar2.Part41d

open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical

variable {K : Type*} [Field K]

/-- The distinct nonmarker primes of a row cost at most the degree remaining
after removing one copy of the selected marker. -/
theorem row_bin_budget {D P : K[X]} (hD : D ≠ 0) (hp : P ∈ irredSuppK D) :
    (∑ Q ∈ (irredSuppK D).erase P, Q.natDegree) + P.natDegree ≤ D.natDegree := by
  classical
  rw [Finset.sum_erase_add _ _ hp]
  have hdvd : (∏ Q ∈ irredSuppK D, Q) ∣ D := by
    refine Finset.prod_dvd_of_coprime ?_ (fun Q hQ => ((mem_irredSuppK_iff hD).mp hQ).2.2)
    intro a ha b hb hab
    exact (irreducible_of_mem_irredSuppK ha).coprime_iff_not_dvd.mpr (fun hd =>
      hab (monic_prime_dvd_prime_eq (monic_of_mem_irredSuppK ha) (monic_of_mem_irredSuppK hb)
        (prime_of_mem_irredSuppK ha) (prime_of_mem_irredSuppK hb) hd))
  have h := Polynomial.natDegree_le_of_dvd hdvd hD
  rwa [Polynomial.natDegree_prod_of_monic _ _ (fun Q hQ => monic_of_mem_irredSuppK hQ)] at h

/-- One bin per row and a final bin for the other markers. Repeated primes
may be assigned to just one of the bins by taking subsets. -/
theorem marked_bin_cover {k T d : ℕ} (i₀ : Fin k) (D P : Fin k → K[X])
    (hD : ∀ i, D i ≠ 0) (hdeg : ∀ i, (D i).natDegree ≤ d)
    (hp : ∀ i, P i ∈ irredSuppK (D i)) (ht : ∀ i, (P i).natDegree = T)
    (htot : k*T ≤ d) (hdist : Function.Injective P)
    (hunique : ∀ i, i ≠ i₀ → P i₀ ∉ irredSuppK (D i)) :
    ∃ bins : Fin (k+1) → Finset K[X],
      (∀ j, P i₀ ∉ bins j) ∧
      (∀ j, ∑ Q ∈ bins j, Q.natDegree ≤ d-T) ∧
      (∀ i Q, Q ∈ irredSuppK (D i) → Q ≠ P i₀ → ∃ j, Q ∈ bins j) := by
  classical
  let row (i : Fin k) := (irredSuppK (D i)).erase (P i)
  let others := (Finset.univ.erase i₀).image P
  let bins : Fin (k+1) → Finset K[X] := fun j => Fin.lastCases (motive := fun _ => Finset K[X]) others row j
  refine ⟨bins, ?_, ?_, ?_⟩
  · intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp [bins, others, Finset.mem_image, hdist.eq_iff]
    · by_cases he : i = i₀
      · subst i
        simp [bins,row]
      · simpa [bins,row] using (show P i₀ ∉ row i from fun hm => hunique i he (Finset.mem_of_mem_erase hm))
  · intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [bins, Fin.lastCases_last]
      calc
        _ = ∑ i ∈ Finset.univ.erase i₀, (P i).natDegree := Finset.sum_image (fun _ _ _ _ h => hdist h)
        _ = (k-1)*T := by simp [ht, Finset.card_erase_of_mem]
        _ ≤ d-T := by
          have hk : 0 < k := Nat.pos_of_ne_zero (fun hz => by have := i₀.isLt; omega)
          have he : (k-1)*T + T = k*T := by
            conv_rhs => rw [show k = (k-1)+1 by omega, Nat.add_mul, one_mul]
          omega
    · simp only [bins, Fin.lastCases_castSucc]
      have h := row_bin_budget (hD i) (hp i)
      rw [ht] at h
      dsimp [row]
      have := hdeg i
      omega
  · intro i Q hQ hn
    by_cases he : Q = P i
    · subst Q
      exact ⟨Fin.last k, by simpa [bins,others] using
        (Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨fun h => hn (congrArg P h), Finset.mem_univ i⟩, rfl⟩ :
          P i ∈ others)⟩
    · exact ⟨i.castSucc, by simpa [bins,row] using ⟨he,hQ⟩⟩

/-- Removing other copies of a shared prime preserves every degree budget.
The new bins partition the old union, assigning a prime to its first bin. -/
theorem disjoint_refinement {t : ℕ} (bins : Fin t → Finset K[X]) :
    ∃ owned : Fin t → Finset K[X], (∀ i, owned i ⊆ bins i) ∧
      Pairwise (fun i j => Disjoint (owned i) (owned j)) ∧
      (∀ p, (∃ i, p ∈ bins i) ↔ ∃ i, p ∈ owned i) := by
  classical
  let owned := fun i => (bins i).filter (fun p => ∀ j, j < i → p ∉ bins j)
  refine ⟨owned, fun i => Finset.filter_subset _ _, ?_, ?_⟩
  · intro i j hij
    rw [Finset.disjoint_left]
    intro p hi hj
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hi
    obtain ⟨h₃,h₄⟩ := Finset.mem_filter.mp hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact h₄ i h h₁
    · exact h₂ j h h₃
  · intro p
    constructor
    · rintro ⟨i, hi⟩
      let owners := Finset.univ.filter (fun j => p ∈ bins j)
      have hex : owners.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      let j := owners.min' hex
      have hj : j ∈ owners := Finset.min'_mem _ _
      refine ⟨j, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, ?_⟩⟩
      intro a ha hap
      exact (not_le_of_gt ha) (Finset.min'_le _ a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hap⟩))
    · rintro ⟨i,hi⟩
      exact ⟨i,(Finset.mem_filter.mp hi).1⟩

/-- Strict real margins for the linear-degree schedule, prior to integer rounding.
The entries bound the CRT budget, target surjectivity, and the errors after
taking the VdC root and absorbing a fixed polynomial factor. -/
structure LinearMargins (k bins : ℕ) (T r H δ : ℝ) : Prop where
  target_pos : 0 < T
  axis_pos : 0 < r
  squarefull_pos : 0 < H
  saving_pos : 0 < δ
  crt : 2*k*T < 1/2
  axis_shorter : r < T
  simple_marker : H < T
  surjective_box : 2*T < (1-r)/2-2*k*H
  witness_tail : δ < r/2
  squarefull_tail : δ < H/2
  dependent_steps : δ*8^bins < T-r-2*k*H
  cubic : δ*8^bins < T/2

theorem explicit_margins_one :
    LinearMargins 1 1 (205/1000) (37/1000) (27/1000) (1/80) := by
  constructor <;> norm_num

theorem explicit_margins_two :
    LinearMargins 2 3 (1/9) (1/45) (1/162) (977/10000000) := by
  constructor <;> norm_num

theorem explicit_margins_three :
    LinearMargins 3 4 (1/13) (1/65) (1/351) (872/100000000) := by
  constructor <;> norm_num

theorem explicit_margins_four :
    LinearMargins 4 5 (1/17) (1/85) (1/612) (848/1000000000) := by
  constructor <;> norm_num

end SuperPolyChar2.Part41d
