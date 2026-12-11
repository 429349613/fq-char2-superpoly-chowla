import SuperPolyChar2.Part53HankelCore
import SuperPolyChar2.Part53ActualFrequencyBridge

/-! Exact reconstruction of a binary finite additive frequency of deficient
Hankel rank, including reduction of its rational numerator. -/
namespace SuperPolyChar2.Part53HankelFrequency

open Polynomial Finset Part53HayesBinary Part53ActualFrequencyBridge Part53HankelCore
open scoped Classical
noncomputable section

/-- Characteristic polynomial of the actual forward recurrence:
the point at offset `s+t` is paired with the coefficient of `X^t`. -/
def recurrenceDen {K : Type*} [Field K] {t : ℕ} (c : Fin t → K) : K[X] :=
  X^t - ∑ i ∈ range t, monomial i (if h : i<t then c ⟨i,h⟩ else 0)

theorem recurrenceDen_coeff {K : Type*} [Field K] {t : ℕ} (c : Fin t → K) (j : ℕ) :
    (recurrenceDen c).coeff j =
      (if j=t then 1 else 0) - (if h : j<t then c ⟨j,h⟩ else 0) := by
  unfold recurrenceDen
  rw [coeff_sub,coeff_X_pow,finsetSum_coeff]
  congr 1
  by_cases hj : j<t
  · rw [sum_eq_single j]
    · simp [hj]
    · intro k _ hk
      simp [coeff_monomial, Ne.symm hk]
    · intro hn
      exact (hn (mem_range.mpr hj)).elim
  · rw [dite_eq_right hj]
    apply sum_eq_zero
    intro k hk
    have ne : k≠j := fun eq => hj (eq ▸ mem_range.mp hk)
    simp [coeff_monomial, Ne.symm ne]

theorem recurrenceDen_degree {K : Type*} [Field K] {t : ℕ} (c : Fin t → K) :
    (recurrenceDen c).natDegree=t := by
  have le : (recurrenceDen c).natDegree ≤ t := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [recurrenceDen_coeff, ite_eq_right (by omega), dite_eq_right (by omega), sub_zero]
  apply le_antisymm le
  by_contra! bad
  have hz := coeff_eq_zero_of_natDegree_lt bad
  have one : (recurrenceDen c).coeff t=1 := by rw [recurrenceDen_coeff]; simp
  exact one_ne_zero (one.symm.trans hz)

theorem recurrenceDen_monic {K : Type*} [Field K] {t : ℕ} (c : Fin t → K) :
    (recurrenceDen c).Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one t (recurrenceDen_degree c).le
  rw [recurrenceDen_coeff]
  simp

/-- Agreement on a prefix transports monic recurrence to the actual
finite-word coefficient condition, with no wraparound. -/
theorem annihilates_prefix {K : Type*} [Field K] {p t : ℕ} (c : Fin t → K)
    {a star : ℕ → K} (hr : Recurs star c)
    (agree : ∀ i < p, a i=star i) (s : ℕ) (hs : s+(recurrenceDen c).natDegree < p) :
    (∑ j ∈ range ((recurrenceDen c).natDegree+1), (recurrenceDen c).coeff j * a (s+j))=0 := by
  rw [recurrenceDen_degree] at hs ⊢
  rw [sum_range_succ, ← Fin.sum_univ_eq_sum_range]
  have top : (recurrenceDen c).coeff t=1 := by rw [recurrenceDen_coeff]; simp
  rw [top,one_mul,agree (s+t) hs,add_comm s t,hr s]
  rw [← sum_add_distrib]
  apply sum_eq_zero
  intro i _
  have hi : i.val<t := i.isLt
  have e : i.val≠t := by omega
  rw [recurrenceDen_coeff,ite_eq_right e,dite_eq_left hi,
    show (⟨i.val,hi⟩ : Fin t)=i by rfl,zero_sub,agree (s+i.val) (by omega),
    add_comm s i.val,neg_mul,neg_add_cancel]

/-- Actual binary frequency packing, after selecting a shortest recurrence
and reducing the finite numerator to a unit. The last frequency digit
was not in the Hankel test and is counted in the budget. -/
theorem rational_tail_of_deficient_hankel_of_le {n j m : ℕ} (gamma : Digits n)
    (hn : n=j+m) (hj : j ≤ m)
    (hr : (hankel (extendDigits gamma) j m).rank < j) :
    ∃ N c : F[X], ∃ k : ℕ, k ≤ n ∧ N.Monic ∧ IsUnit (AdjoinRoot.mk N c) ∧
      N.natDegree+k ≤ (hankel (extendDigits gamma) j m).rank+1 ∧
      ∃ b : Digits k, ∀ i : Fin n, gamma i=ratBit N c i.val+upperBit b i := by
  let a := extendDigits gamma
  let r := (hankel a j m).rank
  obtain ⟨t,ht,c,hc,agree⟩ := deficient_hankel_prefix a hj hr
  let k := r-t+1
  have hk : k ≤ n := by dsimp [k,r,a]; omega
  have cut : j+m-1-(r-t)=n-k := by dsimp [k]; omega
  have hrec : ∀ s, s+(recurrenceDen c).natDegree<n-k →
      (∑ i ∈ range ((recurrenceDen c).natDegree+1),
        (recurrenceDen c).coeff i * extendDigits gamma (s+i))=0 := by
    intro s hs
    exact annihilates_prefix c (extend_recurs a c)
      (fun i hi => agree i (by rwa [cut])) s hs
  obtain ⟨M,P,hm,hunit,hbudget,b,hrep⟩ :=
    rational_tail_of_recurrence (recurrenceDen_monic c) hk gamma hrec
  refine ⟨M,P,k,hk,hm,hunit,?_,b,hrep⟩
  rw [recurrenceDen_degree] at hbudget
  change M.natDegree+k ≤ r+1
  dsimp [k]
  omega

/-- Symmetry of the Hankel matrix gives the same budget for either
orientation of the bilinear box. -/
theorem rational_tail_of_deficient_hankel {n j m : ℕ} (gamma : Digits n)
    (hn : n=j+m)
    (hr : (hankel (extendDigits gamma) j m).rank < min j m) :
    ∃ N c : F[X], ∃ k : ℕ, k ≤ n ∧ N.Monic ∧ IsUnit (AdjoinRoot.mk N c) ∧
      N.natDegree+k ≤ (hankel (extendDigits gamma) j m).rank+1 ∧
      ∃ b : Digits k, ∀ i : Fin n, gamma i=ratBit N c i.val+upperBit b i := by
  by_cases h : j ≤ m
  · exact rational_tail_of_deficient_hankel_of_le gamma hn h (by simpa [min_eq_left h] using hr)
  · have hm : m ≤ j := by omega
    have e : hankel (extendDigits gamma) m j = (hankel (extendDigits gamma) j m).transpose := by
      ext x y
      simp [hankel,Nat.add_comm]
    have er : (hankel (extendDigits gamma) m j).rank = (hankel (extendDigits gamma) j m).rank := by
      rw [e,Matrix.rank_transpose]
    obtain ⟨N,c,k,hk,hN,hu,bd,b,hb⟩ :=
      rational_tail_of_deficient_hankel_of_le gamma (by omega : n=m+j) hm
        (by rw [er]; simpa [min_eq_right hm] using hr)
    exact ⟨N,c,k,hk,hN,hu,by simpa [er] using bd,b,hb⟩

end
end SuperPolyChar2.Part53HankelFrequency

#print axioms SuperPolyChar2.Part53HankelFrequency.recurrenceDen_monic
#print axioms SuperPolyChar2.Part53HankelFrequency.annihilates_prefix
#print axioms SuperPolyChar2.Part53HankelFrequency.rational_tail_of_deficient_hankel



