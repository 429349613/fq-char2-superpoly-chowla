import SuperPolyChar2.Part53ActualFrequencyBridge

/-! # Exact top depth of the represented binary frequency -/
namespace SuperPolyChar2.Part53ExactHeight
open Part53HayesBinary Part53ActualFrequencyBridge Part53HayesActualMass
open scoped Classical

/-- Trim all zero leading slots of the upper component. This step is
essential before applying a primitive infinity coefficient bound. -/
theorem exact_trim {n k : ℕ} (kn : k≤n) (b : Digits k) :
    ∃ l≤k, ∃ v : Digits l,
      (∀ i : Fin n, upperBit v i=upperBit b i) ∧
        (l=0 ∨ digitWeight v l=1) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases kp : k=0
    · exact ⟨k,le_rfl,b,fun _=>rfl,Or.inl kp⟩
    by_cases h : digitWeight b k=0
    · have k1 : k-1<k := by omega
      have hn : k-1≤n := by omega
      have u (i : Fin n) (hi : i.val<n-(k-1)) : upperBit b i=0 := by
        by_cases e : i.val<n-k
        · exact upperBit_zero_below b i e
        · have E : n-i.val=k := by have := i.isLt; omega
          change digitWeight b (n-i.val)=0
          rwa [E]
      obtain ⟨b',be⟩ := upperBit_surj_onto_tail hn (upperBit b : Digits n) u
      obtain ⟨l,le,v,ve,last⟩ := ih (k-1) k1 hn b'
      exact ⟨l,le.trans k1.le,v,fun i=>(ve i).trans (congrFun be i),last⟩
    · have t : digitWeight b k=1 :=
        (by decide : ∀ u : ZMod 2,u≠0 → u=1) (digitWeight b k) h
      exact ⟨k,le_rfl,b,fun _=>rfl,Or.inr t⟩

/-- The trimmed representation has no larger total conductor cost. -/
theorem trim_budget {n k D : ℕ} (kn : k≤n) (d : ℕ) (bd : d+k≤D)
    (b : Digits k) :
    ∃ l≤n, ∃ v : Digits l, d+l≤D ∧
      (∀ i : Fin n, upperBit v i=upperBit b i) ∧ (l=0 ∨ digitWeight v l=1) := by
  obtain ⟨l,lk,v,ev,last⟩ := exact_trim kn b
  exact ⟨l,lk.trans kn,v,by omega,ev,last⟩

end SuperPolyChar2.Part53ExactHeight
#print axioms SuperPolyChar2.Part53ExactHeight.exact_trim
#print axioms SuperPolyChar2.Part53ExactHeight.trim_budget

