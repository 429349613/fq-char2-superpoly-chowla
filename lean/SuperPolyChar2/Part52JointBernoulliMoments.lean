import SuperPolyChar2.Part52BinMoments

/-! # Joint moments of distinct input and output residue events -/
namespace SuperPolyChar2.Part52JointBernoulliMoments
open Finset Part52BinMoments
open scoped Classical

noncomputable def conditionalProb {ι : Type*}
    (A : Finset ι) (p q : ι→ℝ) (i : ι) : ℝ :=
  if i∈A then 0 else q i/(1-p i)

private theorem mass_avoid_factor {ι : Type*} {S C A : Finset ι}
    (cs : C⊆S) (as : A⊆S\C) (p : ι→ℝ) :
    bernoulliMass S A p=(∏ i∈C,(1-p i))*bernoulliMass (S\C) A p := by
  have e : S\A = C∪((S\C)\A) := by
    ext x
    simp only [mem_sdiff,mem_union]
    constructor
    · rintro ⟨hs,ha⟩
      by_cases hc : x∈C
      · exact Or.inl hc
      · exact Or.inr ⟨⟨hs,hc⟩,ha⟩
    · rintro (hc | ⟨⟨hs,_⟩,ha⟩)
      · exact ⟨cs hc,fun hx => (mem_sdiff.mp (as hx)).2 hc⟩
      · exact ⟨hs,ha⟩
  have disj : Disjoint C ((S\C)\A) := by
    apply disjoint_left.mpr
    intro i hi h
    exact (mem_sdiff.mp (mem_sdiff.mp h).1).2 hi
  unfold bernoulliMass
  rw [e,prod_union disj]
  ring

/-- Specifying input hits on D and misses on C has the
expected product law for disjoint D and C. -/
theorem hit_and_avoid {ι : Type*} {S C D : Finset ι}
    (cs : C⊆S) (ds : D⊆S) (disj : Disjoint D C) (p : ι→ℝ) :
    (∑ A∈S.powerset.filter (fun A => D⊆A ∧ Disjoint A C),bernoulliMass S A p) =
      (∏ i∈D,p i)*(∏ i∈C,(1-p i)) := by
  have eq : S.powerset.filter (fun A => D⊆A ∧ Disjoint A C) =
      (S\C).powerset.filter (fun A => D⊆A) := by
    ext A
    simp only [mem_filter,mem_powerset]
    constructor
    · rintro ⟨as,da,ad⟩
      exact ⟨fun i hi => mem_sdiff.mpr ⟨as hi,fun hc => (disjoint_left.mp ad) hi hc⟩,da⟩
    · rintro ⟨as,da⟩
      exact ⟨as.trans sdiff_subset,da,
        disjoint_left.mpr fun i hi hc => (mem_sdiff.mp (as hi)).2 hc⟩
  rw [eq]
  calc
    _ = ∑ A∈(S\C).powerset.filter (fun A => D⊆A),
        (∏ i∈C,(1-p i))*bernoulliMass (S\C) A p := by
      apply sum_congr rfl
      intro A hA
      exact mass_avoid_factor cs (mem_powerset.mp (mem_filter.mp hA).1) p
    _ = _ := by
      rw [←mul_sum,containment_moment (s:=S\C)
        (fun i hi => mem_sdiff.mpr ⟨ds hi,fun hc => (disjoint_left.mp disj) hi hc⟩)]
      ring

/-- After fixing the input hits, the output probability is zero
there and is q/(1-p) elsewhere. Averaging its containment moment
recovers exactly the mixed CRT monomial (zero on overlap). -/
theorem joint_containment {ι : Type*} {S C D : Finset ι}
    (cs : C⊆S) (ds : D⊆S) (p q : ι→ℝ) (p1 : ∀ i∈C,p i≠1) :
    (∑ A∈S.powerset.filter (fun A => D⊆A),
      bernoulliMass S A p*(∏ i∈C,conditionalProb A p q i)) =
        if Disjoint D C then (∏ i∈D,p i)*(∏ i∈C,q i) else 0 := by
  classical
  have e (A : Finset ι) :
      (∏ i∈C,conditionalProb A p q i) =
      if Disjoint A C then ∏ i∈C,q i/(1-p i) else 0 := by
    by_cases h : Disjoint A C
    · rw [ite_eq_left h]
      exact prod_congr rfl (fun i hi => by
        unfold conditionalProb
        rw [ite_eq_right (fun a => (disjoint_left.mp h) a hi)])
    · rw [ite_eq_right h]
      obtain ⟨j,ja,jc⟩ := not_disjoint_iff.mp h
      exact prod_eq_zero jc (by simp [conditionalProb,ja])
  have s :
      (∑ A∈S.powerset.filter (fun A => D⊆A),
        bernoulliMass S A p*(∏ i∈C,conditionalProb A p q i)) =
      (∑ A∈S.powerset.filter (fun A => D⊆A ∧ Disjoint A C),bernoulliMass S A p)*
        (∏ i∈C,q i/(1-p i)) := by
    simp_rw [e,mul_ite,mul_zero]
    rw [←sum_filter,filter_filter,←sum_mul]
  rw [s]
  by_cases h : Disjoint D C
  · rw [ite_eq_left h,hit_and_avoid cs ds h]
    rw [mul_assoc,←prod_mul_distrib]
    congr 1
    apply prod_congr rfl
    intro i hi
    field_simp [sub_ne_zero.mpr (Ne.symm (p1 i hi))]
  · rw [ite_eq_right h]
    have empty : S.powerset.filter (fun A => D⊆A ∧ Disjoint A C)=∅ := by
      apply filter_eq_empty_iff.mpr
      intro A _ H
      exact h (H.2.mono_left H.1)
    rw [empty,sum_empty,zero_mul]

end SuperPolyChar2.Part52JointBernoulliMoments
#print axioms SuperPolyChar2.Part52JointBernoulliMoments.joint_containment
