import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Powerset
import Mathlib.Basic.Real.Basic

/-! # Exact expansion of finite products of disjoint sieve bins -/
namespace SuperPolyChar2.Part52BinExpansion

open Finset
open scoped Classical

/-- The powerset of the disjoint union is exactly the product of the
two powersets, with inverse given by the two bin intersections. -/
theorem sum_powerset_disjoint {ι : Type*} [DecidableEq ι] (S T : Finset ι) (disj : Disjoint S T)
    (f : Finset ι→ℝ) :
    (∑ W∈(S∪T).powerset, f W) =
      ∑ U∈S.powerset, ∑ V∈T.powerset, f (U∪V) := by
  classical
  rw [←sum_product']
  refine sum_bij' (fun W _ => (W∩S,W∩T)) (fun uv _ => uv.1∪uv.2) ?_ ?_ ?_ ?_ ?_
  · intro W _
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,mem_powerset.mpr inter_subset_right⟩
  · intro uv hv
    obtain ⟨hu,hv⟩ := mem_product.mp hv
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp hu) (mem_powerset.mp hv))
  · intro W hW
    have sub := mem_powerset.mp hW
    ext i
    simp only [mem_union,mem_inter]
    exact ⟨fun H => H.elim And.left And.left,fun hi => by
      rcases mem_union.mp (sub hi) with h|h
      · exact Or.inl ⟨hi,h⟩
      · exact Or.inr ⟨hi,h⟩⟩
  · rintro ⟨U,V⟩ hp
    obtain ⟨hu,hv⟩ := mem_product.mp hp
    have us := mem_powerset.mp hu
    have vs := mem_powerset.mp hv
    apply Prod.ext
    · ext i
      simp only [mem_union,mem_inter]
      constructor
      · rintro ⟨hui|hvi,hsi⟩
        · exact hui
        · exact (disjoint_left.mp disj hsi (vs hvi)).elim
      · intro hui
        exact ⟨Or.inl hui,us hui⟩
    · ext i
      simp only [mem_union,mem_inter]
      constructor
      · rintro ⟨hui|hvi,hti⟩
        · exact (disjoint_left.mp disj (us hui) hti).elim
        · exact hvi
      · intro hvi
        exact ⟨Or.inr hvi,vs hvi⟩
  · intro W hW
    have sub := mem_powerset.mp hW
    congr 1
    ext i
    simp only [mem_union,mem_inter]
    exact ⟨fun hi => by
      rcases mem_union.mp (sub hi) with h|h
      · exact Or.inl ⟨hi,h⟩
      · exact Or.inr ⟨hi,h⟩,
      fun H => H.elim And.left And.left⟩

/-- Each subset of the prime union splits uniquely by bins. This is the
coefficient expansion for any choice of single-bin weight. -/
theorem expand_bins {ι κ : Type*} [DecidableEq ι] (J : Finset κ) (S : κ→Finset ι)
    (disj : ∀ i∈J, ∀ j∈J, i≠j → Disjoint (S i) (S j))
    (f : κ→Finset ι→ℝ) :
    (∏ j∈J, ∑ U∈(S j).powerset,f j U) =
      ∑ A∈(J.biUnion S).powerset, ∏ j∈J,f j (A∩S j) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | @insert j J hj ih =>
    have subdisj (i) (hi : i∈J) :
        Disjoint (S j) (S i) :=
      disj j (mem_insert_self _ _) i (mem_insert_of_mem hi) (fun e => hj (e ▸ hi))
    have unionDisj : Disjoint (S j) (J.biUnion S) := by
      apply disjoint_left.mpr
      intro P hP hh
      obtain ⟨i,hi,hS⟩ := mem_biUnion.mp hh
      exact disjoint_left.mp (subdisj i hi) hP hS
    rw [prod_insert hj, ih (fun i hi l hl hne =>
      disj i (mem_insert_of_mem hi) l (mem_insert_of_mem hl) hne),biUnion_insert,
      sum_powerset_disjoint _ _ unionDisj, sum_mul]
    apply sum_congr rfl
    intro U hU
    have us := mem_powerset.mp hU
    rw [mul_sum]
    apply sum_congr rfl
    intro V hV
    have vs := mem_powerset.mp hV
    have eqj : (U∪V)∩S j=U := by
      ext P
      simp only [mem_union,mem_inter]
      constructor
      · rintro ⟨hu|hv,hj'⟩
        · exact hu
        · exact (disjoint_left.mp unionDisj hj' (vs hv)).elim
      · intro hu
        exact ⟨Or.inl hu,us hu⟩
    have eqi (i) (hi : i∈J) : (U∪V)∩S i=V∩S i := by
      ext P
      simp only [mem_union,mem_inter]
      constructor
      · rintro ⟨hu|hv,hii⟩
        · exact (disjoint_left.mp (subdisj i hi) (us hu) hii).elim
        · exact ⟨hv,hii⟩
      · rintro ⟨hv,hii⟩
        exact ⟨Or.inr hv,hii⟩
    rw [prod_insert hj,eqj,prod_congr rfl (fun i hi => congrArg (f i) (eqi i hi))]

/-- Single-bin expansion for an arbitrary event set. -/
theorem alternating_event_expansion {ι : Type*} [DecidableEq ι] (s active : Finset ι) (k : ℕ) :
    (∑ j∈range k,(-1:ℝ)^j*((s∩active).card.choose j:ℝ)) =
      ∑ A∈s.powerset, if A.card<k ∧ A⊆active then (-1:ℝ)^A.card else 0 := by
  classical
  let F := s.powerset.filter (fun A => A.card<k ∧ A⊆active)
  have map (A : Finset ι) (hA : A∈F) : A.card ∈ range k :=
    mem_range.mpr (mem_filter.mp hA).2.1
  rw [←sum_filter]
  change _ = ∑ A∈F,(-1:ℝ)^A.card
  rw [←sum_fiberwise_of_maps_to (t:=range k) map]
  apply sum_congr rfl
  intro j hj
  have E : F.filter (fun A => A.card=j)=(s∩active).powersetCard j := by
    ext A
    simp only [F,mem_filter,mem_powerset,mem_powersetCard]
    constructor
    · rintro ⟨⟨hs,_,ha⟩,hd⟩
      exact ⟨subset_inter hs ha,hd⟩
    · rintro ⟨hsa,hd⟩
      exact ⟨⟨hsa.trans inter_subset_left,hd ▸ mem_range.mp hj,hsa.trans inter_subset_right⟩,hd⟩
  rw [E]
  calc
    _ = ∑ _A∈(s∩active).powersetCard j,(-1:ℝ)^j := by
      rw [sum_const,nsmul_eq_mul,card_powersetCard,mul_comm]
    _ = _ := by
      apply sum_congr rfl
      intro A hA
      rw [(mem_powersetCard.mp hA).2]

/-- The event-weighted product expansion can test the union subset
just once; this is the exact CRT-compatible divisibility indicator. -/
theorem expand_bin_events {ι κ : Type*} [DecidableEq ι] (J : Finset κ) (S : κ→Finset ι)
    (disj : ∀ i∈J, ∀ j∈J, i≠j → Disjoint (S i) (S j))
    (f : κ→Finset ι→ℝ) (active : Finset ι) :
    (∏ j∈J, ∑ U∈(S j).powerset, if U⊆active then f j U else 0) =
      ∑ A∈(J.biUnion S).powerset,
        if A⊆active then (∏ j∈J,f j (A∩S j)) else 0 := by
  classical
  rw [expand_bins J S disj]
  apply sum_congr rfl
  intro A hA
  by_cases ha : A⊆active
  · rw [ite_eq_left ha]
    apply prod_congr rfl
    intro j hj
    rw [ite_eq_left (inter_subset_left.trans ha)]
  · rw [ite_eq_right ha]
    obtain ⟨x,hx,hna⟩ := Set.not_subset.mp ha
    have hx' : x∈J.biUnion S := (mem_powerset.mp hA) hx
    obtain ⟨i,hi,hxi⟩ := mem_biUnion.mp hx'
    apply prod_eq_zero hi
    rw [ite_eq_right]
    intro hh
    exact hna (hh (mem_inter.mpr ⟨hx,hxi⟩))

/-- Independent moment products also reindex by the union, with each
prime appearing exactly once. -/
theorem expand_bin_moments {ι κ : Type*} [DecidableEq ι] (J : Finset κ) (S : κ→Finset ι)
    (disj : ∀ i∈J, ∀ j∈J, i≠j → Disjoint (S i) (S j))
    (f : κ→Finset ι→ℝ) (p : ι→ℝ) :
    (∏ j∈J, ∑ U∈(S j).powerset, f j U*(∏ i∈U,p i)) =
      ∑ A∈(J.biUnion S).powerset,
        (∏ j∈J,f j (A∩S j))*(∏ i∈A,p i) := by
  classical
  rw [expand_bins J S disj]
  apply sum_congr rfl
  intro A ha
  rw [prod_mul_distrib]
  congr 1
  have cover : J.biUnion (fun j => A∩S j)=A := by
    ext i
    constructor
    · intro hi
      obtain ⟨j,_,hh⟩ := mem_biUnion.mp hi
      exact (mem_inter.mp hh).1
    · intro hi
      obtain ⟨j,hj,hs⟩ := mem_biUnion.mp ((mem_powerset.mp ha) hi)
      exact mem_biUnion.mpr ⟨j,hj,mem_inter.mpr ⟨hi,hs⟩⟩
  rw [←prod_biUnion (fun i hi j hj hne =>
    (disj i hi j hj hne).mono inter_subset_right inter_subset_right),cover]

end SuperPolyChar2.Part52BinExpansion

#print axioms SuperPolyChar2.Part52BinExpansion.sum_powerset_disjoint
#print axioms SuperPolyChar2.Part52BinExpansion.expand_bins
#print axioms SuperPolyChar2.Part52BinExpansion.alternating_event_expansion
#print axioms SuperPolyChar2.Part52BinExpansion.expand_bin_events
#print axioms SuperPolyChar2.Part52BinExpansion.expand_bin_moments
