import SuperPolyChar2.Part37jAlmostPrimes
import SuperPolyChar2.Part40fChangeVariable

/-! # Natural counting measure on polynomials with a fixed number of prime factors

Factors are counted with multiplicity. Polynomials in a layer are counted once.
-/

namespace SuperPolyChar2.Part43c

open Polynomial Finset UniqueFactorizationMonoid
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical

attribute [local instance] fintypeMonicDegK
variable {K : Type*} [Field K] [Fintype K]

noncomputable def bigOmega (F : K[X]) : ℕ := (normalizedFactors F).card

noncomputable def layer (K : Type*) [Field K] [Fintype K] (n s : ℕ) : Finset K[X] :=
  ((univ : Finset (MonicDegK K n)).image Subtype.val).filter (fun f => bigOmega f = s)

theorem mem_layer {n s : ℕ} {F : K[X]} :
    F ∈ layer K n s ↔ F.Monic ∧ F.natDegree = n ∧ bigOmega F = s := by
  classical
  simp only [layer,mem_filter,mem_image,mem_univ,true_and,Subtype.exists,MonicDegK]
  aesop

noncomputable def primeRange (K : Type*) [Field K] [Fintype K] (D : Finset ℕ) :
    Finset K[X] := D.biUnion (monicIrredFinsetK K)

theorem mem_primeRange {D : Finset ℕ} {P : K[X]} :
    P ∈ primeRange K D ↔ P.Monic ∧ Irreducible P ∧ P.natDegree ∈ D := by
  classical
  simp only [primeRange,mem_biUnion,mem_monicIrredFinsetK_iff]
  aesop

noncomputable def prefixes (s : ℕ) (S : Finset K[X]) : Finset (Fin s → K[X]) :=
  Fintype.piFinset (fun _ => S)

def prefixDegree {s : ℕ} (p : Fin s → K[X]) := ∑ i, (p i).natDegree

noncomputable def completions (s n : ℕ) (S : Finset K[X]) (last : Finset ℕ) :
    Finset (Σ _ : Fin s → K[X], K[X]) :=
  (prefixes s S).sigma (fun p =>
    if n-prefixDegree p ∈ last then monicIrredFinsetK K (n-prefixDegree p) else ∅)

theorem mem_completions {s n : ℕ} {S : Finset K[X]} {last : Finset ℕ}
    {p : Fin s → K[X]} {Q : K[X]} :
    Sigma.mk p Q ∈ completions s n S last ↔
      (∀ i, p i ∈ S) ∧ Q.Monic ∧ Irreducible Q ∧
        Q.natDegree = n-prefixDegree p ∧ n-prefixDegree p ∈ last := by
  classical
  by_cases h : n-prefixDegree p ∈ last <;>
    simp [completions,prefixes,Fintype.mem_piFinset,mem_monicIrredFinsetK_iff,h]

noncomputable def completedProduct {s : ℕ} (x : Σ _ : Fin s → K[X], K[X]) : K[X] :=
  x.2 * ∏ i, x.1 i

private def completionList {s : ℕ} (x : Σ _ : Fin s → K[X], K[X]) :
    List K[X] := x.2 :: List.ofFn x.1

omit [Fintype K] in
private theorem completionList_injective {s : ℕ} :
    Function.Injective (completionList (K:=K) (s:=s)) := by
  intro ⟨p,P⟩ ⟨q,Q⟩ he
  change P :: List.ofFn p = Q :: List.ofFn q at he
  obtain ⟨rfl,hh⟩ := List.cons.inj he
  obtain rfl := List.ofFn_injective hh
  rfl

private theorem product_factors {s : ℕ} (p : Fin s → K[X])
    (hp : ∀ i, (p i).Monic ∧ Irreducible (p i)) :
    (∏ i, p i).Monic ∧ normalizedFactors (∏ i, p i) = (List.ofFn p : Multiset K[X]) := by
  apply SuperPolyChar2.Part37j.tuple_factors (t:=fun i => (p i).natDegree)
  apply Fintype.mem_piFinset.mpr
  exact fun i => mem_monicIrredFinsetK_iff.mpr ⟨(hp i).1,(hp i).2,rfl⟩

theorem completion_factors {s n : ℕ} {S : Finset K[X]} {last : Finset ℕ}
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    {x : Σ _ : Fin s → K[X], K[X]} (hx : x ∈ completions s n S last) :
    (completedProduct x).Monic ∧
      normalizedFactors (completedProduct x) = (completionList x : Multiset K[X]) := by
  obtain ⟨p,P⟩ := x
  obtain ⟨hp,hm,hi,_⟩ := mem_completions.mp hx
  obtain ⟨hprod,hfac⟩ := product_factors p (fun i => hS _ (hp i))
  refine ⟨hm.mul hprod,?_⟩
  rw [completedProduct,normalizedFactors_mul hm.ne_zero hprod.ne_zero,
    normalizedFactors_irreducible hi, hm.normalize_eq_self,hfac]
  simp [completionList]

theorem completions_fiber_le {s n : ℕ} {S : Finset K[X]} {last : Finset ℕ}
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) (F : K[X]) :
    ((completions s n S last).filter (fun x => completedProduct x = F)).card ≤ (s+1).factorial := by
  classical
  let U := (completions s n S last).filter (fun x => completedProduct x=F)
  change U.card ≤ _
  rcases U.eq_empty_or_nonempty with he | ⟨w,hw⟩
  · simp [he]
  have hw' := mem_filter.mp hw
  have hb : U.card ≤ (completionList w).permutations.toFinset.card := by
    apply card_le_card_of_injOn completionList _ completionList_injective.injOn
    intro x hx
    obtain ⟨hx',hf⟩ := mem_filter.mp hx
    apply List.mem_toFinset.mpr
    apply List.mem_permutations.mpr
    apply Multiset.coe_eq_coe.mp
    rw [← (completion_factors hS hx').2,← (completion_factors hS hw'.1).2,hf,hw'.2]
  exact hb.trans ((List.toFinset_card_le ..).trans_eq (by simp [List.length_permutations,completionList]))

theorem completions_le_layer {s n : ℕ} {S : Finset K[X]} {last : Finset ℕ}
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hfit : ∀ p ∈ prefixes s S, prefixDegree p ≤ n) :
    (completions s n S last).card ≤ (layer K n (s+1)).card*(s+1).factorial := by
  classical
  have hmap : Set.MapsTo (completedProduct (K:=K) (s:=s)) (↑(completions s n S last)) (↑(layer K n (s+1))) := by
    intro ⟨p,P⟩ hx
    obtain ⟨hp,hm,_,hdeg,_⟩ := mem_completions.mp hx
    obtain ⟨hm',hf⟩ := completion_factors hS hx
    apply mem_layer.mpr
    have hpi := product_factors p (fun i => hS _ (hp i))
    have hpd : (∏ i, p i).natDegree = prefixDegree p :=
      Polynomial.natDegree_prod_of_monic _ _ (fun i _ => (hS _ (hp i)).1)
    have hfit' := hfit p (Fintype.mem_piFinset.mpr hp)
    refine ⟨hm',?_,?_⟩
    · change (P*∏ i,p i).natDegree = n
      rw [Polynomial.natDegree_mul hm.ne_zero hpi.1.ne_zero,hpd,hdeg]
      omega
    · simp [bigOmega,hf,completionList]
  rw [card_eq_sum_card_fiberwise hmap]
  exact (sum_le_sum (fun F _ => completions_fiber_le hS F)).trans_eq (by simp)

end SuperPolyChar2.Part43c
