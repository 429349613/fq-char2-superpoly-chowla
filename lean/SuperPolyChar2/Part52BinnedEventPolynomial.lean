import SuperPolyChar2.Part52JointEventPolynomial
import SuperPolyChar2.Part52JointBinBound

/-! # Input gap and output upper weights use the same finite coefficients -/
namespace SuperPolyChar2.Part52BinnedEventPolynomial
open Finset Part52BinExpansion Part52BinMoments Part52ProductEnvelope
open Part52JointEventPolynomial Part52JointBinBound
open scoped Classical

noncomputable def signCoeff {ι : Type*} (c : ℕ) (A : Finset ι) : ℝ :=
  if A.card<c then (-1:ℝ)^A.card else 0

noncomputable def binCoeff {ι : Type*} (J : Finset ℕ) (B : ℕ→Finset ι)
    (d : ℕ→ℕ) (A : Finset ι) : ℝ :=
  ∏ j∈J,signCoeff (d j) (A∩B j)

def depth (k j : ℕ) : ℕ := 2*(k+j)+3
def replaceDepth (k i j : ℕ) : ℕ := if j=i then 2*(k+j)+2 else depth k j

noncomputable def gapCoeff {ι : Type*} (J : Finset ℕ) (B : ℕ→Finset ι)
    (k : ℕ) (A : Finset ι) : ℝ :=
  ∑ j∈J, (binCoeff J B (depth k) A-binCoeff J B (replaceDepth k j) A)

theorem evalCoeff {ι : Type*} (J : Finset ℕ) (B : ℕ→Finset ι)
    (dj : ∀ i∈J,∀ j∈J,i≠j → Disjoint (B i) (B j))
    (d : ℕ→ℕ) (A : Finset ι) :
    evalPoly (J.biUnion B) (binCoeff J B d) A =
      ∏ j∈J, ∑ v∈range (d j),(-1:ℝ)^v*((A∩B j).card.choose v:ℝ) := by
  unfold evalPoly binCoeff
  rw [←expand_bin_events J B dj (fun j => signCoeff (d j)) A]
  apply prod_congr rfl
  intro j _
  rw [inter_comm]
  calc
    _ = ∑ D∈(B j).powerset, if D.card<d j ∧ D⊆A then (-1:ℝ)^D.card else 0 := by
      apply sum_congr rfl
      intro D _
      by_cases h : D⊆A <;> simp [h,signCoeff]
    _ = _ := (alternating_event_expansion (B j) A (d j)).symm

theorem modelCoeff {ι : Type*} (J : Finset ℕ) (B : ℕ→Finset ι)
    (dj : ∀ i∈J,∀ j∈J,i≠j → Disjoint (B i) (B j)) (p : ι→ℝ) (k : ℕ) :
    modelPoly (J.biUnion B) (binCoeff J B (depth k)) p = modelUpper J B p k := by
  unfold modelPoly modelUpper upper binCoeff
  rw [←expand_bin_moments J B dj (fun j => signCoeff (depth k j)) p]
  apply prod_congr rfl
  intro j _
  exact (alternating_expectation (B j) p (depth k j)).symm

theorem evalGap {ι : Type*} (J : Finset ℕ) (B : ℕ→Finset ι)
    (dj : ∀ i∈J,∀ j∈J,i≠j → Disjoint (B i) (B j)) (k : ℕ) (A : Finset ι) :
    evalPoly (J.biUnion B) (gapCoeff J B k) A = rawGap J B k A := by
  unfold evalPoly gapCoeff rawGap
  let L j := binLower (A∩B j).card (k+j)
  let U j := binUpper (A∩B j).card (k+j)
  have H := lower_as_replacements J L U
  have G : gap J L U=∑ j∈J,(upper J U-upper J (fun i => @ite ℝ (i=j) (Classical.propDecidable _) (L i) (U i))) := by
    simpa only [sub_sub_cancel] using congrArg (fun x : ℝ => upper J U-x) H
  change _ = gap J L U
  rw [G]
  have ex (i : ℕ) : (∑ D∈(J.biUnion B).powerset,
      if D⊆A then binCoeff J B (depth k) D-binCoeff J B (replaceDepth k i) D else 0) =
      upper J U-upper J (fun j => @ite ℝ (j=i) (Classical.propDecidable _) (L j) (U j)) := by
    have Ue : evalPoly (J.biUnion B) (binCoeff J B (depth k)) A=upper J U :=
      evalCoeff J B dj (depth k) A
    have Le : evalPoly (J.biUnion B) (binCoeff J B (replaceDepth k i)) A=
        upper J (fun j => @ite ℝ (j=i) (Classical.propDecidable _) (L j) (U j)) := by
      rw [evalCoeff J B dj]
      unfold upper
      apply prod_congr rfl
      intro j _
      by_cases e : j=i <;> simp [e,replaceDepth,depth,L,U,binLower,binUpper]
    rw [←Ue,←Le]
    unfold evalPoly
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro D _
    split_ifs <;> simp
  have distrib (D : Finset ι) :
      (if D⊆A then ∑ j∈J,(binCoeff J B (depth k) D-binCoeff J B (replaceDepth k j) D) else 0) =
      ∑ j∈J,if D⊆A then binCoeff J B (depth k) D-binCoeff J B (replaceDepth k j) D else 0 := by
    by_cases h : D⊆A <;> simp [h]
  simp_rw [distrib]
  rw [sum_comm]
  exact sum_congr rfl (fun j _ => ex j)

theorem binCoeff_cap {ι : Type*} {J : Finset ℕ} {B : ℕ→Finset ι}
    {k : ℕ} {A : Finset ι} (h : binCoeff J B (depth k) A≠0) {j : ℕ} (hj : j∈J) :
    (A∩B j).card≤2*(k+j)+2 := by
  by_contra! H
  apply h
  unfold binCoeff
  apply prod_eq_zero hj
  unfold signCoeff depth
  rw [ite_eq_right (by omega)]

theorem gapCoeff_cap {ι : Type*} {J : Finset ℕ} {B : ℕ→Finset ι}
    {k : ℕ} {A : Finset ι} (h : gapCoeff J B k A≠0) {j : ℕ} (hj : j∈J) :
    (A∩B j).card≤2*(k+j)+2 := by
  by_contra! H
  apply h
  unfold gapCoeff
  apply sum_eq_zero
  intro i _
  have hU : binCoeff J B (depth k) A=0 := by
    by_contra hh
    exact (not_le_of_gt H) (binCoeff_cap hh hj)
  have hL : binCoeff J B (replaceDepth k i) A=0 := by
    unfold binCoeff
    apply prod_eq_zero hj
    unfold signCoeff replaceDepth depth
    by_cases e : j=i
    · rw [ite_eq_left e,ite_eq_right (by omega)]
    · rw [ite_eq_right e,ite_eq_right (by omega)]
  rw [hU,hL,sub_zero]

end SuperPolyChar2.Part52BinnedEventPolynomial
#print axioms SuperPolyChar2.Part52BinnedEventPolynomial.evalGap
