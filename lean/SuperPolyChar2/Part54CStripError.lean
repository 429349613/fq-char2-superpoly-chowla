import SuperPolyChar2.Part54CStripOuterReindex
import SuperPolyChar2.Part54CStripZeroMode
import SuperPolyChar2.Part54CCompletionTariff
import SuperPolyChar2.Part49c3FastSchedule

/-! # The actual binary strip rows in the completion error budget -/
namespace SuperPolyChar2.Part54CStripError

open Polynomial Finset Filter UniqueFactorizationMonoid
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part54CStripOuterReindex Part54CStripBinaryBox Part54CStripBoxes Part54CStripZeroMode
open Part54CStripAux Part54CMajorantRows Part54CStripAggregation Part54CCompletionTariff
open scoped Classical Topology
attribute [local instance] fintypeMonicDegK
noncomputable local instance : DecidableEq F := Classical.decEq F

private theorem sqfree_prime_product {K : Type*} [Field K] {c : K[X]}
    (cm : c.Monic) (cs : Squarefree c) :
    (∏ p ∈ (normalizedFactors c).toFinset,p)=c ∧
      ∀ p∈(normalizedFactors c).toFinset, p.Monic ∧ Irreducible p := by
  have nd := (squarefree_iff_nodup_normalizedFactors cm.ne_zero).mp cs
  refine ⟨?_,?_⟩
  · unfold Finset.prod
    rw [Multiset.toFinset_val,Multiset.map_id',Multiset.dedup_eq_self.mpr nd]
    exact (prod_normalizedFactors_eq cm.ne_zero).trans cm.normalize_eq_self
  · intro p hp
    obtain ⟨pi,pm,_⟩ := (Polynomial.mem_normalizedFactors_iff cm.ne_zero).mp (Multiset.mem_toFinset.mp hp)
    exact ⟨pm,pi⟩

theorem compatible_mixed_error {n A : ℕ} {a b c : F[X]}
    (am : a.Monic) (bm : b.Monic) (cm : c.Monic) (cs : Squarefree c)
    (ac : IsCoprime a shift) (bc : IsCoprime b shift) (cc : IsCoprime c shift)
    (ab : IsCoprime c (a*b)) (ha : a.natDegree+2≤A) (hb : b.natDegree+2≤n-A)
    (long : c.natDegree≤n-A-b.natDegree-2) :
    |rowCount shift n A (a,b,c) - balancedMain n (a,b,c)| ≤
      (2:ℝ)^(n-A-b.natDegree-2-c.natDegree) *
        (2:ℝ)^(normalizedFactors c).toFinset.card := by
  let S := (normalizedFactors c).toFinset
  have C := sqfree_prime_product cm cs
  obtain ⟨t,⟨_,ht⟩,_⟩ := compatible_target cm ab.symm
  have U := (Part46l5.unit_mk_iff c shift).mpr cc.symm
  have ut : IsCoprime t c := by
    have v : IsUnit (AdjoinRoot.mk c (a*b) * AdjoinRoot.mk c t) := ht ▸ U.neg
    exact (Part46l5.unit_mk_iff c t).mp (isUnit_of_mul_isUnit_right v)
  have ar : AdjoinRoot.mk shift a * AdjoinRoot.mk shift (1:F[X])=1 := by
    rw [map_one,mul_one,(coprime_shift_iff_mk a).mp ac.symm]
  have bs : AdjoinRoot.mk shift b * AdjoinRoot.mk shift (1:F[X])=1 := by
    rw [map_one,mul_one,(coprime_shift_iff_mk b).mp bc.symm]
  have row := rowCount_eq_hyperbola am bm (r:=1) (s:=1) (by simp) (by simp) ha hb ar bs ab.symm ht
  have H := Part54CMixedCompletion.hyperbola_mixed_error
    (A:=A-a.natDegree-2) (B:=n-A-b.natDegree-2) (Q:=shift) (R:=shift) (C:=1) (D:=1) (t:=t) S C.2
  dsimp only [S] at H
  rw [C.1] at H
  have M := H long cc.symm cc.symm ut
  rw [←row] at M
  have q : qK F = 2 := rfl
  simp only [q,Nat.cast_ofNat] at M
  have Z := zero_mode_eq_main ha hb ab
  have E : (2:ℝ)^(n-A-b.natDegree-2-c.natDegree) *
      ((2:ℝ)^(A-a.natDegree-2)/(2:ℝ)^c.natDegree*(Part47e.residueUnitCount c:ℝ)) =
      (2:ℝ)^(A-a.natDegree-2)*(2:ℝ)^(n-A-b.natDegree-2)*
        (Part47e.residueUnitCount c:ℝ)/((2:ℝ)^c.natDegree)^2 := by
    have eq : (2:ℝ)^(n-A-b.natDegree-2-c.natDegree)*(2:ℝ)^c.natDegree =
        (2:ℝ)^(n-A-b.natDegree-2) := by rw [←pow_add,Nat.sub_add_cancel long]
    conv_rhs => rw [←eq]
    field_simp
  rwa [E,Z] at M

theorem rowCount_swap {n A : ℕ} (hn : A≤n) (a b c : F[X]) :
    rowCount shift n A (a,b,c) = rowCount shift n (n-A) (b,a,c) := by
  unfold rowCount
  rw [show n-(n-A)=A by omega]
  rw [sum_product,sum_product,sum_comm]
  apply sum_congr rfl
  intro P _
  apply sum_congr rfl
  intro Q _
  simp only [mul_comm P Q]
  ring

theorem balancedMain_swap (n : ℕ) (a b c : F[X]) :
    balancedMain n (a,b,c) = balancedMain n (b,a,c) := by
  simp [balancedMain,modelRow,mul_comm a b]
  split <;> ring

section Reindex
variable {K : Type*} [Field K] [Fintype K]
private theorem sum_by_degree (S : Finset K[X]) (D : ℕ)
    (mono : ∀ x∈S, x.Monic) (deg : ∀ x∈S, x.natDegree≤D) (w : K[X]→ℝ) :
    (∑ x∈S,w x) = ∑ a∈range (D+1), ∑ x : MonicDegK K a, if x.1∈S then w x.1 else 0 := by
  rw [←sum_fiberwise_of_maps_to (g:=natDegree) (t:=range (D+1))
    (fun x hx=>mem_range.mpr (by have := deg x hx; omega))]
  apply sum_congr rfl
  intro a _
  rw [←sum_filter]
  refine sum_bij (fun x hx=>⟨x,mono x (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)
    (fun x hx=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).1⟩)
    (fun _ _ _ _ h=>congrArg Subtype.val h)
    (fun x hx=>⟨x.1,mem_filter.mpr ⟨(mem_filter.mp hx).2,x.2.2⟩,Subtype.ext rfl⟩)
    (fun _ _=>rfl)

private theorem ite_sum_zero {I : Type*} (S : Finset I) (p : Prop) [Decidable p] (f : I→ℝ) :
    (if p then ∑ i∈S, f i else 0) = ∑ i∈S, if p then f i else 0 := by
  split <;> simp_all

/-- Exact zero padding from three actual monic supports into the three
graded full monic degree families. -/
theorem row_sum_eq_graded (S T U : Finset K[X]) (Da Db Dc : ℕ)
    (s : ∀ x∈S, x.Monic ∧ x.natDegree≤Da) (t : ∀ x∈T, x.Monic ∧ x.natDegree≤Db)
    (u : ∀ x∈U, x.Monic ∧ x.natDegree≤Dc) (w : K[X]×K[X]×K[X]→ℝ) :
    (∑ r∈S ×ˢ (T ×ˢ U), w r) =
      gradedSum Da Db Dc (fun _ _ _ x y z =>
        if x.1∈S ∧ y.1∈T ∧ z.1∈U then w (x.1,y.1,z.1) else 0) := by
  simp only [sum_product]
  rw [sum_by_degree S Da (fun x hx=>(s x hx).1) (fun x hx=>(s x hx).2)]
  simp_rw [sum_by_degree T Db (fun x hx=>(t x hx).1) (fun x hx=>(t x hx).2),
    sum_by_degree U Dc (fun x hx=>(u x hx).1) (fun x hx=>(u x hx).2)]
  simp_rw [ite_sum_zero]
  unfold gradedSum
  apply sum_congr rfl
  intro a _
  rw [sum_comm (s:=univ) (t:=range (Db+1))]
  apply sum_congr rfl
  intro b _
  simp_rw [sum_comm (s:=univ) (t:=range (Dc+1))]
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro z _
  split_ifs <;> simp_all
end Reindex

/-- The only analytic row input to the actual error aggregation. -/
def ShortRowEstimate : Prop :=
  ∀ {n A : ℕ} {a b c : F[X]}, a.Monic → b.Monic → c.Monic → Squarefree c →
    IsCoprime a shift → IsCoprime b shift → IsCoprime c shift → IsCoprime c (a*b) →
    a.natDegree+2≤A → b.natDegree+2≤n-A →
    A-a.natDegree-2<c.natDegree → n-A-b.natDegree-2<c.natDegree →
    |rowCount shift n A (a,b,c)-balancedMain n (a,b,c)| ≤
      (4:ℝ)^(normalizedFactors c).toFinset.card * (2:ℝ)^((c.natDegree:ℝ)/2)

noncomputable def mainMass (n : ℕ) : ℝ :=
  expand (auxSupport shift n) (auxSupport shift n) (majorSupport shift n)
    (auxCoeff shift n) (auxCoeff shift n) (majorCoeff shift n) (balancedMain n)

noncomputable def rowAbs (n A : ℕ) (r : F[X]×F[X]×F[X]) : ℝ :=
  |coeff (auxCoeff shift n) (auxCoeff shift n) (majorCoeff shift n) r| *
    |rowCount shift n A r-balancedMain n r|

def shortFlag (n A : ℕ) (r : F[X]×F[X]×F[X]) : Prop :=
  A-r.1.natDegree-2<r.2.2.natDegree ∧ n-A-r.2.1.natDegree-2<r.2.2.natDegree

theorem rowCoeff_le {n : ℕ} (nn : 100≤n) {a b c : F[X]}
    (ha : a∈auxSupport shift n) (hb : b∈auxSupport shift n) :
    |coeff (auxCoeff shift n) (auxCoeff shift n) (majorCoeff shift n) (a,b,c)| ≤ 3 := by
  simp only [coeff, abs_mul]
  calc
    _ ≤ (1*1)*(3:ℝ) := by
      apply mul_le_mul _ (majorant_coeff_bound shift nn c) (abs_nonneg _) (by norm_num)
      exact mul_le_mul (aux_coeff_bound shift ha) (aux_coeff_bound shift hb) (abs_nonneg _) zero_le_one
    _ = _ := by norm_num

private theorem rowEnvelope {n A : ℕ} (short : ShortRowEstimate)
    (nn : 100≤n) (Ad : A≤n/2) (Aq : n<4*A) (hn : shift.natDegree<Part55ChenThreshold.zDegree n)
    {a b c : F[X]} (aS : a∈auxSupport shift n) (bS : b∈auxSupport shift n)
    (cS : c∈majorSupport shift n) :
    (if shortFlag n A (a,b,c) then rowAbs n A (a,b,c) else 0) ≤
      3*(4:ℝ)^(normalizedFactors c).toFinset.card*(2:ℝ)^((c.natDegree:ℝ)/2) ∧
    (if shortFlag n A (a,b,c) then 0 else rowAbs n A (a,b,c)) ≤
      (if b.natDegree+c.natDegree≤n-A+auxLevel n then
        3*(4:ℝ)^(normalizedFactors c).toFinset.card*(2:ℝ)^(n-A+auxLevel n-b.natDegree-c.natDegree)
      else 0) := by
  have A0 := aux_support_bound shift nn aS
  have B0 := aux_support_bound shift nn bS
  have C0 := majorant_support_bound shift nn shift_monic.ne_zero hn c cS
  have cc : IsCoprime c shift := by
    have N : IsCoprime shift c := by simpa only [CharTwo.neg_eq] using C0.2.2.1
    exact N.symm
  have aD : a.natDegree≤n/20 := A0.2.2.2.le
  have bD : b.natDegree≤n/20 := B0.2.2.2.le
  have aa : a.natDegree+2≤A := by omega
  have bb : b.natDegree+2≤n-A := by omega
  have L := rowCoeff_le nn (c:=c) aS bS
  have epos : 0≤3*(4:ℝ)^(normalizedFactors c).toFinset.card*(2:ℝ)^((c.natDegree:ℝ)/2) := by positivity
  have mpos : 0≤(if b.natDegree+c.natDegree≤n-A+auxLevel n then
        3*(4:ℝ)^(normalizedFactors c).toFinset.card*(2:ℝ)^(n-A+auxLevel n-b.natDegree-c.natDegree)
      else 0) := by split <;> positivity
  by_cases co : IsCoprime c (a*b)
  · by_cases flag : shortFlag n A (a,b,c)
    · have er := short A0.1 B0.1 C0.1 C0.2.1 A0.2.2.1 B0.2.2.1 cc co aa bb flag.1 flag.2
      rw [ite_eq_left flag,ite_eq_left flag]
      exact ⟨(mul_le_mul L er (abs_nonneg _) (by norm_num)).trans_eq (by ring),mpos⟩
    · rw [ite_eq_right flag,ite_eq_right flag]
      refine ⟨epos,?_⟩
      have complete : c.natDegree≤A-a.natDegree-2 ∨ c.natDegree≤n-A-b.natDegree-2 := by
        unfold shortFlag at flag
        dsimp only at flag
        omega
      have low : c.natDegree≤n-A := by rcases complete with h|h <;> omega
      have bc : b.natDegree+c.natDegree≤n-A+auxLevel n := by have := B0.2.2.2; omega
      rw [ite_eq_left bc]
      have grow : (2:ℝ)^(normalizedFactors c).toFinset.card ≤
          (4:ℝ)^(normalizedFactors c).toFinset.card :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) _
      have B : |rowCount shift n A (a,b,c)-balancedMain n (a,b,c)| ≤
          (2:ℝ)^(n-A-c.natDegree)*(2:ℝ)^(normalizedFactors c).toFinset.card := by
        rcases complete with h|h
        · have hs : c.natDegree≤n-(n-A)-a.natDegree-2 := by omega
          have E := compatible_mixed_error B0.1 A0.1 C0.1 C0.2.1 B0.2.2.1 A0.2.2.1 cc
            (by simpa only [mul_comm a b] using co) bb (by omega) hs
          rw [←rowCount_swap (by omega : A≤n),←balancedMain_swap n a b c] at E
          exact E.trans (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (by omega)) (by positivity))
        · have E := compatible_mixed_error A0.1 B0.1 C0.1 C0.2.1 A0.2.2.1 B0.2.2.1 cc co aa bb h
          exact E.trans (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (by omega)) (by positivity))
      calc
        _ ≤ 3*((2:ℝ)^(n-A-c.natDegree)*(2:ℝ)^(normalizedFactors c).toFinset.card) :=
          mul_le_mul L B (abs_nonneg _) (by norm_num)
        _ ≤ _ := by
          rw [mul_assoc]
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          rw [mul_comm ((4:ℝ)^_) ((2:ℝ)^_)]
          exact mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2)
            (by have := B0.2.2.2; omega)) grow (by positivity) (by positivity)
  · have Z : balancedMain n (a,b,c)=0 := by simp [balancedMain,modelRow,co]
    have R := incompatible_row_zero shift n A a b c cc co
    have E : rowAbs n A (a,b,c)=0 := by simp [rowAbs,Z,R]
    simp only [E,ite_self]
    exact ⟨epos,mpos⟩

open Part49c

/-- Exact main/error separation on both actual transition windows. This
endpoint consumes only the both-short row estimate; mixed and impossible
rows are handled internally. -/
theorem eventual_box_error (short : ShortRowEstimate) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ n : ℕ in atTop, ∀ A : ℕ,
      A∈Icc (topMark (qK F) shift.natDegree n+1) (n/2) ∨
        A∈Icc (Part47f.roughCut n) (n/3) →
      |boxMass shift n A-mainMass n| ≤ C*(2:ℝ)^((95/100:ℝ)*n) := by
  let C : ℝ := 16*3*(2:ℝ)^(2*((Part36b1b.monicDegLeFinsetK F 200).card:ℝ))
  refine ⟨C,by positivity,?_⟩
  obtain ⟨_,_,G⟩ := fast_geometry (q:=qK F) (by decide) shift.natDegree
  filter_upwards [eventual_budget_95 (K:=F) (L:=3) (by norm_num),G,
    Part47f.cutoff_geometry (C:=0) le_rfl,eventually_ge_atTop (100:ℕ)] with n tariff geo zgeo nn
  intro A window
  have A0 : A≤n/2 ∧ n<4*A := by
    have Z : n<4*Part47f.roughCut n := zgeo.2.2.2.2.1
    have y := geo.2.2.1
    rcases window with h|h <;> obtain ⟨lo,hi⟩ := mem_Icc.mp h <;> omega
  have nh : shift.natDegree<n := by rw [shift_natDegree]; omega
  have nz : shift.natDegree<Part55ChenThreshold.zDegree n := by
    rw [shift_natDegree]
    unfold Part55ChenThreshold.zDegree
    omega
  let Da := auxLevel n
  let Dc := Part55ChenThreshold.ordinaryLevelDegree n
  let B := n-A+Da
  let S := auxSupport shift n
  let T := majorSupport shift n
  let wE (r : F[X]×F[X]×F[X]) := if shortFlag n A r then rowAbs n A r else 0
  let wM (r : F[X]×F[X]×F[X]) := if shortFlag n A r then 0 else rowAbs n A r
  let E (a b c : ℕ) (x : MonicDegK F a) (y : MonicDegK F b) (z : MonicDegK F c) : ℝ :=
    if x.1∈S ∧ y.1∈S ∧ z.1∈T then wE (x.1,y.1,z.1) else 0
  let M (a b c : ℕ) (x : MonicDegK F a) (y : MonicDegK F b) (z : MonicDegK F c) : ℝ :=
    if x.1∈S ∧ y.1∈S ∧ z.1∈T then wM (x.1,y.1,z.1) else 0
  have fitA : 20*Da≤n := by unfold Da auxLevel; omega
  have fitC : 10000*Dc≤5207*n := by unfold Dc Part55ChenThreshold.ordinaryLevelDegree; omega
  have fitB : 5*B≤4*n := by unfold B; omega
  have q : (qK F:ℝ)=2 := by rfl
  have massS : ∀ x∈S, x.Monic ∧ x.natDegree≤Da := by
    intro x hx
    have h := aux_support_bound shift nn hx
    exact ⟨h.1,h.2.2.2.le⟩
  have massT : ∀ x∈T, x.Monic ∧ x.natDegree≤Dc := by
    intro x hx
    have h := majorant_support_bound shift nn shift_monic.ne_zero nz x hx
    exact ⟨h.1,h.2.2.2⟩
  have EE : (∑ r∈S ×ˢ (S ×ˢ T), wE r)=gradedSum Da Da Dc E :=
    row_sum_eq_graded S S T Da Da Dc massS massS massT wE
  have MM : (∑ r∈S ×ˢ (S ×ˢ T), wM r)=gradedSum Da Da Dc M :=
    row_sum_eq_graded S S T Da Da Dc massS massS massT wM
  have bounds := tariff Da Da Dc B fitA fitA fitC fitB E M
  rw [q] at bounds
  have estE : ∀ a≤Da, ∀ b≤Da, ∀ c≤Dc, ∀ x y (z : MonicDegK F c), E a b c x y z ≤
      if Squarefree z.1 then 3*(4:ℝ)^(normalizedFactors z.1).toFinset.card*(2:ℝ)^((c:ℝ)/2) else 0 := by
    intro a _ b _ c _ x y z
    by_cases hz : x.1∈S ∧ y.1∈S ∧ z.1∈T
    · have sf := (majorant_support_bound shift nn shift_monic.ne_zero nz z.1 hz.2.2).2.1
      simpa only [E,ite_eq_left hz,ite_eq_left sf,wE,z.2.2] using
        (rowEnvelope short nn A0.1 A0.2 nz hz.1 hz.2.1 hz.2.2).1
    · unfold E
      rw [ite_eq_right hz]
      split <;> positivity
  have estM : ∀ a≤Da, ∀ b≤Da, ∀ c≤Dc, ∀ x y (z : MonicDegK F c), M a b c x y z ≤
      if Squarefree z.1 ∧ b+c≤B then
        3*(4:ℝ)^(normalizedFactors z.1).toFinset.card*(2:ℝ)^(B-b-c) else 0 := by
    intro a _ b _ c _ x y z
    by_cases hz : x.1∈S ∧ y.1∈S ∧ z.1∈T
    · have sf := (majorant_support_bound shift nn shift_monic.ne_zero nz z.1 hz.2.2).2.1
      simpa only [M,ite_eq_left hz,wM,sf,true_and,y.2.2,z.2.2,B,Da] using
        (rowEnvelope short nn A0.1 A0.2 nz hz.1 hz.2.1 hz.2.2).2
    · unfold M
      rw [ite_eq_right hz]
      split <;> positivity
  have HE := bounds estE estM
  rw [actual_box_expanded nn nh (by omega : A≤n)]
  unfold mainMass
  have E0 := error_le S S T (auxCoeff shift n) (auxCoeff shift n) (majorCoeff shift n)
    (rowCount shift n A) (balancedMain n) (fun r=>|rowCount shift n A r-balancedMain n r|)
    (fun _ _=>le_rfl)
  refine E0.trans ?_
  change ∑ r∈S ×ˢ (S ×ˢ T), rowAbs n A r ≤ _
  have sumEq : (∑ r∈S ×ˢ (S ×ˢ T), rowAbs n A r) =
      ∑ r∈S ×ˢ (S ×ˢ T), (wE r+wM r) := by
    apply sum_congr rfl
    intro r _
    by_cases hr : shortFlag n A r <;> simp [wE,wM,hr]
  rw [sumEq,sum_add_distrib,EE,MM]
  exact HE

end SuperPolyChar2.Part54CStripError

#print axioms SuperPolyChar2.Part54CStripError.compatible_mixed_error
#print axioms SuperPolyChar2.Part54CStripError.eventual_box_error

namespace SuperPolyChar2.Part54CStripError

open Polynomial Finset Filter UniqueFactorizationMonoid
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part54CStripOuterReindex Part54CStripBinaryBox Part54CStripBoxes Part54CStripZeroMode
open Part54CStripAux Part54CMajorantRows Part54CStripAggregation Part54CCompletionTariff
open scoped Classical Topology
attribute [local instance] fintypeMonicDegK
noncomputable local instance : DecidableEq F := Classical.decEq F

/-- The same completion estimate is uniform throughout the open-quarter
to closed-half range. No transition window is assumed; the tariff uses
only the two stated degree inequalities. -/
theorem eventual_box_error_uniform (short : ShortRowEstimate) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ n : ℕ in atTop, ∀ A : ℕ, A≤n/2 ∧ n<4*A →
      |boxMass shift n A-mainMass n| ≤ C*(2:ℝ)^((95/100:ℝ)*n) := by
  let C : ℝ := 16*3*(2:ℝ)^(2*((Part36b1b.monicDegLeFinsetK F 200).card:ℝ))
  refine ⟨C,by positivity,?_⟩
  filter_upwards [eventual_budget_95 (K:=F) (L:=3) (by norm_num),
    eventually_ge_atTop (100:ℕ)] with n tariff nn
  intro A A0
  have nh : shift.natDegree<n := by rw [shift_natDegree]; omega
  have nz : shift.natDegree<Part55ChenThreshold.zDegree n := by
    rw [shift_natDegree]
    unfold Part55ChenThreshold.zDegree
    omega
  let Da := auxLevel n
  let Dc := Part55ChenThreshold.ordinaryLevelDegree n
  let B := n-A+Da
  let S := auxSupport shift n
  let T := majorSupport shift n
  let wE (r : F[X]×F[X]×F[X]) := if shortFlag n A r then rowAbs n A r else 0
  let wM (r : F[X]×F[X]×F[X]) := if shortFlag n A r then 0 else rowAbs n A r
  let E (a b c : ℕ) (x : MonicDegK F a) (y : MonicDegK F b) (z : MonicDegK F c) : ℝ :=
    if x.1∈S ∧ y.1∈S ∧ z.1∈T then wE (x.1,y.1,z.1) else 0
  let M (a b c : ℕ) (x : MonicDegK F a) (y : MonicDegK F b) (z : MonicDegK F c) : ℝ :=
    if x.1∈S ∧ y.1∈S ∧ z.1∈T then wM (x.1,y.1,z.1) else 0
  have fitA : 20*Da≤n := by unfold Da auxLevel; omega
  have fitC : 10000*Dc≤5207*n := by unfold Dc Part55ChenThreshold.ordinaryLevelDegree; omega
  have fitB : 5*B≤4*n := by unfold B; omega
  have q : (qK F:ℝ)=2 := by rfl
  have massS : ∀ x∈S, x.Monic ∧ x.natDegree≤Da := by
    intro x hx
    have h := aux_support_bound shift nn hx
    exact ⟨h.1,h.2.2.2.le⟩
  have massT : ∀ x∈T, x.Monic ∧ x.natDegree≤Dc := by
    intro x hx
    have h := majorant_support_bound shift nn shift_monic.ne_zero nz x hx
    exact ⟨h.1,h.2.2.2⟩
  have EE : (∑ r∈S ×ˢ (S ×ˢ T), wE r)=gradedSum Da Da Dc E :=
    row_sum_eq_graded S S T Da Da Dc massS massS massT wE
  have MM : (∑ r∈S ×ˢ (S ×ˢ T), wM r)=gradedSum Da Da Dc M :=
    row_sum_eq_graded S S T Da Da Dc massS massS massT wM
  have bounds := tariff Da Da Dc B fitA fitA fitC fitB E M
  rw [q] at bounds
  have estE : ∀ a≤Da, ∀ b≤Da, ∀ c≤Dc, ∀ x y (z : MonicDegK F c), E a b c x y z ≤
      if Squarefree z.1 then 3*(4:ℝ)^(normalizedFactors z.1).toFinset.card*(2:ℝ)^((c:ℝ)/2) else 0 := by
    intro a _ b _ c _ x y z
    by_cases hz : x.1∈S ∧ y.1∈S ∧ z.1∈T
    · have sf := (majorant_support_bound shift nn shift_monic.ne_zero nz z.1 hz.2.2).2.1
      simpa only [E,ite_eq_left hz,ite_eq_left sf,wE,z.2.2] using
        (rowEnvelope short nn A0.1 A0.2 nz hz.1 hz.2.1 hz.2.2).1
    · unfold E
      rw [ite_eq_right hz]
      split <;> positivity
  have estM : ∀ a≤Da, ∀ b≤Da, ∀ c≤Dc, ∀ x y (z : MonicDegK F c), M a b c x y z ≤
      if Squarefree z.1 ∧ b+c≤B then
        3*(4:ℝ)^(normalizedFactors z.1).toFinset.card*(2:ℝ)^(B-b-c) else 0 := by
    intro a _ b _ c _ x y z
    by_cases hz : x.1∈S ∧ y.1∈S ∧ z.1∈T
    · have sf := (majorant_support_bound shift nn shift_monic.ne_zero nz z.1 hz.2.2).2.1
      simpa only [M,ite_eq_left hz,wM,sf,true_and,y.2.2,z.2.2,B,Da] using
        (rowEnvelope short nn A0.1 A0.2 nz hz.1 hz.2.1 hz.2.2).2
    · unfold M
      rw [ite_eq_right hz]
      split <;> positivity
  have HE := bounds estE estM
  rw [actual_box_expanded nn nh (by omega : A≤n)]
  unfold mainMass
  have E0 := error_le S S T (auxCoeff shift n) (auxCoeff shift n) (majorCoeff shift n)
    (rowCount shift n A) (balancedMain n) (fun r=>|rowCount shift n A r-balancedMain n r|)
    (fun _ _=>le_rfl)
  refine E0.trans ?_
  change ∑ r∈S ×ˢ (S ×ˢ T), rowAbs n A r ≤ _
  have sumEq : (∑ r∈S ×ˢ (S ×ˢ T), rowAbs n A r) =
      ∑ r∈S ×ˢ (S ×ˢ T), (wE r+wM r) := by
    apply sum_congr rfl
    intro r _
    by_cases hr : shortFlag n A r <;> simp [wE,wM,hr]
  rw [sumEq,sum_add_distrib,EE,MM]
  exact HE

end SuperPolyChar2.Part54CStripError

#print axioms SuperPolyChar2.Part54CStripError.eventual_box_error_uniform
