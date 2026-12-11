import SuperPolyChar2.Part52ConcreteJointGap
import SuperPolyChar2.Part52DyadicBrackets
import SuperPolyChar2.Part46gBuchstabLevels

/-! # Replacing the input roughness indicator in a signed row -/
namespace SuperPolyChar2.Part52InputReplacement
open Polynomial Finset Char2Chowla.Part27a1
open Part52ActualJointModel Part52ActualJointGap Part52BinnedEventPolynomial
open Part52JointBinBound Part52ProductEnvelope Part52BinMoments Part52LocalDensity
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK

noncomputable def indicator (S : Finset K[X]) (F : K[X]) : ℝ :=
  if ∀ P∈S, ¬P∣F then 1 else 0

section
attribute [local instance 10000] polyDecEq

omit [Fintype K] [CharP K 2] in
theorem row_bracket (J : Finset ℕ) (B : ℕ→Finset K[X]) (k : ℕ) (F : K[X])
    (db : ∀ j∈J,∀ l∈J,j≠l → Disjoint (B j) (B l)) :
    0≤actualUpper J B k F-indicator (J.biUnion B) F ∧
    actualUpper J B k F-indicator (J.biUnion B) F≤actualGap J B k F := by
  let A := (J.biUnion B).filter (·∣F)
  let I (j : ℕ) : ℝ := if (A∩B j).card=0 then 1 else 0
  let L (j : ℕ) := binLower (A∩B j).card (k+j)
  let U (j : ℕ) := binUpper (A∩B j).card (k+j)
  have H (j : ℕ) := bonferroni_bin (A∩B j).card (k+j)
  have bounds := bracket J L I U (fun j _ => by dsimp [I]; split_ifs <;> norm_num)
    (fun j _ => (H j).2.1) (fun j _ => (H j).1)
  have t : (∏ j∈J,I j)=indicator (J.biUnion B) F := by
    unfold indicator
    split_ifs with R
    · apply prod_eq_one
      intro j _
      have e : A∩B j=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro P hp
        have Ha := mem_filter.mp (mem_inter.mp hp).1
        exact R P Ha.1 Ha.2
      simp [I,e]
    · push Not at R
      obtain ⟨P,hP,hdiv⟩ := R
      obtain ⟨j,hj,hB⟩ := mem_biUnion.mp hP
      have p : 0<(A∩B j).card := card_pos.mpr
        ⟨P,mem_inter.mpr ⟨mem_filter.mpr ⟨hP,hdiv⟩,hB⟩⟩
      exact prod_eq_zero hj (by dsimp only [I]; rw [ite_eq_right p.ne'])
  rw [t] at bounds
  have e : actualUpper J B k F=upper J U := evalCoeff J B db (depth k) A
  rw [e]
  change 0≤upper J U-indicator (J.biUnion B) F ∧
    upper J U-indicator (J.biUnion B) F≤gap J L U
  exact ⟨sub_nonneg.mpr bounds.2,sub_le_comm.mp bounds.1⟩

set_option maxHeartbeats 1100000 in
/-- Replacing the input rough indicator in either signed Type I row is
charged on the joint density scale, also when the multiplier is a mark. -/
theorem replace (n u z k d : ℕ) (U h : K[X]) (zu : z≤u)
    (uc : ∀ P∈densityPrimes h z,IsCoprime U P)
    (size : 4*(k+2)*u+4*(d+2)*z≤n)
    (w : K[X]→ℝ)
    (hw : ∀ F, |w F|≤actualUpper (range (z+1)) (Part52DyadicModel.bin h z) d (U*F+h)) :
    let S := primeBand K 1 u
    let J := range (u+1)
    let B := Part52InputBins.inputBin K u
    |(∑ F : MonicDegK K n,indicator S F.val*w F.val)-
      (∑ F : MonicDegK K n,actualUpper J B k F.val*w F.val)| ≤
    (qK K:ℝ)^n*((densityProduct h z*(1+rate 3 d))*
      (∏ P∈S,(1-localProb (K:=K) P))*rate 4 k) := by
  dsimp only
  let J := range (u+1)
  let B := Part52InputBins.inputBin K u
  have db (j) (_hj : j∈J) (l) (_hl : l∈J) (ne : j≠l) : Disjoint (B j) (B l) :=
    Part52InputBins.bins_disjoint K u ne
  rw [←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (Part52ConcreteJointGap.joint_gap n u z k d U h zu uc size)
  apply sum_le_sum
  intro F _
  have hb := row_bracket J B k F.val db
  rw [show J.biUnion B=primeBand K 1 u from (Part52ConcreteJointGap.same_biUnion J B _ _).trans (Part52InputBins.bins_partition K u)] at hb
  rw [←sub_mul,abs_mul,abs_sub_comm,abs_of_nonneg hb.1]
  exact mul_le_mul hb.2 (hw _) (abs_nonneg _) (hb.1.trans hb.2)

omit [CharP K 2] in
theorem output_eq (h : K[X]) (z d : ℕ) (G : K[X]) :
    actualUpper (range (z+1)) (Part52DyadicModel.bin h z) d G =
      Part52DyadicCoefficients.actual h z (Part52DyadicBrackets.deep d) G := by
  let J := range (z+1)
  let B := Part52DyadicModel.bin h z
  unfold actualUpper
  rw [evalCoeff J B (fun j _ l _ ne => Part52DyadicModel.bins_disjoint h z ne)]
  unfold Part52DyadicCoefficients.actual
  apply prod_congr rfl
  intro j hj
  have e : ((J.biUnion B).filter (·∣G))∩B j = (B j).filter (·∣G) := by
    ext P
    simp only [mem_inter,mem_filter]
    exact ⟨fun H => ⟨H.2,H.1.2⟩,
      fun H => ⟨⟨mem_biUnion.mpr ⟨j,hj,H.1⟩,H.2⟩,H.1⟩⟩
  rw [e]
  rfl



end

omit [CharP K 2] in
theorem input_indicator_eq (u : ℕ) {F : K[X]} (hF : F≠0) :
    indicator (primeBand K 1 u) F = (Part46g.roughIndicator (u+1) F:ℝ) := by
  classical
  have H : (∀ P∈primeBand K 1 u, ¬P∣F) ↔ Part46a.Rough (u+1) F := by
    constructor
    · intro hr P hp
      obtain ⟨hi,hm,hd⟩ := (Polynomial.mem_normalizedFactors_iff hF).mp hp
      by_contra! bad
      have hP : P∈primeBand K 1 u :=
        mem_biUnion.mpr ⟨P.natDegree,mem_Icc.mpr
          ⟨hi.natDegree_pos,by omega⟩,Char2Chowla.Part27b2A.mem_monicIrredFinsetK_iff.mpr ⟨hm,hi,rfl⟩⟩
      exact hr P hP hd
    · intro hr P hp hd
      obtain ⟨j,hj,hP⟩ := mem_biUnion.mp hp
      obtain ⟨hm,hi,e⟩ := Char2Chowla.Part27b2A.mem_monicIrredFinsetK_iff.mp hP
      have h1 := hr P ((Polynomial.mem_normalizedFactors_iff hF).mpr ⟨hi,hm,hd⟩)
      have h2 := (mem_Icc.mp hj).2
      omega
  unfold indicator Part46g.roughIndicator
  by_cases v : Part46a.Rough (u+1) F
  · rw [ite_eq_left (H.mpr v),ite_eq_left v]; norm_num
  · rw [ite_eq_right (mt H.mp v),ite_eq_right v]; norm_num

end SuperPolyChar2.Part52InputReplacement
#print axioms SuperPolyChar2.Part52InputReplacement.replace
