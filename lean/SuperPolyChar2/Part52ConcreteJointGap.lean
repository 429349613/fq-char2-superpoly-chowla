import SuperPolyChar2.Part52ActualJointGap
import SuperPolyChar2.Part52InputBins
import SuperPolyChar2.Part52DyadicModel

/-! # Joint gap for the concrete prime bands -/
namespace SuperPolyChar2.Part52ConcreteJointGap
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part52ActualJointModel Part52ActualJointGap Part52BinnedEventPolynomial
open Part52JointBinBound Part52LocalDensity Part52DyadicModel
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK

omit [CharP K 2] in
private theorem out_eq (P : K[X]) (H : (4:ℕ)≤qK K^P.natDegree) :
    outputProb P=badProbability P := by
  have h : (4:ℝ)≤(qK K:ℝ)^P.natDegree := by exact_mod_cast H
  unfold outputProb localProb badProbability
  rw [inv_pow]
  let x := (qK K:ℝ)^P.natDegree
  change x⁻¹/(1-x⁻¹)=1/(x-1)
  have hx : 4≤x := h
  have hn : x≠0 := by linarith
  have hm : x-1≠0 := by linarith
  have ht : 1-x⁻¹≠0 := by
    have hlt := (inv_lt_one₀ (show 0<x by linarith)).mpr (show 1<x by linarith)
    linarith
  field_simp [hn,hm,ht]

omit [CharP K 2] in
private theorem band_meta {P : K[X]} {a z : ℕ} (hp : P∈primeBand K a z) :
    P.Monic ∧ Irreducible P ∧ a≤P.natDegree ∧ P.natDegree≤z := by
  classical
  obtain ⟨j,hj,hp⟩ := mem_biUnion.mp hp
  obtain ⟨m,i,e⟩ := mem_monicIrredFinsetK_iff.mp hp
  exact ⟨m,i,e ▸ (mem_Icc.mp hj).1,e ▸ (mem_Icc.mp hj).2⟩

omit [CharP K 2] in
private theorem mono_band {v u : ℕ} (vu : v≤u) :
    primeBand K 1 v⊆primeBand K 1 u := by
  intro P hp
  obtain ⟨j,hj,hp⟩ := mem_biUnion.mp hp
  exact mem_biUnion.mpr ⟨j,mem_Icc.mpr ⟨(mem_Icc.mp hj).1,(mem_Icc.mp hj).2.trans vu⟩,hp⟩

theorem same_biUnion {ι α : Type*} (J : Finset ι) (B : ι→Finset α)
    (e₁ e₂ : DecidableEq α) : @Finset.biUnion ι α e₁ J B=@Finset.biUnion ι α e₂ J B := by
  rw [Subsingleton.elim e₁ e₂]

private theorem same_inter {α : Type*} (A B : Finset α)
    (e₁ e₂ : DecidableEq α) :
    @min (Finset α) (@Finset.instMin α e₁) A B=@min (Finset α) (@Finset.instMin α e₂) A B := by
  rw [Subsingleton.elim e₁ e₂]

omit [CharP K 2] in
private theorem output_member {h G : K[X]} {z j : ℕ} (hp : G∈bin h z j) :
    (4:ℕ)≤qK K^G.natDegree := (mem_filter.mp (mem_inter.mp hp).1).2.2

attribute [local instance 10000] polyDecEq

set_option maxHeartbeats 1600000 in
/-- The input truncation cost carries the additional density of the
output condition, on the exact joint arithmetic layer. -/
theorem joint_gap (n u z k d : ℕ) (U h : K[X]) (zu : z≤u)
    (uc : ∀ P∈densityPrimes h z,IsCoprime U P)
    (size : 4*(k+2)*u+4*(d+2)*z≤n) :
    (∑ F : MonicDegK K n,
      actualGap (range (u+1)) (Part52InputBins.inputBin K u) k F.val *
      actualUpper (range (z+1)) (bin h z) d (U*F.val+h)) ≤
    (qK K:ℝ)^n*((densityProduct h z*(1+rate 3 d))*
      (∏ P∈primeBand K 1 u,(1-localProb (K:=K) P))*rate 4 k) := by
  let J := range (u+1)
  let I := range (z+1)
  let B := Part52InputBins.inputBin K u
  let O := bin h z
  have JB : J.biUnion B=primeBand K 1 u := (same_biUnion J B _ _).trans (Part52InputBins.bins_partition K u)
  have IO : I.biUnion O=densityPrimes h z := (same_biUnion I O _ _).trans (bins_partition h z)
  have sup : I.biUnion O⊆J.biUnion B := by
    rw [IO,JB]
    exact (filter_subset _ _).trans (mono_band zu)
  have sp (P) (hp : P∈J.biUnion B) : P.Monic ∧ Irreducible P := by
    rw [JB] at hp
    exact ⟨(band_meta hp).1,(band_meta hp).2.1⟩
  have tc (P) (hp : P∈I.biUnion O) : IsCoprime U P ∧ IsCoprime P h := by
    have irr := (sp P (sup hp)).2
    rw [IO] at hp
    exact ⟨uc P hp,irr.coprime_iff_not_dvd.mpr (mem_filter.mp hp).2.1⟩
  have q4 (P) (hp : P∈I.biUnion O) : (4:ℝ)≤(qK K:ℝ)^P.natDegree := by
    rw [IO] at hp
    exact_mod_cast (mem_filter.mp hp).2.2
  have om (j) (_hj : j∈I) : (∑ P∈O j,outputProb P)≤3 := by
    unfold O
    calc
      _ = ∑ P∈bin h z j,badProbability P := sum_congr rfl fun P hp =>
        out_eq P (output_member hp)
      _ ≤ _ := bin_mass h z j
  have deg (A : Finset K[X]) (hA : A∈(J.biUnion B).powerset)
      (D : Finset K[X]) (hD : D∈(I.biUnion O).powerset)
      (a : gapCoeff J B k A≠0) (dd : binCoeff I O (depth d) D≠0) :
      (∏ i∈A,i).natDegree+(∏ i∈D,i).natDegree≤n := by
    have AA := mem_powerset.mp hA
    have DD := mem_powerset.mp hD
    have ad := Part52InputBins.input_support_degree u k A (JB ▸ AA)
      (fun j hj => by
        have HH := gapCoeff_cap a hj
        rwa [same_inter A (B j) _ (fun a b => AddMonoidAlgebra.instDecidableEq a b)] at HH)
    have ddg := dyadic_support_degree h z d D (IO ▸ DD)
      (fun j hj => by
        have HH := binCoeff_cap dd hj
        rwa [same_inter D (O j) _ (fun a b => AddMonoidAlgebra.instDecidableEq a b)] at HH)
    have na := natDegree_prod A id (fun i hi => (sp i (AA hi)).1.ne_zero)
    have nd := natDegree_prod D id (fun i hi => (sp i (sup (DD hi))).1.ne_zero)
    simp only [id_eq] at na nd
    rw [na,nd]
    omega
  have H := actual_joint_gap n U h J I B O k d (by norm_num : (0:ℝ)≤2)
    (by norm_num : (0:ℝ)≤3)
    (fun j _ l _ ne => Part52InputBins.bins_disjoint K u ne)
    (fun j _ l _ ne => bins_disjoint h z ne) sup sp tc q4
    (fun j _ => Part52InputBins.input_mass u j) om deg
  have out : (∏ P∈I.biUnion O,(1-outputProb P))=densityProduct h z := by
    rw [IO]
    unfold densityProduct
    change (∏ P∈densityPrimes h z,(1-outputProb P)) =
      ∏ P∈densityPrimes h z,(1-badProbability P)
    apply prod_congr rfl
    intro P hp
    rw [out_eq P (mem_filter.mp hp).2.2]
  rw [out,JB,show (2:ℝ)*2=4 by norm_num] at H
  exact H

end SuperPolyChar2.Part52ConcreteJointGap
#print axioms SuperPolyChar2.Part52ConcreteJointGap.joint_gap
