import SuperPolyChar2.Part63S86CaseOnePrincipal
namespace SuperPolyChar2.Part63.S86.CaseOne
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open SuperPolyChar2.Part63.S86CaseTwo
open SuperPolyChar2.Part52BinMoments SuperPolyChar2.Part52JointBinBound
open SuperPolyChar2.Part52BinnedEventPolynomial SuperPolyChar2.Part52JointEventPolynomial
open SuperPolyChar2.Part52InputBins SuperPolyChar2.Part52LocalDensity
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]


open SuperPolyChar2.Part63.EulerRelative
open SuperPolyChar2.Part52ActualJointModel
variable [CharP K 2]

theorem nu_upper {P : K[X]} (hi : Irreducible P) : 0 ≤ ν P ∧ ν P ≤ 2/size P := by
  have hh := size_two hi
  have h1 : 0 < size P - 1 := by linarith
  have hp : 0 < size P := by linarith
  rw [ν, ← one_div]
  exact ⟨by positivity, (div_le_div_iff₀ h1 hp).mpr (by linarith)⟩

theorem prob_bounds (D : K[X]) {u : K[X] → ℝ} (hu : ∀ P, 0 ≤ u P) (P : K[X]) :
    0 ≤ lowProb D u P ∧ lowProb D u P ≤ 2*localProb P ∧ lowProb D u P ≤ 1/2 := by
  by_cases hd : 2 ≤ P.natDegree
  · have h4 := size_four hd
    have hq : 0 < size P := by linarith
    have hq1 : 0 < size P - 1 := by linarith
    have hl : 0 ≤ ν P := by unfold ν; positivity
    have he : lowProb D u P ≤ ν P := mul_le_of_le_one_left hl
      (sub_le_self _ (retained_range D hu P).1)
    refine ⟨mul_nonneg (sub_nonneg.mpr (retained_range D hu P).2) hl, he.trans ?_, he.trans ?_⟩
    · rw [localProb, inv_pow, ← div_eq_mul_inv,ν,←one_div]
      exact (div_le_div_iff₀ hq1 hq).mpr (by linarith)
    · rw [ν, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  · have e : lowProb D u P = 0 := by simp [lowProb, retained, hd]
    rw [e]
    unfold localProb
    exact ⟨le_rfl,by positivity,by norm_num⟩

theorem binModel_upper (D : K[X]) (z : ℕ) {u : K[X] → ℝ} (hu : ∀ P,0 ≤ u P) :
    binModel D z u ≤ (∏ P∈primeBand K 2 z, (1-lowProb D u P)) * (1+rate 4 1) := by
  let p := lowProb D u
  let J := range (z+1)
  let B := inputBin K z
  have dj (i : ℕ) (_ : i∈J) (j : ℕ) (_ : j∈J) (hne : i≠j) :
      Disjoint (B i) (B j) := bins_disjoint K z hne
  have mass (j : ℕ) (_ : j∈J) : (∑ P ∈ B j, p P) ≤ 4 := by
    calc
      _ ≤ ∑ P ∈ B j,2*localProb P := sum_le_sum fun P _ => (prob_bounds D hu P).2.1
      _ ≤ _ := by
        rw [←mul_sum]
        exact (mul_le_mul_of_nonneg_left (input_mass (K:=K) z j) (by norm_num : (0:ℝ) ≤ 2)).trans
          (by norm_num)
  have mc : binModel D z u = modelUpper J B p 1 := by
    let C := letI : DecidableEq K[X] := Classical.decEq _; J.biUnion B
    have ce : C = primeBand K 1 z := by
      rw [←bins_partition]
      ext P
      simp only [C,J,B,mem_biUnion]
    have H := modelCoeff J B dj p 1
    change modelPoly C _ p = _ at H
    rw [ce] at H
    exact H
  rw [mc]
  apply (upper_le J B p 1 (by norm_num : (0:ℝ)≤4)
    (fun P => (prob_bounds D hu P).1) (fun _ _ P _ => (prob_bounds D hu P).2.2) mass).trans_eq
  have e : J.biUnion B = primeBand K 1 z := bins_partition K z
  rw [←prod_biUnion dj,e,←band_two,prod_filter]
  congr 1
  apply prod_congr rfl
  intro P _
  by_cases hd : 2 ≤ P.natDegree
  · rw [ite_eq_left hd]
  · simp [p,lowProb,retained,hd]

def tagCost : ℝ := 2 * 2^202

theorem high_upper (D : K[X]) {n z : ℕ} (hz : z ≤ n) :
    (∑ T ∈ highSets D n z, tagWeight T * ∏ P ∈ T, ν P) ≤
      (2:ℝ)^(qK K+99) * (Real.exp tagCost * (((n:ℝ)+1)/((z:ℝ)+1))^tagCost) := by
  let V (T : Finset K[X]) := tagCost^T.card * ∏ P∈T, 1/size P
  have tc : 0 ≤ tagCost := by unfold tagCost; positivity
  have sub : highSets D n z ⊆ (primeBand K (z+1) n).powerset :=
    fun _ ht => (mem_filter.mp (mem_filter.mp ht).1).1
  apply le_trans _ (mul_le_mul_of_nonneg_left (packed_tag_euler (K:=K) hz tc) (by positivity))
  have h : (∑ T ∈ highSets D n z,V T) ≤ ∑ T ∈ (primeBand K (z+1) n).powerset,V T :=
    sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by unfold V size; positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro T ht
  have hu (P) (hp : P ∈ T) := nu_upper (tagMembers (mem_filter.mp ht).1 P hp).2
  have e : (∏ P ∈ T, ν P) ≤ ∏ P ∈ T, (2:ℝ)*(1/size P) :=
    prod_le_prod₀ (fun P hp => (hu P hp).1) (fun P hp =>
      (hu P hp).2.trans_eq (by ring))
  apply (mul_le_mul_of_nonneg_left e (tagWeight_nonneg T)).trans_eq
  rw [prod_mul_distrib,prod_const]
  unfold tagWeight V tagCost
  rw [mul_pow]
  ring

theorem high_nonneg (D : K[X]) (n z : ℕ) :
    0 ≤ ∑ T ∈ highSets D n z, tagWeight T * ∏ P ∈ T, ν P :=
  sum_nonneg (fun T ht => mul_nonneg (tagWeight_nonneg T)
    (prod_nonneg (fun P hp => (nu_upper (tagMembers (mem_filter.mp ht).1 P hp).2).1)))

end
end SuperPolyChar2.Part63.S86.CaseOne

#print axioms SuperPolyChar2.Part63.S86.CaseOne.nu_upper
#print axioms SuperPolyChar2.Part63.S86.CaseOne.prob_bounds
#print axioms SuperPolyChar2.Part63.S86.CaseOne.binModel_upper
#print axioms SuperPolyChar2.Part63.S86.CaseOne.high_upper
#print axioms SuperPolyChar2.Part63.S86.CaseOne.high_nonneg