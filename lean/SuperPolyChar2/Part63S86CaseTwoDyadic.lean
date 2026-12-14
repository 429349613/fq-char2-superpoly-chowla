import SuperPolyChar2.Part63S86CaseTwoMergedCRT
import SuperPolyChar2.Part52InputBins
import SuperPolyChar2.Part52BinnedEventPolynomial

/-! The merged dyadic Bonferroni upper bound uses actual prime
incidences on the two correlated polynomials. The degree budget is for
the supported terms, not full-period independence. -/

namespace SuperPolyChar2.Part63.S86CaseTwo
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part52BinMoments Part52JointBinBound Part52BinnedEventPolynomial
open Part52JointEventPolynomial Part52InputBins Part52LocalDensity Part52ActualJointModel
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeMonicDegK
@[instance_reducible] noncomputable def collarPolyDecEq : DecidableEq K[X] := Classical.decEq _


/-- Apply exact CRT separately to each nonzero Bonferroni coefficient. -/
theorem merged_poly_eq {n : ℕ} {D M h : K[X]} {S : Finset K[X]}
    (dM : D.Monic) (mM : M.Monic) (dm : IsCoprime D M)
    (sg : ∀ P ∈ S, P.Monic ∧ Prime P ∧ ¬P∣D*M)
    (u : Finset K[X] → ℝ)
    (bud : ∀ A ∈ S.powerset, u A ≠ 0 →
      D.natDegree+M.natDegree+(∑ P ∈ A, P.natDegree) ≤ n)
    (a b : K[X] → ℝ) :
    (∑ F ∈ compactCRTLayer n D M h, modelPoly S u (mergedHit h a b F.val)) =
      (qK K:ℝ)^(n-(D.natDegree+M.natDegree)) *
      modelPoly S u (fun P => (a P+b P)*localProb P) := by
  unfold modelPoly
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro A hA
  rw [←mul_sum]
  by_cases hu : u A = 0
  · simp [hu]
  rw [merged_moment dM mM dm (fun P hp => sg P (mem_powerset.mp hA hp)) (bud A hA hu)]
  rw [prod_mul_distrib]
  unfold localProb
  rw [prod_pow_eq_pow_sum]
  let s := ∑ P ∈ A,P.natDegree
  let d := D.natDegree+M.natDegree
  let q : ℝ := qK K
  have hq : 0 < q := by dsimp [q]; exact_mod_cast Fintype.card_pos (α:=K)
  have hb : d+s≤n := bud A hA hu
  change u A*(q^(n-(d+s))*(∏ P ∈ A,(a P+b P))) =
      q^(n-d)*(u A*((∏ P ∈ A,(a P+b P))*(q⁻¹)^s))
  rw [show n-d = (n-(d+s))+s by omega,pow_add,inv_pow]
  field_simp

/-- The local sieve works on primes of both cutoffs together, or any
subcollection such as the restriction to primes disjoint from D M. -/
def collarBin (D M : K[X]) (z j : ℕ) : Finset K[X] :=
  (inputBin K z j).filter (fun P => 2 ≤ P.natDegree ∧ ¬ P∣D*M)

private theorem collarBin_cap (D M : K[X]) (z : ℕ) {A : Finset K[X]}
    (asub : A ⊆ (range (z+1)).biUnion (collarBin D M z))
    (cap : ∀ j ∈ range (z+1), (A∩collarBin D M z j).card ≤ 2*(1+j)+2) :
    (∑ P ∈ A, P.natDegree) ≤ 12*z := by
  have asub' : A ⊆ primeBand K 1 z := by
    rw [←bins_partition]
    intro P hp
    obtain ⟨i,hi,hs⟩ := mem_biUnion.mp (asub hp)
    exact mem_biUnion.mpr ⟨i,hi,(mem_filter.mp hs).1⟩
  have cap' (j : ℕ) (hj : j∈range (z+1)) : (A∩inputBin K z j).card ≤ 2*(1+j)+2 := by
    have eq : A∩inputBin K z j = A∩collarBin D M z j := by
      ext P
      simp only [mem_inter,collarBin,mem_filter]
      constructor
      · rintro ⟨hp,hs⟩
        obtain ⟨i,_,hq⟩ := mem_biUnion.mp (asub hp)
        exact ⟨hp,hs,(mem_filter.mp hq).2⟩
      · exact fun p => ⟨p.1,p.2.1⟩
    rw [eq]
    exact cap j hj
  exact input_support_degree z 1 A asub' cap'

variable [CharP K 2]

/-- Complete finite S86 P2 estimate from the actual F,F+h incidence:
weighted bad classes may coincide only via the prescribed `b P=0` rule
on hits. Every nonzero sieve coefficient is paid for at most \`12 z\`. -/
theorem merged_dyadic_upper {n z : ℕ} {D M h : K[X]} (dM : D.Monic)
    (mM : M.Monic) (dm : IsCoprime D M) (bud : D.natDegree+M.natDegree+12*z≤n)
    (a b : K[X] → ℝ) (ha0 : ∀ P, 0 ≤ a P) (hb0 : ∀ P, 0 ≤ b P)
    (ha : ∀ P, a P ≤ 1) (hb : ∀ P, b P ≤ 1) (hh : ∀ P, P∣h → b P = 0) :
    let J := range (z+1)
    let B := collarBin D M z
    let S := J.biUnion B
    (∑ F ∈ compactCRTLayer n D M h, ∏ P ∈ S, (1-mergedHit h a b F.val P)) ≤
      (qK K:ℝ)^(n-(D.natDegree+M.natDegree)) *
      (∏ P ∈ S, (1-(a P+b P)*localProb P)) * (1+rate 4 1) := by
  intro J B S
  let u := binCoeff J B (depth 1)
  let p : K[X] → ℝ := fun P => (a P+b P)*localProb P
  have dj (i : ℕ) (_ : i∈J) (j : ℕ) (_ : j∈J) (hne : i≠j) : Disjoint (B i) (B j) :=
    (Part52InputBins.bins_disjoint K z hne).mono (filter_subset ..) (filter_subset ..)
  have sg (P : K[X]) (hp : P ∈ S) : P.Monic ∧ Prime P ∧ ¬P∣D*M := by
    obtain ⟨j,_,hp⟩ := mem_biUnion.mp hp
    have hd := (mem_inter.mp (mem_filter.mp hp).1).1
    obtain ⟨d,_,hd⟩ := mem_biUnion.mp hd
    have ho := mem_monicIrredFinsetK_iff.mp hd
    exact ⟨ho.1,ho.2.1.prime,(mem_filter.mp hp).2.2⟩
  have support (A : Finset K[X]) (hA : A∈S.powerset) (hcoeff : u A ≠ 0) :
      D.natDegree+M.natDegree+(∑ P ∈ A,P.natDegree) ≤ n := by
    have cap (j : ℕ) (hj : j∈J) : (A∩B j).card ≤ 2*(1+j)+2 := by
      let c := letI : DecidableEq K[X] := collarPolyDecEq; A ∩ B j
      have e : c = A∩B j := by ext P; simp only [c,mem_inter]
      have H := binCoeff_cap hcoeff hj
      change c.card ≤ 2*(1+j)+2 at H
      rwa [e] at H
    have hAdeg := collarBin_cap D M z (mem_powerset.mp hA) cap
    omega
  have p0 (P : K[X]) : 0 ≤ p P := mul_nonneg (add_nonneg (ha0 P) (hb0 P)) (by unfold localProb; positivity)
  have pp (P : K[X]) : p P ≤ 2*localProb P :=
    mul_le_mul_of_nonneg_right (by linarith only [ha P,hb P]) (by unfold localProb; positivity)
  have half (j : ℕ) (_ : j∈J) (P : K[X]) (hp : P∈B j) : p P ≤ 1/2 := by
    have hdeg := (mem_filter.mp hp).2.1
    have q2 : (2:ℝ) ≤ qK K := qK_cast_ge_two
    have q4 : (4:ℝ) ≤ (qK K:ℝ)^P.natDegree := by
      calc
        4 = (2:ℝ)^2 := by norm_num
        _ ≤ (qK K:ℝ)^2 := pow_le_pow_left₀ (by norm_num) q2 2
        _ ≤ _ := pow_le_pow_right₀ (by linarith) hdeg
    apply (pp P).trans
    rw [localProb,inv_pow]
    have h4 : ((qK K:ℝ)^P.natDegree)⁻¹ ≤ (4:ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) q4
    linarith only [h4]
  have mass (j : ℕ) (_ : j∈J) : (∑ P ∈ B j, p P) ≤ 4 := by
    calc
      _ ≤ ∑ P ∈ B j,2*localProb P := sum_le_sum fun P _ => pp P
      _ ≤ ∑ P ∈ inputBin K z j,2*localProb P :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun P _ _ => by unfold localProb; positivity)
      _ ≤ _ := by rw [←mul_sum]; linarith only [input_mass (K:=K) z j]
  have ph0 (F : K[X]) (P : K[X]) : 0 ≤ mergedHit h a b F P :=
    mergedHit_nonneg (ha0 P) (hb0 P)
  have ph1 (F : K[X]) (P : K[X]) : mergedHit h a b F P ≤ 1 :=
    mergedHit_le_one (ha P) (hb P) (hh P)
  have mc (w : K[X]→ℝ) : modelPoly S u w = modelUpper J B w 1 := by
    let C := letI : DecidableEq K[X] := collarPolyDecEq; J.biUnion B
    have ce : C = S := by ext P; simp only [C,S,mem_biUnion]
    have H := modelCoeff J B dj w 1
    change modelPoly C u w = _ at H
    rwa [ce] at H
  calc
    _ ≤ ∑ F ∈ compactCRTLayer n D M h, modelPoly S u (mergedHit h a b F.val) := by
      apply sum_le_sum
      intro F _
      rw [mc]
      unfold S
      rw [prod_biUnion dj]
      apply prod_le_prod₀
      · intro j _
        exact prod_nonneg (fun P _ => sub_nonneg.mpr (ph1 F.val P))
      · intro j _
        exact (bin_model_spec (B j) (mergedHit h a b F.val) (1+j) (ph0 F.val)
          (fun P _ => ph1 F.val P)).2.1
    _ = (qK K:ℝ)^(n-(D.natDegree+M.natDegree)) * modelPoly S u p :=
      merged_poly_eq dM mM dm sg u support a b
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [mc]
      unfold S
      rw [prod_biUnion dj]
      exact upper_le J B p 1 (by norm_num) p0 half mass

end
end SuperPolyChar2.Part63.S86CaseTwo

#print axioms SuperPolyChar2.Part63.S86CaseTwo.merged_poly_eq
#print axioms SuperPolyChar2.Part63.S86CaseTwo.merged_dyadic_upper
