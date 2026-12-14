import SuperPolyChar2.Part63S86CaseTwoDensity
import SuperPolyChar2.Part63S86CaseTwoDyadic

/-! Paid local arithmetic in Case 2. No frequency integration, heavy
selection, or tail absorption is asserted by the local count itself. -/

namespace SuperPolyChar2.Part63.S86CaseTwo

open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open EulerRelative Part52LocalDensity Part52InputBins Part52ActualJointModel Part52JointBinBound
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK


omit [CharP K 2] in
private theorem mem_shortPrimeBand {P : K[X]} {a z : ℕ} :
    P ∈ primeBand K a z ↔ P.Monic ∧ Irreducible P ∧ a ≤ P.natDegree ∧ P.natDegree ≤ z := by
  unfold primeBand
  rw [mem_biUnion]
  constructor
  · rintro ⟨d,hd,hP⟩
    obtain ⟨pm,pi,pd⟩ := mem_monicIrredFinsetK_iff.mp hP
    exact ⟨pm,pi,pd ▸ (mem_Icc.mp hd).1,pd ▸ (mem_Icc.mp hd).2⟩
  · rintro ⟨pm,pi,p0,p1⟩
    exact ⟨P.natDegree,mem_Icc.mpr ⟨p0,p1⟩,mem_monicIrredFinsetK_iff.mpr ⟨pm,pi,rfl⟩⟩

private theorem size_ge_four {P : K[X]} (h : 2 ≤ P.natDegree) : (4:ℝ) ≤ size P := by
  unfold size
  have hq : (2:ℝ) ≤ qK K := qK_cast_ge_two
  calc
    4 = (2:ℝ)^2 := by norm_num
    _ ≤ (qK K:ℝ)^2 := pow_le_pow_left₀ (by norm_num) hq 2
    _ ≤ _ := pow_le_pow_right₀ (by linarith) h

omit [CharP K 2] in
theorem collarBins_exact (D M : K[X]) (z : ℕ) :
    (range (z+1)).biUnion (collarBin D M z) =
      (primeBand K 2 z).filter (fun P => ¬ P∣D*M) := by
  ext P
  constructor
  · intro hp
    obtain ⟨j,hj,hs⟩ := mem_biUnion.mp hp
    obtain ⟨ht,dP,pr⟩ := mem_filter.mp hs
    have h0 := mem_shortPrimeBand.mp (mem_inter.mp ht).1
    exact mem_filter.mpr ⟨mem_shortPrimeBand.mpr ⟨h0.1,h0.2.1,dP,h0.2.2.2⟩,pr⟩
  · intro hp
    obtain ⟨hs,pr⟩ := mem_filter.mp hp
    have h0 := mem_shortPrimeBand.mp hs
    have ha : P ∈ primeBand K 1 z :=
      mem_shortPrimeBand.mpr ⟨h0.1,h0.2.1,by omega,h0.2.2.2⟩
    rw [← Part52InputBins.bins_partition K z] at ha
    obtain ⟨j,hj,hb⟩ := mem_biUnion.mp ha
    exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hb,h0.2.2.1,pr⟩⟩

omit [CharP K 2] in
private theorem primeBand_union (zF zY : ℕ) :
    primeBand K 2 zF ∪ primeBand K 2 zY = primeBand K 2 (max zF zY) := by
  ext P
  simp only [mem_union,mem_shortPrimeBand,le_max_iff]
  tauto

/-- Deleting local factors costs at most two per prime removed. -/
theorem deleteLocal_le {α : Type*} [DecidableEq α] (S R : Finset α) (g : α→ℝ)
    (h : ∀ P∈S, (1:ℝ)/2 ≤ g P) :
    (∏ P∈S \ R,g P) ≤ 2^(S∩R).card * ∏ P∈S,g P := by
  have hd : S∩R⊆S := inter_subset_left
  have p0 : 0 ≤ ∏ P∈(S\R),g P :=
    prod_nonneg (fun P hp => (by linarith only [h P (mem_sdiff.mp hp).1]))
  have h0 : (1/2:ℝ)^(S∩R).card ≤ ∏ P∈S∩R,g P := by
    rw [←prod_const]
    exact prod_le_prod₀ (fun _ _ => by norm_num) (fun P hp => h P (hd hp))
  rw [←prod_sdiff hd]
  have e : S \ (S∩R) = S\R := by
    ext P; simp only [mem_sdiff,mem_inter]; tauto
  rw [e]
  have B := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h0 p0) (show 0≤(2:ℝ)^(S∩R).card by positivity)
  have He : (2:ℝ)^(S∩R).card * ((1/2:ℝ)^(S∩R).card*(∏ P∈S\R,g P))
      = ∏ P∈S\R,g P := by
    rw [←mul_assoc,←mul_pow]
    norm_num
  rw [He] at B
  exact B.trans_eq (congrArg _ (mul_comm _ _))

omit [Fintype K] [CharP K 2] in
private theorem shortPrunedMass {S : Finset K[X]} {D M : K[X]}
    (d0 : D ≠ 0) (m0 : M ≠ 0) (sp : ∀ P∈S, P.Monic ∧ Irreducible P) :
    (S∩irredSuppK (D*M)).card ≤ (irredSuppK D).card+(irredSuppK M).card := by
  have sub : S∩irredSuppK (D*M) ⊆ irredSuppK D ∪ irredSuppK M := by
    intro P hp
    obtain ⟨hs,hm⟩ := mem_inter.mp hp
    have hD := ((mem_irredSuppK_iff (mul_ne_zero d0 m0)).mp hm).2.2
    apply mem_union.mpr
    exact ((sp P hs).2.prime.dvd_or_dvd hD).imp
      (fun H => (mem_irredSuppK_iff d0).mpr ⟨(sp P hs).1,(sp P hs).2,H⟩)
      (fun H => (mem_irredSuppK_iff m0).mpr ⟨(sp P hs).1,(sp P hs).2,H⟩)
  exact (card_le_card sub).trans (card_union_le _ _)

/-- Endpoint with *actual* cutoffs and the actual singular factor. The
relaxation budget is just the bound on the sum of the selected local
perturbations, not a CRT or prime distribution assumption. -/
theorem actual_merged_sieve {n zF zY : ℕ} {D M h : K[X]}
    (dM : D.Monic) (mM : M.Monic) (dm : IsCoprime D M)
    (h0 : h ≠ 0) (hadm : qK K = 2 → X*(X+1)∣h)
    (bud : D.natDegree+M.natDegree+12*max zF zY≤n)
    (f y : K[X]→ℝ) (f0 : ∀ P,0≤f P) (f1 : ∀ P,f P≤1)
    (y0 : ∀ P,0≤y P) (y1 : ∀ P,y P≤1)
    (rbud : (∑ P∈primeBand K 2 zF ∪ primeBand K 2 zY,
      relax h (primeBand K 2 zF) (primeBand K 2 zY) f y P)≤1/4) :
    let L := primeBand K 2 zF
    let R := primeBand K 2 zY
    let a := leftBad h L f
    let b := rightBad h R y
    (∑ F ∈ compactCRTLayer n D M h,
      ∏ P ∈ (L∪R).filter (fun P => ¬P∣D*M), (1-mergedHit h a b F.val P)) ≤
        (qK K:ℝ)^(n-(D.natDegree+M.natDegree)) *
        (2:ℝ)^((irredSuppK D).card+(irredSuppK M).card) * (18*(1+rate 4 1)) *
        (∏ P∈L, (1-1/size P))*(∏ P∈R, (1-1/size P))*movingSingular h := by
  intro L R a b
  let S := L∪R
  let T := irredSuppK (D*M)
  let p := fun P => 1 - (a P+b P)/size P
  let q : ℝ := qK K
  have sp (P : K[X]) (hp : P∈S) : P.Monic ∧ Irreducible P := by
    have hh : P∈primeBand K 2 (max zF zY) := by rwa [←primeBand_union]
    exact ⟨(mem_shortPrimeBand.mp hh).1,(mem_shortPrimeBand.mp hh).2.1⟩
  have hq (P : K[X]) (hp : P∈S) : 4 ≤ size P := by
    have hh : P∈primeBand K 2 (max zF zY) := by rwa [←primeBand_union]
    exact size_ge_four (mem_shortPrimeBand.mp hh).2.2.1
  have hL (P : K[X]) := bad_left_unit (h:=h) L f0 f1 P
  have hR (P : K[X]) := bad_right_unit (h:=h) R y0 y1 P
  have gateR (P : K[X]) (hh : P∣h) : b P = 0 := by simp [b,rightBad,hh]
  have hp (P : K[X]) (hs : P∈S) : (1:ℝ)/2 ≤ p P := by
    unfold p
    apply le_sub_comm.mp
    apply (div_le_iff₀ (by linarith only [hq P hs])).mpr
    linarith only [(hL P).2,(hR P).2,hq P hs]
  have m1 : (range (max zF zY+1)).biUnion (collarBin D M (max zF zY)) =
      S.filter (fun P => ¬ P∣D*M) := by
    rw [collarBins_exact,←primeBand_union]
  have m2 : S.filter (fun P => ¬ P∣D*M) = S\T := by
    ext P
    simp only [mem_filter,mem_sdiff]
    constructor
    · rintro ⟨hs,ht⟩
      exact ⟨hs,fun pt => ht ((mem_irredSuppK_iff (mul_ne_zero dM.ne_zero mM.ne_zero)).mp pt).2.2⟩
    · rintro ⟨hs,ht⟩
      exact ⟨hs,fun pt => ht ((mem_irredSuppK_iff (mul_ne_zero dM.ne_zero mM.ne_zero)).mpr
        ⟨(sp P hs).1,(sp P hs).2,pt⟩)⟩
  have pp (P : K[X]) : 1-(a P+b P)*localProb P = p P := by
    unfold p localProb size
    rw [div_eq_mul_inv,inv_pow]
  have H := merged_dyadic_upper dM mM dm bud a b
    (fun P => (hL P).1) (fun P => (hR P).1) (fun P => (hL P).2) (fun P => (hR P).2) gateR
  dsimp only at H
  rw [m1,prod_congr rfl (fun P _ => pp P)] at H
  refine H.trans ?_
  have hc := shortPrunedMass dM.ne_zero mM.ne_zero sp
  have m0 : 0 ≤ ∏ P∈S,p P := prod_nonneg (fun P hs => (by linarith only [hp P hs]))
  have d := deleteLocal_le S T p hp
  have Dmain := d.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hc) m0)
  have Pmain := asymmetric_density h0 hadm sp hq f0 y0 rbud
  have F0 : 0 ≤ 1+rate 4 1 := by unfold rate; positivity
  rw [m2]
  calc
    _ ≤ q^(n-(D.natDegree+M.natDegree)) *
        ((2:ℝ)^((irredSuppK D).card+(irredSuppK M).card) * ∏ P∈S,p P) * (1+rate 4 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Dmain (by positivity)) F0
    _ ≤ q^(n-(D.natDegree+M.natDegree)) *
        ((2:ℝ)^((irredSuppK D).card+(irredSuppK M).card) *
          (18*(∏ P∈L,(1-1/size P))*(∏ P∈R,(1-1/size P))*movingSingular h)) *
        (1+rate 4 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left Pmain (by positivity)) (by positivity)) F0
    _ = _ := by ring

end
end SuperPolyChar2.Part63.S86CaseTwo

#print axioms SuperPolyChar2.Part63.S86CaseTwo.collarBins_exact
#print axioms SuperPolyChar2.Part63.S86CaseTwo.deleteLocal_le
#print axioms SuperPolyChar2.Part63.S86CaseTwo.actual_merged_sieve
