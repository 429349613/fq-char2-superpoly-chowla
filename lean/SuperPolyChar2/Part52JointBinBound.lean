import SuperPolyChar2.Part52BernoulliBins
import SuperPolyChar2.Part52BernoulliTilt

/-! # Product-density bound for the conditional dyadic input gap -/
namespace SuperPolyChar2.Part52JointBinBound
open Finset Part52BinMoments Part52ProductEnvelope Part52BernoulliBins Part52BernoulliTilt
open scoped Classical

noncomputable def modelUpper {ι : Type*} (J : Finset ℕ) (B : ℕ→Finset ι)
    (p : ι→ℝ) (k : ℕ) : ℝ :=
  upper J (fun j => expect (B j) p (fun t => binUpper t (k+j)))

noncomputable def rate (C : ℝ) (k : ℕ) : ℝ :=
  let E := (4/3:ℝ)*Real.exp (4*C)*(1/2:ℝ)^(2*k+2)
  Real.exp E*E

noncomputable def rawGap {ι : Type*} (J : Finset ℕ)
    (B : ℕ→Finset ι) (k : ℕ) (A : Finset ι) : ℝ :=
  gap J (fun j => binLower (A∩B j).card (k+j))
    (fun j => binUpper (A∩B j).card (k+j))

theorem upper_le {ι : Type*} (J : Finset ℕ) (B : ℕ→Finset ι) (p : ι→ℝ)
    (k : ℕ) {C : ℝ} (C0 : 0≤C) (p0 : ∀ i,0≤p i)
    (half : ∀ j∈J,∀ i∈B j,p i≤1/2)
    (mass : ∀ j∈J,(∑ i∈B j,p i)≤C) :
    modelUpper J B p k ≤ (∏ j∈J,∏ i∈B j,(1-p i))*(1+rate C k) := by
  let V j := ∏ i∈B j,(1-p i)
  let L j := expect (B j) p (fun t => binLower t (k+j))
  let U j := expect (B j) p (fun t => binUpper t (k+j))
  have spec (j) (hj : j∈J) := bin_model_spec (B j) p (k+j) p0
    (fun i hi => (half j hj i hi).trans (by norm_num))
  have V0 (j) (hj : j∈J) : 0≤V j := prod_nonneg
    (fun i hi => sub_nonneg.mpr ((half j hj i hi).trans (by norm_num)))
  have B1 := (bracket J L V U V0 (fun j hj => (spec j hj).2.1)
    (fun j hj => (spec j hj).1)).1
  have G : gap J L U≤(∏ j∈J,V j)*rate C k := by
    simpa only [rate,mul_assoc] using (dyadic_model_gap J B p k C0 p0 half mass).2
  change upper J U ≤ (∏ j∈J,V j)*(1+rate C k)
  rw [mul_add,mul_one]
  linarith only [B1,G]

theorem rawGap_nonneg {ι : Type*} (J : Finset ℕ)
    (B : ℕ→Finset ι) (k : ℕ) (A : Finset ι) :
    0≤rawGap J B k A := by
  unfold rawGap gap
  apply sum_nonneg
  intro j _
  have H (i : ℕ) := bonferroni_bin (A∩B i).card (k+i)
  refine mul_nonneg (sub_nonneg.mpr ((H j).1.trans (H j).2.1)) ?_
  apply prod_nonneg
  intro i _
  apply le_trans _ (H i).2.1
  split_ifs <;> norm_num

theorem expected_rawGap_le {ι : Type*} (J : Finset ℕ) (B : ℕ→Finset ι)
    (disj : ∀ j∈J,∀ k∈J,j≠k → Disjoint (B j) (B k)) (p : ι→ℝ)
    (k : ℕ) {C : ℝ} (C0 : 0≤C) (p0 : ∀ i,0≤p i)
    (half : ∀ j∈J,∀ i∈B j,p i≤1/2)
    (mass : ∀ j∈J,(∑ i∈B j,p i)≤C) :
    (∑ A∈(J.biUnion B).powerset,bernoulliMass (J.biUnion B) A p*rawGap J B k A) ≤
      (∏ i∈J.biUnion B,(1-p i))*rate C k := by
  unfold rawGap
  rw [expect_gap J B disj p (fun j A => binLower A.card (k+j))
    (fun j A => binUpper A.card (k+j))]
  change gap J (fun j => expect (B j) p (fun t => binLower t (k+j)))
    (fun j => expect (B j) p (fun t => binUpper t (k+j))) ≤ _
  rw [prod_biUnion disj]
  simpa only [rate,mul_assoc] using (dyadic_model_gap J B p k C0 p0 half mass).2

noncomputable def outProb {ι : Type*} (A : Finset ι) (w : ι→ℝ) (i : ι) : ℝ :=
  if i∈A then 0 else w i

noncomputable def tiltFactor {ι : Type*} (T : Finset ι) (w : ι→ℝ) (i : ι) : ℝ :=
  if i∈T then (1-w i)⁻¹ else 1

private theorem conditional_survival {ι : Type*} (T A : Finset ι) (w : ι→ℝ)
    (h : ∀ i∈T,w i≤1/2) :
    (∏ i∈T,(1-outProb A w i)) =
      (∏ i∈T,(1-w i))*(∏ i∈A,tiltFactor T w i) := by
  have e : (∏ i∈A,tiltFactor T w i) =
      ∏ i∈T,(if i∈A then (1-w i)⁻¹ else 1) := by
    calc
      _ = ∏ i∈A∩T,tiltFactor T w i := by
        symm
        apply prod_subset inter_subset_left
        intro i hi hn
        have hT : i∉T := fun ht => hn (mem_inter.mpr ⟨hi,ht⟩)
        simp [tiltFactor,hT]
      _ = ∏ i∈A∩T,(if i∈A then (1-w i)⁻¹ else 1) := by
        apply prod_congr rfl
        intro i hi
        simp [tiltFactor,(mem_inter.mp hi).1,(mem_inter.mp hi).2]
      _ = _ := by
        apply prod_subset inter_subset_right
        intro i hi hn
        have hA : i∉A := fun ha => hn (mem_inter.mpr ⟨ha,hi⟩)
        simp [hA]
  rw [e,←prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  have nz : 1-w i≠0 := by linarith [h i hi]
  by_cases a : i∈A
  · simp [outProb,a,nz]
  · simp [outProb,a]

/-- The joint upper weight times the input gap is bounded by both
survival densities, not merely one of them. -/
theorem conditional_gap_bound {ι : Type*}
    (J I : Finset ℕ) (B O : ℕ→Finset ι)
    (dB : ∀ j∈J,∀ k∈J,j≠k → Disjoint (B j) (B k))
    (dO : ∀ j∈I,∀ k∈I,j≠k → Disjoint (O j) (O k))
    (p w : ι→ℝ) (k depth : ℕ) {C H : ℝ} (C0 : 0≤C) (H0 : 0≤H)
    (p0 : ∀ i,0≤p i) (ph : ∀ i∈J.biUnion B,p i≤1/2)
    (w0 : ∀ i,0≤w i) (wh : ∀ i∈I.biUnion O,w i≤1/2)
    (wm : ∀ j∈I,(∑ i∈O j,w i)≤H)
    (t0 : ∀ i, 0≤tilted (p i) (tiltFactor (I.biUnion O) w i))
    (th : ∀ j∈J,∀ i∈B j,tilted (p i) (tiltFactor (I.biUnion O) w i)≤1/2)
    (tm : ∀ j∈J,(∑ i∈B j,tilted (p i) (tiltFactor (I.biUnion O) w i))≤C) :
    (∑ A∈(J.biUnion B).powerset,bernoulliMass (J.biUnion B) A p*rawGap J B k A*
      modelUpper I O (outProb A w) depth) ≤
    ((∏ i∈I.biUnion O,(1-w i))*(1+rate H depth))*
      (∏ i∈J.biUnion B,(1-p i))*rate C k := by
  let S := J.biUnion B
  let T := I.biUnion O
  let t := tiltFactor T w
  let V := (∏ i∈T,(1-w i))*(1+rate H depth)
  have r0 : 0≤rate H depth := by unfold rate; positivity
  have V0 : 0≤V := mul_nonneg
    (prod_nonneg (fun i hi => sub_nonneg.mpr ((wh i hi).trans (by norm_num)))) (by linarith)
  have tn (i) : 0≤t i := by
    unfold t tiltFactor
    split_ifs with hi
    · exact inv_nonneg.mpr (sub_nonneg.mpr ((wh i hi).trans (by norm_num)))
    · norm_num
  have normal (i) (hi : i∈S) : 0<normalizer (p i) (t i) := by
    unfold normalizer
    have pz := mul_nonneg (p0 i) (tn i)
    have hh := ph i hi
    linarith
  have upper (A : Finset ι) (_ : A∈S.powerset) :
      modelUpper I O (outProb A w) depth≤V*(∏ i∈A,t i) := by
    have low (i : ι) : 0≤outProb A w i := by
      unfold outProb
      split_ifs
      · exact le_rfl
      · exact w0 i
    have leq (i : ι) : outProb A w i≤w i := by
      unfold outProb
      split_ifs
      · exact w0 i
      · exact le_rfl
    have B1 := upper_le I O (outProb A w) depth H0 low
      (fun j hj i hi => (leq i).trans (wh i (mem_biUnion.mpr ⟨j,hj,hi⟩)))
      (fun j hj => (sum_le_sum (fun i _ => leq i)).trans (wm j hj))
    rw [←prod_biUnion dO,conditional_survival T A w wh] at B1
    exact B1.trans_eq (by unfold V t; ring)
  exact joint_bound S p t (fun i _ => p0 i) (fun i hi => (ph i hi).trans (by norm_num))
    normal (rawGap J B k) (fun A => modelUpper I O (outProb A w) depth) V (rate C k) V0
    (fun A _ => rawGap_nonneg J B k A) upper
    (expected_rawGap_le J B dB (fun i => tilted (p i) (t i)) k C0 t0 th tm)

end SuperPolyChar2.Part52JointBinBound
#print axioms SuperPolyChar2.Part52JointBinBound.expected_rawGap_le

#print axioms SuperPolyChar2.Part52JointBinBound.conditional_gap_bound
