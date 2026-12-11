import SuperPolyChar2.Part52ActualJointModel
import SuperPolyChar2.Part52BinnedEventPolynomial

/-! # The actual joint Bonferroni gap on a monic layer -/
namespace SuperPolyChar2.Part52ActualJointGap
open Polynomial Finset Char2Chowla.Part27a1
open Part52ActualJointModel Part52BinnedEventPolynomial Part52JointBinBound
open Part52BernoulliTilt Part52JointBernoulliMoments Part52JointEventPolynomial
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeMonicDegK
attribute [local instance 10000] polyDecEq

noncomputable def outputProb (P : K[X]) : ℝ :=
  localProb P/(1-localProb P)

noncomputable def actualGap {K : Type*} [Field K] (J : Finset ℕ)
    (B : ℕ→Finset K[X]) (k : ℕ) (F : K[X]) : ℝ :=
  rawGap J B k ((J.biUnion B).filter (·∣F))

noncomputable def actualUpper {K : Type*} [Field K] (J : Finset ℕ)
    (B : ℕ→Finset K[X]) (k : ℕ) (F : K[X]) : ℝ :=
  evalPoly (J.biUnion B) (binCoeff J B (depth k)) ((J.biUnion B).filter (·∣F))

private theorem q1 : (1:ℝ)<qK K := by exact_mod_cast (Fintype.one_lt_card (α:=K))

private theorem p0 (P : K[X]) : 0≤localProb P := by unfold localProb; positivity

private theorem p1 (P : K[X]) : localProb P≤1 := by
  unfold localProb
  have qp : (0:ℝ)<qK K := lt_trans zero_lt_one q1
  exact pow_le_one₀ (inv_nonneg.mpr qp.le) ((inv_le_one₀ qp).mpr q1.le)

private theorem local_prob_half (P : K[X]) (hp : Irreducible P) : localProb P≤1/2 := by
  have Q2 : (2:ℝ)≤qK K := by
    exact_mod_cast (show 2≤qK K by exact Fintype.one_lt_card (α:=K))
  have e : (qK K:ℝ)≤(qK K:ℝ)^P.natDegree :=
    by simpa only [pow_one] using (pow_le_pow_right₀ q1.le hp.natDegree_pos)
  unfold localProb
  rw [inv_pow,←one_div]
  exact one_div_le_one_div_of_le (by norm_num) (Q2.trans e)

private theorem out_prob_half (P : K[X]) (hp : (4:ℝ)≤(qK K:ℝ)^P.natDegree) :
    outputProb P≤1/2 := by
  have h : localProb P≤1/4 := by
    unfold localProb
    rw [inv_pow,←one_div]
    exact one_div_le_one_div_of_le (by norm_num) hp
  unfold outputProb
  exact (div_le_iff₀ (by linarith)).mpr (by linarith)

private theorem out_prob_twice (P : K[X]) (h : localProb P≤1/2) :
    outputProb P≤2*localProb P := by
  unfold outputProb
  apply (div_le_iff₀ (by linarith)).mpr
  have H := mul_nonneg (p0 P) (show 0≤1-2*localProb P by linarith)
  nlinarith only [H]

private theorem tilt_eq (T : Finset K[X]) (P : K[X])
    (h : ∀ i∈T,(4:ℝ)≤(qK K:ℝ)^i.natDegree) :
    tilted (localProb P) (tiltFactor T outputProb P) =
      if P∈T then outputProb P else localProb P := by
  by_cases t : P∈T
  · rw [ite_eq_left t,tiltFactor,ite_eq_left t]
    let Q := (qK K:ℝ)^P.natDegree
    have q4 : 4≤Q := h P t
    have E : localProb P=1/Q := by unfold localProb Q; rw [inv_pow,one_div]
    unfold outputProb
    rw [E]
    have NZ : 1-1/Q≠0 := by
      have h1 : (1:ℝ)/Q<1 := (div_lt_one (by linarith)).mpr (by linarith)
      linarith
    have J : 1-(1/Q)/(1-1/Q)=(Q-2)/(Q-1) := by
      field_simp [show Q≠0 by linarith,show Q-1≠0 by linarith,NZ]
      ring
    rw [J,inv_div,residue_tilt Q q4]
    field_simp [show Q≠0 by linarith,show Q-1≠0 by linarith,NZ]
  · rw [ite_eq_right t,tiltFactor,ite_eq_right t]
    unfold tilted normalizer
    ring_nf

set_option maxHeartbeats 1600000 in
/-- Under the true CRT support conditions, the actual input gap
times the output upper weight has two density factors. -/
theorem actual_joint_gap (n : ℕ) (U h : K[X]) (J I : Finset ℕ)
    (B O : ℕ→Finset K[X]) (k d : ℕ) {C H : ℝ} (C0 : 0≤C) (H0 : 0≤H)
    (db : ∀ j∈J,∀ l∈J,j≠l → Disjoint (B j) (B l))
    (do' : ∀ j∈I,∀ l∈I,j≠l → Disjoint (O j) (O l))
    (su : I.biUnion O⊆J.biUnion B)
    (sp : ∀ P∈J.biUnion B,P.Monic ∧ Irreducible P)
    (tc : ∀ P∈I.biUnion O,IsCoprime U P ∧ IsCoprime P h)
    (q4 : ∀ P∈I.biUnion O,(4:ℝ)≤(qK K:ℝ)^P.natDegree)
    (bm : ∀ j∈J,(∑ i∈B j,localProb i)≤C)
    (om : ∀ j∈I,(∑ i∈O j,outputProb i)≤H)
    (deg : ∀ A∈(J.biUnion B).powerset,∀ D∈(I.biUnion O).powerset,
        gapCoeff J B k A≠0 → binCoeff I O (depth d) D≠0 →
        (∏ i∈A,i).natDegree+(∏ i∈D,i).natDegree≤n) :
    (∑ F : MonicDegK K n,actualGap J B k F.val*actualUpper I O d (U*F.val+h)) ≤
      (qK K:ℝ)^n*(((∏ i∈I.biUnion O,(1-outputProb i))*(1+rate H d))*
        (∏ i∈J.biUnion B,(1-localProb i))*rate (2*C) k) := by
  unfold actualGap actualUpper
  simp_rw [←evalGap J B db k]
  apply (actual_model su sp U h tc n (gapCoeff J B k) (binCoeff I O (depth d)) deg).le.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp_rw [modelCoeff I O do', evalGap J B db k]
  have e (A : Finset K[X]) : conditionalProb A localProb localProb = outProb A outputProb := by
    funext P
    rfl
  simp_rw [e]
  have th (j) (hj : j∈J) (P) (hp : P∈B j) :
      tilted (localProb P) (tiltFactor (I.biUnion O) outputProb P)≤1/2 := by
    rw [tilt_eq _ _ q4]
    split_ifs with Hh
    · exact out_prob_half P (q4 P Hh)
    · exact local_prob_half P (sp P (mem_biUnion.mpr ⟨j,hj,hp⟩)).2
  have tm (j) (hj : j∈J) :
      (∑ i∈B j,tilted (localProb i) (tiltFactor (I.biUnion O) outputProb i))≤2*C := by
    calc
      _ ≤ ∑ i∈B j,2*localProb i := by
        apply sum_le_sum
        intro P hp
        rw [tilt_eq _ _ q4]
        split_ifs
        · exact out_prob_twice P (local_prob_half P (sp P (mem_biUnion.mpr ⟨j,hj,hp⟩)).2)
        · linarith [p0 P]
      _ ≤ _ := by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left (bm j hj) (by norm_num)
  have t0 (P : K[X]) : 0≤tilted (localProb P) (tiltFactor (I.biUnion O) outputProb P) := by
    rw [tilt_eq _ _ q4]
    split_ifs
    · exact div_nonneg (p0 P) (sub_nonneg.mpr (p1 P))
    · exact p0 P
  exact conditional_gap_bound J I B O db do' localProb outputProb k d (by positivity) H0 p0
    (fun P hp => local_prob_half P (sp P hp).2)
    (fun P => div_nonneg (p0 P) (sub_nonneg.mpr (p1 P)))
    (fun P hp => out_prob_half P (q4 P hp)) om t0 th tm

end SuperPolyChar2.Part52ActualJointGap
#print axioms SuperPolyChar2.Part52ActualJointGap.actual_joint_gap
