import SuperPolyChar2.Part52InputReplacement
import SuperPolyChar2.Part52JointMarkBudget
import SuperPolyChar2.Part52RealFractionalSieve
import SuperPolyChar2.Part52PrimeStripTuples

/-! # The actual unmarked and marked rough rows with a joint upper weight -/
namespace SuperPolyChar2.Part52ActualInputRows
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part52LocalDensity Part52JointBinBound Part52ActualJointModel
open Part52ActualJointGap Part52InputReplacement Part52DyadicCoefficients
open Part52DyadicBrackets Part52RealFractionalSieve
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK

noncomputable def inputWeight (u k : ℕ) (F : K[X]) : ℝ :=
  actualUpper (range (u+1)) (Part52InputBins.inputBin K u) k F

noncomputable def replacedRow (w : K[X]→ℝ) (n u k : ℕ) : ℝ :=
  ∑ F∈Part46f.monics K n,inputWeight u k F*w F

noncomputable def replacedMarkedRow (w : K[X]→ℝ) (n u k b y : ℕ) : ℝ :=
  ∑ D∈Icc b y,∑ P∈monicIrredFinsetK K D,replacedRow (fun F => w (P*F)) (n-D) u k

noncomputable def loss (h : K[X]) (u z k d : ℕ) : ℝ :=
  (densityProduct h z*(1+rate 3 d))*(∏ P∈primeBand K 1 u,(1-localProb P))*rate 4 k

omit [CharP K 2] in
private theorem sum_layer (n : ℕ) (w : K[X]→ℝ) :
    ∑ F∈Part46f.monics K n,w F = ∑ F : MonicDegK K n,w F.val := by
  classical
  unfold Part46f.monics
  rw [sum_image Subtype.val_injective.injOn]

theorem replace_row (n u z k d : ℕ) (U h : K[X]) (zu : z≤u)
    (uc : ∀ P∈densityPrimes h z,IsCoprime U P)
    (size : 4*(k+2)*u+4*(d+2)*z≤n)
    (w : K[X]→ℝ) (hw : ∀ F,|w F|≤actual h z (deep d) (U*F+h)) :
    |roughRow w n (u+1)-replacedRow w n u k|≤(qK K:ℝ)^n*loss h u z k d := by
  have H := replace n u z k d U h zu uc size w (fun F => by rw [output_eq]; exact hw F)
  dsimp only at H
  unfold roughRow replacedRow inputWeight loss
  rw [sum_layer,sum_layer]
  have eq : (∑ F : MonicDegK K n,indicator (primeBand K 1 u) F.val*w F.val) =
      ∑ F : MonicDegK K n,(Part46g.roughIndicator (u+1) F.val:ℝ)*w F.val := by
    apply sum_congr rfl
    intro F _
    rw [input_indicator_eq u F.property.1.ne_zero]
  rw [eq] at H
  exact H

omit [CharP K 2] in
private theorem unit_mark {P Q h : K[X]} {D z : ℕ}
    (hp : P∈monicIrredFinsetK K D) (hq : Q∈densityPrimes h z) (zD : z<D) :
    IsCoprime P Q := by
  classical
  obtain ⟨_,pi,pd⟩ := mem_monicIrredFinsetK_iff.mp hp
  obtain ⟨j,hj,hQ⟩ := mem_biUnion.mp (mem_filter.mp hq).1
  have qd := (mem_monicIrredFinsetK_iff.mp hQ).2.2
  have hz := (mem_Icc.mp hj).2
  apply pi.coprime_iff_not_dvd.mpr
  intro e
  have hi := natDegree_le_of_dvd e (mem_monicIrredFinsetK_iff.mp hQ).1.ne_zero
  omega

private theorem loss_nonneg (h : K[X]) (u z k d : ℕ)
    (h0 : h≠0) (hz : max 2 (h.natDegree+1)≤z) : 0≤loss h u z k d := by
  have den := (density_bounds h0 hz).1
  have hD : 0≤densityProduct h z := (by positivity : (0:ℝ)≤_).trans den
  have p1 (P : K[X]) : localProb P≤1 := by
    unfold localProb
    have q2 : (2:ℝ)≤qK K := qK_cast_ge_two
    apply pow_le_one₀ (by positivity)
    exact (inv_le_one₀ (by linarith : (0:ℝ)<qK K)).mpr (by linarith)
  have hS : 0≤∏ P∈primeBand K 1 u,(1-localProb P) :=
    prod_nonneg fun P _ => sub_nonneg.mpr (p1 P)
  unfold loss rate
  positivity

/-- The actual marked rough row may be replaced at four times the
single-row joint cost. There is no linear loss from summing marks. -/
theorem replace_marked (n u z k d b y : ℕ) {h : K[X]} (h0 : h≠0)
    (hz : max 2 (h.natDegree+1)≤z) (zu : z≤u) (zB : z<b)
    (bpos : 0<b) (hb : n≤4*b) (hy : y≤n)
    (size : 4*(k+2)*u+4*(d+2)*z≤n-y)
    (w : K[X]→ℝ) (hw : ∀ F,|w F|≤actual h z (deep d) (F+h)) :
    |markedRow w n (u+1) b y-replacedMarkedRow w n u k b y|≤
      4*((qK K:ℝ)^n*loss h u z k d) := by
  unfold markedRow replacedMarkedRow
  simp_rw [←sum_sub_distrib]
  apply Part52JointMarkBudget.marked_budget n b y bpos hb hy _ (loss_nonneg h u z k d h0 hz)
  intro D hD P hP
  exact replace_row (n-D) u z k d P h zu
    (fun _ hQ => unit_mark hP hQ (zB.trans_le (mem_Icc.mp hD).1))
    (size.trans (Nat.sub_le_sub_left (mem_Icc.mp hD).2 n))
    (fun F => w (P*F)) (fun F => hw (P*F))

end SuperPolyChar2.Part52ActualInputRows
#print axioms SuperPolyChar2.Part52ActualInputRows.replace_row
#print axioms SuperPolyChar2.Part52ActualInputRows.replace_marked
