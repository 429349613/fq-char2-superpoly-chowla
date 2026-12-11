import SuperPolyChar2.Part54CAuxBernoulli
import SuperPolyChar2.Part54CJointExpansion
import SuperPolyChar2.Part54CJointModelRow
import SuperPolyChar2.Part54CStripAdmissible

/-! # Exact identification and size of the actual binary zero-mode main -/
namespace SuperPolyChar2.Part54CStripMainIdentity
open Polynomial Finset Filter
open Char2Chowla.Part27a1
open Part54CStripBinaryBox Part54CStripZeroMode Part54CStripAdmissible
open Part54CStripAux Part54CAuxBernoulli Part54CMajorantRows
open Part54CBernoulliPolynomial Part54CJointRows Part54CJointModelRow Part54CJointExpansion
open Part54CStripMajorant Part54CStripAggregation Part55SwitchProfile Part55ChenThreshold
open scoped Classical BigOperators
set_option maxHeartbeats 1200000
noncomputable local instance (priority := 10000) : DecidableEq F := Classical.decEq F
noncomputable local instance (priority := 10000) (S : Finset F[X]) : DecidableEq (↥S) := Classical.decEq _

noncomputable def auxPattern (h : F[X]) (n : ℕ) (x : majorPlaces h n → Bool) : ℝ :=
  Part54CBernoulliRows.subsetWeight (auxSupport h n) (required (majorPlaces h n)) (auxCoeff h n) x

noncomputable def majorPattern (h : F[X]) (n : ℕ) (x : majorPlaces h n → Bool) : ℝ :=
  Part54CBernoulliRows.subsetWeight (majorSupport h n) (required (majorPlaces h n)) (majorCoeff h n) x

noncomputable def jointMean (h : F[X]) (n : ℕ) : ℝ :=
  ∑ a : majorPlaces h n→Bool, ∑ b : majorPlaces h n→Bool, ∑ c : majorPlaces h n→Bool,
    (auxPattern h n a*auxPattern h n b*majorPattern h n c) *
      ∏ p : majorPlaces h n, hitMass (residueRecip (p:F[X])) (a p) (b p) (c p)

noncomputable def weightedZeroMode (n : ℕ) : ℝ :=
  expand (auxSupport shift n) (auxSupport shift n) (majorSupport shift n)
    (auxCoeff shift n) (auxCoeff shift n) (majorCoeff shift n) (balancedMain n)

private noncomputable def density (n : ℕ)
    (x : (majorPlaces shift n→Bool)×(majorPlaces shift n→Bool)×(majorPlaces shift n→Bool)) : ℝ :=
  ∏ p : majorPlaces shift n,
    hitMass (residueRecip (p:F[X])) (x.1 p) (x.2.1 p) (x.2.2 p)

theorem joint_eq_model (n : ℕ) (hn : 100≤n) :
    jointMean shift n =
      expand (auxSupport shift n) (auxSupport shift n) (majorSupport shift n)
        (auxCoeff shift n) (auxCoeff shift n) (majorCoeff shift n) modelRow := by
  have hd : shift.natDegree<zDegree n := by
    rw [shift_natDegree]
    unfold zDegree
    omega
  let S := majorPlaces shift n
  calc
    _ = Part54CStripAggregation.expand (auxSupport shift n) (auxSupport shift n)
          (majorSupport shift n) (auxCoeff shift n) (auxCoeff shift n) (majorCoeff shift n)
          (fun r => requiredMoment (density n) (required S r.1) (required S r.2.1)
            (required S r.2.2)) := by
      have E := joint_expand_nested (P:=S) (auxSupport shift n) (auxSupport shift n)
        (majorSupport shift n) (auxCoeff shift n) (auxCoeff shift n) (majorCoeff shift n)
        (required S) (required S) (required S) (density n)
      refine Eq.trans ?_ E
      unfold jointMean auxPattern majorPattern
      refine Finset.sum_congr (Finset.ext fun _ => by simp only [Finset.mem_univ]) ?_
      intro a _
      refine Finset.sum_congr (Finset.ext fun _ => by simp only [Finset.mem_univ]) ?_
      intro b _
      refine Finset.sum_congr (Finset.ext fun _ => by simp only [Finset.mem_univ]) ?_
      intro c _
      rfl
    _ = _ := by
      unfold Part54CStripAggregation.expand
      apply sum_congr rfl
      intro r hr
      obtain ⟨ha,hrest⟩ := mem_product.mp hr
      obtain ⟨hb,hc⟩ := mem_product.mp hrest
      obtain ⟨am,asq,ai⟩ := aux_rows shift_monic.ne_zero shift_admissible hn _ ha
      obtain ⟨bm,bsq,bi⟩ := aux_rows shift_monic.ne_zero shift_admissible hn _ hb
      obtain ⟨cm,csq,ci⟩ := major_rows shift_monic.ne_zero shift_admissible hn hd _ hc
      apply congrArg (fun x : ℝ => Part54CStripAggregation.coeff
        (auxCoeff shift n) (auxCoeff shift n) (majorCoeff shift n) r * x)
      change requiredMoment (density n) (required S r.1) (required S r.2.1) (required S r.2.2) = modelRow r
      refine Eq.trans (requiredMoment_nested (P:=S) (density n) _ _ _) ?_
      have E := joint_modelRow (S:=S) (fun _ hp=>hp) am bm cm asq bsq csq ai bi ci
      refine Eq.trans ?_ E
      refine Finset.sum_congr (Finset.ext fun _ => by simp only [Finset.mem_univ]) ?_
      intro a _
      refine Finset.sum_congr (Finset.ext fun _ => by simp only [Finset.mem_univ]) ?_
      intro b _
      refine Finset.sum_congr (Finset.ext fun _ => by simp only [Finset.mem_univ]) ?_
      intro c _
      rfl

theorem weighted_zero_mode_eq (n : ℕ) (hn : 100≤n) :
    weightedZeroMode n = (2:ℝ)^(n-4) * jointMean shift n := by
  rw [joint_eq_model n hn]
  unfold weightedZeroMode Part54CStripAggregation.expand balancedMain
  rw [mul_sum]
  apply sum_congr rfl
  intro r _
  ring

end SuperPolyChar2.Part54CStripMainIdentity
#print axioms SuperPolyChar2.Part54CStripMainIdentity.joint_eq_model
#print axioms SuperPolyChar2.Part54CStripMainIdentity.weighted_zero_mode_eq
