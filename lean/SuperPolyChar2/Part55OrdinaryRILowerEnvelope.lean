import SuperPolyChar2.Part55OrdinaryRIPhysicalChild

/-! # One lower row preserves geometric error envelopes -/
namespace SuperPolyChar2.Part55OrdinaryRILowerEnvelope

open Finset Polynomial
open Part55OrdinaryRIWalk Part55OrdinaryRIOneStep Part55OrdinaryRIPhysicalChild
open Part55OrdinaryRITransitions Part55OrdinaryRIHighContract
open Part55OrdinaryRIActualRecurrence
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000

theorem lower_row_bound {h : K[X]} (w : ℕ) (w1 : 1≤ w)
    (i : State h) (wz : w≤ i.z) (fit : fitB false i) (f : State h→ℝ)
    {A C : ℝ} (A0 : 0≤ A) (C0 : 0≤ C)
    (coh : ∀ d, w≤ d → d≤ i.z → ∀ pick : K[X]→Prop,
      degreeCoefficient i.P d pick ≤ A*(i.z:ℝ)/(d:ℝ)^2)
    (bf : ∀ j : State h, fitB true j → w≤ j.z → |f j|≤ C*radius j) :
    |∑ p∈rowSet w false i,wt i.P p*f (safeChild i p)| ≤ (2*A*C*Real.exp 1)*radius i := by
  let S := rowSet w false i
  have E (p : K[X]) (hp : p∈S) :
      |f (safeChild i p)| ≤ C*Real.exp (-((i.R:ℝ)-p.natDegree)/p.natDegree) := by
    have F := row_safe w1 false i fit hp
    have U := row_mem w1 false i fit hp
    have H := bf (safeChild i p) ((flip_fit _ false).mpr F.2.2.2)
      (by rw [F.1]; exact U.2.1)
    simpa only [radius,F.1,F.2.1,Nat.cast_sub (U.2.2.1.trans i.domain),neg_div] using H
  have EQ : S=i.P.toFinset.filter (fun p=>p.natDegree∈Icc w i.z) := by
    ext p
    simp only [S,rowSet,Bool.false_eq_true,↓reduceIte,highs,mem_filter,List.mem_toFinset,mem_Icc]
    exact and_congr_right fun hp=>⟨fun hw=>⟨hw,(suffix_data i hp).1⟩,And.left⟩
  have hR : 2*(i.z:ℝ)≤ i.R := by exact_mod_cast fit
  have zp : 0<(i.z:ℝ) := by exact_mod_cast (show 0< i.z by have := i.zpos; omega)
  have r2 : 2≤(i.R:ℝ)/i.z := (le_div_iff₀ zp).mpr hR
  calc
    _ ≤ ∑ p∈S,|wt i.P p*f (safeChild i p)| := abs_sum_le_sum_abs ..
    _ ≤ ∑ p∈S,wt i.P p*(C*Real.exp (-((i.R:ℝ)-p.natDegree)/p.natDegree)) := by
      apply sum_le_sum
      intro p hp
      have pP := (row_mem w1 false i fit hp).1
      rw [abs_mul,abs_of_nonneg (selection_nonneg i p pP)]
      exact mul_le_mul_of_nonneg_left (E p hp) (selection_nonneg i p pP)
    _ = C*highLowerExp w i.z i.R i.P := by
      unfold highLowerExp
      rw [EQ,mul_sum]
      exact sum_congr rfl (fun _ _=>by ring)
    _ ≤ C*(A*Real.exp 1*Real.exp (-(i.R:ℝ)/i.z)*(1/((i.R:ℝ)/i.z)+1/i.z)) :=
      mul_le_mul_of_nonneg_left (high_lower_envelope w1 wz hR A0 i.P i.window coh) C0
    _ ≤ _ := by
      rw [radius,←neg_div]
      have q1 := (div_le_one (by linarith : 0<(i.R:ℝ)/i.z)).mpr (by linarith : 1≤(i.R:ℝ)/i.z)
      have q2 := (div_le_one zp).mpr (by exact_mod_cast i.zpos : (1:ℝ)≤ i.z)
      have H : 1/((i.R:ℝ)/i.z)+1/(i.z:ℝ)≤2 := by linarith
      calc
        _ = (C*(A*Real.exp 1*Real.exp (-((i.R:ℝ)/i.z))))*(1/((i.R:ℝ)/i.z)+1/i.z) := by ring
        _ ≤ (C*(A*Real.exp 1*Real.exp (-((i.R:ℝ)/i.z))))*2 :=
          mul_le_mul_of_nonneg_left H (by positivity)
        _ = _ := by ring

end SuperPolyChar2.Part55OrdinaryRILowerEnvelope

#print axioms SuperPolyChar2.Part55OrdinaryRILowerEnvelope.lower_row_bound
