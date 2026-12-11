import SuperPolyChar2.Part55OrdinaryRIWalk
import SuperPolyChar2.Part55OrdinaryRISmallChild

/-! # Low mesh tails for both actual labelled one-step rows -/
namespace SuperPolyChar2.Part55OrdinaryRISmallRow

open Finset Polynomial
open Part55OrdinaryRIWalk Part55OrdinaryRIWindows Part55OrdinaryRITransitions
open Part55OrdinaryRIHighContract Part55OrdinaryRISmallChild Part55OrdinaryRIDiscrete
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

private theorem lattice_nat {w m : ℕ} (wm : w≤ m) (f : ℝ→ℝ) :
    (∑ d∈Icc w m, f d) = lattice w m f := by
  rw [show Icc w m = Ico w (m+1) by ext d; simp,
    sum_Ico_eq_sum_range,show m+1-w=m-w+1 by omega]
  simp only [lattice,Nat.cast_add]

/-- The tail bound uses the full, exact labelled choices. The marker
`pick` permits the strict upper admission rule, a lower row, or a partial
same-degree prefix, without changing the estimate. -/
theorem tail_small {h : K[X]} (i : State h) (w b : ℕ) (w1 : 1≤ w)
    {A C a : ℝ} (A0 : 0≤ A) (C0 : 0≤ C)
    (ap : 0< a) (as : a≤ 1/3) (ba : (b:ℝ)≤ a*i.z)
    (coh : ∀ d, w≤ d → d≤ i.z → ∀ pick : K[X]→Prop,
      degreeCoefficient i.P d pick ≤ A*(i.z:ℝ)/(d:ℝ)^2)
    (pick : K[X]→Prop) (F : K[X]→ℝ)
    (dom : ∀ p∈i.P, pick p → w≤ p.natDegree → p.natDegree≤ b →
      |F p|≤ C*Real.exp (-(((i.R:ℝ)-p.natDegree)/p.natDegree))) :
    Real.exp ((i.R:ℝ)/i.z) *
        |∑ p∈i.P.toFinset.filter (fun p=>p.natDegree∈Icc w b ∧ pick p), wt i.P p*F p| ≤
      (A*C)*(Real.exp (2-1/a)+9*Real.exp 1/i.z) := by
  by_cases wb : w≤ b
  · have bp : (0:ℝ)< b := by exact_mod_cast (show 0< b by omega)
    have Zp : (0:ℝ)< i.z := by exact_mod_cast (show 0< i.z by have E:=i.zpos; omega)
    have bz : b≤ i.z := by
      have r : (b:ℝ)≤(i.z:ℝ) := ba.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr as) Zp.le])
      exact_mod_cast r
    let G (d : ℕ) := C*Real.exp (-(((i.R:ℝ)-d)/d))
    let S := i.P.toFinset.filter (fun p=>p.natDegree∈Icc w b ∧ pick p)
    have row : |∑ p∈S,wt i.P p*F p|≤∑ d∈Icc w b, (A*(i.z:ℝ)/(d:ℝ)^2)*G d := by
      calc
        _ ≤ ∑ p∈S,|wt i.P p*F p| := abs_sum_le_sum_abs ..
        _ = ∑ p∈S,wt i.P p*|F p| := by
          apply sum_congr rfl
          intro p hp
          rw [abs_mul,abs_of_nonneg (selection_nonneg i p (List.mem_toFinset.mp (mem_filter.mp hp).1))]
        _ ≤ _ := group_envelope wb bz i.P i.window (fun d dh db=>coh d dh (db.trans bz))
          pick (fun p=>|F p|) G (by
            intro p hp pp dw db
            exact dom p hp pp dw db) (fun _ _ _=>by dsimp [G]; positivity)
    calc
      _ ≤ Real.exp ((i.R:ℝ)/i.z) * (∑ d∈Icc w b, (A*(i.z:ℝ)/(d:ℝ)^2)*G d) :=
        mul_le_mul_of_nonneg_left row (Real.exp_pos _).le
      _ = (A*C)*(Real.exp ((i.R:ℝ)/i.z+1)*(i.z:ℝ))*lattice w b (Part55OrdinaryRIGrid.inner (i.R:ℝ)) := by
        rw [← lattice_nat wb, mul_sum,mul_sum]
        apply sum_congr rfl
        intro d hd
        have dp : (0:ℝ)< d := by exact_mod_cast (show 0< d by have := (mem_Icc.mp hd).1; omega)
        unfold G Part55OrdinaryRIGrid.inner
        rw [show -(((i.R:ℝ)-d)/d) = 1 + (-(i.R:ℝ)/(d:ℝ)) by field_simp [dp.ne']; ring,
          Real.exp_add,Real.exp_add]
        ring
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (lattice_small w1 wb (by exact_mod_cast i.domain) ap as ba) (mul_nonneg A0 C0)
  · have empty : i.P.toFinset.filter (fun p=>p.natDegree∈Icc w b ∧ pick p) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      have H := mem_Icc.mp (mem_filter.mp hp).2.1
      omega
    rw [empty,sum_empty,abs_zero,mul_zero]
    positivity

end SuperPolyChar2.Part55OrdinaryRISmallRow

#print axioms SuperPolyChar2.Part55OrdinaryRISmallRow.tail_small
