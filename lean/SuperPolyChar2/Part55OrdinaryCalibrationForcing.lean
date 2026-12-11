import SuperPolyChar2.Part55OrdinaryCalibrationWalk
import SuperPolyChar2.Part55OrdinaryRIFailureActual

/-! # The true unshifted high failure forcing is dominated by h=1 -/
namespace SuperPolyChar2.Part55OrdinaryCalibrationForcing
open Finset Polynomial
open Part55OrdinaryCalibrationWalk Part55OrdinaryCalibrationPair
open Part55OrdinaryCalibrationWindow Part55OrdinaryCalibrationRecurrence
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

def force₀ (w : ℕ) (i : State K) : ℝ :=
  ∑ p∈(highs w i.P).filter (fun p=>¬ (3*p.natDegree < i.R)),wt₀ i.P p

theorem force₀_nonneg (w : ℕ) (i : State K) : 0≤force₀ w i := by
  apply sum_nonneg
  intro p hp
  exact selection_nonneg i p (in_highs (mem_filter.mp hp).1).1

theorem force₀_le_shifted {w : ℕ} (w2 : 2≤w) (i : State K) :
    force₀ w i ≤ Part55OrdinaryRIFailureActual.force w i.R (i.P.filter keep) := by
  have eq : highs w i.P = Part55OrdinaryRIActualRecurrence.highs w (i.P.filter keep) := by
    ext p
    unfold highs Part55OrdinaryRIActualRecurrence.highs
    simp only [mem_filter,List.mem_toFinset,List.mem_filter]
    constructor
    · rintro ⟨hp,hw⟩
      exact ⟨List.mem_filter.mp (high_child i.window i.sorted hp (w2.trans hw)).1,hw⟩
    · rintro ⟨⟨hp,_⟩,hw⟩
      exact ⟨hp,hw⟩
  unfold force₀ Part55OrdinaryRIFailureActual.force
  rw [←eq]
  apply sum_le_sum
  intro p hp
  obtain ⟨hm,hw⟩ := in_highs (mem_filter.mp hp).1
  exact wt₀_le_shifted i.window i.sorted hm (w2.trans hw)

theorem force₀_weighted_bound {w : ℕ} (w2 : 2≤w) :
    ∃ A : ℝ, 0≤A ∧ ∀ i : State K,
      Real.exp ((i.R:ℝ)/i.z)*force₀ w i≤A := by
  obtain ⟨A,a0,H⟩ := Part55OrdinaryRIFailureActual.force_weighted_bound (1:K[X]) one_ne_zero w
  refine ⟨A,a0,fun i=>?_⟩
  exact (mul_le_mul_of_nonneg_left (force₀_le_shifted w2 i) (Real.exp_pos _).le).trans
    (H i.z i.R i.zpos i.domain _ (i.distinct.filter _) (i.sorted.sublist List.filter_sublist)
      (filter_window i.window))

end
end SuperPolyChar2.Part55OrdinaryCalibrationForcing
#print axioms SuperPolyChar2.Part55OrdinaryCalibrationForcing.force₀_weighted_bound

