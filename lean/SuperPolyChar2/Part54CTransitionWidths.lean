import SuperPolyChar2.Part54CScheduledTransition
import SuperPolyChar2.Part49eElementaryPrimeShifts

namespace SuperPolyChar2.Part54CTransitionWidths
open Polynomial Char2Chowla.Part27a1 Char2Chowla.Part27b2A
variable {K : Type*} [Field K] [Fintype K]

open Filter Part49c
open scoped Topology

theorem stripWidth_small (h : K[X]) :
    Tendsto (fun n : ℕ => ((n/2-topMark (qK K) h.natDegree n+1 : ℕ) : ℝ) / n)
      atTop (𝓝 0) := by
  obtain ⟨C,_,G⟩ := fast_geometry (q:=qK K) Fintype.one_lt_card h.natDegree
  have Z := (Part49e.fast_rate_zero.const_mul C).add
    (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ))
  rw [mul_zero,add_zero] at Z
  apply squeeze_zero' (Eventually.of_forall fun n => by positivity) _ Z
  filter_upwards [G,eventually_gt_atTop (0:ℕ)] with n W hp
  have hN : (0:ℝ)<n := by exact_mod_cast hp
  rw [Nat.cast_add,Nat.cast_one,add_div]
  exact add_le_add W.2.2.2.2.2.2.2.1 le_rfl

theorem tripleWidth_small :
    Tendsto (fun n : ℕ => ((n/3-Part47f.roughCut n+1 : ℕ) : ℝ) / n)
      atTop (𝓝 0) := by
  have H := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have Z := (tendsto_inv_atTop_zero.comp H).add
    (tendsto_const_div_atTop_nhds_zero_nat (6:ℝ))
  rw [zero_add] at Z
  apply squeeze_zero' (Eventually.of_forall fun n => by positivity) _ Z
  filter_upwards [Part47f.cutoff_geometry (C:=0) le_rfl,eventually_gt_atTop (0:ℕ)] with n W hp
  have hN : (0:ℝ)<n := by exact_mod_cast hp
  have w := W.2.2.2.2.2.2.2.2.1
  have b : n/3-Part47f.roughCut n+1 ≤ n.sqrt+6 := by omega
  have sq : ((n.sqrt:ℝ))^2 ≤ n := by exact_mod_cast (by simpa only [sq] using Nat.sqrt_le n)
  have root : (n.sqrt:ℝ) ≤ Real.sqrt (n:ℝ) :=
    le_of_sq_le_sq (by simpa only [Real.sq_sqrt hN.le] using sq) (Real.sqrt_nonneg _)
  have rpos : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.2 hN
  calc
    _ ≤ (Real.sqrt (n:ℝ)+6)/n :=
      div_le_div_of_nonneg_right ((by exact_mod_cast b :
        (((n/3-Part47f.roughCut n+1 : ℕ):ℝ)) ≤ (n.sqrt:ℝ)+6).trans (add_le_add root le_rfl)) hN.le
    _ = (Real.sqrt (n:ℝ))⁻¹ + 6/n := by
      rw [add_div]
      congr 1
      have E := Real.sq_sqrt hN.le
      field_simp
      nlinarith only [E]

end SuperPolyChar2.Part54CTransitionWidths
#print axioms SuperPolyChar2.Part54CTransitionWidths.stripWidth_small
#print axioms SuperPolyChar2.Part54CTransitionWidths.tripleWidth_small
