import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The deterministic concentration reduction for the centered rough ratio -/
namespace SuperPolyChar2.Part53RatioConcentration
open Finset
open scoped Classical
variable {α : Type*}

theorem bad_count (A : Finset α) (N D D₀ : α→ℝ) (c d ε : ℝ)
    (dp : 0<d) (ep : 0<ε) (floor : ∀ h∈A,d≤D₀ h) :
    ((A.filter (fun h => D h≤0 ∨ ε < |N h/D h-c|)).card:ℝ) ≤
      ∑ h∈A, (4*(D h-D₀ h)^2/d^2 + 4*(N h-c*D h)^2/(ε*d)^2) := by
  classical
  let bad (h : α) := D h≤0 ∨ ε < |N h/D h-c|
  rw [←sum_boole]
  apply sum_le_sum
  intro h hh
  have Dfloor := floor h hh
  have E1 : 0≤4*(D h-D₀ h)^2/d^2 := by positivity
  have E2 : 0≤4*(N h-c*D h)^2/(ε*d)^2 := by positivity
  by_cases H : bad h
  · rw [ite_eq_left H]
    by_cases hD : D h≤d/2
    · have absdiff : d/2≤|D h-D₀ h| := (by linarith : d/2≤-(D h-D₀ h)).trans (neg_le_abs _)
      have Hsq := pow_le_pow_left₀ (show 0≤d/2 by positivity) absdiff 2
      rw [sq_abs] at Hsq
      refine (show (1:ℝ)≤4*(D h-D₀ h)^2/d^2 from ?_).trans (le_add_of_nonneg_right E2)
      apply (le_div_iff₀ (by positivity : 0<d^2)).mpr
      nlinarith only [Hsq]
    · have Dpos : 0<D h := by linarith
      have rat : ε < |N h/D h-c| := H.resolve_left (by linarith)
      rw [show N h/D h-c=(N h-c*D h)/D h by field_simp [Dpos.ne']] at rat
      rw [abs_div,abs_of_pos Dpos] at rat
      have G := (lt_div_iff₀ Dpos).mp rat
      have K : ε*d/2≤|N h-c*D h| := by
        nlinarith only [G,mul_lt_mul_of_pos_left (lt_of_not_ge hD) ep]
      have Hsq := pow_le_pow_left₀ (show 0≤ε*d/2 by positivity) K 2
      rw [sq_abs] at Hsq
      refine (show (1:ℝ)≤4*(N h-c*D h)^2/(ε*d)^2 from ?_).trans (le_add_of_nonneg_left E1)
      apply (le_div_iff₀ (by positivity : 0<(ε*d)^2)).mpr
      nlinarith only [Hsq]
  · rw [ite_eq_right H]
    exact add_nonneg E1 E2

end SuperPolyChar2.Part53RatioConcentration
#print axioms SuperPolyChar2.Part53RatioConcentration.bad_count

