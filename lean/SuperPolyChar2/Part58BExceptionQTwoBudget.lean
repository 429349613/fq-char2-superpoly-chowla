import SuperPolyChar2.Part58BExceptionQTwo
import SuperPolyChar2.Part58BExceptionBudget

/-! # Part 58B: unconditional weighted negligibility of both Q₂ screens

The counts include every shifted product in the ordered complementary
range, not just coprime or previously sifted rows. The shift is any fixed
nonzero binary polynomial; no distribution or cancellation input is used.
-/

namespace SuperPolyChar2.Part58BExceptions

open Polynomial Filter Char2Chowla.Part27a1 Part58BExceptionQTwo
open scoped Classical Topology
noncomputable section

private abbrev BPoly := (ZMod 2)[X]

def qTwoRange (n i j : ℕ) : Prop :=
  i ≤ j ∧ j < n - 9*n/20 ∧ 1000*(i+j) ≤ 969*n

def qTwoZeroBlock (H : BPoly) (n i j : ℕ) : ℝ :=
  if qTwoRange n i j then (screenCount n i j H (· = 0) : ℝ) else 0

def qTwoPowerfulBlock (H : BPoly) (n i j : ℕ) : ℝ :=
  if qTwoRange n i j then
    (screenCount n i j H (fun w => w ≠ 0 ∧ (n-i-j)/40000 ≤ (sqfullPartK w).natDegree) : ℝ)
  else 0

private def qRate : ℝ := (2:ℝ)^(-1/4000000 : ℝ)

private theorem normalized_q_count {n i c s C d : ℕ}
    (hi : i ≤ n) (hs : n ≤ 4000000*s)
    (h : c * 2^s ≤ (i/2+1)*(C*2^(n+d))) :
    (c:ℝ) / (2:ℝ)^n ≤ ((C:ℝ)*2^d)*((n:ℝ)+1)^1*qRate^n := by
  have rate : (1:ℝ) ≤ qRate^n*2^s := by
    have hs' : (n:ℝ) ≤ 4000000*(s:ℝ) := by exact_mod_cast hs
    unfold qRate
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), ← Real.rpow_natCast (2:ℝ) s,
      ← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact Real.one_le_rpow (by norm_num) (by linarith)
  have hc : (c:ℝ) * 2^s ≤ ((n:ℝ)+1)*((C:ℝ)*2^(n+d)) := by
    exact_mod_cast h.trans (Nat.mul_le_mul_right _ (by omega : i/2+1 ≤ n+1))
  rw [div_le_iff₀ (by positivity), pow_one]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<2^s)
  refine hc.trans ?_
  calc
    _ ≤ ((n:ℝ)+1)*((C:ℝ)*2^(n+d)) * (qRate^n * 2^s) :=
      le_mul_of_one_le_right (by positivity) rate
    _ = _ := by rw [pow_add]; ring

theorem weighted_QTwo_zero {H : BPoly} (hh : H ≠ 0) :
    Tendsto (fun n : ℕ => blockMass (qTwoZeroBlock H) n / (2:ℝ)^n) atTop (𝓝 0) := by
  have r0 : 0 < qRate := by unfold qRate; positivity
  have r1 : qRate < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  apply weighted_exception_budget (C := 1*2^H.natDegree) r0.le r1 1
  · intro n i j
    unfold qTwoZeroBlock
    split <;> positivity
  filter_upwards [eventually_ge_atTop (8000000:ℕ)] with n hn
  intro i hi j _
  unfold qTwoZeroBlock
  split
  · rename_i hr
    obtain ⟨hij,_,hr⟩ := hr
    have hc := QTwo_zero hh hij (by omega : i+j ≤ n)
    have hu := normalized_q_count (C:=1) (d:=H.natDegree) hi
      (by omega : n ≤ 4000000*((n-j+i)/2)) (by simpa only [one_mul] using hc :
        screenCount n i j H (· = 0) * 2^((n-j+i)/2) ≤ (i/2+1)*(1*2^(n+H.natDegree)))
    simpa only [Nat.cast_one] using hu
  · rw [zero_div]; positivity

theorem weighted_QTwo_powerful {H : BPoly} (hh : H ≠ 0) :
    Tendsto (fun n : ℕ => blockMass (qTwoPowerfulBlock H) n / (2:ℝ)^n) atTop (𝓝 0) := by
  have r0 : 0 < qRate := by unfold qRate; positivity
  have r1 : qRate < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  apply weighted_exception_budget (C := 8*2^H.natDegree) r0.le r1 1
  · intro n i j
    unfold qTwoPowerfulBlock
    split <;> positivity
  filter_upwards [eventually_ge_atTop (8000000:ℕ)] with n hn
  intro i hi j _
  unfold qTwoPowerfulBlock
  split
  · rename_i hr
    obtain ⟨hij,_,hr⟩ := hr
    have hc := QTwo_powerful hh hij (by omega : i+j ≤ n) ((n-i-j)/40000)
    have hu := normalized_q_count hi
      (by omega : n ≤ 4000000*(((n-i-j)/40000+1)/2)) hc
    simpa only [Nat.cast_ofNat] using hu
  · rw [zero_div]; positivity

end
end SuperPolyChar2.Part58BExceptions

#print axioms SuperPolyChar2.Part58BExceptions.weighted_QTwo_zero
#print axioms SuperPolyChar2.Part58BExceptions.weighted_QTwo_powerful
