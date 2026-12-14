import SuperPolyChar2.Part64AssemblyLimit
import SuperPolyChar2.Part64AssemblyShell

/-! Quantitative outer collar comparison from the two genuine fixed
cofactor terms. The seven divisor terms vanish for each fixed cutoff. -/
namespace SuperPolyChar2.Part64

open Polynomial Filter Part63
open scoped Classical Topology
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

def CriticalCollarBound (K : Type*) [Field K] [Fintype K] [CharP K 2] : Prop :=
  ∃ C : ℝ, ∀ x : ℝ, 20000 < x → ∀ᶠ n : ℕ in atTop, ∀ H : K[X], Admissible n H →
    |criticalLeft x n H| / scale n H + |criticalRight x n H| / scale n H ≤ C * smoothCollarRate x

private theorem subnorm (a b : ℝ) : |a-b| ≤ |a|+|b| := by
  simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le a 0 b

theorem unequal_shell_limit (x : ℝ) (hx : 20000 < x) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ H : K[X], Admissible n H →
      |unequalDivisorShell x n H / scale n H| < ε := by
  have hp : 0 < ε/8 := by positivity
  filter_upwards [
    unequal_collar_left (K:=K) .fixed x hx _ hp, unequal_collar_left (K:=K) .rem x hx _ hp,
    unequal_collar_left (K:=K) .rev x hx _ hp, unequal_collar_right (K:=K) .fixed x hx _ hp,
    unequal_collar_right (K:=K) .rem x hx _ hp, unequal_collar_right (K:=K) .rev x hx _ hp,
    unequal_collar_left (K:=K) .collar x hx _ hp]
    with n h₁ h₂ h₃ h₄ h₅ h₆ h₇
  intro H ha
  let s := scale n H
  let a := divisorPair x n H .collar .fixed / s
  let b := divisorPair x n H .collar .rem / s
  let c := divisorPair x n H .collar .rev / s
  let d := divisorPair x n H .fixed .collar / s
  let e := divisorPair x n H .rem .collar / s
  let f := divisorPair x n H .rev .collar / s
  let g := divisorPair x n H .collar .collar / s
  have ea : |a| < ε/8 := by simpa only [a,s,divisorPair,Real.dist_eq,sub_zero] using h₁ H ha
  have eb : |b| < ε/8 := by simpa only [b,s,divisorPair,Real.dist_eq,sub_zero] using h₂ H ha
  have ec : |c| < ε/8 := by simpa only [c,s,divisorPair,Real.dist_eq,sub_zero] using h₃ H ha
  have ed : |d| < ε/8 := by simpa only [d,s,divisorPair,Real.dist_eq,sub_zero] using h₄ H ha
  have ee : |e| < ε/8 := by simpa only [e,s,divisorPair,Real.dist_eq,sub_zero] using h₅ H ha
  have ef : |f| < ε/8 := by simpa only [f,s,divisorPair,Real.dist_eq,sub_zero] using h₆ H ha
  have eg : |g| < ε/8 := by simpa only [g,s,divisorPair,Real.dist_eq,sub_zero] using h₇ H ha
  have hi : unequalDivisorShell x n H / s = a+b-c+d+e-f+g := by
    simp only [unequalDivisorShell,a,b,c,d,e,f,g,add_div,sub_div]
  change |unequalDivisorShell x n H / s| < ε
  rw [hi]
  have h₁ := abs_add_le a b
  have h₂ := subnorm (a+b) c
  have h₃ := abs_add_le (a+b-c) d
  have h₄ := abs_add_le (a+b-c+d) e
  have h₅ := subnorm (a+b-c+d+e) f
  have h₆ := abs_add_le (a+b-c+d+e-f) g
  linarith only [ea,eb,ec,ed,ee,ef,eg,h₁,h₂,h₃,h₄,h₅,h₆,he]

theorem collar_comparison_of_bound (hc : CriticalCollarBound K) : CollarComparison K := by
  obtain ⟨C,hC⟩ := hc
  refine ⟨C+1, fun x hx => ?_⟩
  have hpos : 0 < smoothCollarRate x :=
    div_pos (Real.log_pos ((show (1:ℝ) ≤ 20000 by norm_num).trans_lt hx))
      (Real.rpow_pos_of_pos ((show (0:ℝ) ≤ 20000 by norm_num).trans_lt hx) _)
  filter_upwards [hC x hx, unequal_shell_limit (K:=K) x hx hpos, eventually_gt_atTop (1:ℕ)]
    with n hc' hs hn
  intro H ha
  have hq := goldbach_scale_pos ha
  rw [Real.dist_eq, ← sub_div, unequal_exact_gap x hn ha, add_div, sub_div, neg_div]
  calc
    _ ≤ |- (criticalLeft x n H / scale n H) - criticalRight x n H / scale n H| +
        |unequalDivisorShell x n H / scale n H| := abs_add_le _ _
    _ ≤ |criticalLeft x n H| / scale n H +
        |criticalRight x n H| / scale n H + |unequalDivisorShell x n H / scale n H| := by
      have u := subnorm (-(criticalLeft x n H / scale n H)) (criticalRight x n H / scale n H)
      rw [abs_neg, abs_div, abs_div, abs_of_pos hq] at u
      exact add_le_add_left u _
    _ ≤ (C+1) * smoothCollarRate x := by
      rw [add_mul,one_mul]
      exact add_le_add (hc' H ha) (hs H ha).le

end
end SuperPolyChar2.Part64

#print axioms SuperPolyChar2.Part64.unequal_shell_limit
#print axioms SuperPolyChar2.Part64.collar_comparison_of_bound

