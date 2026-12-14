import SuperPolyChar2.Part63S94SpliceCaseOne
import SuperPolyChar2.Part63S94Ch2Euler

/-! S94 actual compact-channel interfaces. The native Ch2 main term is
proved and used. Ch1 ideal Euler evaluation is not substituted for its
actual CRT/corner comparison, and Ch3 uses the actual divisor collar. -/

namespace SuperPolyChar2.Part63.S94Splice
open Polynomial Finset Filter Part46f Part46h1 Char2Chowla.Part27a1
open scoped Classical Topology
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK

def Ch1ActualLimit (K : Type*) [Field K] [Fintype K] [CharP K 2] : Prop :=
  ∀ x : ℝ, 20000<x → ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop,
    ∀ h : K[X], MovingPrimePower.Admissible n h →
      dist (movingGatedBracket n h
          (movingSmoothDivisor n (s86SmoothDegreeWeight x n))
          (movingSmoothDivisor n (s86SmoothDegreeWeight x n)) /
        s86MovingScale n h) 1 < ε

/-- The zero-main-term true divisor product left in Ch3 after the
already formalized Ch1 minus Ch2 identity. -/
def Ch3ActualRemainder (K : Type*) [Field K] [Fintype K] [CharP K 2] : Prop :=
  ∀ x : ℝ, 20000<x → ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop,
    ∀ h : K[X], MovingPrimePower.Admissible n h →
      |movingGatedBracket n h
          (movingSmoothDivisor n (s86SmoothDegreeWeight x n))
          (movingSmoothDivisor n (hWeight x n))| / s86MovingScale n h < ε

def SignedBoxActualLimit (K : Type*) [Field K] [Fintype K] [CharP K 2] : Prop :=
  ∀ x : ℝ, 20000<x → ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop,
    ∀ h : K[X], MovingPrimePower.Admissible n h →
      |movingGatedBracket n h
          (movingSmoothCofactor n (s86SmoothDegreeWeight x n))
          (movingSmoothCofactor n (s86SmoothDegreeWeight x n))| /
        s86MovingScale n h < ε

private theorem actual_divisor_ch3 {x : ℝ} {n : ℕ} (hn : 0<n) {h : K[X]} (hh : h.degree<n) :
    movingGatedBracket n h (movingSmoothDivisor n (s86SmoothDegreeWeight x n))
      (movingSmoothCollar n (s86SmoothDegreeWeight x n)) =
    movingGatedBracket n h (movingSmoothDivisor n (s86SmoothDegreeWeight x n))
      (movingSmoothDivisor n (hWeight x n)) := by
  unfold movingGatedBracket
  apply sum_congr rfl
  intro F _
  have hf : F.val+h∈monics K n := MovingPrimePower.shift_mem hh (mem_monic_layer.mpr F.prop)
  rw [actual_divisor_collar x hn hf]

private theorem four_abs (a b c d : ℝ) :
    |2*a - b - 2*c + d| ≤ 2*|a|+|b|+2*|c|+|d| := by
  have h₁ := abs_add_le (2*a - b - 2*c) d
  have h₂ : |2*a-b-2*c|≤|2*a-b|+|2*c| := by simpa using abs_sub_le (2*a-b) 0 (2*c)
  have h₃ : |2*a-b|≤|2*a|+|b| := by simpa using abs_sub_le (2*a) 0 b
  have h₄ (x : ℝ) : |2*x|=2*|x| := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [h₄] at h₂ h₃
  linarith only [h₁,h₂,h₃]

theorem actual_compact_from_channels (H1 : Ch1ActualLimit K) (H3 : Ch3ActualRemainder K)
    (Hbox : SignedBoxActualLimit K) :
    ∀ x : ℝ, 20000<x → ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop,
      ∀ h : K[X], MovingPrimePower.Admissible n h →
        dist (s86MovingCompact x n h / s86MovingScale n h) 1 < ε := by
  intro x hx ε e0
  have f0 : 0<ε/8 := by positivity
  have x12 : 12≤x := (by norm_num : (12:ℝ)≤20000).trans hx.le
  filter_upwards [H1 x hx _ f0, ch2_actual_singular_relative_uniform (K:=K) x12 _ f0,
    H3 x hx _ f0, Hbox x hx _ f0, eventually_ge_atTop (1:ℕ)] with n h1 h2 h3 h4 hn
  intro h ha
  let S := s86MovingScale n h
  let w := s86SmoothDegreeWeight x n
  let Md := movingSmoothDivisor (K:=K) n w
  let Mg := movingSmoothCofactor (K:=K) n w
  let B := movingGatedBracket n h
  let a := B Md movingLambda/S-1
  let b := B Md Md/S-1
  let c := B Md (movingSmoothDivisor n (hWeight x n))/S
  let d := B Mg Mg/S
  have sp : 0<S := scale_pos ha
  have C : s86MovingCompact x n h / S - 1 = 2*a-b-2*c+d := by
    rw [s94_smooth_compact_channels x hn ha.2.1]
    change (2*B Md movingLambda-B Md Md-2*B Md (movingSmoothCollar n w)+B Mg Mg)/S-1 = _
    rw [show B Md (movingSmoothCollar n w)=B Md (movingSmoothDivisor n (hWeight x n)) from
      actual_divisor_ch3 hn ha.2.1]
    unfold a b c d
    ring
  have ea : |a|<ε/8 := by simpa only [Real.dist_eq,a,B,Md,w,S,s86MovingScale] using h2 h ha
  have eb : |b|<ε/8 := by simpa only [Real.dist_eq] using h1 h ha
  have ec : |c|<ε/8 := by unfold c; rw [abs_div,abs_of_pos sp]; exact h3 h ha
  have ed : |d|<ε/8 := by unfold d; rw [abs_div,abs_of_pos sp]; exact h4 h ha
  rw [Real.dist_eq,C]
  exact (four_abs a b c d).trans_lt (by linarith only [ea,eb,ec,ed,e0])

/-- Full formal assembly, with only the outstanding concrete arithmetic
interfaces exposed. None of those interfaces is assumed to hold globally. -/
theorem eventual_moving_twins_of_actual_channels
    (H1 : Ch1ActualLimit K) (H3 : Ch3ActualRemainder K) (Hbox : SignedBoxActualLimit K)
    (HT : TupleFamilyEstimate K) (HS : DivisorShellEstimate K) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ h : K[X], MovingPrimePower.Admissible n h →
      ∃ P Q : K[X], P.Monic ∧ P.natDegree = n ∧ Irreducible P ∧
        Q.Monic ∧ Q.natDegree = n ∧ Irreducible Q ∧ P ≠ Q ∧ Q = P+h ∧ P+Q = h :=
  moving_eventually_pairs_of_s86
    (moving_estimates_of_splice (actual_compact_from_channels H1 H3 Hbox) (caseOne_of_tupleFamily HT) HS)

end
end SuperPolyChar2.Part63.S94Splice

#print axioms SuperPolyChar2.Part63.S94Splice.actual_compact_from_channels
#print axioms SuperPolyChar2.Part63.S94Splice.eventual_moving_twins_of_actual_channels

