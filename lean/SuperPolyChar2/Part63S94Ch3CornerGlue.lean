import SuperPolyChar2.Part63S94Ch3Limits

/-! Exact moving corner window for Ch3 and a single assembly of the three
remaining splice corner estimates. Splice 1 is already unconditional. -/

namespace SuperPolyChar2.Part63.S94Ch3
open Polynomial Finset Filter S94Splice
open scoped Classical Topology
noncomputable section

theorem ch3_corner_window {x : ℝ} (hx : 20000<x) {n i j : ℕ} (hn : 0<n) (hi : i≤n)
    (hH : hWeight x n i≠0) (hw : s86SmoothDegreeWeight x n j≠0)
    (hc : n < i + j + n/2500) :
    ((4999:ℝ)/10000 < (i:ℝ)/n ∧ (i:ℝ)/n < 5001/10000) ∧
    ((4995:ℝ)/10000 < (j:ℝ)/n ∧ (j:ℝ)/n < 1/2) := by
  have n0 : 0<(n:ℝ) := by exact_mod_cast hn
  have H := hWeight_support hx hn hi hH
  have ti := (div_lt_iff₀ n0).mp H.2
  have t : (2500:ℝ)*(n/2500:ℕ)≤n := by exact_mod_cast (show 2500*(n/2500)≤n by omega)
  have c : (n:ℝ)<(i:ℝ)+j+(n/2500:ℕ) := by exact_mod_cast hc
  refine ⟨H,?_⟩
  constructor
  · apply (lt_div_iff₀ n0).mpr
    linarith only [ti,t,c]
  · by_contra! jn
    have a := (le_div_iff₀ n0).mp jn
    apply hw
    unfold s86SmoothDegreeWeight halfWeight
    rw [max_eq_left (by linarith only [a] : (n:ℝ)/2-j≤0),zero_mul]

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

private theorem shell_abs (a b c d : ℝ) :
    |2*a+2*b-2*c+d|≤2*|a|+2*|b|+2*|c|+|d| := by
  have h1 := abs_add_le (2*a+2*b-2*c) d
  have h2 : |2*a+2*b-2*c|≤|2*a+2*b|+|2*c| := by simpa using abs_sub_le (2*a+2*b) 0 (2*c)
  have h3 := abs_add_le (2*a) (2*b)
  have A (v : ℝ) : |2*v|=2*|v| := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [A] at h2
  rw [A,A] at h3
  linarith only [h1,h2,h3]

/-- The exact three outstanding H×u, H×reverse(u), H×H corner inputs
suffice for the four-term outer shell. No ideal mass is re-inserted as
an unproved premise. -/
theorem divisor_shell_of_signed_corners
    (Hu : CornerEstimate K uWeight)
    (Hr : CornerEstimate K (fun x n => reverseWeight n (uWeight x n)))
    (HH : CornerEstimate K hWeight) : DivisorShellEstimate K := by
  have H1 := pure_splice_g (K:=K)
  have H2 := paired_of_corner uWeight (fun x _ _ hn => companion_u x hn) Hu
  have H3 := paired_of_corner (fun x n => reverseWeight n (uWeight x n))
    (fun _ hx _ hn => companion_reverse_u hx hn) Hr
  have H4 := paired_of_corner hWeight (fun _ hx _ hn => companion_H hx hn) HH
  intro x hx ε ε0
  have e : 0<ε/8 := by positivity
  filter_upwards [H1 x hx (ε/8) e,H2 x hx (ε/8) e,H3 x hx (ε/8) e,H4 x hx (ε/8) e]
    with n Z1 Z2 Z3 Z4
  intro h ha
  let S := s86MovingScale n h
  let A := movingSmoothDivisor (K:=K) n (hWeight x n)
  let B := movingGatedBracket n h A
  let a := B (movingSmoothDivisor n (gWeight n))/S
  let b := B (movingSmoothDivisor n (uWeight x n))/S
  let c := B (movingSmoothDivisor n (reverseWeight n (uWeight x n)))/S
  let d := B A/S
  have s0 : 0<S := scale_pos ha
  have b1 : |a|<ε/8 := by unfold a; rw [abs_div,abs_of_pos s0]; exact Z1 h ha
  have b2 : |b|<ε/8 := by unfold b; rw [abs_div,abs_of_pos s0]; exact Z2 h ha
  have b3 : |c|<ε/8 := by unfold c; rw [abs_div,abs_of_pos s0]; exact Z3 h ha
  have b4 : |d|<ε/8 := by unfold d; rw [abs_div,abs_of_pos s0]; exact Z4 h ha
  have E : divisorShell x n h / S = 2*a+2*b-2*c+d := by
    unfold divisorShell a b c d B A
    ring
  calc
    _ = |divisorShell x n h/S| := by rw [abs_div,abs_of_pos s0]
    _ ≤ _ := by
      rw [E]
      exact (shell_abs a b c d).trans (by linarith only [b1,b2,b3,b4,ε0])

end
end SuperPolyChar2.Part63.S94Ch3

#print axioms SuperPolyChar2.Part63.S94Ch3.ch3_corner_window
#print axioms SuperPolyChar2.Part63.S94Ch3.divisor_shell_of_signed_corners

