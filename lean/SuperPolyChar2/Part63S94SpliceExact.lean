import SuperPolyChar2.Part63S86CaseTwoGatedBridge
import SuperPolyChar2.Part63S94CompactDominance

/-! S94 §1.3, exact splice algebra (no analytic cancellation is assumed).
The cofactor of the prescribed fixed weight is the Case 2 Gamma, not the
cofactor of the x-dependent weight. All other terms are divisor pairs. -/

namespace SuperPolyChar2.Part63.S94Splice
open Polynomial Finset Part46f Part46h1 Char2Chowla.Part27a1 Char2Chowla.Part27b2A Part36b1b
open S86CaseTwo
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeMonicDegK

def gWeight (n d : ℕ) : ℝ := (n:ℝ)*splice ((d:ℝ)/n)
def uWeight (x : ℝ) (n d : ℕ) : ℝ := s86SmoothDegreeWeight x n d - gWeight n d
def hWeight (x : ℝ) (n d : ℕ) : ℝ := (n:ℝ)*S86.kernel x n d
def reverseWeight (n : ℕ) (w : ℕ → ℝ) (d : ℕ) : ℝ := w (n-d)

theorem cofactor_eq_divisor_reverse (n : ℕ) (w : ℕ → ℝ) (F : K[X]) :
    movingSmoothCofactor n w F = movingSmoothDivisor n (reverseWeight n w) F := by
  unfold movingSmoothCofactor movingSmoothDivisor reverseWeight
  apply sum_bij (fun d _ => n-d)
  · intro d hd
    have := mem_range.mp hd
    exact mem_range.mpr (by omega)
  · intro i hi j hj eq
    have := mem_range.mp hi
    have := mem_range.mp hj
    omega
  · intro d hd
    have := mem_range.mp hd
    exact ⟨n-d,mem_range.mpr (by omega),by omega⟩
  · intro d hd
    have := mem_range.mp hd
    rw [show n-(n-d)=d by omega]

theorem actual_fixedGamma (n : ℕ) (hn : 0<n) {F : K[X]} (hF : F∈monics K n) :
    movingSmoothCofactor n (gWeight n) F = fixedGammaUnnormalized n F := by
  have n0 : 0<(n:ℝ) := by exact_mod_cast hn
  have hM := mem_monic_layer.mp hF
  rw [cofactor_eq_divisor_reverse, movingSmoothDivisor, S86.weighted_rows _ hF,
    fixedGammaUnnormalized, fixedGamma, mul_sum]
  apply sum_congr rfl
  intro D hD
  have dd : D.natDegree ≤ n := hM.2 ▸
    natDegree_le_of_dvd ((mem_monicDivisorsK hM.1.ne_zero).mp hD).2 hM.1.ne_zero
  have eq : ((n-D.natDegree : ℕ):ℝ)/n = 1-(D.natDegree:ℝ)/n := by
    rw [Nat.cast_sub dd, sub_div, div_self n0.ne']
  unfold reverseWeight gWeight
  rw [eq]
  ring

theorem actual_divisor_collar (x : ℝ) {n : ℕ} (hn : 0<n) {F : K[X]} (hF : F∈monics K n) :
    movingSmoothCollar n (s86SmoothDegreeWeight x n) F =
      movingSmoothDivisor n (hWeight x n) F := by
  rw [S86.actual_collar x hn hF]
  unfold S86.profile movingSmoothDivisor
  rw [S86.weighted_rows _ hF, mul_sum]
  simp only [zero_add, hWeight]
  apply sum_congr rfl
  intro D _
  ring

theorem fixed_low_splice (x : ℝ) (n : ℕ) (F : K[X]) :
    movingSmoothWeight n (s86SmoothDegreeWeight x n) F =
      movingSmoothDivisor n (gWeight n) F - movingSmoothCofactor n (gWeight n) F +
      movingSmoothDivisor n (uWeight x n) F - movingSmoothCofactor n (uWeight x n) F := by
  rw [movingSmoothWeight_eq_sub]
  unfold movingSmoothDivisor movingSmoothCofactor uWeight
  simp only [sub_mul, sum_sub_distrib]
  ring

private theorem bracket_congr_left {n : ℕ} {h : K[X]} {A A' : K[X]→ℝ} (B : K[X]→ℝ)
    (hA : ∀ F∈monics K n, A F = A' F) :
    movingGatedBracket n h A B = movingGatedBracket n h A' B := by
  unfold movingGatedBracket
  apply sum_congr rfl
  intro F _
  rw [hA F.val (mem_monic_layer.mpr F.prop)]

private theorem bracket_right_four (n : ℕ) (h : K[X])
    (H A B C D : K[X]→ℝ) :
    movingGatedBracket n h H (fun F => A F-B F+C F-D F) =
      movingGatedBracket n h H A - movingGatedBracket n h H B +
        movingGatedBracket n h H C - movingGatedBracket n h H D := by
  unfold movingGatedBracket
  simp only [←sum_sub_distrib, ←sum_add_distrib]
  apply sum_congr rfl
  intro F _
  by_cases t : IsCoprime h F.val
  · simp only [t,ite_true]
    ring
  · simp [t]

variable [CharP K 2]

private theorem bracket_congr_right {n : ℕ} {h : K[X]} (hh : h.degree<n)
    (A : K[X]→ℝ) {B B' : K[X]→ℝ} (hB : ∀ F∈monics K n, B F = B' F) :
    movingGatedBracket n h A B = movingGatedBracket n h A B' := by
  unfold movingGatedBracket
  apply sum_congr rfl
  intro F _
  have hf : F.val+h∈monics K n := MovingPrimePower.shift_mem hh (mem_monic_layer.mpr F.prop)
  rw [hB _ hf]

theorem actual_difference_two (x : ℝ) {n : ℕ} (hn : 0<n) {h : K[X]} (hh : h.degree<n) :
    let V := movingSmoothWeight (K:=K) n (s86SmoothDegreeWeight x n)
    let H := movingSmoothCollar (K:=K) n (s86SmoothDegreeWeight x n)
    MovingPrimePower.gated n h - s86MovingCompact x n h =
      2*movingGatedBracket n h H V + movingGatedBracket n h H H := by
  dsimp only
  rw [moving_gated_eq_actual, s86MovingCompact]
  let V := movingSmoothWeight (K:=K) n (s86SmoothDegreeWeight x n)
  let H := movingSmoothCollar (K:=K) n (s86SmoothDegreeWeight x n)
  change movingGatedBracket n h movingLambda movingLambda - movingGatedBracket n h V V =
    2*movingGatedBracket n h H V + movingGatedBracket n h H H
  have three : movingGatedBracket n h movingLambda movingLambda - movingGatedBracket n h V V =
      movingGatedBracket n h V H + movingGatedBracket n h H V + movingGatedBracket n h H H := by
    unfold movingGatedBracket
    rw [←sum_sub_distrib,←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro F _
    have hf : F.val∈monics K n := mem_monic_layer.mpr F.prop
    have hg : F.val+h∈monics K n := MovingPrimePower.shift_mem hh hf
    by_cases g : IsCoprime h F.val
    · simp only [g,ite_true]
      rw [movingSmoothWeight_complement hn hf (s86SmoothDegreeWeight x n),
        movingSmoothWeight_complement hn hg (s86SmoothDegreeWeight x n)]
      change (V F.val + H F.val) * (V (F.val+h) + H (F.val+h)) - V F.val * V (F.val+h) =
        V F.val * H (F.val+h) + H F.val * V (F.val+h) + H F.val * H (F.val+h)
      ring
    · simp [g]
  rw [three,movingGatedBracket_comm hh V H]
  ring

/-- The four exact divisor-pair splice remainders. The third is a divisor
row with the reversed difference of weights, not a cofactor hypothesis. -/
def divisorShell (x : ℝ) (n : ℕ) (h : K[X]) : ℝ :=
  let A := movingSmoothDivisor n (hWeight x n)
  2*movingGatedBracket n h A (movingSmoothDivisor n (gWeight n)) +
  2*movingGatedBracket n h A (movingSmoothDivisor n (uWeight x n)) -
  2*movingGatedBracket n h A (movingSmoothDivisor n (reverseWeight n (uWeight x n))) +
    movingGatedBracket n h A A

/-- Exact gap between actual gated Mangoldt mass and the compact part.
Only one term requires S86 Case 1 / Case 2, with the fixed real splice. -/
theorem actual_splice (x : ℝ) {n : ℕ} (hn : 0<n) {h : K[X]} (hh : h.degree<n) :
    MovingPrimePower.gated n h - s86MovingCompact x n h =
      -2 * movingGatedBracket n h
        (movingSmoothCollar n (s86SmoothDegreeWeight x n)) (fixedGammaUnnormalized n) +
      divisorShell x n h := by
  rw [actual_difference_two x hn hh]
  let V := movingSmoothWeight (K:=K) n (s86SmoothDegreeWeight x n)
  let H := movingSmoothCollar (K:=K) n (s86SmoothDegreeWeight x n)
  let A := movingSmoothDivisor (K:=K) n (hWeight x n)
  let M := movingSmoothDivisor (K:=K) n (gWeight n)
  let U := movingSmoothDivisor (K:=K) n (uWeight x n)
  let R := movingSmoothCofactor (K:=K) n (uWeight x n)
  let G := fixedGammaUnnormalized (K:=K) n
  let B := movingGatedBracket n h
  have vb : V = fun F => M F-movingSmoothCofactor n (gWeight n) F+U F-R F :=
    funext (fixed_low_splice x n)
  have gamma : B H (movingSmoothCofactor n (gWeight n)) = B H G :=
    bracket_congr_right hh H (fun _ hf => actual_fixedGamma n hn hf)
  have reverse : R = movingSmoothDivisor n (reverseWeight n (uWeight x n)) :=
    funext (cofactor_eq_divisor_reverse n (uWeight x n))
  have hb : ∀ F∈monics K n, H F=A F := fun _ hf => actual_divisor_collar x hn hf
  have hhA : B H H = B A A :=
    (bracket_congr_left H hb).trans (bracket_congr_right hh A hb)
  change 2*B H V+B H H = -2*B H G+divisorShell x n h
  rw [vb, show B H (fun F => M F-movingSmoothCofactor n (gWeight n) F+U F-R F) =
      B H M-B H (movingSmoothCofactor n (gWeight n))+B H U-B H R from
    bracket_right_four n h H M _ U R, gamma, hhA, show B H M = B A M from bracket_congr_left (h:=h) M hb,
    show B H U = B A U from bracket_congr_left (h:=h) U hb, show B H R = B A R from bracket_congr_left (h:=h) R hb, reverse]
  unfold divisorShell
  ring

end
end SuperPolyChar2.Part63.S94Splice

#print axioms SuperPolyChar2.Part63.S94Splice.actual_fixedGamma
#print axioms SuperPolyChar2.Part63.S94Splice.actual_divisor_collar
#print axioms SuperPolyChar2.Part63.S94Splice.actual_splice


