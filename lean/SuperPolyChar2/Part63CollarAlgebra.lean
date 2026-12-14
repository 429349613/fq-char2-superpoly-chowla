import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Exact identities for the reflected von Mangoldt split and the affine collar. -/
namespace SuperPolyChar2.Part63
open Finset

noncomputable def halfWeight (n d : ℕ) : ℝ := max 0 ((n : ℝ) / 2 - d)

theorem halfWeight_sub_reflect {n d : ℕ} (hd : d ≤ n) :
    halfWeight n d - halfWeight n (n - d) = (n : ℝ) / 2 - d := by
  unfold halfWeight
  rw [Nat.cast_sub hd]
  by_cases h : (0 : ℝ) ≤ (n : ℝ) / 2 - d
  · rw [max_eq_right h, max_eq_left (by linarith)]
    ring
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    ring

theorem sum_halfWeight_complement (n : ℕ) (f : ℕ → ℝ) :
    (∑ d ∈ range (n+1), halfWeight n d * (f d - f (n-d))) =
    ∑ d ∈ range (n+1), ((n : ℝ)/2 - d) * f d := by
  have hrev : (∑ d ∈ range (n+1), halfWeight n d * f (n-d)) =
      ∑ d ∈ range (n+1), halfWeight n (n-d) * f d := by
    apply sum_bij (fun d _ => n-d)
    · intro d hd
      simp only [mem_range] at *
      omega
    · intro a ha b hb hab
      simp only [mem_range] at ha hb
      omega
    · intro b hb
      simp only [mem_range] at hb
      exact ⟨n-b, mem_range.mpr (by omega), by omega⟩
    · intro d hd
      simp only [mem_range] at hd
      have h : n - (n-d) = d := by omega
      rw [h]
  simp_rw [mul_sub]
  rw [sum_sub_distrib, hrev, ← sum_sub_distrib]
  apply sum_congr rfl
  intro d hd
  rw [← sub_mul, halfWeight_sub_reflect (by have := mem_range.mp hd; omega)]

def affineDiff (a : ℝ) (f : ℝ → ℝ) : ℝ → ℝ := fun x => f x - f (x + a)
def signedCube : List ℝ → (ℝ → ℝ) → ℝ → ℝ
  | [], f => f
  | a :: as, f => signedCube as (affineDiff a f)

theorem signedCube_zero (xs : List ℝ) :
    signedCube xs (fun _ => 0) = fun _ => 0 := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    have h : affineDiff a (fun _ => 0) = fun _ => 0 := by
      funext x
      simp [affineDiff]
    simp only [signedCube, h, ih]

theorem signedCube_affine (a b c d : ℝ) (xs : List ℝ) :
    signedCube (a :: b :: xs) (fun x => c*x+d) = fun _ => 0 := by
  have h : affineDiff b (affineDiff a (fun x => c*x+d)) = fun _ => 0 := by
    funext x
    unfold affineDiff
    ring
  simp only [signedCube, h, signedCube_zero]

end SuperPolyChar2.Part63
