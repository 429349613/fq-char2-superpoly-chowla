import SuperPolyChar2.Part42cPrimeLargeSieve
import SuperPolyChar2.Part34aDilatedSquareReduction

/-! # The exact coefficient energy of the two prime congruence conditions -/

namespace SuperPolyChar2.Part42e
open Finset Polynomial
open SuperPolyChar2.Part39a SuperPolyChar2.Part42c SuperPolyChar2.Part32a
open Char2Chowla.Part27a1
open scoped Classical

private abbrev F := ZMod 2
noncomputable local instance (t : ℕ) : Fintype (degreeLT F t) := fintypeDegreeLTK F t

private theorem avg_sum {X I : Type*} [Fintype X] (s : Finset I) (f : I → X → ℝ) :
    wAvg (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, wAvg (f i) := by
  unfold wAvg
  rw [Finset.sum_comm,Finset.sum_div]

private theorem avg_scale {X : Type*} [Fintype X] (a : ℝ) (f : X → ℝ) :
    wAvg (fun x => a*f x)=a*wAvg f := by
  simp only [wAvg,←Finset.mul_sum,mul_div_assoc]

/-- For two prime moduli, simultaneous collisions give the full coefficient
energy exactly. The polynomials used to represent each residue may depend on
the row and the modulus, and both moduli are allowed to be the same. -/
theorem joint_residue_parseval {p q : F[X]} {t s : ℕ}
    (hp : p.Monic) (hq : q.Monic) (dp : p.natDegree=t) (dq : q.natDegree=s)
    (ht : 0<t) (hs : 0<s) {I : Type*} [Fintype I] (x y : I→F[X]) (c : I→ℝ) :
    wAvg (fun v : degreeLT F s => wAvg (fun u : degreeLT F t =>
      (∑ i, (c i*primeSign q v.1 (y i))*primeSign p u.1 (x i))^2)) =
      ∑ i, ∑ j, (c i*c j) *((if p∣x i+x j then 1 else 0)*(if q∣y i+y j then 1 else 0)) := by
  classical
  simp_rw [residue_parseval hp dp ht,avg_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  let e : ℝ := if p∣x i+x j then 1 else 0
  have he (v : degreeLT F s) : (c i*primeSign q v.1 (y i)*(c j*primeSign q v.1 (y j)))*e =
      ((c i*c j)*e)*primeSign q v.1 (y i+y j) := by
    rw [primeSign_add]
    ring
  change wAvg (fun v : degreeLT F s => (c i*primeSign q v.1 (y i)*(c j*primeSign q v.1 (y j)))*e) = _
  simp_rw [he]
  rw [avg_scale, residue_orthogonality hq dq hs, mul_assoc]

section Cross
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- Clearing two invertible slope denominators leaves one polynomial on which
the Frobenius axes act. This is the same polynomial on every axis. -/
theorem axis_cross (π b c h : K[X]) :
    c*axisD π (b*h) + b*axisD π (c*h) = axisD π (b*c*(b+c)*h) := by
  rw [show b*c*(b+c)*h = c^2*(b*h)+b^2*(c*h) by ring,axisD_add]
  rw [Part34.axisD_mul_sq,Part34.axisD_mul_sq]

/-- Among two distinct prime axes at least one cleared collision polynomial
is nonzero for distinct nonzero slopes and a nonzero shift. -/
theorem collision_axis_nonzero {π τ b c h : K[X]} (hπ : π.Monic) (hτ : τ.Monic)
    (iπ : Irreducible π) (iτ : Irreducible τ) (hne : π≠τ)
    (hb : b≠0) (hc : c≠0) (hbc : b≠c) (hh : h≠0) :
    c*axisD π (b*h)+b*axisD π (c*h)≠0 ∨ c*axisD τ (b*h)+b*axisD τ (c*h)≠0 := by
  by_contra! hz
  rw [axis_cross] at hz
  have hxy : b+c≠0 := fun he => hbc (add_right_cancel (he.trans (CharTwo.add_self_eq_zero c).symm))
  have hf := Part42a.axis_pair_injective hπ hτ iπ iτ hne
  have he : (axisD π (b*c*(b+c)*h),axisD τ (b*c*(b+c)*h)) = (axisD π 0,axisD τ 0) := by
    rw [hz.1,←axis_cross,hz.2]
    simp [axisD]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero hb hc) hxy) hh) (hf he)

end Cross
end SuperPolyChar2.Part42e
