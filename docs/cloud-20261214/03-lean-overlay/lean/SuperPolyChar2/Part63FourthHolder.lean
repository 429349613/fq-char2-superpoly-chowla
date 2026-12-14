import SuperPolyChar2.Part63ReciprocalAlgebra
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Fourth-moment reduction for the balanced reciprocal corner

Two applications of finite Cauchy–Schwarz give the exact third power of
the outer cardinality.  Only the outer coefficients are bounded in absolute
value.  The inner sum survives intact until its complete fourth moment.
-/

namespace SuperPolyChar2.Part63

open Finset

variable {ι κ : Type*}

/-- Fourth power form of Hölder with the constant sequence, without division
by a cardinality.  In particular this applies to an empty residue slice. -/
theorem sum_fourth_le_card_cube_mul_sum_fourth (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 4 ≤ (s.card : ℝ) ^ 3 * ∑ i ∈ s, f i ^ 4 := by
  have h (g : ι → ℝ) :
      (∑ i ∈ s, g i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, g i ^ 2 := by
    simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] using
      sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) g
  have h₂ : (∑ i ∈ s, f i ^ 2) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 4 := by
    refine (h (fun i => f i ^ 2)).trans (le_of_eq ?_)
    apply congrArg (fun x : ℝ => (s.card : ℝ) * x)
    exact sum_congr rfl (fun i _ => show (f i ^ 2) ^ 2 = f i ^ 4 by ring)
  calc
    _ = ((∑ i ∈ s, f i) ^ 2) ^ 2 := by ring
    _ ≤ ((s.card : ℝ) * ∑ i ∈ s, f i ^ 2) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) (h f) 2
    _ = (s.card : ℝ) ^ 2 * (∑ i ∈ s, f i ^ 2) ^ 2 := mul_pow _ _ 2
    _ ≤ (s.card : ℝ) ^ 2 * ((s.card : ℝ) * ∑ i ∈ s, f i ^ 4) :=
      mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)
    _ = _ := by ring

/-- Triangle inequality on the outer variable followed by two real
Cauchy–Schwarz inequalities.  Both real and complex short sums are allowed. -/
theorem norm_sum_mul_fourth_le {R : Type*} [SeminormedRing R]
    (s : Finset ι) (α S : ι → R) {A : ℝ} (hα : ∀ i ∈ s, ‖α i‖ ≤ A) :
    ‖∑ i ∈ s, α i * S i‖ ^ 4 ≤
      (s.card : ℝ) ^ 3 * A ^ 4 * ∑ i ∈ s, ‖S i‖ ^ 4 := by
  have h : ‖∑ i ∈ s, α i * S i‖ ≤ A * ∑ i ∈ s, ‖S i‖ := by
    rw [mul_sum]
    refine (norm_sum_le s _).trans (sum_le_sum fun i hi => ?_)
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hα i hi) (norm_nonneg _))
  calc
    _ ≤ (A * ∑ i ∈ s, ‖S i‖) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) h 4
    _ = A ^ 4 * (∑ i ∈ s, ‖S i‖) ^ 4 := mul_pow _ _ 4
    _ ≤ A ^ 4 * ((s.card : ℝ) ^ 3 * ∑ i ∈ s, ‖S i‖ ^ 4) :=
      mul_le_mul_of_nonneg_left (sum_fourth_le_card_cube_mul_sum_fourth s (fun i => ‖S i‖))
        (by positivity)
    _ = _ := by ring

/-- Completion costs no multiplicity factor for an injective outer map.
The cardinality on the right is still that of the original short box. -/
theorem norm_sum_mul_fourth_le_of_injOn {R : Type*} [SeminormedRing R]
    (s : Finset ι) (t : Finset κ) (α : ι → R) (S : κ → R) (φ : ι → κ)
    {A E : ℝ} (hα : ∀ i ∈ s, ‖α i‖ ≤ A) (hφ : Set.InjOn φ ↑s)
    (hmap : ∀ i ∈ s, φ i ∈ t) (hE : (∑ x ∈ t, ‖S x‖ ^ 4) ≤ E) :
    ‖∑ i ∈ s, α i * S (φ i)‖ ^ 4 ≤ (s.card : ℝ) ^ 3 * A ^ 4 * E := by
  classical
  refine (norm_sum_mul_fourth_le s α (fun i => S (φ i)) hα).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans ?_ hE
  apply sum_le_sum_of_injOn φ hφ (image_subset_iff.mpr hmap)
  · exact fun _ _ => le_rfl
  · exact fun x _ _ => by positivity

/-- Complex fourth-moment entry point, keeping all complex phases inside S. -/
theorem complex_sum_mul_fourth_le (s : Finset ι) (α S : ι → ℂ)
    {A : ℝ} (hα : ∀ i ∈ s, ‖α i‖ ≤ A) :
    ‖∑ i ∈ s, α i * S i‖ ^ 4 ≤
      (s.card : ℝ) ^ 3 * A ^ 4 * ∑ i ∈ s, ‖S i‖ ^ 4 :=
  norm_sum_mul_fourth_le s α S hα

/-- Real form for the signed characteristic-two transform. -/
theorem abs_sum_mul_fourth_le (s : Finset ι) (α S : ι → ℝ)
    {A : ℝ} (hα : ∀ i ∈ s, |α i| ≤ A) :
    |∑ i ∈ s, α i * S i| ^ 4 ≤
      (s.card : ℝ) ^ 3 * A ^ 4 * ∑ i ∈ s, |S i| ^ 4 := by
  simpa only [Real.norm_eq_abs] using
    norm_sum_mul_fourth_le s α S (A := A) (by simpa only [Real.norm_eq_abs] using hα)

/-- Interface for a complete fourth moment proved by additive orthogonality.
The outer map need only be injective on the actual short support. -/
theorem abs_sum_mul_fourth_le_of_energy [Fintype κ]
    (s : Finset ι) (α : ι → ℝ) (S : κ → ℝ) (φ : ι → κ)
    {A energy : ℝ} (hα : ∀ i ∈ s, |α i| ≤ A) (hφ : Set.InjOn φ ↑s)
    (hE : (∑ x : κ, S x ^ 4) ≤ energy) :
    |∑ i ∈ s, α i * S (φ i)| ^ 4 ≤ (s.card : ℝ) ^ 3 * A ^ 4 * energy := by
  have hfour (r : ℝ) : ‖r‖ ^ 4 = r ^ 4 := by
    rw [Real.norm_eq_abs, (by decide : Even (4 : ℕ)).pow_abs]
  have hE' : (∑ x : κ, ‖S x‖ ^ 4) ≤ energy := by
    simpa only [hfour] using hE
  simpa only [Real.norm_eq_abs] using
    norm_sum_mul_fourth_le_of_injOn s univ α S φ (A := A)
      (by simpa only [Real.norm_eq_abs] using hα) hφ (fun _ _ => mem_univ _) hE'

section PolynomialBox

open Polynomial

/-- Real corner estimate with actual inverse lifts: on a short polynomial
box two representatives with the same inverse must coincide. The energy
term is the unit-supported four-inverse count, with no normalization. -/
theorem reciprocal_outer_fourth_le {K : Type*} [Field K] [Fintype K]
    (A V : Finset K[X]) (E η : K[X]) [Fintype (degreeLT K E.natDegree)]
    (inv : K[X] → K[X]) (α : K[X] → ℝ) (S : degreeLT K E.natDegree → ℝ)
    (φ : K[X] → degreeLT K E.natDegree) {C B : ℝ}
    (hα : ∀ v ∈ V, |α v| ≤ C) (hdeg : ∀ v ∈ V, v.natDegree < E.natDegree)
    (hinv : ∀ v ∈ V, E ∣ v * (φ v).val - 1)
    (hE : (∑ x : degreeLT K E.natDegree, S x ^ 4) ≤
      (Fintype.card K : ℝ)^E.natDegree * B^4 * (reciprocalInverseEnergy A E η inv : ℝ)) :
    |∑ v ∈ V, α v * S (φ v)| ^ 4 ≤ (V.card : ℝ)^3 * C^4 *
      ((Fintype.card K : ℝ)^E.natDegree * B^4 * (reciprocalInverseEnergy A E η inv : ℝ)) := by
  refine abs_sum_mul_fourth_le_of_energy V α S φ hα ?_ hE
  intro x hx y hy hxy
  exact reciprocal_short_inverse_injective (hdeg x hx) (hdeg y hy)
    (hinv x hx) (hinv y hy) (by rw [hxy, sub_self]; exact dvd_zero E)

/-- Summation over the actual moduli preserves the original short cardinality.
The input is the single-modulus bound with a common scalar budget.  The
right side uses the maximum divisor count, not a free collision parameter. -/
theorem reciprocal_moduli_fourth_le {K : Type*} [Field K] [Fintype K] [CharP K 2]
    (A T : Finset K[X]) (inv : K[X] → K[X] → K[X]) (Z : K[X] → ℝ)
    {η : K[X]} {u : ℕ} {R : ℝ} (hη : η ≠ 0) (hR : 0 ≤ R)
    (hA : ∀ x ∈ A, x ≠ 0 ∧ x.natDegree ≤ u)
    (hZ : ∀ E ∈ T, |Z E| ^ 4 ≤ R * (reciprocalInverseEnergy A E η (inv E) : ℝ)) :
    let D := reciprocalDivisorMaximum K (max (4*u) (η.natDegree + 3*u))
    (∑ E ∈ T, |Z E| ^ 4) ≤
      R * ((T.card * A.card^2 * (1+D) + A.card^4 * D : ℕ) : ℝ) := by
  dsimp only
  refine (sum_le_sum hZ).trans ?_
  rw [← Finset.mul_sum, ← Nat.cast_sum]
  exact mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (reciprocal_inverse_energy_sum_le A T inv hη hA)) hR

end PolynomialBox

end SuperPolyChar2.Part63
