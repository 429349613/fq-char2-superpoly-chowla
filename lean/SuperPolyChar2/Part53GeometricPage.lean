import SuperPolyChar2.Part53ExceptionalGate
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Basic

/-! # Geometric-series version of the one-exception sieve gate -/
namespace SuperPolyChar2.Part53GeometricPage

open Finset
open scoped Classical

theorem hasSum_block {I : Type*} (S : Finset I) (z : I→ℂ)
    (inside : ∀ i∈S, ‖z i‖<1) :
    HasSum (fun n : ℕ => ∑ i∈S, ((z i)^(n+1)).re)
      (∑ i∈S, (z i/(1-z i)).re) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have e : HasSum (fun n : ℕ => ((z a)^(n+1)).re) (z a/(1-z a)).re := by
      simpa only [pow_succ',div_eq_mul_inv] using
        Complex.hasSum_re ((hasSum_geometric_of_norm_lt_one (inside a (mem_insert_self _ _))).mul_left (z a))
    have A := e.add (ih fun i hi => inside i (mem_insert_of_mem hi))
    simpa only [sum_insert ha] using A

theorem log_derivative_bound {I : Type*} (S : Finset I) (z : I→ℂ)
    (inside : ∀ i∈S, ‖z i‖<1) {r : ℝ} (r0 : 0≤r) (r1 : r<1)
    (extra : ℕ→ℝ) {E : ℝ} (ext : HasSum extra E)
    (positive : ∀ n : ℕ, 0≤r^(n+1)+extra n-(∑ i∈S, ((z i)^(n+1)).re)) :
    ∑ i∈S,(z i/(1-z i)).re≤r/(1-r)+E := by
  have R : HasSum (fun n : ℕ => r^(n+1)) (r/(1-r)) := by
    simpa only [pow_succ',div_eq_mul_inv] using
      (hasSum_geometric_of_lt_one r0 r1).mul_left r
  have S' := (R.add ext).sub (hasSum_block S z inside)
  have B : 0 ≤ ∑' n : ℕ, (r^(n+1)+extra n-(∑ i∈S,((z i)^(n+1)).re)) := tsum_nonneg positive
  rw [S'.tsum_eq] at B
  linarith only [B]

theorem uniqueness {I : Type*} (S : Finset I) (v : I→ℝ) {s D : ℝ}
    (D1 : 1≤D) (hs : s=1/(1000*D))
    (cardS : (S.card:ℝ)≤8*D) (small : ∀ j∈S,-(1/2:ℝ)≤v j)
    (zeta_upper : ∑ i∈S,v i≤1/s+2*D+1)
    {i j : I} (hi : i∈S) (hj : j∈S)
    (p : (9/10:ℝ)/s-1≤v i) (q : (9/10:ℝ)/s-1≤v j) :
    i=j := by
  classical
  by_contra ne
  let A := (S.erase i).erase j
  have jmem : j∈S.erase i := mem_erase.mpr ⟨Ne.symm ne,hj⟩
  have H₁ := sum_erase_add S v hi
  have H₂ := sum_erase_add (S.erase i) v jmem
  have hA : (A.card:ℝ)≤8*D := by
    exact (by exact_mod_cast (card_erase_le.trans card_erase_le) :
      (A.card:ℝ)≤S.card).trans cardS
  have H : -(4*D)≤∑ x∈A,v x := by
    have e : (∑ _x∈A, -(1/2:ℝ)) ≤ ∑ x∈A,v x :=
      sum_le_sum (fun x hx => small x (mem_of_mem_erase (mem_of_mem_erase hx)))
    simp only [sum_const,nsmul_eq_mul] at e
    linarith only [hA,e]
  have H₂' : (∑ x∈A,v x)+v j=∑ x∈S.erase i,v x := H₂
  have P : v i+v j≤1/s+6*D+1 := by linarith only [H₁,H₂',H,zeta_upper]
  exact Part53ExceptionalGate.two_roots_impossible D1 hs p q P

/-- Sum the exact coefficientwise 3–4–1 inequality when both of the
non-zeta factors are represented by reciprocal roots. -/
theorem three_four_one_log_bound {I J : Type*} (S : Finset I) (T : Finset J)
    (z : I → ℂ) (w : J → ℂ)
    (hz : ∀ i∈S, ‖z i‖ < 1) (hw : ∀ j∈T, ‖w j‖ < 1)
    {r : ℝ} (r0 : 0 ≤ r) (r1 : r < 1)
    (pos : ∀ n : ℕ, 0 ≤ 3*r^(n+1) -
      4*(∑ i∈S, ((z i)^(n+1)).re) - (∑ j∈T, ((w j)^(n+1)).re)) :
    4*(∑ i∈S, (z i/(1-z i)).re) + (∑ j∈T, (w j/(1-w j)).re) ≤ 3*r/(1-r) := by
  have R : HasSum (fun n : ℕ => r^(n+1)) (r/(1-r)) := by
    simpa only [pow_succ',div_eq_mul_inv] using
      (hasSum_geometric_of_lt_one r0 r1).mul_left r
  have H := ((R.mul_left 3).sub ((hasSum_block S z hz).mul_left 4)).sub
    (hasSum_block T w hw)
  have P : 0 ≤ ∑' n : ℕ, (3*r^(n+1) - 4*(∑ i∈S, ((z i)^(n+1)).re) -
      (∑ j∈T, ((w j)^(n+1)).re)) := tsum_nonneg pos
  rw [H.tsum_eq] at P
  calc
    _ ≤ 3*(r/(1-r)) := by linarith only [P]
    _ = _ := by ring

end SuperPolyChar2.Part53GeometricPage
#print axioms SuperPolyChar2.Part53GeometricPage.log_derivative_bound
#print axioms SuperPolyChar2.Part53GeometricPage.uniqueness

