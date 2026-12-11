import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # Scalar inequalities for the exceptional-ray gate in Part53

These are scalar and finite-energy lemmas. The identification of the
Euler log derivatives of joint ray characters is not asserted here.
-/
namespace SuperPolyChar2.Part53ExceptionalGate

open Finset
open scoped Classical

/-- For a normalized inverse root at an interior radius, the discarded
real logarithmic derivative costs at most one half. -/
theorem half_lower {x y : ℝ} (h : x^2+y^2<1) :
    -(1/2:ℝ) ≤ (1-x)/((1-x)^2+y^2)-1 := by
  have X : x<1 := by nlinarith [sq_nonneg y, sq_nonneg (x-1)]
  have D : 0<(1-x)^2+y^2 := by positivity
  have B : (1/2:ℝ)*((1-x)^2+y^2) ≤ 1-x := by nlinarith
  linarith only [(le_div_iff₀ D).mpr B]

/-- Close to either real axis, a root and its conjugate each contribute
almost the whole principal pole. -/
theorem near_axis {s x y : ℝ} (sp : 0<s)
    (hx : s≤1-x) (HX : 1-x≤(102/100:ℝ)*s) (hy : |y|≤s/4) :
    (9/10:ℝ)/s-1 ≤ (1-x)/((1-x)^2+y^2)-1 := by
  have D : 0<(1-x)^2+y^2 := by
    have X : 0<1-x := sp.trans_le hx
    positivity
  rw [sub_le_sub_iff_right]
  apply (div_le_div_iff₀ sp D).mpr
  have XX := pow_le_pow_left₀ (show 0≤1-x by linarith) HX 2
  have YY := pow_le_pow_left₀ (abs_nonneg y) hy 2
  rw [sq_abs] at YY
  have SX := mul_le_mul_of_nonneg_right hx sp.le
  nlinarith only [XX,YY,SX,sq_nonneg s]

/-- Away from both real axes, the rotated principal square does not
supply a full additional pole in the 3-4-1 argument. -/
theorem rotated_principal {s R c : ℝ} (sp : 0<s)
    (hR : R=1-s) (Rlo : (999/1000:ℝ)≤R) (hc : s^2/10≤c) :
    ((1-R^2)/(s^2+R*c)-1)/2 ≤ (92/100:ℝ)/s := by
  have cp : 0≤c := (by positivity : 0≤s^2/10).trans hc
  have Rp : 0≤R := by linarith
  have D : 0<s^2+R*c := by positivity
  have HD : (10999/10000:ℝ)*s^2≤s^2+R*c := by
    have H := mul_le_mul Rlo hc (by positivity : 0≤s^2/10) Rp
    nlinarith only [H]
  have HN : 1-R^2≤2*s := by rw [hR]; nlinarith [sq_nonneg s]
  have B : (1-R^2)*s ≤ (184/100:ℝ)*(s^2+R*c) := by
    nlinarith only [mul_le_mul_of_nonneg_right HN sp.le,HD,sq_nonneg s]
  have F := (div_le_div_iff₀ D sp).mpr B
  have ep : (184/100:ℝ)/s=2*((92/100:ℝ)/s) := by ring
  rw [ep] at F
  linarith only [F]

/-- Two roots in the narrow window are incompatible with one positive
pole and the allowed degree-sized remainder. -/
theorem two_roots_impossible {D s v w : ℝ} (D1 : 1≤D)
    (hs : s=1/(1000*D))
    (hv : (9/10:ℝ)/s-1≤v) (hw : (9/10:ℝ)/s-1≤w)
    (pole : v+w≤1/s+6*D+1) : False := by
  have d0 : D≠0 := by linarith
  have h : 1/s=1000*D := by rw [hs]; field_simp
  have ev : (9/10:ℝ)/s=(9/10:ℝ)*(1/s) := by ring
  rw [ev,h] at hv hw
  rw [h] at pole
  linarith only [D1,hv,hw,pole]

/-- In the wide-angle 3-4-1 estimate the possible rotated principal
factor leaves a positive margin. -/
theorem wide_root_impossible {D s v : ℝ} (D1 : 1≤D)
    (hs : s=1/(1000*D))
    (hv : (99/100:ℝ)/s-1≤v)
    (pole : 4*v≤3/s+(92/100:ℝ)/s+3*D+1) : False := by
  have d0 : D≠0 := by linarith
  have h : 1/s=1000*D := by rw [hs]; field_simp
  simp only [div_eq_mul_inv,one_mul] at h hv pole
  rw [h] at hv pole
  linarith only [D1,hv,pole]

variable {I : Type*} [Fintype I]

/-- The exact fourth-mass step for a normalized Fourier coefficient
family with an independent uniform supremum bound. -/
theorem fourth_mass (a : I→ℝ) {r : ℝ}
    (non : ∀ j, 0≤a j) (sup : ∀ j, a j≤r) (mass : ∑ j, (a j)^2≤1) :
    ∑ j, (a j)^4≤r^2 := by
  calc
    _ ≤ ∑ j, r^2 * (a j)^2 := by
      apply sum_le_sum
      intro j _
      rw [show (a j)^4=(a j)^2*(a j)^2 by ring]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (non j) (sup j) _) (by positivity)
    _ = r^2*(∑ j,(a j)^2) := by rw [mul_sum]
    _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left mass (sq_nonneg r)

end SuperPolyChar2.Part53ExceptionalGate
#print axioms SuperPolyChar2.Part53ExceptionalGate.half_lower
#print axioms SuperPolyChar2.Part53ExceptionalGate.near_axis
#print axioms SuperPolyChar2.Part53ExceptionalGate.rotated_principal
#print axioms SuperPolyChar2.Part53ExceptionalGate.two_roots_impossible
#print axioms SuperPolyChar2.Part53ExceptionalGate.wide_root_impossible
#print axioms SuperPolyChar2.Part53ExceptionalGate.fourth_mass

