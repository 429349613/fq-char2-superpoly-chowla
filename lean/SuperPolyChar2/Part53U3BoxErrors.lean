import SuperPolyChar2.Part53ActualU3Criteria
import SuperPolyChar2.Part53AdmissibleError

/-! # Almost-all strict-u=3 criterion using actual box centers -/
namespace SuperPolyChar2.Part53ActualU3Twins
open Polynomial Finset Filter Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical Topology
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

private theorem normalized_err {I : Type*} (S : ℕ → Finset I)
    (f g : ℕ → I → ℝ) (d : ℕ → ℝ)
    (h : Tendsto (fun n => (∑ x ∈ S n,(f n x/d n - g n x/d n)^2) /
      ((S n).card:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => (∑ x ∈ S n,(f n x-g n x)^2) /
      (((S n).card:ℝ)*(d n)^2)) atTop (𝓝 0) := by
  convert h using 1
  funext n
  simp only [←sub_div,div_pow,←sum_div]
  rw [div_div,mul_comm ((d n)^2)]

/-- Combines actual shifted populations, a positive-density collection of
allowed shifts, and any centers satisfying the stated variance and uniform
main-term bounds. No hypothesis on the square errors survives. -/
theorem actual_twin_density_of_box_errors
    (U S : ℕ → Finset K[X]) (boxR boxM Sc : ℕ → K[X] → ℝ)
    (d eR eM : ℕ → ℝ) {δ c eps : ℝ} (dp : 0 < δ) (cp : 0 < c) (ep : 0 < eps)
    (lo : ∀ᶠ (n : ℕ) in atTop, c*(qK K:ℝ)^n/(n:ℝ)^2 ≤ d n)
    (classLower : ∀ᶠ n in atTop, ∀ h ∈ S n, d n ≤ Sc n h)
    (ok : ∀ᶠ (n : ℕ) in atTop, ∀ h ∈ S n, h=0 ∨ h.natDegree<n)
    (hS : ∀ᶠ n in atTop, S n ⊆ U n ∧ δ*((U n).card:ℝ) ≤ (S n).card)
    (vR : Tendsto (fun n => (∑ h ∈ U n,
      ((roughShift n h).card/d n-boxR n h)^2)/((U n).card:ℝ)) atTop (𝓝 0))
    (vM : Tendsto (fun n => (∑ h ∈ U n,
      ((signedShift n h:ℝ)/d n-boxM n h)^2)/((U n).card:ℝ)) atTop (𝓝 0))
    (eR0 : Tendsto eR atTop (𝓝 0)) (eM0 : Tendsto eM atTop (𝓝 0))
    (uR : ∀ᶠ n in atTop, ∀ h ∈ S n,
      |boxR n h-(1+Real.log 2)*Sc n h/d n| ≤ eR n)
    (uM : ∀ᶠ n in atTop, ∀ h ∈ S n,
      |boxM n h-(-(1-Real.log 2))*Sc n h/d n| ≤ eM n) :
    Tendsto (fun n => (((S n).filter (fun h =>
      eps < abs ((twinShift n h).card/Sc n h-1))).card:ℝ)/(S n).card)
      atTop (𝓝 0) := by
  apply actual_twin_density_of_two_errors S Sc d cp ep lo classLower ok
  · exact normalized_err S (fun n h => (roughShift n h).card)
      (fun n h => (1+Real.log 2)*Sc n h) d
      (Part53AdmissibleError.mean_square_of_variance_and_uniform U S
        (fun n h => (roughShift n h).card/d n) boxR
        (fun n h => (1+Real.log 2)*Sc n h/d n) eR dp hS vR eR0 uR)
  · exact normalized_err S (fun n h => signedShift n h)
      (fun n h => (-(1-Real.log 2))*Sc n h) d
      (Part53AdmissibleError.mean_square_of_variance_and_uniform U S
        (fun n h => (signedShift n h:ℝ)/d n) boxM
        (fun n h => (-(1-Real.log 2))*Sc n h/d n) eM dp hS vM eM0 uM)

end
end SuperPolyChar2.Part53ActualU3Twins
#print axioms SuperPolyChar2.Part53ActualU3Twins.actual_twin_density_of_box_errors
