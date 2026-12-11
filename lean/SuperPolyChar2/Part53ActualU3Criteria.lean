import SuperPolyChar2.Part53ActualU3Twins

/-! # Two-error criterion for the actual strict-u=3 population -/
namespace SuperPolyChar2.Part53ActualU3Twins
open Polynomial Finset Filter Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical Topology
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- The residual squares need no separate distribution hypothesis. The two
remaining normalized quadratic errors are for the actual unsigned and
Möbius-weighted prime shifts, not abstract replacement sequences. -/
theorem actual_twin_density_of_two_errors (S : ℕ → Finset K[X])
    (Sc : ℕ → K[X] → ℝ) (d : ℕ → ℝ) {c eps : ℝ} (cp : 0 < c) (ep : 0 < eps)
    (lo : ∀ᶠ (n : ℕ) in atTop, c*(qK K:ℝ)^n/(n:ℝ)^2 ≤ d n)
    (classLower : ∀ᶠ n in atTop, ∀ h ∈ S n, d n ≤ Sc n h)
    (ok : ∀ᶠ (n : ℕ) in atTop, ∀ h ∈ S n, h=0 ∨ h.natDegree<n)
    (hR : Tendsto (fun n => (∑ h ∈ S n,
        ((roughShift n h).card-(1+Real.log 2)*Sc n h)^2) /
      (((S n).card:ℝ)*(d n)^2)) atTop (𝓝 0))
    (hM : Tendsto (fun n => (∑ h ∈ S n,
        ((signedShift n h:ℝ)-(-(1-Real.log 2))*Sc n h)^2) /
      (((S n).card:ℝ)*(d n)^2)) atTop (𝓝 0)) :
    Tendsto (fun n => (((S n).filter (fun h =>
      eps < abs ((twinShift n h).card/Sc n h-1))).card:ℝ)/(S n).card)
      atTop (𝓝 0) := by
  refine Part53U3Density.twin_density_of_u3_errors S
    (fun n h => (twinShift n h).card)
    (fun n h => (roughShift n h).card)
    (fun n h => signedShift n h)
    (fun n h => (squareShift n h).card) Sc d eps ep ?_ ?_ hR hM
    (actual_squares_negligible S d cp lo ok)
  · filter_upwards [lo, classLower, eventually_gt_atTop (0:ℕ)] with n hn hSc hp
    have qpos : (0:ℝ)<qK K := by exact_mod_cast (zero_lt_one.trans_le (by
      have H := two_le_qK (K:=K)
      omega : 1≤qK K))
    exact ⟨(by positivity : 0<c*(qK K:ℝ)^n/(n:ℝ)^2).trans_le hn,hSc⟩
  · filter_upwards [ok, eventually_gt_atTop (0:ℕ)] with n hok hp
    exact fun h hh => shifted_u3_identity hp (hok h hh)

end
end SuperPolyChar2.Part53ActualU3Twins
#print axioms SuperPolyChar2.Part53ActualU3Twins.actual_twin_density_of_two_errors
