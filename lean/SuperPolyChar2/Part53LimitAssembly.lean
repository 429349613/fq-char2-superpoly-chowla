import SuperPolyChar2.Part53RatioConcentration

/-! # Converting the two off-box mean-square bounds into the shift-density limit -/
namespace SuperPolyChar2.Part53LimitAssembly
open Filter Finset
open scoped Classical Topology

variable {I : Type*}

/-- The conditional endpoint for the remaining arithmetic verification.
Both errors are normalized by the square of the same denominator scale;
the ratio of empty or nonpositive denominators is counted as bad. -/
theorem ratio_in_density (S : ℕ → Finset I) (N D D0 : ℕ → I → ℝ)
    (d : ℕ → ℝ) (c eps : ℝ) (ep : 0<eps)
    (dp : ∀ᶠ n in atTop, 0<d n)
    (floor : ∀ᶠ n in atTop, ∀ h∈S n,d n≤D0 n h)
    (errD : Tendsto (fun n => (∑ h∈S n,(D n h-D0 n h)^2) /
      ((S n).card*(d n)^2)) atTop (𝓝 0))
    (errN : Tendsto (fun n => (∑ h∈S n,(N n h-c*D n h)^2) /
      ((S n).card*(d n)^2)) atTop (𝓝 0)) :
    Tendsto (fun n => (((S n).filter (fun h => D n h≤0 ∨ eps < abs (N n h/D n h-c))).card:ℝ) /
      (S n).card) atTop (𝓝 0) := by
  have upper := (errD.const_mul 4).add (errN.const_mul (4/eps^2))
  simp only [mul_zero,add_zero] at upper
  apply squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) _ upper
  filter_upwards [dp,floor] with n hn hf
  let s : ℝ := (S n).card
  let a := ∑ h∈S n,(D n h-D0 n h)^2
  let b := ∑ h∈S n,(N n h-c*D n h)^2
  have count := Part53RatioConcentration.bad_count (S n) (N n) (D n) (D0 n) c (d n) eps hn ep hf
  have eq :
      (∑ h∈S n,(4*(D n h-D0 n h)^2/(d n)^2 + 4*(N n h-c*D n h)^2/(eps*d n)^2))
        = 4*a/(d n)^2 + 4*b/(eps*d n)^2 := by
    simp only [a,b,sum_add_distrib,div_eq_mul_inv,←sum_mul,mul_sum]
  rw [eq] at count
  apply (div_le_div_of_nonneg_right count (by positivity : 0≤s)).trans_eq
  change (4*a/(d n)^2+4*b/(eps*d n)^2)/s =
    4*(a/(s*(d n)^2))+(4/eps^2)*(b/(s*(d n)^2))
  by_cases hs : s=0
  · simp [hs]
  · field_simp [hs,ep.ne',hn.ne']

end SuperPolyChar2.Part53LimitAssembly
#print axioms SuperPolyChar2.Part53LimitAssembly.ratio_in_density