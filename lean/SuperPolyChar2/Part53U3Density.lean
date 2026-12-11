import SuperPolyChar2.Part53TwinU3
import SuperPolyChar2.Part53ProductEnergy

/-! # Mean-square transfer to the strict u=3 almost-all twin conclusion -/
namespace SuperPolyChar2.Part53U3Density
open Filter Finset
open scoped Classical Topology
noncomputable section

/-- The exact Chen–Möbius identity and three quadratic errors suffice.
The normalizer may vary with the shift; only a common lower bound is
required. This does not assume the actual off-box estimates. -/
theorem twin_density_of_u3_errors {I : Type*} (S : ℕ→Finset I)
    (Twin Rough Mu Sq Sc : ℕ→I→ℝ) (d : ℕ→ℝ) (eps : ℝ) (ep : 0<eps)
    (lower : ∀ᶠ n in atTop, 0<d n ∧ ∀ h∈S n,d n≤Sc n h)
    (id : ∀ᶠ n in atTop, ∀ h∈S n,2*Twin n h=Rough n h-Sq n h-Mu n h)
    (hR : Tendsto (fun n => (∑ h∈S n,(Rough n h-(1+Real.log 2)*Sc n h)^2) /
      (((S n).card:ℝ)*(d n)^2)) atTop (𝓝 0))
    (hM : Tendsto (fun n => (∑ h∈S n,(Mu n h-(-(1-Real.log 2))*Sc n h)^2) /
      (((S n).card:ℝ)*(d n)^2)) atTop (𝓝 0))
    (hQ : Tendsto (fun n => (∑ h∈S n,(Sq n h)^2) /
      (((S n).card:ℝ)*(d n)^2)) atTop (𝓝 0)) :
    Tendsto (fun n => (((S n).filter (fun h=>eps < abs (Twin n h/Sc n h-1))).card:ℝ) /
      (S n).card) atTop (𝓝 0) := by
  have lim := ((hR.add hM).add hQ).const_mul (3/(4*eps^2))
  simp only [add_zero,mul_zero] at lim
  apply squeeze_zero' (Eventually.of_forall (fun _=>by positivity)) _ lim
  filter_upwards [lower,id] with n hn hid
  let R (h : I) := Rough n h-(1+Real.log 2)*Sc n h
  let M (h : I) := Mu n h-(-(1-Real.log 2))*Sc n h
  let Q (h : I) := Sq n h
  let Bad (h : I) := eps < abs (Twin n h/Sc n h-1)
  have floor := hn.1
  have bound (h : I) (hh : h∈S n) :
      (if Bad h then (1:ℝ) else 0) ≤
        (3/(4*eps^2)) * ((R h)^2+(M h)^2+(Q h)^2) / (d n)^2 := by
    by_cases hb : Bad h
    · rw [ite_eq_left hb]
      have scp : 0<Sc n h := floor.trans_le (hn.2 h hh)
      have small : eps*d n < abs (Twin n h-Sc n h) := by
        change eps < abs (Twin n h/Sc n h-1) at hb
        rw [←div_self scp.ne',←sub_div,abs_div,abs_of_pos scp] at hb
        exact (mul_le_mul_of_nonneg_left (hn.2 h hh) ep.le).trans_lt
          ((lt_div_iff₀ scp).mp hb)
      have square := pow_le_pow_left₀ (by positivity : 0≤eps*d n) small.le 2
      rw [sq_abs] at square
      have delta : 2*(Twin n h-Sc n h)=R h-M h-Q h := by
        dsimp [R,M,Q]
        linear_combination hid h hh
      have sBound : (R h-M h-Q h)^2 ≤ 3*((R h)^2+(M h)^2+(Q h)^2) := by
        nlinarith only [sq_nonneg (R h+M h),sq_nonneg (R h+Q h),sq_nonneg (M h-Q h)]
      rw [←delta,mul_pow] at sBound
      apply (le_div_iff₀ (sq_pos_of_pos floor)).mpr
      have pos : 0<4*eps^2 := by positivity
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ pos).mpr
      nlinarith only [square,sBound]
    · rw [ite_eq_right hb]
      positivity
  have sum := sum_le_sum (fun h hh=>bound h hh)
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one] at sum
  have den : 0≤((S n).card:ℝ) := by positivity
  calc
    _ ≤ (∑ h∈S n,(3/(4*eps^2))*((R h)^2+(M h)^2+(Q h)^2)/(d n)^2) /
        ((S n).card:ℝ) := div_le_div_of_nonneg_right sum den
    _ = _ := by
      simp only [R,M,Q,←sum_div,←mul_sum,sum_add_distrib]
      ring

end
end SuperPolyChar2.Part53U3Density
#print axioms SuperPolyChar2.Part53U3Density.twin_density_of_u3_errors

