import SuperPolyChar2.Part43dDensityOne
import SuperPolyChar2.Part41m2ConcreteWalsh

/-! # Exponential single-prime mean square across the full natural shift box -/
namespace SuperPolyChar2.Part43d
open Filter Polynomial Char2Chowla.Part27a1 SuperPolyChar2.Part39a
open scoped Topology Classical
noncomputable local instance (n : ℕ) : Fintype (degreeLT F n) := fintypeDegreeLTK F n

/-- The explicit two-point rate on the entire shift space of height at most `n+1`.
The target average is the ordinary arithmetic mean on monic irreducibles. -/
theorem primeShift_full_height_true_exponential :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop,
      wAvg (fun x : degreeLT F (n+2) => (primeShift n x.1)^2) ≤
        (Iq F n:ℝ)⁻¹ + C*(2:ℝ)^(-(977/10000000:ℝ)*(n:ℝ)) := by
  apply primeShift_full_height_exponential (A:=1) (by norm_num) (by norm_num)
  · have h₁ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    have h₂ := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<9/8)
    norm_num at h₁ h₂
    linarith
  · filter_upwards [Part41m.moving_walsh_two (K:=F)] with n hn
    intro h hi hd
    simpa only [Part41k.walsh_zero_eq_corr,show qK F=2 by decide,Nat.cast_ofNat,one_mul]
      using hn h hi hd 0

/-- The exceptional fraction at any positive threshold, including thresholds
chosen as a function of the prime degree. -/
theorem primeShift_full_height_exponential_exception :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, 0<t →
      wAvg (fun x : degreeLT F (n+2) =>
        if t ≤ |primeShift n x.1| then (1:ℝ) else 0) ≤
        ((Iq F n:ℝ)⁻¹+C*(2:ℝ)^(-(977/10000000:ℝ)*(n:ℝ)))/t^2 := by
  obtain ⟨C,hC,h⟩ := primeShift_full_height_true_exponential
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with n hn t ht
  exact exceptional_fraction_le _ ht hn

end SuperPolyChar2.Part43d
