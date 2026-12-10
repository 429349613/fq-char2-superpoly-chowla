import SuperPolyChar2.Part44aWalshScheduleOptima
import SuperPolyChar2.Part43dExponentialEndpoint

/-! # Improved two-point exponent in the natural-height prime-shift variance -/
namespace SuperPolyChar2.Part44a
open Filter Polynomial Char2Chowla.Part27a1 Part39a Part43d
open scoped Topology Classical
noncomputable local instance improvedPrimeFintype (n : ℕ) : Fintype (degreeLT F n) := fintypeDegreeLTK F n

theorem prime_shift_variance {δ : ℝ} (hδ : 0<δ) (hs : δ<1/4114) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop,
      wAvg (fun x : degreeLT F (n+2) => (primeShift n x.1)^2) ≤
        (Iq F n:ℝ)⁻¹+C*(2:ℝ)^(-δ*n) := by
  apply primeShift_full_height_exponential (A:=1) one_pos hδ
  · have h₁ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    have h₂ := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<9/8)
    norm_num at h₁ h₂
    nlinarith only [mul_le_mul_of_nonneg_left h₁ hδ.le,hs,h₂]
  · filter_upwards [two_point_walsh (K:=F) hs] with n H h hi hd
    simpa only [Part41k.walsh_zero_eq_corr,show qK F=2 by decide,Nat.cast_ofNat,one_mul] using H h hi hd 0

end SuperPolyChar2.Part44a
