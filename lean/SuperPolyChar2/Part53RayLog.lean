import SuperPolyChar2.Part53RayEuler
import SuperPolyChar2.Part53GeometricPage

/-! # The interior 3–4–1 log-derivative inequality for exactly the joint Euler traces -/
namespace SuperPolyChar2.Part53RayLog
open Polynomial Finset Char2Chowla.Part27a1
open Part53RayEuler Part53RaySeries
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]

theorem sum_rotated {d : ℕ} (a : Fin d → ℂ) (c : ℂ) (s : ℝ) (n : ℕ) :
    s^n * (c^n * ∑ i,(a i)^n).re =
    ∑ i, (((s:ℂ)*c*a i)^n).re := by
  rw [mul_sum,Complex.re_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_pow,mul_pow,←Complex.ofReal_pow,mul_assoc]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

/-- The analytic inequality for a nonprincipal joint ray character whose
square is also nonprincipal. No lower bound on the root gap is used. -/
theorem actual_three_four_one_log [CharP K 2] {M : K[X]} (hm : M.Monic) {k : ℕ}
    (chi : Ray M k →* ℂ) {d e : ℕ} (a : Fin d → ℂ) (b : Fin e → ℂ)
    (ta : ∀ n : ℕ, 1 ≤ n → (rayWeight M k chi).trace n = -(∑ i, (a i)^n))
    (tb : ∀ n : ℕ, 1 ≤ n → (rayWeight M k (chi^2)).trace n = -(∑ i, (b i)^n))
    (w : ℂ) (hw : ‖w‖=1) {r : ℝ} (r0 : 0 ≤ r) (r1 : r < 1) :
    let z := fun i => ((r/(qK K:ℝ):ℝ):ℂ)*w*a i
    let u := fun i => ((r/(qK K:ℝ):ℝ):ℂ)*(w^2)*b i
    4*(∑ i,(z i/(1-z i)).re) + (∑ i,(u i/(1-u i)).re) ≤ 3*r/(1-r) := by
  dsimp only
  let q : ℝ := qK K
  have qpos : 0 < q := qK_cast_pos
  let s : ℝ := r/q
  have sn : 0 ≤ s := div_nonneg r0 qpos.le
  have sq : s*q = r := div_mul_cancel₀ _ qpos.ne'
  have inside (c : ℂ) (hc : ‖c‖=1) (z : ℂ) (hz : ‖z‖≤q) :
      ‖(s:ℂ)*c*z‖ < 1 := by
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg sn,hc,mul_one]
    exact ((mul_le_mul_of_nonneg_left hz sn).trans_eq sq).trans_lt r1
  have hw2 : ‖w^2‖=1 := by rw [norm_pow,hw,one_pow]
  apply Part53GeometricPage.three_four_one_log_bound univ univ _ _
    (fun i _ => inside w hw (a i) (ray_spectral_radius hm chi a ta i))
    (fun i _ => inside (w^2) hw2 (b i) (ray_spectral_radius hm (chi^2) b tb i)) r0 r1
  intro n
  let j := n+1
  have h := ray_trace_positive hm chi w hw (Nat.succ_pos n)
  change 0 ≤ 3*q^j + 4*(w^j * (rayWeight M k chi).trace j).re +
      ((w^j)^2 * (rayWeight M k (chi^2)).trace j).re at h
  simp only [ta j (Nat.succ_pos n),tb j (Nat.succ_pos n),mul_neg,Complex.neg_re] at h
  have wpower : (w^j)^2=(w^2)^j := by rw [←pow_mul,←pow_mul,Nat.mul_comm j 2]
  rw [wpower] at h
  have h' := mul_nonneg (pow_nonneg sn j) h
  have sqpow : s^j*q^j = r^j := by rw [←mul_pow,sq]
  change 0 ≤ 3*r^j - 4*(∑ i, (((s:ℂ)*w*a i)^j).re) -
    (∑ i, (((s:ℂ)*(w^2)*b i)^j).re)
  rw [←sum_rotated a w s j,←sum_rotated b (w^2) s j]
  nlinarith only [h',sqpow]

end
end SuperPolyChar2.Part53RayLog
#print axioms SuperPolyChar2.Part53RayLog.actual_three_four_one_log