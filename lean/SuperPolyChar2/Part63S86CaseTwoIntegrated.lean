import SuperPolyChar2.Part63S86CaseTwoRate
import SuperPolyChar2.Part63S86CaseTwoSchwartzMajorant

/-! Closed Case 2 bound for the actual moving polynomial correlation
with two fixed Schwartz kernels. Fourier inversion does not lose a
factor of n because the pointwise two-frequency arithmetic is applied
after taking the finite average. -/

namespace SuperPolyChar2.Part63.S86CaseTwo
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open MeasureTheory
open scoped Classical FourierTransform
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK

def spectrum (f : SchwartzMap ℝ ℂ) (x : ℝ) (F : K[X]) (t : ℝ) : ℝ :=
  ‖(𝓕 f : SchwartzMap ℝ ℂ) t‖ * ∏ P∈irredSuppK F, freqWeight x t P.natDegree

omit [Fintype K] [CharP K 2] in
theorem spectrum_nonneg (f : SchwartzMap ℝ ℂ) (x : ℝ) (F : K[X]) (t : ℝ) :
    0≤spectrum f x F t :=
  mul_nonneg (norm_nonneg _) (prod_nonneg (fun P _ => freqWeight_nonneg x t P.natDegree))

omit [Fintype K] [CharP K 2] in
theorem spectrum_integrable (f : SchwartzMap ℝ ℂ) (x : ℝ) (F : K[X]) :
    Integrable (spectrum f x F) := by
  apply ((𝓕 f : SchwartzMap ℝ ℂ).integrable.norm.const_mul
    ((2:ℝ)^(irredSuppK F).card)).mono'
  · unfold spectrum freqWeight
    fun_prop
  · filter_upwards [] with t
    rw [Real.norm_of_nonneg (spectrum_nonneg f x F t)]
    unfold spectrum
    rw [mul_comm ((2:ℝ)^(irredSuppK F).card)]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [←prod_const]
    exact prod_le_prod₀ (fun P _ => freqWeight_nonneg x t P.natDegree)
      (fun P _ => freqWeight_le_two x t P.natDegree)

def FourierMoment (f : SchwartzMap ℝ ℂ) (m : ℕ) : ℝ :=
  ∫ t : ℝ, (1+|t|)^m*‖(𝓕 f : SchwartzMap ℝ ℂ) t‖

/-- Integrate the actual heavy-frequency estimate against the two fixed
Schwartz transform densities. The result is an unconditional estimate
for this sector of the true shifted Möbius correlation. -/
theorem actual_heavy_schwartz {n : ℕ} {h : K[X]} {δ : ℝ}
    (hn : 0<n) (hd : 0<δ) (hd1 : δ≤1)
    (hh : h.degree<n) (h0 : h ≠ 0) (hadm : qK K = 2 → X*(X+1)∣h)
    (f g : SchwartzMap ℝ ℂ) (a b : ℝ) :
    (δ*(n:ℝ)^2) *
      ((∑ F : MonicDegK K n, if IsCoprime h F.val ∧ heavySmoothRegion δ n F.val then
        ‖schwartzMu f (δ*n) a F.val‖*‖schwartzMu g n b (F.val+h)‖ else 0) /
        (qK K:ℝ)^n) ≤
      freqDecayConst K * movingSingular h * Real.exp (-(3:ℝ)/(100*δ)) *
        FourierMoment f (FExp+1) * FourierMoment g (YExp+1) := by
  let q : ℝ := qK K
  let c : ℝ := δ*(n:ℝ)^2/q^n
  let E (F : MonicDegK K n) := IsCoprime h F.val ∧ heavySmoothRegion δ n F.val
  let A (F : MonicDegK K n) ξ := spectrum f (δ*n) F.val ξ
  let B (F : MonicDegK K n) t := spectrum g n (F.val+h) t
  let W (F : MonicDegK K n) ξ t := if E F then A F ξ*B F t else 0
  let H (ξ t : ℝ) := c*∑ F : MonicDegK K n, W F ξ t
  let ff (ξ : ℝ) := (1+|ξ|)^(FExp+1)*‖(𝓕 f : SchwartzMap ℝ ℂ) ξ‖
  let gg (t : ℝ) := (1+|t|)^(YExp+1)*‖(𝓕 g : SchwartzMap ℝ ℂ) t‖
  let M := freqDecayConst K*movingSingular h*Real.exp (-(3:ℝ)/(100*δ))
  have q0 : 0<q := by dsimp [q]; exact_mod_cast (qK_pos (K:=K))
  have c0 : 0≤c := by dsimp [c]; positivity
  have ffI : Integrable ff := schwartz_weighted_L1 (𝓕 f) _
  have ggI : Integrable gg := schwartz_weighted_L1 (𝓕 g) _
  have A0 (F : MonicDegK K n) (ξ : ℝ) : 0≤A F ξ := spectrum_nonneg _ _ _ _
  have B0 (F : MonicDegK K n) (t : ℝ) : 0≤B F t := spectrum_nonneg _ _ _ _
  have W0 (F : MonicDegK K n) (ξ t : ℝ) : 0≤W F ξ t := by
    unfold W
    split
    · exact mul_nonneg (A0 F ξ) (B0 F t)
    · exact le_rfl
  have H0 (ξ t : ℝ) : 0≤H ξ t := mul_nonneg c0 (sum_nonneg (fun F _ => W0 F ξ t))
  have P (F : MonicDegK K n) :
      (if E F then ‖schwartzMu f (δ*n) a F.val‖*‖schwartzMu g n b (F.val+h)‖ else 0)
        ≤ ∫ ξ : ℝ, ∫ t : ℝ, W F ξ t := by
    by_cases hE : E F
    · simp only [W,hE,ite_true,integral_const_mul,integral_mul_const]
      have fm := Part63.MovingPrimePower.shift_mem hh (Part46h1.mem_monic_layer.mpr F.prop)
      have f1 := schwartz_mobius_majorant F.prop.1 f (δ*n) a
      have g1 := schwartz_mobius_majorant (Part46h1.mem_monic_layer.mp fm).1 g n b
      exact mul_le_mul f1 g1 (norm_nonneg _) (integral_nonneg (A0 F))
    · simp [W,hE]
  have Wi (F : MonicDegK K n) (ξ : ℝ) : Integrable (W F ξ) := by
    by_cases hg : E F
    · simp only [W,hg,ite_true]
      exact (spectrum_integrable g n (F.val+h)).const_mul _
    · simp [W,hg]
  have Wj (F : MonicDegK K n) : Integrable (fun ξ : ℝ => ∫ t : ℝ,W F ξ t) := by
    by_cases hg : E F
    · simp only [W,hg,ite_true,integral_const_mul]
      exact (spectrum_integrable f (δ*n) F.val).mul_const _
    · simp [W,hg]
  have Csum : (∑ F : MonicDegK K n, ∫ ξ : ℝ, ∫ t : ℝ,W F ξ t) =
      ∫ ξ : ℝ, ∫ t : ℝ, ∑ F : MonicDegK K n,W F ξ t := by
    rw [←integral_finsetSum _ (fun F _ => Wj F)]
    simp_rw [integral_finsetSum _ (fun F _ => Wi F _)]
  have Hpoint (ξ t : ℝ) : H ξ t ≤ M * ff ξ * gg t := by
    have J := heavy_frequency_decay hn hd hd1 hh h0 hadm ξ t
    unfold H
    have HT :
        (∑ F : MonicDegK K n, W F ξ t) =
          (‖(𝓕 f : SchwartzMap ℝ ℂ) ξ‖*‖(𝓕 g : SchwartzMap ℝ ℂ) t‖) *
            ∑ F : MonicDegK K n, if E F then
              (∏ P∈irredSuppK F.val,freqWeight (δ*n) ξ P.natDegree) *
              (∏ P∈irredSuppK (F.val+h),freqWeight n t P.natDegree) else 0 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro F _
      by_cases hg : E F <;> simp [W,hg,A,B,spectrum]
      ring
    rw [HT]
    have Hn := mul_le_mul_of_nonneg_left J (mul_nonneg
      (norm_nonneg ((𝓕 f : SchwartzMap ℝ ℂ) ξ)) (norm_nonneg ((𝓕 g : SchwartzMap ℝ ℂ) t)))
    apply le_trans _ (Hn.trans_eq _)
    · dsimp only [c,q,E]
      simp only [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm,le_refl]
    · unfold M ff gg
      ring
  have pointInner (ξ : ℝ) : (∫ t : ℝ,H ξ t) ≤ ∫ t : ℝ,M*ff ξ*gg t :=
    integral_mono_of_nonneg (ae_of_all _ (H0 ξ)) (ggI.const_mul _) (ae_of_all _ (Hpoint ξ))
  have ii : Integrable (fun ξ : ℝ => ∫ t : ℝ,M*ff ξ*gg t) := by
    simp_rw [integral_const_mul,mul_assoc]
    exact (ffI.mul_const _).const_mul _
  have pointOuter : (∫ ξ : ℝ, ∫ t : ℝ,H ξ t) ≤ ∫ ξ : ℝ, ∫ t : ℝ,M*ff ξ*gg t :=
    integral_mono_of_nonneg (ae_of_all _ (fun ξ => integral_nonneg (H0 ξ))) ii
      (ae_of_all _ pointInner)
  calc
    _ = c * ∑ F : MonicDegK K n,
      if E F then ‖schwartzMu f (δ*n) a F.val‖*‖schwartzMu g n b (F.val+h)‖ else 0 := by
      unfold c E; ring
    _ ≤ c*∑ F : MonicDegK K n, ∫ ξ : ℝ, ∫ t : ℝ,W F ξ t :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun F _ => P F)) c0
    _ = ∫ ξ : ℝ, ∫ t : ℝ,H ξ t := by
      rw [Csum]
      unfold H
      simp_rw [integral_const_mul]
    _ ≤ _ := pointOuter
    _ = ∫ ξ : ℝ, (M*ff ξ)*(∫ t : ℝ,gg t) := by simp_rw [integral_const_mul]
    _ = (M*(∫ t : ℝ,gg t))*(∫ ξ : ℝ,ff ξ) := by
      rw [←integral_const_mul]
      exact integral_congr_ae (ae_of_all _ (fun _ => by ring))
    _ = _ := by unfold M FourierMoment ff gg; ring

end
end SuperPolyChar2.Part63.S86CaseTwo

#print axioms SuperPolyChar2.Part63.S86CaseTwo.spectrum_integrable
#print axioms SuperPolyChar2.Part63.S86CaseTwo.actual_heavy_schwartz
