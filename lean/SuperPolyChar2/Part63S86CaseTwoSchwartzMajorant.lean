import SuperPolyChar2.Part63S86CaseTwoMuFourier

/-! Fourier inversion and the exact Möbius product on the actual
divisor weight of a Schwartz kernel, with arbitrary centre and scale. -/

namespace SuperPolyChar2.Part63.S86CaseTwo
open Polynomial Finset Char2Chowla.Part27a1 SuperPolyChar2.Part36b1b
open MeasureTheory
open scoped Classical FourierTransform RealInnerProductSpace
noncomputable section
variable {K : Type*} [Field K] [Fintype K]

private def plane (t u : ℝ) : ℂ := Complex.exp (Complex.I * ((2*Real.pi*t*u:ℝ):ℂ))

private theorem norm_plane (t u : ℝ) : ‖plane t u‖ = 1 := Complex.norm_exp_I_mul_ofReal _

private theorem inversion_apply (f : SchwartzMap ℝ ℂ) (u : ℝ) :
    f u = ∫ t : ℝ, plane t u * (𝓕 f : SchwartzMap ℝ ℂ) t := by
  conv_lhs => rw [←FourierTransform.fourierInv_fourier_eq (F:=SchwartzMap ℝ ℂ) f]
  change (𝓕⁻ (𝓕 f) : SchwartzMap ℝ ℂ) u = _
  rw [SchwartzMap.fourierInv_coe,Real.fourierInv_eq']
  apply integral_congr_ae
  filter_upwards [] with t
  simp only [plane,Real.inner_apply,smul_eq_mul]
  congr 2
  push_cast
  ring

private theorem plane_integrable (f : SchwartzMap ℝ ℂ) (u : ℝ) :
    Integrable (fun t : ℝ => plane t u * (𝓕 f : SchwartzMap ℝ ℂ) t) := by
  apply ((𝓕 f : SchwartzMap ℝ ℂ).integrable.norm).mono'
  · unfold plane
    fun_prop
  · filter_upwards [] with t
    rw [norm_mul,norm_plane,one_mul]

def schwartzMu (f : SchwartzMap ℝ ℂ) (x a : ℝ) (F : K[X]) : ℂ :=
  ∑ D∈monicDivisorsK F,(muK D:ℂ)*f (((D.natDegree:ℝ)-a)/x)

theorem schwartz_mobius_integral {F : K[X]} (fm : F.Monic)
    (f : SchwartzMap ℝ ℂ) (x a : ℝ) :
    schwartzMu f x a F =
      ∫ t : ℝ, ((𝓕 f : SchwartzMap ℝ ℂ) t * plane t (-a/x)) *
        ∏ P∈irredSuppK F, (1-plane t ((P.natDegree:ℝ)/x)) := by
  unfold schwartzMu
  simp_rw [inversion_apply f,←integral_const_mul]
  rw [←integral_finsetSum _ (fun D _ => (plane_integrable f _).const_mul _)]
  apply integral_congr_ae
  filter_upwards [] with t
  let z : ℂ := Complex.I * ((2*Real.pi*t/x:ℝ):ℂ)
  have unplane (D : K[X]) :
      plane t (((D.natDegree:ℝ)-a)/x) = plane t (-a/x) * Complex.exp (z*D.natDegree) := by
    unfold plane z
    rw [←Complex.exp_add]
    congr 1
    push_cast
    ring
  have zp (P : K[X]) : Complex.exp (z*P.natDegree) = plane t ((P.natDegree:ℝ)/x) := by
    unfold plane z
    congr 1
    push_cast
    ring
  calc
    _ = ((𝓕 f : SchwartzMap ℝ ℂ) t * plane t (-a/x)) *
        ∑ D∈monicDivisorsK F,(muK D:ℂ)*Complex.exp (z*D.natDegree) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro D _
      rw [unplane]
      ring
    _ = _ := by rw [mobius_fourier_product fm]; simp_rw [zp]

/-- Exact dual-variable route (no absolute value is taken on individual
divisors). This is the Fourier insertion needed on each actual side of
Case 2. -/
theorem schwartz_mobius_majorant {F : K[X]} (fm : F.Monic)
    (f : SchwartzMap ℝ ℂ) (x a : ℝ) :
    ‖schwartzMu f x a F‖ ≤
      ∫ t : ℝ, ‖(𝓕 f : SchwartzMap ℝ ℂ) t‖ * ∏ P∈irredSuppK F, freqWeight x t P.natDegree := by
  rw [schwartz_mobius_integral fm]
  apply (norm_integral_le_integral_norm _).trans_eq
  apply integral_congr_ae
  filter_upwards [] with t
  rw [norm_mul,norm_mul,norm_plane,mul_one,norm_prod]
  congr 1
  apply prod_congr rfl
  intro P _
  rw [norm_sub_rev]
  unfold plane freqWeight
  congr 3
  ring

end
end SuperPolyChar2.Part63.S86CaseTwo

#print axioms SuperPolyChar2.Part63.S86CaseTwo.schwartz_mobius_integral
#print axioms SuperPolyChar2.Part63.S86CaseTwo.schwartz_mobius_majorant
