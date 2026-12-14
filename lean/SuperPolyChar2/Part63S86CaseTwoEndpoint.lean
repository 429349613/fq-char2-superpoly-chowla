import SuperPolyChar2.Part63S86CaseTwoActualKernels
import SuperPolyChar2.Part63S86CaseTwoIntegrated

/-! The actual S86 Case 2 half-edge normalized collar and fixed smooth
cofactor splice. Both kernels are tied to the audited pointwise weights
rather than supplied as analytic assumptions. -/

namespace SuperPolyChar2.Part63.S86CaseTwo
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open SuperPolyChar2.Part36b1b SuperPolyChar2.Part46f SuperPolyChar2.Part46h1
open scoped Classical Topology
noncomputable section

variable {K : Type*} [Field K] [Fintype K]

theorem normalized_collar_schwartz {n : ℕ} (hn : 0<n) {F : K[X]}
    (fM : F.Monic) (fn : F.natDegree=n) {δ : ℝ} (hδ : 0<δ) :
    ((movingSmoothCollar n (s86SmoothDegreeWeight (1/δ) n) F / (n:ℝ):ℝ):ℂ) =
      (δ:ℂ) * schwartzMu collarSchwartz (δ*n) (n/2) F := by
  have hf : F∈monics K n := mem_monic_layer.mpr ⟨fM,fn⟩
  have nr : (0:ℝ)<n := by exact_mod_cast hn
  rw [S86.actual_collar _ hn hf,
    show (n:ℝ)*S86.profile (1/δ) n F 0 / n = S86.profile (1/δ) n F 0 by field_simp]
  simp only [S86.profile,zero_add,schwartzMu,Complex.ofReal_sum,mul_sum]
  apply sum_congr rfl
  intro D hD
  have dF := (mem_monicDivisorsK fM.ne_zero).mp hD
  have deg : D.natDegree≤n := fn ▸ natDegree_le_of_dvd dF.2 fM.ne_zero
  rw [actual_kernel_eq hn deg hδ,collarSchwartz_apply]
  push_cast
  ring

theorem normalized_collar_abs {n : ℕ} (hn : 0<n) {F : K[X]}
    (fM : F.Monic) (fn : F.natDegree=n) {δ : ℝ} (hδ : 0<δ) :
    |movingSmoothCollar n (s86SmoothDegreeWeight (1/δ) n) F / (n:ℝ)| =
      δ*‖schwartzMu collarSchwartz (δ*n) (n/2) F‖ := by
  simpa only [Complex.norm_real,Real.norm_eq_abs,norm_mul,abs_of_pos hδ] using
    congrArg (fun t : ℂ => ‖t‖) (normalized_collar_schwartz hn fM fn hδ)

/-- The fixed cofactor Γg, with the actual polynomial degree inserted. -/
def fixedGamma (n : ℕ) (F : K[X]) : ℝ :=
  ∑ D∈monicDivisorsK F, (muK D:ℝ)*splice (1-(D.natDegree:ℝ)/n)

theorem fixedGamma_schwartz (n : ℕ) (F : K[X]) :
    (fixedGamma n F:ℂ) = schwartzMu spliceSchwartz n 0 F := by
  simp only [fixedGamma,schwartzMu,Complex.ofReal_sum,sub_zero,spliceSchwartz_apply]
  apply sum_congr rfl
  intro D _
  push_cast
  rfl

theorem fixedGamma_abs (n : ℕ) (F : K[X]) :
    |fixedGamma n F| = ‖schwartzMu spliceSchwartz n 0 F‖ := by
  simpa only [Complex.norm_real,Real.norm_eq_abs] using
    congrArg (fun t : ℂ => ‖t‖) (fixedGamma_schwartz n F)

variable [CharP K 2]
attribute [local instance] fintypeMonicDegK

/-- Mechanized S86 Case 2 on the actual square-thin heavy sector, at the
exact smooth collar of the Part63 endpoint. No exception or local sieve
bound is left as a hypothesis. The exceptional square-thick sector is
handled independently by actual_exceptional_divisor_pair. -/
theorem s86_actual_caseTwo {n : ℕ} {h : K[X]} {δ : ℝ}
    (hn : 0<n) (hd : 0<δ) (hd1 : δ≤1) (hh : h.degree<n) (h0 : h≠0)
    (hadm : qK K = 2 → X*(X+1)∣h) :
    (n:ℝ)^2 *
      ((∑ F : MonicDegK K n, if IsCoprime h F.val ∧ heavySmoothRegion δ n F.val then
        |movingSmoothCollar n (s86SmoothDegreeWeight (1/δ) n) F.val/(n:ℝ)| *
          |fixedGamma n (F.val+h)| else 0) / (qK K:ℝ)^n) ≤
      freqDecayConst K * movingSingular h * Real.exp (-(3:ℝ)/(100*δ)) *
        FourierMoment collarSchwartz (FExp+1) * FourierMoment spliceSchwartz (YExp+1) := by
  have Hfin := actual_heavy_schwartz hn hd hd1 hh h0 hadm collarSchwartz spliceSchwartz (n/2) 0
  have ee (F : MonicDegK K n) :
      (if IsCoprime h F.val ∧ heavySmoothRegion δ n F.val then
        |movingSmoothCollar n (s86SmoothDegreeWeight (1/δ) n) F.val/(n:ℝ)| *
          |fixedGamma n (F.val+h)| else 0) =
      δ*(if IsCoprime h F.val ∧ heavySmoothRegion δ n F.val then
        ‖schwartzMu collarSchwartz (δ*n) (n/2) F.val‖ *
          ‖schwartzMu spliceSchwartz n 0 (F.val+h)‖ else 0) := by
    rw [normalized_collar_abs hn F.prop.1 F.prop.2 hd,fixedGamma_abs]
    split <;> ring
  simp_rw [ee,←mul_sum]
  apply le_trans _ Hfin
  simp only [mul_assoc,mul_comm,mul_left_comm,div_eq_mul_inv,le_refl]

end
end SuperPolyChar2.Part63.S86CaseTwo

#print axioms SuperPolyChar2.Part63.S86CaseTwo.normalized_collar_schwartz
#print axioms SuperPolyChar2.Part63.S86CaseTwo.s86_actual_caseTwo
