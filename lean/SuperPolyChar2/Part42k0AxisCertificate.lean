import SuperPolyChar2.Part42kMarkedTwoRows


/-! # Arithmetic data of a retained marked axis cell -/

namespace SuperPolyChar2.Part42k

open Polynomial Finset Char2Chowla.Part27a1
open SuperPolyChar2.Part32a SuperPolyChar2.Part32d SuperPolyChar2.Part39a
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance axisMeanBox (m : ℕ) : Fintype (degreeLT K m) := fintypeDegreeLTK K m
noncomputable local instance axisMeanMonic (n : ℕ) : Fintype (MonicDegK K n) := fintypeMonicDegK K n

/-- Shared slope data across all monic base points and both marked rows. -/
structure RetainedInput (K : Type*) [Field K] where
  b : Fin 2 → K[X]
  h : Fin 2 → K[X]
  g : Fin 2 → K[X]
  core : Fin 2 → K[X]
  root : Fin 2 → K[X]
  reduced : Fin 2 → K[X]
  b_eq : ∀ i, b i=g i*(core i*(root i)^2)
  h_eq : ∀ i, h i=g i*reduced i
  sqfree : ∀ i, Squarefree (core i)
  coprime : ∀ i, IsCoprime (core i*(root i)^2) (reduced i)

/-- Finite algebraic conditions realizing a marked fibre at the pair of prime hits.
Every field of the certificate is a degree, divisibility, or polynomial equality. -/
structure AxisCertificate (m J : ℕ) (π a : K[X]) (X : RetainedInput K)
    (p : Fin 2 → K[X]) where
  w : WideRows K
  box : w.α+w.β=m
  margin : w.J=J
  marker : w.P=p
  frozen : ∀ i, X.g i ∣ w.R
  conductor : ∀ i, w.D i=axisD π ((X.core i*X.root i)^2*a+X.core i*X.reduced i)
  offset : ∀ i, w.U i=axisE π ((X.core i*X.root i)^2*a+X.core i*X.reduced i)
  slope : ∀ i, w.c i=π*(X.core i*X.root i)
  axis_unit : ∀ i, ¬π∣w.D i
  height : ∀ i, (w.U i).natDegree≤(w.D i).natDegree ∧ (w.c i).natDegree+(m-1)≤(w.D i).natDegree

/-- Root-extracted signed fibre estimate; the factor 2 covers the exact constant 5122. -/
theorem AxisCertificate.mean_le {m J : ℕ} {π a : K[X]} {X : RetainedInput K} {p : Fin 2 → K[X]}
    (C : AxisCertificate m J π a X p) (hi : Irreducible π) :
    |wAvg (fun u : degreeLT K m => ∏ i, (muK (X.b i*(a+π*u.1^2)+X.h i):ℝ))| ≤
      (5122*(qK K:ℝ)^(-(J:ℤ)))^((2048:ℝ)⁻¹) := by
  have h := retained_shifted_mu_fibre_power C.w a π hi X.b X.h X.g X.core X.root X.reduced
    X.b_eq X.h_eq X.sqfree X.coprime C.frozen C.conductor C.offset C.slope C.axis_unit
    (fun i x => row_height (C.height i).1 (by rw [C.box]; exact (C.height i).2) x)
  rw [C.box,C.margin] at h
  apply (Real.le_rpow_inv_iff_of_pos (abs_nonneg _) (by positivity) (by norm_num : (0:ℝ)<2048)).mpr
  simpa only [show (2048:ℝ)=((2048:ℕ):ℝ) by norm_num,Real.rpow_natCast] using h

/-- The numerical cost of the eighth-power subgroup iteration on the signed fibre. -/
theorem terminal_exp {q : ℝ} (hq : 0<q) (J : ℕ) :
    (5122*q^(-(J:ℤ)))^((2048:ℝ)⁻¹) ≤ 2*Real.exp (-(Real.log q)*(J:ℝ)/2048) := by
  rw [Real.mul_rpow (by norm_num) (by positivity)]
  have h1 : (5122:ℝ)^((2048:ℝ)⁻¹) ≤ 2 := by
    apply (Real.rpow_inv_le_iff_of_pos (by norm_num) (by norm_num) (by norm_num : (0:ℝ)<2048)).mpr
    rw [show (2048:ℝ)=((2048:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    exact (show (5122:ℝ)≤2^(13:ℕ) by norm_num).trans (pow_le_pow_right₀ (by norm_num) (by decide : 13≤2048))
  have h2 : (q^(-(J:ℤ)))^((2048:ℝ)⁻¹) = Real.exp (-(Real.log q)*(J:ℝ)/2048) := by
    rw [←Real.rpow_intCast,←Real.rpow_mul hq.le,Real.rpow_def_of_pos hq]
    push_cast
    congr 1
    ring
  rw [h2]
  exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

/-- The same signed bound in the subgroup formulation used by fixed-slope moments. -/
theorem AxisCertificate.fibreMean_le {n m J : ℕ} {π : K[X]} (x : degreeLT K n)
    {X : RetainedInput K} {p : Fin 2 → K[X]}
    (C : AxisCertificate m J π (monicOfDegLT n x).1 X p) (hi : Irreducible π)
    (hn : π.natDegree+2*m≤n+1) :
    |Part39c.fibreMean (axisSubgroupK π hn) (fun z : degreeLT K n =>
        ∏ i, (muK (X.b i*(monicOfDegLT n z).1+X.h i):ℝ)) x| ≤
      2*Real.exp (-(Real.log (qK K:ℝ))*(J:ℝ)/2048) := by
  have h := C.mean_le hi
  unfold Part39c.fibreMean
  rw [subgroupCard_axisSubgroupK hi.ne_zero hn, sum_axisSubgroupK_eq hi.ne_zero hn, Nat.cast_pow]
  simp_rw [monicOfDegLT_add]
  apply le_trans _ (terminal_exp (qK_cast_pos (K:=K)) J)
  unfold wAvg at h
  rw [card_degreeLTK,Nat.cast_pow] at h
  simpa only [div_eq_inv_mul,one_div,axisShiftEl,mul_one] using h



end SuperPolyChar2.Part42k
