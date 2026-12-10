import SuperPolyChar2.Part39mLinearWitnessClosure
import SuperPolyChar2.Part37dSemiprimeTransfer

/-! # Shifted Möbius cancellation on products of two primes over the binary field -/
namespace SuperPolyChar2.Part39r

open Polynomial Finset Filter
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A Char2Chowla.Part27b2D
open SuperPolyChar2.Part32d SuperPolyChar2.Part37d SuperPolyChar2.Part39a
open SuperPolyChar2.Part39d SuperPolyChar2.Part39m
open scoped Classical Topology

/-- The normalized sum on prime pairs; the two prime degrees need not be equal. -/
noncomputable def shiftedPrimePair (A B : ℕ) : ℝ :=
  (∑ p ∈ monicIrredFinsetK (ZMod 2) A, ∑ q ∈ monicIrredFinsetK (ZMod 2) B,
    (muK (p*q+1) : ℝ)) / ((Iq (ZMod 2) A : ℝ) * Iq (ZMod 2) B)

theorem shiftedPrimePair_offdiag :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ A : ℕ in atTop, ∀ B : ℕ, 1 ≤ B → B ≤ A/1000 →
      |shiftedPrimePair A B| ≤
        Real.sqrt (2 * (A:ℝ) * (2 * (B:ℝ) / (2:ℝ)^B + Real.exp (-c*Real.sqrt A))) := by
  classical
  obtain ⟨c,hc,hpair⟩ := retained_pair_sqrt_F2
  refine ⟨c,hc,?_⟩
  filter_upwards [hpair,eventually_ge_atTop 1] with A hbound hA
  intro B hB hBA
  let K := ZMod 2
  let _ : Fintype (MonicDegK K A) := fintypeMonicDegK K A
  let _ : Fintype (degreeLT K A) := fintypeDegreeLTK K A
  have hq : qK K = 2 := by decide
  unfold shiftedPrimePair
  rw [show (2 : ℝ)^B = (qK K : ℝ)^B by rw [hq]; norm_num]
  apply cs_semiprime_avg_le_gen (K := K) hA hB (monicIrredFinsetK K B) Subset.rfl
    (fun p q => (muK (p*q+1) : ℝ)) (fun a q => by exact_mod_cast abs_muK_le_one (a*q+1))
    (Real.exp_pos _).le
  intro p hp q hq' hpq
  let b : Fin 2 → K[X] := ![p,q]
  have hm (i : Fin 2) : b i ∈ monicIrredFinsetK K B := by fin_cases i <;> assumption
  have hs (i : Fin 2) := mem_monicIrredFinsetK_iff.mp (hm i)
  have H := hbound B hBA b (fun i => (hs i).1) (fun i => (hs i).2.2.le) hpq (fun i => by
    rintro ⟨s,_,hds,hd⟩
    have hu := (hs i).2.1.squarefree s (by simpa only [sq] using hd)
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega)
  have he :
      (∑ x : degreeLT K A, ((∏ i, muK (b i * (monicOfDegLT A x).1 + 1) : ℤ) : ℝ)) =
      ∑ a : MonicDegK K A, (muK (a.1*p+1) : ℝ) * (muK (a.1*q+1) : ℝ) := by
    refine Fintype.sum_equiv (monicOfDegLT (K := K) A) _ _ (fun x => ?_)
    simp only [Fin.prod_univ_two, Int.cast_mul, b, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mul_comm p, mul_comm q]
  rw [wAvg, he, card_degreeLTK, Nat.cast_pow] at H
  exact H

/-- The algebraic lower bandwidth condition is equivalent to
`3 log_2(A) ≤ B` for positive A. -/
theorem shiftedPrimePair_log_to_linear :
    ∀ᶠ A : ℕ in atTop, ∀ B : ℕ, 1 ≤ B → B ≤ A/1000 → A^3 ≤ 2^B →
      |shiftedPrimePair A B| ≤ Real.sqrt (6/(A:ℝ)) := by
  obtain ⟨c,hc,h⟩ := shiftedPrimePair_offdiag
  filter_upwards [h, absorb_polynomial (P:=2) hc, eventually_ge_atTop 1] with A hA hpoly hpos
  intro B hB hBA hlow
  have hAr : (0:ℝ) < A := by exact_mod_cast (show 0 < A by omega)
  have hBA' : (B:ℝ) ≤ A := by exact_mod_cast (show B≤A by omega)
  have hlow' : (A:ℝ)^3 ≤ (2:ℝ)^B := by exact_mod_cast hlow
  have hE : Real.exp (-c*Real.sqrt A) ≤ 1/(A:ℝ)^2 := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact hpoly.trans (Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hc.le (Real.sqrt_nonneg A)]))
  have hd : 2*(B:ℝ)/(2:ℝ)^B ≤ 2/(A:ℝ)^2 := by
    calc _ ≤ (2*(A:ℝ))/(A:ℝ)^3 := div_le_div₀ (by positivity) (by linarith) (by positivity) hlow'
         _ = _ := by field_simp
  refine (hA B hB hBA).trans (Real.sqrt_le_sqrt ?_)
  calc 2*(A:ℝ)*_ ≤ 2*(A:ℝ)*(2/(A:ℝ)^2+1/(A:ℝ)^2) :=
        mul_le_mul_of_nonneg_left (add_le_add hd hE) (by positivity)
       _ = _ := by field_simp; ring

/-- In particular all permitted positive linear ratios enjoy a square-root
exponential saving. The lower threshold already starts at square-root width. -/
theorem shiftedPrimePair_sqrt_to_linear :
    ∃ v : ℝ, 0 < v ∧ ∀ᶠ A : ℕ in atTop, ∀ B : ℕ, Real.sqrt A ≤ B → B ≤ A/1000 →
      |shiftedPrimePair A B| ≤ Real.exp (-v * Real.sqrt A) := by
  obtain ⟨c,hc,h⟩ := shiftedPrimePair_offdiag
  let v := min c (Real.log 2)
  have hv : 0 < v := lt_min hc (by positivity)
  refine ⟨v / 4,by positivity,?_⟩
  filter_upwards [h, absorb_polynomial (P := 3) hv, eventually_ge_atTop 6] with A hA habs h6
  intro B hB hBA
  have hApos : 0 < (A:ℝ) := by exact_mod_cast (show 0<A by omega)
  have hBpos : 1 ≤ B := by
    have : (0:ℝ) < B := (Real.sqrt_pos.mpr hApos).trans_le hB
    exact_mod_cast this
  let X := Real.exp (-v*Real.sqrt A)
  have hX : 0 < X := Real.exp_pos _
  have hΔ : Real.exp (-c*Real.sqrt A) ≤ X := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left ..)) (Real.sqrt_nonneg _))
  have hd : 1/(2:ℝ)^B ≤ X := by
    rw [one_div, ← zpow_natCast, ← zpow_neg, ← Real.rpow_intCast,
      Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    apply Real.exp_le_exp.mpr
    push_cast
    have he := mul_le_mul (show v ≤ Real.log 2 from min_le_right ..) hB
      (Real.sqrt_nonneg _) (Real.log_nonneg (by norm_num : (1:ℝ)≤2))
    linarith
  have hBr : (B:ℝ) ≤ A := by exact_mod_cast (show B≤A by omega)
  have hdiag : 2*(B:ℝ)/(2:ℝ)^B ≤ 2*A*X := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul (by linarith) hd (by positivity) (by positivity)
  have h6r : (6:ℝ) ≤ A := by exact_mod_cast h6
  have hpoly : 2*(A:ℝ)*(2*A*X + X) ≤ (A:ℝ)^3*X := by
    have h₁ : (A:ℝ)*(A-4) ≥ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr h6r) hApos.le]
    have h₂ := mul_le_mul_of_nonneg_left h₁ hApos.le
    calc _ = (2*(A:ℝ)*(2*A + 1))*X := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith only [h₂]) hX.le
  have hrad := ((mul_le_mul_of_nonneg_left (add_le_add hdiag hΔ) (by positivity : 0 ≤ 2*(A:ℝ))).trans hpoly).trans habs
  calc _ ≤ _ := hA B hBpos hBA
       _ ≤ _ := Real.sqrt_le_sqrt hrad
       _ = _ := by
         rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
         congr 1
         ring

/-- A concrete positive-linear family in the total degree of the product. -/
theorem shiftedPrimePair_linear_example :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ A : ℕ in atTop,
       |shiftedPrimePair A (A/4000)| ≤ Real.exp (-c*Real.sqrt A) := by
  obtain ⟨c,hc,h⟩ := shiftedPrimePair_sqrt_to_linear
  refine ⟨c,hc,?_⟩
  filter_upwards [h,eventually_ge_atTop 64000000] with A hA hbig
  apply hA _ _ (by omega)
  have hscale : A ≤ 8000*(A/4000) := by omega
  have hquot : 8000 ≤ A/4000 := by omega
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  have h := Nat.mul_le_mul_right (A/4000) hquot
  exact_mod_cast hscale.trans (by simpa only [sq] using h)

end SuperPolyChar2.Part39r
