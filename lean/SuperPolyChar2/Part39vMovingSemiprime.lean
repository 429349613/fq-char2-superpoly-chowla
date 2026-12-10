import SuperPolyChar2.Part39uMovingPair
import SuperPolyChar2.Part37bSquareTails

/-! # Uniform moving-target Möbius cancellation on products of two primes -/

namespace SuperPolyChar2.Part39v

open Polynomial Finset Filter
open Char2Chowla.Part27a1 Char2Chowla.Part27b1A Char2Chowla.Part27b2A Char2Chowla.Part27b2D
open SuperPolyChar2.Part32a SuperPolyChar2.Part32d SuperPolyChar2.Part34 SuperPolyChar2.Part36a
open SuperPolyChar2.Part37b SuperPolyChar2.Part37d SuperPolyChar2.Part37h
open SuperPolyChar2.Part39a SuperPolyChar2.Part39d SuperPolyChar2.Part39j
open scoped Classical Topology

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable local instance (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Fintype (degreeLT F n) := fintypeDegreeLTK F n
noncomputable local instance (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Fintype (MonicDegK F n) := fintypeMonicDegK F n

noncomputable def movingPrimePair (N : K[X]) (A B : ℕ) : ℝ :=
  (∑ p ∈ monicIrredFinsetK K A, ∑ q ∈ monicIrredFinsetK K B,
    (muK (N+p*q) : ℝ)) / ((Iq K A : ℝ)*Iq K B)

/-- Transfer the two-row Möbius estimate to the original prime pair. -/
theorem movingPrimePair_of_dilated {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    {N : K[X]} (hNm : N.Monic) (hNdeg : N.natDegree = A+B+1) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hpair : ∀ c a : Fin 2 → K[X], (∀ i, (c i).Monic) → (∀ i, (c i).natDegree ≤ B) →
      (∀ i, (a i).Monic) → (∀ i, (a i).natDegree = A + 2*(c i).natDegree + 1) →
      (c 1)^2*a 0 + (c 0)^2*a 1 ≠ 0 →
      (∀ π ∈ monicIrredFinsetK K (witnessRadius (effectiveRows K 2) A - 1),
        ∀ F : MonicDegK K A, ∀ i (P : K[X]), Irreducible P →
          4*witnessRadius (effectiveRows K 2) A < P.natDegree →
          P ∣ rows π c a F.1 i → ¬ P ∣ c i) →
        |wAvg (dilCorrIntegrandK c a A)| ≤ Δ) :
    |movingPrimePair N A B| ≤
      Real.sqrt (2*(A : ℝ)*(2*(B : ℝ)/(qK K : ℝ)^B + Δ)) +
      2*(N.natDegree : ℝ)/(qK K : ℝ)^B := by
  classical
  unfold movingPrimePair
  apply cs_semiprime_moving_le hA hB N hNm.ne_zero (fun F Q => (muK (N+F*Q):ℝ))
    (fun F Q => by exact_mod_cast abs_muK_le_one (N+F*Q)) hΔ
  intro p hp q hq hpN hqN hpq
  let c : Fin 2 → K[X] := ![p,q]
  let a := fun i => c i*N
  have hps (i : Fin 2) : c i ∈ monicIrredFinsetK K B := by fin_cases i <;> assumption
  have hs (i : Fin 2) := mem_monicIrredFinsetK_iff.mp (hps i)
  have hcn (i : Fin 2) : ¬ c i ∣ N := by fin_cases i <;> assumption
  have hd (i : Fin 2) : (a i).natDegree = A+2*(c i).natDegree+1 := by
    dsimp only [a]; rw [Polynomial.natDegree_mul (hs i).1.ne_zero hNm.ne_zero, hNdeg, (hs i).2.2]; omega
  have hV : (c 1)^2*a 0+(c 0)^2*a 1 ≠ 0 := by
    rw [show (c 1)^2*a 0+(c 0)^2*a 1=c 0*c 1*N*(c 0+c 1) by dsimp only [a]; ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hs 0).1.ne_zero (hs 1).1.ne_zero) hNm.ne_zero)
      (fun he => hpq (add_eq_zero_iff_eq_polyK.mp he))
  have hh := hpair c a (fun i => (hs i).1) (fun i => (hs i).2.2.le)
    (fun i => (hs i).1.mul hNm) hd hV (fun π hx F i P hi hj hd => by
      have hπ := mem_monicIrredFinsetK_iff.mp hx
      have hh' := not_dvd_class_slope_of_large_dil_conductor (π := π) (S := c i) (R := 1)
        (h := 1) (u := N) hπ.1.ne_zero (hs i).2.1.squarefree one_ne_zero one_ne_zero
        ((hs i).2.1.coprime_iff_not_dvd.mpr (hcn i)) (by rw [hπ.2.2]; omega)
        (by simp) (by simp) hi hj F.1 (by simpa only [one_mul,mul_one,rows,a] using hd)
      simpa only [one_mul,mul_one] using hh')
  have hf (i : Fin 2) (F : K[X]) : muK (N+F*c i) = muK (c i) * muK ((c i)^2*F+a i) := by
    have hfac : c i = c i * (1 : K[X])^2 := by simp
    simpa only [mul_one,a,add_comm N,mul_comm F] using
      (mobius_frob_freeze_identity_Fq hfac (hs i).2.1.squarefree
        ((hs i).2.1.coprime_iff_not_dvd.mpr (hcn i)) F).1
  have hbound := weighted_product_le_of_class_factors (X := degreeLT K A) (fun _ => 1)
    (fun i x => muK (N + (monicOfDegLT A x).1*c i))
    (fun i x => muK ((c i)^2*(monicOfDegLT A x).1+a i)) (fun i => muK (c i)) Δ
    (fun i => abs_muK_le_one _) (fun i x => hf i (monicOfDegLT A x).1)
    (by simpa only [one_mul,wAvg,dilCorrIntegrandK] using hh)
  have he := (monicOfDegLT (K := K) A).sum_comp
    (fun F : MonicDegK K A => (muK (N+F.1*p):ℝ)*(muK (N+F.1*q):ℝ))
  simp only [one_mul,Fin.prod_univ_two,Int.cast_mul,c,Matrix.cons_val_zero,Matrix.cons_val_one] at hbound
  rw [he,card_degreeLTK,Nat.cast_pow] at hbound
  exact hbound

/-- The off-diagonal estimate is uniform in the moving target. -/
theorem movingPrimePair_offdiag :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ A : ℕ in atTop, ∀ B : ℕ, 1 ≤ B →
      B ≤ A/(10000*(effectiveRows K 2+1)) → ∀ N : MonicDegK K (A+B+1),
      |movingPrimePair N.1 A B| ≤
        Real.sqrt (2*(A : ℝ)*(2*(B : ℝ)/(qK K : ℝ)^B + Real.exp (-c*Real.sqrt A))) +
        2*((A+B+1 : ℕ) : ℝ)/(qK K : ℝ)^B := by
  obtain ⟨c,hc,hpair⟩ := Part39u.moving_dilated_pair_sqrt (K := K)
  refine ⟨c,hc,?_⟩
  filter_upwards [hpair,eventually_ge_atTop 1] with A h hA
  intro B hB hlin N
  simpa only [N.2.2] using movingPrimePair_of_dilated hA hB N.2.1 N.2.2
    (Real.exp_pos _).le (h B hlin)

omit [CharP K 2] in
/-- A logarithmic lower cutoff already gives cancellation up to the
positive linear upper bound. -/
theorem log_to_linear_of_offdiag
    (value : (A B : ℕ) → MonicDegK K (A+B+1) → ℝ)
    (keep : ℕ → ℕ → Prop) (hshort : ∀ A B, keep A B → B ≤ A)
    (hoff : ∃ c : ℝ, 0 < c ∧ ∀ᶠ A : ℕ in atTop, ∀ B : ℕ, 1 ≤ B →
      keep A B → ∀ N : MonicDegK K (A+B+1),
      |value A B N| ≤ Real.sqrt (2*(A : ℝ)*(2*(B : ℝ)/(qK K : ℝ)^B + Real.exp (-c*Real.sqrt A))) +
        2*((A+B+1 : ℕ) : ℝ)/(qK K : ℝ)^B) :
    ∀ᶠ A : ℕ in atTop, ∀ B : ℕ, 1 ≤ B → keep A B →
      A^3 ≤ (qK K)^B → ∀ N : MonicDegK K (A+B+1),
        |value A B N| ≤ Real.sqrt (6/(A:ℝ)) + 6/(A:ℝ)^2 := by
  obtain ⟨c,hc,h⟩ := hoff
  filter_upwards [h,absorb_polynomial (P:=2) hc,eventually_ge_atTop 1] with A hA hp hpos
  intro B hB hlin hlow N
  have hBA : B ≤ A := hshort A B hlin
  have hBr : (B:ℝ) ≤ A := by exact_mod_cast hBA
  have hAr : (1:ℝ) ≤ A := by exact_mod_cast hpos
  have hAr' : (0:ℝ) < A := by linarith
  have hlo : (A:ℝ)^3 ≤ (qK K : ℝ)^B := by exact_mod_cast hlow
  have he : Real.exp (-c*Real.sqrt A) ≤ 1/(A:ℝ)^2 := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact hp.trans (Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hc.le (Real.sqrt_nonneg A)]))
  have hd : 2*(B:ℝ)/(qK K : ℝ)^B ≤ 2/(A:ℝ)^2 := by
    calc _ ≤ 2*(A:ℝ)/(A:ℝ)^3 := div_le_div₀ (by positivity) (by linarith) (by positivity) hlo
         _ = _ := by field_simp
  apply (hA B hB hlin N).trans
  apply add_le_add
  · apply Real.sqrt_le_sqrt
    calc _ ≤ 2*(A:ℝ)*(2/(A:ℝ)^2+1/(A:ℝ)^2) :=
           mul_le_mul_of_nonneg_left (add_le_add hd he) (by positivity)
         _ = _ := by field_simp; ring
  · calc _ ≤ 6*(A:ℝ)/(A:ℝ)^3 := div_le_div₀ (by positivity) (by push_cast; linarith) (by positivity) hlo
         _ = _ := by field_simp

theorem movingPrimePair_log_to_linear :
    ∀ᶠ A : ℕ in atTop, ∀ B : ℕ, 1 ≤ B → B ≤ A/(10000*(effectiveRows K 2+1)) →
      A^3 ≤ (qK K)^B → ∀ N : MonicDegK K (A+B+1),
        |movingPrimePair N.1 A B| ≤ Real.sqrt (6/(A:ℝ)) + 6/(A:ℝ)^2 :=
  log_to_linear_of_offdiag (fun A B N => movingPrimePair N.1 A B)
    (fun A B => B ≤ A/(10000*(effectiveRows K 2+1)))
    (fun _ _ h => h.trans (Nat.div_le_self _ _)) movingPrimePair_offdiag

/-- On widths between square root and the linear ceiling, the uniform
moving-target sum has a stretched-exponential saving. -/
theorem sqrt_to_linear_of_offdiag
    (value : (A B : ℕ) → MonicDegK K (A+B+1) → ℝ)
    (keep : ℕ → ℕ → Prop) (hshort : ∀ A B, keep A B → B ≤ A)
    (hoff : ∃ c : ℝ, 0 < c ∧ ∀ᶠ A : ℕ in atTop, ∀ B : ℕ, 1 ≤ B →
      keep A B → ∀ N : MonicDegK K (A+B+1),
      |value A B N| ≤ Real.sqrt (2*(A : ℝ)*(2*(B : ℝ)/(qK K : ℝ)^B + Real.exp (-c*Real.sqrt A))) +
        2*((A+B+1 : ℕ) : ℝ)/(qK K : ℝ)^B) :
    ∃ v : ℝ, 0 < v ∧ ∀ᶠ A : ℕ in atTop, ∀ B : ℕ, Real.sqrt A ≤ B →
      keep A B → ∀ N : MonicDegK K (A+B+1),
        |value A B N| ≤ Real.exp (-v*Real.sqrt A) := by
  obtain ⟨c,hc,h⟩ := hoff
  let v := min c (Real.log 2)
  have hv : 0 < v := lt_min hc (by positivity)
  refine ⟨(v/2)/2,by positivity,?_⟩
  filter_upwards [h,absorb_polynomial (P:=3) (show 0<v/2 by positivity),eventually_ge_atTop 10]
    with A hA hpoly h10
  intro B hB hlin N
  have hAr : (10:ℝ) ≤ A := by exact_mod_cast h10
  have hAp : (0:ℝ) < A := by linarith
  have hBp : 1 ≤ B := by exact_mod_cast ((Real.sqrt_pos.mpr hAp).trans_le hB)
  have hBr : (B:ℝ) ≤ A := by exact_mod_cast hshort A B hlin
  let X := Real.exp (-v*Real.sqrt A)
  let Y := Real.exp (-(v/2)*Real.sqrt A)
  have hX : 0 < X := Real.exp_pos _
  have hY : 0 < Y := Real.exp_pos _
  have hXY : X ≤ Y := Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hv.le (Real.sqrt_nonneg A)])
  have hsq : Y^2 = X := by dsimp [X,Y]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hE : Real.exp (-c*Real.sqrt A) ≤ X := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left ..)) (Real.sqrt_nonneg _))
  have hq2 : (2:ℝ) ≤ qK K := qK_cast_ge_two
  have hd : 1/(qK K : ℝ)^B ≤ X := by
    calc _ ≤ 1/(2:ℝ)^B := by
           exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by norm_num) hq2 _)
         _ ≤ X := by
           rw [one_div,← zpow_natCast,← zpow_neg,← Real.rpow_intCast,
             Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
           apply Real.exp_le_exp.mpr
           push_cast
           have := mul_le_mul (show v ≤ Real.log 2 from min_le_right ..) hB (Real.sqrt_nonneg _)
             (Real.log_nonneg (by norm_num : (1:ℝ)≤2))
           linarith
  have hdiag : 2*(B:ℝ)/(qK K : ℝ)^B ≤ 2*A*X := by
    rw [div_eq_mul_one_div]; exact mul_le_mul (by linarith) hd (by positivity) (by positivity)
  have hN : 2*((A+B+1 : ℕ) : ℝ)/(qK K : ℝ)^B ≤ 6*A*Y := by
    rw [div_eq_mul_one_div]; exact mul_le_mul (by push_cast; linarith) (hd.trans hXY)
      (by positivity) (by positivity)
  have hrad : Real.sqrt (2*(A:ℝ)*(2*(B:ℝ)/(qK K:ℝ)^B + Real.exp (-c*Real.sqrt A))) ≤ (A:ℝ)^2*Y := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    calc _ ≤ 2*(A:ℝ)*(2*A*X+X) := mul_le_mul_of_nonneg_left (add_le_add hdiag hE) (by positivity)
         _ = (2*A*(2*A+1):ℝ)*X := by ring
         _ ≤ ((A:ℝ)^2)^2 * X := by
           apply mul_le_mul_of_nonneg_right _ hX.le
           nlinarith [mul_nonneg (sub_nonneg.mpr hAr) hAp.le,
             sq_nonneg ((A:ℝ)^2-A), sq_nonneg ((A:ℝ)^2-4*A)]
         _ = _ := by rw [mul_pow,hsq]
  calc _ ≤ _ := hA B hBp hlin N
       _ ≤ (A:ℝ)^2*Y + 6*A*Y := add_le_add hrad hN
       _ = ((A:ℝ)^2+6*A)*Y := by ring
       _ ≤ (A:ℝ)^3*Y := by
         apply mul_le_mul_of_nonneg_right _ hY.le
         nlinarith [mul_nonneg (sub_nonneg.mpr hAr) (sq_nonneg (A:ℝ)),
           mul_nonneg (sub_nonneg.mpr hAr) hAp.le]
       _ ≤ _ := hpoly

theorem movingPrimePair_sqrt_to_linear :
    ∃ v : ℝ, 0 < v ∧ ∀ᶠ A : ℕ in atTop, ∀ B : ℕ, Real.sqrt A ≤ B →
      B ≤ A/(10000*(effectiveRows K 2+1)) → ∀ N : MonicDegK K (A+B+1),
        |movingPrimePair N.1 A B| ≤ Real.exp (-v*Real.sqrt A) :=
  sqrt_to_linear_of_offdiag (fun A B N => movingPrimePair N.1 A B)
    (fun A B => B ≤ A/(10000*(effectiveRows K 2+1)))
    (fun _ _ h => h.trans (Nat.div_le_self _ _)) movingPrimePair_offdiag

end SuperPolyChar2.Part39v
