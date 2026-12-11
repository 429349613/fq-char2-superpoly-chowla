import SuperPolyChar2.Part51LambdaAsymptotic
import SuperPolyChar2.Part51RoughTransfer
import SuperPolyChar2.FrobRankNullityObstruction
import SuperPolyChar2.Part51Main
import SuperPolyChar2.Part51LambdaUniform

/-! # Actual quadratic families as one-term linearized families -/

namespace SuperPolyChar2.Part51Quadratic

open Filter Polynomial SuperPolyChar2.Part51 SuperPolyChar2.Part51TypeITransfer
open SuperPolyChar2.Part51RoughTransfer SuperPolyChar2.Part51Schedule
open SuperPolyChar2.Part51LambdaAsymptotic
open Char2Chowla.Part27a1 Char2Chowla.Part27a3A

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- A quadratic value with all coefficients allowed to be nonmonic. -/
noncomputable def quadraticEval (C A B F : K[X]) : K[X] := C*F^2+A*F+B

/-- No monicity condition on C is needed. The normalized squarefree
factorization absorbs the leading scalar into the square over K. -/
theorem quadratic_coefficient_factorization {C : K[X]} (hC : C≠0) :
    ∃ Q c : K[X], Q.Monic ∧ Squarefree Q ∧ c≠0 ∧ C=Q*c^2 ∧
      Q.natDegree≤C.natDegree ∧ c.natDegree≤C.natDegree := by
  obtain ⟨Q,c,hQ,hQs,hc,he⟩ := SuperPolyChar2.FrobObstruction.exists_sqfree_core_mul_sq hC
  have hd : C.natDegree=Q.natDegree+2*c.natDegree := by
    rw [he,natDegree_mul hQ.ne_zero (pow_ne_zero _ hc),natDegree_pow]
  exact ⟨Q,c,hQ,hQs,hc,he,by omega,by omega⟩

omit [Fintype K] [CharP K 2] in
/-- Equality of the values, not merely equality after averaging. -/
theorem linearized_one_eq_quadratic (Q A B c F : K[X]) :
    linearized Q A B (fun _ : Fin 1 => c) F = quadraticEval (Q*c^2) A B F := by
  simp only [linearized,Fin.sum_univ_one,Fin.val_zero,frobIter_eq_pow,pow_zero,pow_one,quadraticEval]
  ring

/-- One normalized representation with an explicit coefficient-height
bound, all nondegenerate data retained. -/
theorem quadratic_as_linearized {C A B : K[X]} (hC : C≠0) :
    ∃ Q : K[X], ∃ c : Fin 1 → K[X],
      Q.Monic ∧ Squarefree Q ∧ c (Fin.last 0)≠0 ∧
      HeightLE Q A B c (max C.natDegree (max A.natDegree B.natDegree)) ∧
      ∀ F, linearized Q A B c F=quadraticEval C A B F := by
  obtain ⟨Q,c,hQ,hQs,hc,he,hQd,hcd⟩ := quadratic_coefficient_factorization hC
  refine ⟨Q,fun _ => c,hQ,hQs,hc,⟨hQd.trans (le_max_left ..),?_,?_,?_⟩,?_⟩
  · exact (le_max_left A.natDegree B.natDegree).trans (le_max_right ..)
  · exact (le_max_right A.natDegree B.natDegree).trans (le_max_right ..)
  · intro _
    exact hcd.trans (le_max_left ..)
  · intro F
    simpa only [← he] using linearized_one_eq_quadratic Q A B c F

open Asymptotics

/-- A genuine height-uniform bound on linearized values specializes to
the complete normalized quadratic means and gives the stated rate. -/
theorem quadratic_isBigO_of_height_uniform {C A B : K[X]} (hC : C≠0) (hA : A≠0)
    (w : K[X] → ℝ) (L : ℝ) (hL : 0≤L) (hmain : HeightUniformEstimate K 0 w L) :
    IsBigO atTop (fun n => monicAvg n (fun F => w (quadraticEval C A B F)))
      (fun n : ℕ => Real.sqrt (Real.log (n:ℝ)/(n:ℝ))) := by
  obtain ⟨Q,c,hQ,hQs,hc,hh,he⟩ := quadratic_as_linearized (A:=A) (B:=B) hC
  let h := max C.natDegree (max A.natDegree B.natDegree)
  apply IsBigO.of_bound (L*((h:ℝ)+2))
  have hlog : ∀ᶠ n : ℕ in atTop, 1≤Real.log (n:ℝ) :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop (2:ℕ),hlog] with n hn hln
  have hn' : 0<n := by omega
  have hnorm := hmain Q A B c h n hh hQ hQs hA hc hn'
  simp only [he] at hnorm
  have hnr : (0:ℝ)<n := by positivity
  have hb : ((h:ℝ)+1+decayScale n)/(n:ℝ) ≤ ((h:ℝ)+2)*targetRate 0 n := by
    have hs := targetRate_ge_inv (m:=0) hn hln
    have ht : decayScale n/(n:ℝ)=targetRate 0 n := by simp [targetRate,decayScale]
    rw [add_div,ht,div_eq_mul_inv]
    calc
      _ ≤ ((h:ℝ)+1)*targetRate 0 n+targetRate 0 n :=
        add_le_add_left (mul_le_mul_of_nonneg_left hs (by positivity)) _
      _ = _ := by ring
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    ← targetRate_zero_eq_sqrt_log_div hn']
  exact hnorm.trans (by
    rw [mul_div_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left hb hL)

/-- The corresponding cancellation statement uses the same actual mean. -/
theorem quadratic_tendsto_zero_of_height_uniform {C A B : K[X]} (hC : C≠0) (hA : A≠0)
    (w : K[X] → ℝ) (L : ℝ) (hL : 0≤L) (hmain : HeightUniformEstimate K 0 w L) :
    Tendsto (fun n => monicAvg n (fun F => w (quadraticEval C A B F))) atTop (nhds 0) := by
  apply (quadratic_isBigO_of_height_uniform hC hA w L hL hmain).trans_tendsto
  apply (tendsto_targetRate_zero 0).congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  exact targetRate_zero_eq_sqrt_log_div hn

/-- The same uniform input yields Type I estimates on all monic M,
without requiring M to be squarefree. -/
theorem quadratic_typeI_of_height_uniform {C A B : K[X]} (hC : C≠0) (hA : A≠0)
    (w : K[X] → ℝ) (hw : ∀ P, |w P|≤1)
    (L : ℝ) (hL : 0≤L) (hmain : HeightUniformEstimate K 0 w L) :
    ∃ D : ℝ, 0≤D ∧ ∀ (M : K[X]) (n : ℕ), M.Monic → 2≤n →
      |multipleAvg M n (fun F => w (quadraticEval C A B F))| ≤
        D*((M.natDegree:ℝ)+decayScale n)/(n:ℝ) := by
  obtain ⟨Q,c,hQ,hQs,hc,hh,he⟩ := quadratic_as_linearized (A:=A) (B:=B) hC
  let h := max C.natDegree (max A.natDegree B.natDegree)
  refine ⟨max 2 (2*L*((h:ℝ)+2^(0+1)+2)), (by positivity), ?_⟩
  intro M n hM hn
  have h := uniform_typeI_transfer hL hw hmain hh hQ hQs hA hc hM
    (by omega : 0<n) (one_le_decayScale hn)
  simpa only [he] using h

/-- The rough cutoff transfer uses the same actual quadratic integrand
and the correct normalized mass of each conditioning progression. -/
theorem quadratic_rough_tendsto_zero_of_typeI (C A B : K[X])
    (w : K[X] → ℝ) (hw : ∀ P, |w P|≤1) (D : ℝ) (hD : 0≤D)
    (hI : ∀ᶠ n : ℕ in atTop, ∀ (M : K[X]), M.Monic →
      |multipleAvg M n (fun F => w (quadraticEval C A B F))| ≤
        D*((M.natDegree:ℝ)+decayScale n)/(n:ℝ)) :
    Tendsto (fun n => roughAverage K (cutoff n) n
      (fun F => w (quadraticEval C A B F))) atTop (nhds 0) := by
  classical
  let f := fun F => w (quadraticEval C A B F)
  apply tendsto_roughAverage_zero_of_typeI K f D hD (fun n F => hw _)
  filter_upwards [schedule_bounds, hI] with n hs hIn
  intro M hM hMdeg
  have hMn : M.natDegree≤n := hMdeg.trans hs.2.2.2.2.2.2
  have he : progressionSum K n M f / (qK K : ℝ)^n =
      invNorm K M * multipleAvg M n f := by
    unfold progressionSum
    rw [← Finset.sum_filter]
    rw [Finset.sum_subtype _ (p:=fun F : MonicDegK K n => M ∣ F.val) (fun _ => by simp)]
    simpa only [invNorm,inv_pow] using full_mass_monic_multiples hM hMn f
  have hQ : 0 < (qK K : ℝ)^n := pow_pos qK_cast_pos _
  have hInv : 0 ≤ invNorm K M := by unfold invNorm; positivity
  have habs := congrArg abs he
  rw [abs_div,abs_of_pos hQ,abs_mul,abs_of_nonneg hInv] at habs
  have h : |progressionSum K n M f| / (qK K : ℝ)^n ≤
      invNorm K M * (D*((M.natDegree:ℝ)+decayScale n)/(n:ℝ)) := by
    rw [habs]
    exact mul_le_mul_of_nonneg_left (hIn M hM) hInv
  refine ((div_le_iff₀ hQ).mp h).trans_eq ?_
  unfold decayScale
  ring

theorem quadratic_rough_tendsto_zero_of_height_uniform {C A B : K[X]}
    (hC : C≠0) (hA : A≠0) (w : K[X] → ℝ) (hw : ∀ P, |w P|≤1)
    (L : ℝ) (hL : 0≤L) (hmain : HeightUniformEstimate K 0 w L) :
    Tendsto (fun n => roughAverage K (cutoff n) n
      (fun F => w (quadraticEval C A B F))) atTop (nhds 0) := by
  obtain ⟨D,hD,hI⟩ := quadratic_typeI_of_height_uniform (B:=B) hC hA w hw L hL hmain
  apply quadratic_rough_tendsto_zero_of_typeI C A B w hw D hD
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  exact fun M hM => hI M n hM hn

/-- The height-uniform boundary-free input implies the short-family
input needed for the global Liouville square peel. The linear coefficient
is fixed and all other transformed degrees are logarithmic. -/
theorem uniformShortMobius_of_height_uniform {d : ℕ} (A : K[X])
    (c : Fin (d+1) → K[X]) (hA : A≠0) (hc : c (Fin.last d)≠0)
    (L : ℝ) (hL : 0≤L)
    (hmain : HeightUniformEstimate K d (fun F => (muK F:ℝ)) L) :
    UniformShortMobius A c := by
  intro D hD
  let E : ℝ := A.natDegree+3*D+3
  have hE : 0≤E := by dsimp [E]; positivity
  refine ⟨L*E,mul_nonneg hL hE,?_⟩
  filter_upwards [eventually_ge_atTop (4:ℕ)] with n hn
  intro k B' c' hnk hkn hB hc' hnz
  have hk : 2≤k := by omega
  have hk' : (0:ℝ)<k := by exact_mod_cast (by omega : 0<k)
  have hkn' : (n:ℝ)≤2*(k:ℝ) := by exact_mod_cast hnk
  have hk2 : (2:ℝ)≤k := by exact_mod_cast hk
  have hlog : Real.log ((n:ℝ)+1) ≤ 3*Real.log (k:ℝ) := by
    calc
      _ ≤ Real.log (3*(k:ℝ)) := Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 3+Real.log (k:ℝ) := Real.log_mul (by norm_num) hk'.ne'
      _ ≤ _ := by
        have hh : Real.log 3 ≤ Real.log ((k:ℝ)^2) :=
          Real.log_le_log (by norm_num) (by nlinarith)
        rw [Real.log_pow] at hh
        norm_num at hh
        linarith only [hh]
  have hln : 0≤Real.log (k:ℝ) := Real.log_nonneg (by linarith)
  have hlogS : Real.log (k:ℝ)≤decayScale k := by
    unfold decayScale
    apply (Real.le_sqrt hln (by positivity)).mpr
    have h0 := (Real.log_le_sub_one_of_pos hk').trans (sub_le_self _ (by norm_num))
    simpa only [sq] using mul_le_mul_of_nonneg_right h0 hln
  let J : ℕ := ⌈D*Real.log ((n:ℝ)+1)⌉₊
  let h := max A.natDegree J
  have hJ : (J:ℝ) < D*Real.log ((n:ℝ)+1)+1 :=
    Nat.ceil_lt_add_one (mul_nonneg hD.le (Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n])))
  have hceil : D*Real.log ((n:ℝ)+1) ≤ (J:ℝ) := Nat.le_ceil _
  have hh : HeightLE 1 A B' c' h := by
    refine ⟨by simp,le_max_left ..,?_,?_⟩
    · exact ((Nat.cast_le (α:=ℝ)).mp (hB.trans hceil)).trans (le_max_right ..)
    · intro j
      exact ((Nat.cast_le (α:=ℝ)).mp ((hc' j).trans hceil)).trans (le_max_right ..)
  have hbd : (h:ℝ)+1+decayScale k ≤ E*decayScale k := by
    have h1 := one_le_decayScale hk
    have hh' : (h:ℝ)≤A.natDegree+(J:ℝ) := by
      exact_mod_cast (show max A.natDegree J≤A.natDegree+J from max_le (by omega) (by omega))
    have hterm := mul_le_mul_of_nonneg_left (hlog.trans (mul_le_mul_of_nonneg_left hlogS (by norm_num))) hD.le
    have hterm' := mul_le_mul_of_nonneg_left h1 (show (0:ℝ)≤(A.natDegree:ℝ)+2 by positivity)
    dsimp [E]
    nlinarith only [hh',hJ,hterm,hterm']
  have h0 := hmain 1 A B' c' h k hh (monic_one) (squarefree_one) hA (hnz _ hc) (by omega)
  refine h0.trans ?_
  have htr : targetRate 0 k=decayScale k/(k:ℝ) := by simp [targetRate,decayScale]
  rw [htr]
  calc
    _ ≤ L*(E*decayScale k)/(k:ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbd hL) hk'.le
    _ = _ := by ring

/-- For fixed quadratics, the global Liouville bound already follows
from the uniform Möbius estimate. The stronger varying-modulus Type I
conclusion instead uses a height-uniform Liouville estimate. -/
theorem quadratic_lambda_from_height_uniform_mu {C A B : K[X]} (hC : C≠0) (hA : A≠0)
    (L : ℝ) (hL : 0≤L) (hmain : HeightUniformEstimate K 0 (fun F => (muK F:ℝ)) L) :
    IsBigO atTop (fun n => monicAvg n (fun F => (lambdaK (quadraticEval C A B F):ℝ)))
      (fun n : ℕ => Real.sqrt (Real.log (n:ℝ)/(n:ℝ))) ∧
    Tendsto (fun n => monicAvg n (fun F => (lambdaK (quadraticEval C A B F):ℝ))) atTop (nhds 0) := by
  obtain ⟨Q,c,hQ,_,hc,_,he⟩ := quadratic_as_linearized (A:=A) (B:=B) hC
  have hQ' : Q≠0 := hQ.ne_zero
  have hshort := uniformShortMobius_of_height_uniform (Q*A) (fun j => Q*c j)
    (mul_ne_zero hQ' hA) (mul_ne_zero hQ' hc) L hL hmain
  constructor
  · simpa only [he] using liouville_isBigO_of_uniform_short_mu Q A B c hQ' hA hshort
  · simpa only [he] using tendsto_liouville_of_uniform_short_mu Q A B c hQ' hA hshort

set_option maxHeartbeats 1000000 in
/-- The actual Möbius and Liouville quadratic averages both have the
square-root logarithmic rate and tend to zero. Only C and A must be
nonzero; the leading coefficient C need not be monic. -/
theorem quadratic_mu_lambda_cancellation {C A B : K[X]} (hC : C≠0) (hA : A≠0) :
    (IsBigO atTop (fun n => monicAvg n (fun F => (muK (quadraticEval C A B F):ℝ)))
        (fun n : ℕ => Real.sqrt (Real.log (n:ℝ)/(n:ℝ))) ∧
      Tendsto (fun n => monicAvg n (fun F => (muK (quadraticEval C A B F):ℝ))) atTop (nhds 0)) ∧
    (IsBigO atTop (fun n => monicAvg n (fun F => (lambdaK (quadraticEval C A B F):ℝ)))
        (fun n : ℕ => Real.sqrt (Real.log (n:ℝ)/(n:ℝ))) ∧
      Tendsto (fun n => monicAvg n (fun F => (lambdaK (quadraticEval C A B F):ℝ))) atTop (nhds 0)) := by
  obtain ⟨L,hL,hmu⟩ := SuperPolyChar2.Part51Main.height_uniform_mu (K:=K) 0
  exact ⟨⟨quadratic_isBigO_of_height_uniform (B:=B) hC hA (fun F => (muK F:ℝ)) L hL hmu,
    quadratic_tendsto_zero_of_height_uniform (B:=B) hC hA (fun F => (muK F:ℝ)) L hL hmu⟩,
    quadratic_lambda_from_height_uniform_mu (B:=B) hC hA L hL hmu⟩

/-- The quadratic Möbius Type I bound is uniform over all monic moduli. -/
theorem quadratic_mu_typeI {C A B : K[X]} (hC : C≠0) (hA : A≠0) :
    ∃ D : ℝ, 0≤D ∧ ∀ (M : K[X]) (n : ℕ), M.Monic → 2≤n →
      |multipleAvg M n (fun F => (muK (quadraticEval C A B F):ℝ))| ≤
        D*((M.natDegree:ℝ)+Real.sqrt ((n:ℝ)*Real.log n))/(n:ℝ) := by
  obtain ⟨L,hL,hmu⟩ := SuperPolyChar2.Part51Main.height_uniform_mu (K:=K) 0
  simpa only [decayScale] using
    quadratic_typeI_of_height_uniform (B:=B) hC hA (fun F => (muK F:ℝ)) abs_muK_real_le_one L hL hmu

set_option maxHeartbeats 1000000 in
/-- The actual quadratic Möbius mean on the advertised rough layer tends
to zero. The cutoff is the rounded strict least-prime-degree threshold. -/
theorem quadratic_mu_rough_tendsto_zero {C A B : K[X]} (hC : C≠0) (hA : A≠0) :
    Tendsto (fun n => roughAverage K (cutoff n) n
      (fun F => (muK (quadraticEval C A B F):ℝ))) atTop (nhds 0) := by
  obtain ⟨L,hL,hmu⟩ := SuperPolyChar2.Part51Main.height_uniform_mu (K:=K) 0
  exact quadratic_rough_tendsto_zero_of_height_uniform (B:=B) hC hA (fun F => (muK F:ℝ)) abs_muK_real_le_one L hL hmu

/-- The quadratic Liouville Type I bound holds uniformly over monic
moduli, including nonsquarefree moduli. -/
theorem quadratic_lambda_typeI {C A B : K[X]} (hC : C≠0) (hA : A≠0) :
    ∃ D : ℝ, 0≤D ∧ ∀ᶠ n : ℕ in atTop, ∀ (M : K[X]), M.Monic →
      |multipleAvg M n (fun F => (lambdaK (quadraticEval C A B F):ℝ))| ≤
        D*((M.natDegree:ℝ)+decayScale n)/(n:ℝ) := by
  obtain ⟨Q,c,hQ,_,hc,hh,he⟩ := quadratic_as_linearized (A:=A) (B:=B) hC
  obtain ⟨D,hD,ht⟩ := SuperPolyChar2.Part51LambdaUniform.uniform_typeI_lambda hh hQ hA hc
  refine ⟨D,hD,?_⟩
  filter_upwards [ht] with n hn
  intro M hM
  simpa only [he,targetRate,decayScale,mul_div_assoc] using hn M hM

set_option maxHeartbeats 1000000 in
/-- The actual quadratic Liouville mean tends to zero on the same
strict least-prime-degree rough layer. -/
theorem quadratic_lambda_rough_tendsto_zero {C A B : K[X]} (hC : C≠0) (hA : A≠0) :
    Tendsto (fun n => roughAverage K (cutoff n) n
      (fun F => (lambdaK (quadraticEval C A B F):ℝ))) atTop (nhds 0) := by
  obtain ⟨D,hD,hI⟩ := quadratic_lambda_typeI (B:=B) hC hA
  exact quadratic_rough_tendsto_zero_of_typeI C A B (fun F => (lambdaK F:ℝ)) abs_lambdaK_real_le_one D hD hI

end SuperPolyChar2.Part51Quadratic
