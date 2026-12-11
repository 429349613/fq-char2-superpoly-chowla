import SuperPolyChar2.Part51Main
import SuperPolyChar2.Part51LambdaUniform
import SuperPolyChar2.Part51LambdaAsymptotic
import SuperPolyChar2.Part51RoughTransfer

/-! # Unconditional asymptotic endpoints for additive polynomial families -/

namespace SuperPolyChar2.Part51EndToEnd

open Filter Polynomial Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part51 Part51TypeITransfer Part51Schedule Part51LambdaAsymptotic Part51RoughTransfer
open scoped Classical Topology
attribute [local instance] fintypeMonicDegK

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

omit [Fintype K] [CharP K 2] in
private theorem height_exists {d : ℕ} (Q A B : K[X]) (c : Fin d → K[X]) :
    ∃ h, HeightLE Q A B c h := by
  refine ⟨max (max Q.natDegree A.natDegree)
    (max B.natDegree (Finset.univ.sup fun j => (c j).natDegree)), ?_⟩
  unfold HeightLE
  exact ⟨(le_max_left _ _).trans (le_max_left _ _),
    (le_max_right _ _).trans (le_max_left _ _),
    (le_max_left _ _).trans (le_max_right _ _),
    fun j => (Finset.le_sup (f := fun i => (c i).natDegree) (Finset.mem_univ j)).trans
      ((le_max_right _ _).trans (le_max_right _ _))⟩

theorem mobius_eventual_rate {d : ℕ} (Q A B : K[X]) (c : Fin (d+1) → K[X])
    (hQ : Q.Monic) (hQs : Squarefree Q) (hA : A ≠ 0) (hc : c (Fin.last d) ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      |monicAvg n (fun F => (muK (linearized Q A B c F) : ℝ))| ≤ C * targetRate 0 n := by
  obtain ⟨h, hh⟩ := height_exists Q A B c
  obtain ⟨C, hC, hmu⟩ := Part51Main.height_uniform_mu (K := K) d
  refine ⟨C*((h:ℝ)+2), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  have hs := one_le_decayScale hn
  have H : (h:ℝ)+1+decayScale n ≤ ((h:ℝ)+2)*decayScale n := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) h) (show 0 ≤ decayScale n-1 by linarith)]
  have ht := hmu Q A B c h n hh hQ hQs hA hc (by omega)
  calc
    _ ≤ C * (((h:ℝ)+2)*decayScale n) / (n:ℝ) :=
      ht.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left H hC) (by positivity))
    _ = _ := by simp only [targetRate, Nat.cast_zero, zero_add, decayScale, mul_div_assoc]; ring

private theorem isBigO_of_eventual_rate (a : ℕ → ℝ) {C : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, |a n| ≤ C * targetRate 0 n) :
    Asymptotics.IsBigO atTop a (fun n : ℕ => Real.sqrt (Real.log (n:ℝ)/(n:ℝ))) := by
  apply Asymptotics.IsBigO.of_bound C
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with n hn hn'
  simpa only [targetRate_zero_eq_sqrt_log_div hn',Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)] using hn

theorem mobius_isBigO {d : ℕ} (Q A B : K[X]) (c : Fin (d+1) → K[X])
    (hQ : Q.Monic) (hQs : Squarefree Q) (hA : A ≠ 0) (hc : c (Fin.last d) ≠ 0) :
    Asymptotics.IsBigO atTop (fun n => monicAvg n (fun F =>
      (muK (linearized Q A B c F) : ℝ)))
      (fun n : ℕ => Real.sqrt (Real.log (n:ℝ)/(n:ℝ))) := by
  obtain ⟨C, _, h⟩ := mobius_eventual_rate Q A B c hQ hQs hA hc
  exact isBigO_of_eventual_rate _ h

theorem tendsto_mobius {d : ℕ} (Q A B : K[X]) (c : Fin (d+1) → K[X])
    (hQ : Q.Monic) (hQs : Squarefree Q) (hA : A ≠ 0) (hc : c (Fin.last d) ≠ 0) :
    Tendsto (fun n => monicAvg n (fun F => (muK (linearized Q A B c F) : ℝ)))
      atTop (𝓝 0) := by
  obtain ⟨C, _, h⟩ := mobius_eventual_rate Q A B c hQ hQs hA hc
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _
    (by simpa only [mul_zero] using (tendsto_targetRate_zero 0).const_mul C)
  simpa only [Real.norm_eq_abs] using h

theorem uniform_typeI_mobius {d : ℕ} (Q A B : K[X]) (c : Fin (d+1) → K[X])
    (hQ : Q.Monic) (hQs : Squarefree Q) (hA : A ≠ 0) (hc : c (Fin.last d) ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∀ M : K[X], M.Monic →
      |multipleAvg M n (fun F => (muK (linearized Q A B c F) : ℝ))| ≤
        C * targetRate M.natDegree n := by
  obtain ⟨h, hh⟩ := height_exists Q A B c
  obtain ⟨C, hC, hmu⟩ := Part51Main.height_uniform_mu (K := K) d
  refine ⟨max 2 (2*C*((h:ℝ)+2^(d+1)+2)), (by norm_num : (0:ℝ) ≤ 2).trans (le_max_left _ _), ?_⟩
  intro n hn M hM
  simpa only [targetRate, decayScale, mul_div_assoc] using
    uniform_typeI_transfer hC abs_muK_real_le_one hmu hh hQ hQs hA hc hM
      (by omega) (one_le_decayScale hn)

private theorem tendsto_rough_of_normalized_typeI (f : K[X] → ℝ)
    (hf : ∀ F, |f F| ≤ 1) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ n : ℕ in atTop, ∀ M : K[X], M.Monic →
      |multipleAvg M n f| ≤ C * targetRate M.natDegree n) :
    Tendsto (fun n => roughAverage K (cutoff n) n f) atTop (𝓝 0) := by
  apply tendsto_roughAverage_zero_of_typeI K f C hC (fun _ F => hf F.1)
  filter_upwards [h, schedule_bounds] with n hn hs D hD hdeg
  have hDn := hdeg.trans hs.2.2.2.2.2.2
  have hsum : progressionSum K n D f = ∑ F : {F : MonicDegK K n // D ∣ F.1}, f F.1.1 := by
    simp only [progressionSum, ← Finset.sum_filter]
    exact Finset.sum_subtype _ (by simp) _
  have hq : (0 : ℝ) < qK K := by exact_mod_cast Fintype.card_pos (α := K)
  have hh := full_mass_monic_multiples hD hDn f
  rw [← hsum, div_eq_iff (pow_ne_zero _ hq.ne'), mul_comm] at hh
  rw [hh, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (qK K : ℝ)^n),
    abs_of_nonneg (by positivity : 0 ≤ (qK K : ℝ)⁻¹^D.natDegree)]
  rw [invNorm, inv_pow, ← mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simpa only [targetRate, mul_div_assoc] using hn D hD

/-- Cancellation on the strict quarter-power rough layer. The exact real cutoff
is identified with the integer predicate by `Part51RoughTransfer.rough_cutoff_iff`. -/
theorem tendsto_rough_mobius {d : ℕ} (Q A B : K[X]) (c : Fin (d+1) → K[X])
    (hQ : Q.Monic) (hQs : Squarefree Q) (hA : A ≠ 0) (hc : c (Fin.last d) ≠ 0) :
    Tendsto (fun n => roughAverage K (cutoff n) n (fun F =>
      (muK (linearized Q A B c F) : ℝ))) atTop (𝓝 0) := by
  obtain ⟨C, hC, h⟩ := uniform_typeI_mobius Q A B c hQ hQs hA hc
  exact tendsto_rough_of_normalized_typeI _ (fun _ => abs_muK_real_le_one _) hC
    ((eventually_ge_atTop (2:ℕ)).mono fun n hn => h n hn)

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


private theorem uniformShortMobius {d : ℕ} (A : K[X]) (c : Fin (d+1) → K[X])
    (hA : A ≠ 0) (hc : c (Fin.last d) ≠ 0) :
    UniformShortMobius A c := by
  obtain ⟨C, hC, hmu⟩ := Part51Main.height_uniform_mu (K := K) d
  exact uniformShortMobius_of_height_uniform A c hA hc C hC hmu

theorem liouville_isBigO {d : ℕ} (Q A B : K[X]) (c : Fin (d+1) → K[X])
    (hQ : Q ≠ 0) (hA : A ≠ 0) (hc : c (Fin.last d) ≠ 0) :
    Asymptotics.IsBigO atTop (fun n => monicAvg n (fun F =>
      (lambdaK (linearized Q A B c F) : ℝ)))
      (fun n : ℕ => Real.sqrt (Real.log (n:ℝ)/(n:ℝ))) :=
  liouville_isBigO_of_uniform_short_mu Q A B c hQ hA
    (uniformShortMobius (Q*A) _ (mul_ne_zero hQ hA) (mul_ne_zero hQ hc))

theorem tendsto_liouville {d : ℕ} (Q A B : K[X]) (c : Fin (d+1) → K[X])
    (hQ : Q ≠ 0) (hA : A ≠ 0) (hc : c (Fin.last d) ≠ 0) :
    Tendsto (fun n => monicAvg n (fun F => (lambdaK (linearized Q A B c F) : ℝ)))
      atTop (𝓝 0) :=
  tendsto_liouville_of_uniform_short_mu Q A B c hQ hA
    (uniformShortMobius (Q*A) _ (mul_ne_zero hQ hA) (mul_ne_zero hQ hc))

/-- Liouville cancellation uniformly over all monic progression moduli. -/
theorem uniform_typeI_liouville {d : ℕ} (Q A B : K[X]) (c : Fin (d+1) → K[X])
    (hQ : Q.Monic) (hA : A ≠ 0) (hc : c (Fin.last d) ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ M : K[X], M.Monic →
      |multipleAvg M n (fun F => (lambdaK (linearized Q A B c F) : ℝ))| ≤
        C * targetRate M.natDegree n := by
  obtain ⟨h, hh⟩ := height_exists Q A B c
  exact Part51LambdaUniform.uniform_typeI_lambda hh hQ hA hc

/-- Liouville cancellation on the strict quarter-power rough layer. -/
theorem tendsto_rough_liouville {d : ℕ} (Q A B : K[X]) (c : Fin (d+1) → K[X])
    (hQ : Q.Monic) (hA : A ≠ 0) (hc : c (Fin.last d) ≠ 0) :
    Tendsto (fun n => roughAverage K (cutoff n) n (fun F =>
      (lambdaK (linearized Q A B c F) : ℝ))) atTop (𝓝 0) := by
  obtain ⟨C, hC, h⟩ := uniform_typeI_liouville Q A B c hQ hA hc
  exact tendsto_rough_of_normalized_typeI _ (fun _ => abs_lambdaK_real_le_one _) hC h


end SuperPolyChar2.Part51EndToEnd
