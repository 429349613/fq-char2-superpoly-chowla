import SuperPolyChar2.Part55OrdinaryRIClassicalTail
import SuperPolyChar2.Part55OrdinaryRIUniqueness

/-! # Continuous finite-depth Rosser profiles and their geometric error -/
namespace SuperPolyChar2.Part55OrdinaryRIContinuumDepth
open Filter Set MeasureTheory intervalIntegral
open Part55OrdinaryRIClassicalTail Part55OrdinaryRIKernel
open scoped Topology Interval
noncomputable section

def A (s : ℝ) : ℝ := max 0 (3/s-1)
def op (b : ℝ) (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  (∫ x in Ioi (max b (s-1)), f x)/s

def Udepth : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | k+1 => fun s => A s+op 2 (op 1 (Udepth k)) s

def Vdepth (k : ℕ) : ℝ → ℝ := op 1 (Udepth k)

private theorem tail_cont {b : ℝ} {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi b)) :
    ContinuousOn (fun t => ∫ x in Ioi t, f x) (Ici b) := by
  apply continuousOn_of_locally_continuousOn
  intro t ht
  have bt : b ≤ t := ht
  have c : b ≤ t+1 := by linarith
  refine ⟨Iio (t+1),isOpen_Iio,by simp,?_⟩
  have H : IntervalIntegrable f volume b (t+1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le c).mpr
      (hf.mono_set (fun x hx=>hx.1))
  have J := continuousOn_primitive_interval' H left_mem_uIcc
  rw [uIcc_of_le c] at J
  have S : Ici b ∩ Iio (t+1) ⊆ Icc b (t+1) :=
    fun _ hx=>⟨hx.1,le_of_lt hx.2⟩
  apply ((continuousOn_const (c:=∫ x in Ioi b, f x)).sub (J.mono S)).congr
  intro x hx
  have E := integral_Ioi_sub_Ioi hf hx.1
  change (∫ y in Ioi x, f y) = (∫ y in Ioi b, f y)-(∫ y in b..x, f y)
  linarith only [E]

private theorem op_cont {a b : ℝ} {f : ℝ → ℝ} (ap : 0<a)
    (hf : IntegrableOn f (Ioi b)) : ContinuousOn (op b f) (Ici a) := by
  unfold op
  have ci : Continuous (fun s : ℝ=>max b (s-1)) :=
    continuous_const.max (continuous_id.sub continuous_const)
  exact ((tail_cont hf).comp ci.continuousOn (fun _ _=>mem_Ici.mpr (le_max_left _ _))).div
    continuousOn_id (fun s hs=>(ap.trans_le hs).ne')

private theorem exp_integrable {b C : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ici b)) (E : ∀ s ≥ b, |f s| ≤ C*Real.exp (-s)) :
    IntegrableOn f (Ioi b) := by
  have hc : ContinuousOn f (Ioi b) := hf.mono (fun _ hx=>mem_Ici.mpr (le_of_lt hx))
  apply ((integrableOn_exp_neg_Ioi b).const_mul C).mono'
    (hc.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
  rw [Real.norm_eq_abs]
  exact E x (le_of_lt hx)

private theorem op_exp {b C : ℝ} {f : ℝ → ℝ}
    (E : ∀ x ≥ b, |f x| ≤ C*Real.exp (-x)) {s : ℝ} (sp : 0<s) :
    |op b f s| ≤ (C*Real.exp 1)*Real.exp (-s)/s := by
  have C0 : 0≤C := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (E b le_rfl))
    (Real.exp_pos (-b))
  let M := max b (s-1)
  have B : |∫ x in Ioi M, f x| ≤ C*Real.exp (-M) := by
    rw [←integral_exp_neg_Ioi,←MeasureTheory.integral_const_mul,←Real.norm_eq_abs]
    apply MeasureTheory.norm_integral_le_of_norm_le ((integrableOn_exp_neg_Ioi M).const_mul C)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs]
    exact E x ((le_max_left _ _).trans (le_of_lt hx))
  have m := le_max_right b (s-1)
  unfold op
  rw [abs_div,abs_of_pos sp]
  calc
    _ ≤ C*Real.exp (-M)/s := div_le_div_of_nonneg_right B sp.le
    _ ≤ C*Real.exp (1-s)/s := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) C0) sp.le
    _ = _ := by rw [sub_eq_add_neg,Real.exp_add]; ring

private theorem op_envelope {a b C : ℝ} {f : ℝ → ℝ} (a1 : 1≤a)
    (E : ∀ x ≥ b, |f x| ≤ C*Real.exp (-x)) :
    ∀ s ≥ a, |op b f s| ≤ (C*Real.exp 1)*Real.exp (-s) := by
  intro s hs
  have S := a1.trans hs
  have C0 : 0≤C := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (E b le_rfl))
    (Real.exp_pos (-b))
  exact (op_exp E (by linarith : 0<s)).trans ((div_le_self (by positivity) S))

private theorem A_envelope : ∀ s ≥ 1, |A s| ≤ (3*Real.exp 3)*Real.exp (-s) := by
  intro s hs
  have p : 0<s := by linarith
  unfold A
  rw [abs_of_nonneg (le_max_left _ _)]
  by_cases h : (3:ℝ) ≤ s
  · rw [max_eq_left (sub_nonpos.mpr ((div_le_one p).mpr h))]
    positivity
  · rw [mul_assoc,←Real.exp_add]
    have he : 1≤Real.exp (3 + -s) := by
      rw [←Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith : 0≤3 + -s)
    have ht : (3:ℝ)/s≤3 := div_le_self (by norm_num) hs
    have H : max (0:ℝ) (3/s-1) ≤ 3 := max_le (by norm_num) (by linarith only [ht])
    exact H.trans (by linarith only [he])

theorem Udepth_regular (k : ℕ) :
    ContinuousOn (Udepth k) (Ici 1) ∧ ∃ C, ∀ s ≥ 1, |Udepth k s|≤C*Real.exp (-s) := by
  induction k with
  | zero =>
    exact ⟨continuousOn_const,⟨0,fun _ _=>by simp [Udepth]⟩⟩
  | succ k ih =>
    obtain ⟨hc,C,E⟩ := ih
    have G := op_envelope (a:=2) (by norm_num) E
    have vc := op_cont (by norm_num : (0:ℝ)<2) (exp_integrable hc E)
    have B : ContinuousOn A (Ici 1) := by
      unfold A
      have D : ContinuousOn (fun s : ℝ => 3/s-1) (Ici 1) :=
        (continuousOn_const.div continuousOn_id
          (fun x hx=>ne_of_gt (lt_of_lt_of_le (by norm_num) hx))).sub continuousOn_const
      exact continuous_max.comp_continuousOn (continuousOn_const.prodMk D)
    refine ⟨B.add (op_cont (by norm_num : (0:ℝ)<1) (exp_integrable vc G)), ?_⟩
    refine ⟨3*Real.exp 3 + (C*Real.exp 1)*Real.exp 1, fun s hs=>?_⟩
    have I := op_envelope (a:=1) (by norm_num) G s hs
    unfold Udepth
    calc
      _ ≤ |A s|+|op 2 (op 1 (Udepth k)) s| := abs_add_le _ _
      _ ≤ _ := by rw [add_mul]; exact add_le_add (A_envelope s hs) I

theorem Vdepth_regular (k : ℕ) :
    ContinuousOn (Vdepth k) (Ici 2) ∧ ∃ C, ∀ s ≥ 2, |Vdepth k s|≤C*Real.exp (-s) := by
  obtain ⟨hc,C,E⟩ := Udepth_regular k
  exact ⟨op_cont (by norm_num) (exp_integrable hc E),⟨C*Real.exp 1,op_envelope (by norm_num) E⟩⟩


private theorem op_sub {b : ℝ} {f g : ℝ → ℝ}
    (F : IntegrableOn f (Ioi b)) (G : IntegrableOn g (Ioi b)) (s : ℝ) :
    op b (fun x=> f x-g x) s=op b f s-op b g s := by
  unfold op
  rw [integral_sub (F.mono_set (Ioi_subset_Ioi (le_max_left _ _)))
    (G.mono_set (Ioi_subset_Ioi (le_max_left _ _))),sub_div]

private theorem op_weighted {C : ℝ} (C0 : 0≤C) {g : ℝ→ℝ}
    (E : ∀ x ≥ 2, |g x| ≤ (C*Real.exp 1)*(Real.exp (-x)/x))
    {s : ℝ} (hs : 1 ≤ s) : |op 2 g s|≤(991/1000:ℝ)*C*Real.exp (-s) := by
  let M := max (2:ℝ) (s-1)
  have hm : 2≤M := le_max_left _ _
  have mp : 0<M := (by norm_num : (0:ℝ)<2).trans_le hm
  have J : IntegrableOn (fun x : ℝ => Real.exp (-x)/x) (Ioi M) := by
    apply ((integrableOn_exp_neg_Ioi M).const_mul M⁻¹).mono'
      (((Real.continuous_exp.comp continuous_neg).measurable.div measurable_id).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    have xp : 0 < x := mp.trans hx
    change ‖Real.exp (-x)/x‖ ≤ M⁻¹ * Real.exp (-x)
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),div_eq_mul_inv,mul_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ xp mp).2 (le_of_lt hx))
      (Real.exp_pos _).le
  have B : |∫ x in Ioi M, g x| ≤ (C*Real.exp 1)*(∫ x in Ioi M, Real.exp (-x)/x) := by
    rw [←MeasureTheory.integral_const_mul,←Real.norm_eq_abs]
    apply MeasureTheory.norm_integral_le_of_norm_le (J.const_mul _)
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs]
    exact E x (hm.trans (le_of_lt hx))
  have sp : 0<s := by linarith
  rw [op,abs_div,abs_of_pos sp]
  calc
    _ ≤ _ := div_le_div_of_nonneg_right B sp.le
    _ = (Real.exp (s+1)/s*(∫ x in Ioi M, Real.exp (-x)/x))*(C*Real.exp (-s)) := by
      have eu : Real.exp s*Real.exp (-s)=1 := by rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
      rw [Real.exp_add]
      calc _ = ((C*Real.exp 1)*(∫ x in Ioi M, Real.exp (-x)/x)/s)*
                (Real.exp s*Real.exp (-s)) := by rw [eu,mul_one]
           _ = _ := by ring
    _ ≤ _ := by
      have K := mul_le_mul_of_nonneg_right (two_step_kernel s hs).le
        (show 0≤C*Real.exp (-s) by positivity)
      simpa only [mul_assoc] using K

theorem geometric_error {C : ℝ} (C0 : 0≤C)
    (EU : ∀ s ≥ 1, |U s|≤C*Real.exp (-s))
    (EV : ∀ s ≥ 2, |V s|≤C*Real.exp (-s)) :
    ∀ k : ℕ, (∀ s ≥ 1, |U s-Udepth k s|≤C*(991/1000:ℝ)^k*Real.exp (-s)) ∧
      (∀ s ≥ 2, |V s-Vdepth k s|≤(C*(991/1000:ℝ)^k*Real.exp 1)*Real.exp (-s)/s) := by
  have Ctail := classical_tail_of_envelope EU EV
  have hu : ContinuousOn U (Ici 1) := by
    unfold U
    exact (continuousOn_const.mul Part55OrdinaryClassicalProfiles.upper_continuous).sub continuousOn_const
  have hv : ContinuousOn V (Ici 2) := by
    unfold V
    exact (continuousOn_const.sub (continuousOn_const.mul
      Part55OrdinaryClassicalProfiles.lower_continuous)).mono
      (fun x hx=> (by norm_num : (1:ℝ)≤2).trans hx)
  have VI := exp_integrable hv EV
  have UI := exp_integrable hu EU
  have lower (k : ℕ) (H : ∀ s ≥ 1, |U s-Udepth k s|≤C*(991/1000:ℝ)^k*Real.exp (-s)) :
      ∀ s ≥ 2, |V s-Vdepth k s|≤(C*(991/1000:ℝ)^k*Real.exp 1)*Real.exp (-s)/s := by
    obtain ⟨hc,c,B⟩ := Udepth_regular k
    intro s hs
    have E : V s=op 1 U s := by
      unfold op
      rw [max_eq_right (by linarith : (1:ℝ) ≤ s-1)]
      exact Ctail.2 s hs
    rw [E,Vdepth,←op_sub UI (exp_integrable hc B)]
    exact op_exp H (by linarith)
  have upper : ∀ k : ℕ, ∀ s ≥ 1, |U s-Udepth k s|≤C*(991/1000:ℝ)^k*Real.exp (-s) := by
    intro k
    induction k with
    | zero => simpa [Udepth] using EU
    | succ k ih =>
      obtain ⟨hc,c,B⟩ := Vdepth_regular k
      intro s hs
      have E := Ctail.1 s hs
      change U s=A s+op 2 V s at E
      rw [Udepth,E,add_sub_add_left_eq_sub]
      change |op 2 V s-op 2 (Vdepth k) s| ≤ _
      rw [←op_sub VI (exp_integrable hc B)]
      have D : ∀ t ≥ 2, |V t-Vdepth k t| ≤
          (C*(991/1000:ℝ)^k*Real.exp 1)*(Real.exp (-t)/t) := by
        intro t ht
        simpa only [mul_div_assoc] using lower k ih t ht
      calc
        _ ≤ (991/1000:ℝ)*(C*(991/1000:ℝ)^k)*Real.exp (-s) :=
          op_weighted (by positivity) D hs
        _ = _ := by rw [pow_succ]; ring
  intro k
  exact ⟨upper k,lower k (upper k)⟩


end
end SuperPolyChar2.Part55OrdinaryRIContinuumDepth

#print axioms SuperPolyChar2.Part55OrdinaryRIContinuumDepth.Udepth_regular
#print axioms SuperPolyChar2.Part55OrdinaryRIContinuumDepth.Vdepth_regular

#print axioms SuperPolyChar2.Part55OrdinaryRIContinuumDepth.geometric_error
