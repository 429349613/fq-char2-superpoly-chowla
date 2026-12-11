import SuperPolyChar2.Part55OrdinaryRIPhysicalChild
import SuperPolyChar2.Part55OrdinaryRIKernelSubstitution

/-! # Integrable continuum kernel and its uniform discarded short interval -/
namespace SuperPolyChar2.Part55OrdinaryRIContinuumCut

open Set MeasureTheory intervalIntegral
open Part55OrdinaryRIOneStep Part55OrdinaryRIPhysicalChild Part55OrdinaryRIKernelSubstitution
open scoped Topology

theorem on_cap_ratio (b : Bool) {s t : ℝ} (hs : baseMin b≤ s)
    (tp : 0< t) (tu : t≤ rowCap b s) :
    (childMin b:ℝ) ≤ s/t-1 := by
  cases b
  · have h : (2:ℝ)≤ s := hs
    have T : t≤1 := tu
    have E := (le_div_iff₀ tp).mpr (show 2*t≤ s by linarith)
    change (1:ℝ)≤ s/t-1
    linarith only [E]
  · have T := (le_min_iff.mp tu).2
    have E := (le_div_iff₀ tp).mpr (show 3*t≤ s by linarith)
    change (2:ℝ)≤ s/t-1
    linarith only [E]

theorem continuum_cut (b : Bool) {g : ℝ→ℝ} {C s a : ℝ} (C0 : 0≤ C)
    (hs : baseMin b≤ s) (a0 : 0< a) (a3 : a<1/3)
    (cg : ContinuousOn g (Set.Ici (childMin b:ℝ)))
    (bg : ∀ t≥(childMin b:ℝ), |g t|≤ C*Real.exp (-t)) :
    |(∫ t in a..rowCap b s,g (s/t-1)/t^2)-
      ((∫ x in Set.Ioi (max (childMin b:ℝ) (s-1)),g x)/s)|≤ (2*C*Real.exp 1/s^2)*a := by
  let B := rowCap b s
  have sp : 0< s := by cases b <;> simp [baseMin] at hs <;> linarith
  have Ba : a≤ B := a3.le.trans (rowCap_lower b hs)
  have Bp : 0< B := a0.trans_le Ba
  let k (t : ℝ) := g (s/t-1)/t^2
  let D := 2*C*Real.exp 1/s^2
  have D0 : 0≤ D := by dsimp [D]; positivity
  have Rc (t : ℝ) (ht : t∈Ioc 0 B) : (childMin b:ℝ)≤ s/t-1 :=
    on_cap_ratio b hs ht.1 ht.2
  have kc : ContinuousOn k (Ioc 0 B) := by
    have tp (t : ℝ) (ht : t∈Ioc 0 B) := ht.1.ne'
    have aC : ContinuousOn (fun t : ℝ=>s/t-1) (Ioc 0 B) :=
      (continuousOn_const.div continuousOn_id tp).sub continuousOn_const
    exact (cg.comp aC Rc).div (continuousOn_id.pow 2) (fun t ht=>pow_ne_zero 2 (tp t ht))
  have kb (t : ℝ) (ht : t∈Ioc 0 B) : |k t|≤ D := by
    let x := s/t
    have xp : 0< x := div_pos sp ht.1
    have Q : x^2≤2*Real.exp x := by linarith [Real.quadratic_le_exp_of_nonneg xp.le]
    have H : x^2*Real.exp (-x)≤2 := by
      rw [Real.exp_neg]
      simpa only [div_eq_mul_inv] using (div_le_iff₀ (Real.exp_pos x)).mpr Q
    dsimp [k]
    rw [abs_div,abs_of_nonneg (sq_nonneg t)]
    refine (div_le_div_of_nonneg_right (bg _ (Rc t ht)) (sq_nonneg t)).trans ?_
    change C*Real.exp (-(x-1))/t^2≤ D
    have EQ : C*Real.exp (-(x-1))/t^2=(C*Real.exp 1/s^2)*(x^2*Real.exp (-x)) := by
      rw [show -(x-1)=1+(-x) by ring,Real.exp_add]
      dsimp [x]
      field_simp [sp.ne',ht.1.ne']
    rw [EQ]
    exact (mul_le_mul_of_nonneg_left H (by positivity : 0≤ C*Real.exp 1/s^2)).trans_eq
      (by dsimp [D]; ring)
  have ki : IntegrableOn k (Ioc 0 B) := by
    apply Integrable.mono' (g:=fun _=>D) (integrableOn_const (by simp))
      (kc.aestronglyMeasurable measurableSet_Ioc)
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
    simpa only [Real.norm_eq_abs] using kb t ht
  have hfull : IntervalIntegrable k volume 0 B := (intervalIntegrable_iff_integrableOn_Ioc_of_le Bp.le).mpr ki
  have hsmall : IntervalIntegrable k volume 0 a :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le a0.le).mpr
      (ki.mono_set (fun _ ht=>⟨ht.1,ht.2.trans Ba⟩))
  have hlarge : IntervalIntegrable k volume a B :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Ba).mpr
      (ki.mono_set (fun _ ht=>⟨a0.trans ht.1,ht.2⟩))
  have Hfull : (∫ t in (0:ℝ)..B,k t)=((∫ x in Set.Ioi (max (childMin b:ℝ) (s-1)),g x)/s) := by
    rw [integral_of_le Bp.le]
    have Eq : B=min 1 (s/((childMin b:ℝ)+1)) := by
      cases b
      · change (1:ℝ)=min 1 (s/(1+1))
        have U : (2:ℝ)≤ s := hs
        rw [min_eq_left (by apply (le_div_iff₀ (by norm_num)).mpr; linarith)]
      · change min 1 (s/3)=min 1 (s/(2+1))
        norm_num
    rw [Eq]
    exact cutoff_kernel sp (by positivity) g
  rw [←Hfull,←integral_add_adjacent_intervals hsmall hlarge]
  change |(∫ t in a..B,k t)-((∫ t in (0:ℝ)..a,k t)+(∫ t in a..B,k t))|≤D*a
  rw [add_comm (∫ t in (0:ℝ)..a,k t),sub_add_cancel_left,abs_neg]
  have norm : ‖∫ t in (0:ℝ)..a,k t‖≤ D*|a-0| :=
    norm_integral_le_of_norm_le_const (fun t ht=>by
      have S : t∈Ioc (0:ℝ) B := by
        rw [uIoc_of_le a0.le] at ht
        exact ⟨ht.1,ht.2.trans Ba⟩
      simpa only [Real.norm_eq_abs] using kb t S)
  simpa only [Real.norm_eq_abs,sub_zero,abs_of_nonneg a0.le] using norm

end SuperPolyChar2.Part55OrdinaryRIContinuumCut

#print axioms SuperPolyChar2.Part55OrdinaryRIContinuumCut.continuum_cut
