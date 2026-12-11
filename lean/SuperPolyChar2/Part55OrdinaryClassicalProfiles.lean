import SuperPolyChar2.Part53DickmanBuchstab
import SuperPolyChar2.Part55ChenRemainingIntegrals

/-! # Ordinary linear sieve profile formulas from classical delay recurrences -/
namespace SuperPolyChar2.Part55OrdinaryClassicalProfiles
open Filter Finset Set MeasureTheory intervalIntegral
open Part53DickmanBuchstab Part53HarmonicLimit Part55ChenThreshold
open scoped Topology Interval Classical
noncomputable section

def upper (s : ℝ) : ℝ := (volterra 1 s + volterra (-1) s)/s
def lower (s : ℝ) : ℝ := (volterra 1 s - volterra (-1) s)/s

private theorem volterra_cont_on (c : ℝ) {B : ℝ} (hB : 1  ≤  B) :
    ContinuousOn (volterra c) (Icc 1 B) := by
  let N := ⌈B⌉₊ + 1
  have hN : 0<N := Nat.succ_pos _
  have bN : B  ≤  (N:ℝ)+1 := by
    have H := Nat.le_ceil B
    dsimp [N]
    push_cast
    linarith
  have V : ContinuousOn (volterraPartial c N) (Icc (1:ℝ) B) := by
    unfold volterraPartial
    apply continuousOn_finsetSum
    intro k _
    obtain ⟨L,G,hL,hG,hm,hlip⟩ := kernel_control k hB
    have H : LipschitzOnWith L.toNNReal (kernel k) (Icc 1 B) :=
      lipschitzOnWith_iff_dist_le_mul.mpr
        (by simpa only [Real.dist_eq,Real.coe_toNNReal _ hL] using hlip)
    exact continuousOn_const.mul H.continuousOn
  exact V.congr (fun t ht => volterra_eq_partial c t hN (ht.2.trans bN))

private theorem volterra_norm_integrable (c : ℝ) {b : ℝ} (hb : 1 ≤ b) :
    IntervalIntegrable (fun t=>volterra c t/t) volume 1 b :=
  ContinuousOn.intervalIntegrable_of_Icc hb
    ((volterra_cont_on c hb).div continuousOn_id (fun x hx=>by have h := hx.1; linarith))

theorem upper_int {b : ℝ} (hb : 1 ≤ b) : IntervalIntegrable upper volume 1 b := by
  unfold upper
  simp_rw [add_div]
  exact (volterra_norm_integrable 1 hb).add (volterra_norm_integrable (-1) hb)

theorem lower_int {b : ℝ} (hb : 1 ≤ b) : IntervalIntegrable lower volume 1 b := by
  unfold lower
  simp_rw [sub_div]
  exact (volterra_norm_integrable 1 hb).sub (volterra_norm_integrable (-1) hb)

theorem upper_delay {s : ℝ} (hs : 1 ≤ s) :
    s*upper s=2+∫ t in 1..max 1 (s-1), lower t := by
  have a := volterra_recurrence 1 s
  have b := volterra_recurrence (-1) s
  unfold upper lower
  rw [show s*((volterra 1 s+volterra (-1) s)/s)=volterra 1 s+volterra (-1) s by
    field_simp [show s ≠ 0 by linarith] ]
  rw [a,b]
  simp_rw [sub_div,integral_sub (volterra_norm_integrable 1 (le_max_left _ _))
    (volterra_norm_integrable (-1) (le_max_left _ _))]
  ring

theorem lower_delay {s : ℝ} (hs : 1 ≤ s) :
    s*lower s=∫ t in 1..max 1 (s-1), upper t := by
  have a := volterra_recurrence 1 s
  have b := volterra_recurrence (-1) s
  unfold upper lower
  rw [show s*((volterra 1 s-volterra (-1) s)/s)=volterra 1 s-volterra (-1) s by
    field_simp [show s ≠ 0 by linarith] ]
  rw [a,b]
  simp_rw [add_div,integral_add (volterra_norm_integrable 1 (le_max_left _ _))
    (volterra_norm_integrable (-1) (le_max_left _ _))]
  ring

theorem lower_zero {s : ℝ} (hs : 1 ≤ s) (ht : s ≤ 2) : lower s=0 := by
  have e := lower_delay hs
  rw [max_eq_left (by linarith : s-1 ≤ 1),intervalIntegral.integral_same] at e
  exact (mul_eq_zero.mp e).resolve_left (by linarith)

theorem upper_initial {s : ℝ} (hs : 1 ≤ s) (ht : s ≤ 3) : upper s=2/s := by
  have e := upper_delay hs
  have z : (∫ t in 1..max 1 (s-1),lower t)=0 := by
    rw [←intervalIntegral.integral_zero]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (le_max_left _ _)] at hx
    exact lower_zero hx.1 (hx.2.trans (max_le (by norm_num) (by linarith)))
  rw [z,add_zero] at e
  exact (eq_div_iff (by linarith : s ≠ 0)).mpr (by simpa only [mul_comm] using e)

private theorem two_over_integral {b : ℝ} (hb : 1 ≤ b) :
    (∫ t in 1..b,(2:ℝ)/t)=2*Real.log b := by
  simp_rw [div_eq_mul_inv]
  rw [intervalIntegral.integral_const_mul,integral_inv]
  · simp
  · rw [Set.uIcc_of_le hb]
    simp

theorem lower_first {s : ℝ} (hs : 2 ≤ s) (ht : s ≤ 4) :
    lower s=2*Real.log (s-1)/s := by
  have e := lower_delay (by linarith : 1 ≤ s)
  rw [max_eq_right (by linarith : 1 ≤ s-1)] at e
  have E : (∫ t in 1..s-1,upper t)=∫ t in 1..s-1,(2:ℝ)/t := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith : 1 ≤ s-1)] at hx
    exact upper_initial hx.1 (by linarith [hx.2])
  rw [E,two_over_integral (by linarith)] at e
  exact (eq_div_iff (by linarith : s ≠ 0)).mpr (by simpa only [mul_comm] using e)


theorem upper_eq_normalizedF {s : ℝ} (hs : 1 ≤ s) (ht : s ≤ 5) :
    upper s=normalizedF s := by
  by_cases H : s ≤ 3
  · rw [upper_initial hs H, normalizedF, ite_eq_left H]
  unfold normalizedF
  rw [ite_eq_right H]
  have e := upper_delay hs
  rw [max_eq_right (by linarith : 1 ≤ s-1)] at e
  have zero : (∫ t in 1..(2:ℝ),lower t)=0 := by
    rw [←intervalIntegral.integral_zero]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)] at hx
    exact lower_zero hx.1 hx.2
  have split := integral_interval_sub_left (lower_int (by linarith : 1 ≤ s-1))
    (lower_int (by norm_num : (1:ℝ) ≤ 2))
  rw [zero,sub_zero] at split
  rw [split] at e
  let f : ℝ → ℝ := fun t => 2*Real.log (t-2)/(t-1)
  have same : (∫ t in 2..s-1,lower t)=∫ t in 2..s-1,f (t+1) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith : (2:ℝ) ≤ s-1)] at hx
    rw [lower_first hx.1 (by linarith [hx.2])]
    dsimp [f]
    ring_nf
  rw [same,intervalIntegral.integral_comp_add_right] at e
  simp only [show (2:ℝ)+1=3 by norm_num,sub_add_cancel] at e
  exact (eq_div_iff (by linarith : s ≠ 0)).mpr (by simpa only [mul_comm,f] using e)

theorem lower_eq_normalizedf {s : ℝ} (hs : 4 ≤ s) (ht : s ≤ 6) :
    lower s=normalizedf s := by
  unfold normalizedf
  have e := lower_delay (by linarith : 1 ≤ s)
  rw [max_eq_right (by linarith : 1 ≤ s-1)] at e
  have base : (∫ t in 1..(3:ℝ),upper t)=2*Real.log 3 := by
    rw [←two_over_integral (by norm_num : (1:ℝ) ≤ 3)]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (1:ℝ) ≤ 3)] at hx
    exact upper_initial hx.1 hx.2
  have split := integral_interval_sub_left (upper_int (by linarith : 1 ≤ s-1))
    (upper_int (by norm_num : (1:ℝ) ≤ 3))
  rw [base] at split
  have es : s*lower s=2*Real.log 3+(∫ t in 3..s-1,upper t) := by linarith only [e,split]
  let f : ℝ → ℝ := fun t => normalizedF (t-1)
  have same : (∫ t in 3..s-1,upper t)=∫ t in 3..s-1,f (t+1) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith : (3:ℝ) ≤ s-1)] at hx
    simpa only [f,add_sub_cancel_right] using upper_eq_normalizedF
      (by linarith [hx.1] : 1 ≤ x) (by linarith [hx.2] : x ≤ 5)
  rw [same,intervalIntegral.integral_comp_add_right] at es
  simp only [show (3:ℝ)+1=4 by norm_num,sub_add_cancel] at es
  exact (eq_div_iff (by linarith : s ≠ 0)).mpr (by simpa only [mul_comm,f] using es)


theorem upper_continuous : ContinuousOn upper (Ici 1) := by
  have h (B : ℝ) (hB : 1 ≤ B) : ContinuousOn upper (Icc 1 B) := by
    unfold upper
    exact ((volterra_cont_on 1 hB).add (volterra_cont_on (-1) hB)).div
      continuousOn_id (fun x hx => by have := hx.1; linarith)
  apply continuousOn_of_locally_continuousOn
  intro x hx
  refine ⟨Iio (x+1), isOpen_Iio, by simp, ?_⟩
  have hx' : 1 ≤ x := hx
  exact (h (x+1) (by linarith)).mono (fun _ hz=>⟨hz.1,hz.2.le⟩)

theorem lower_continuous : ContinuousOn lower (Ici 1) := by
  have h (B : ℝ) (hB : 1 ≤ B) : ContinuousOn lower (Icc 1 B) := by
    unfold lower
    exact ((volterra_cont_on 1 hB).sub (volterra_cont_on (-1) hB)).div
      continuousOn_id (fun x hx => by have := hx.1; linarith)
  apply continuousOn_of_locally_continuousOn
  intro x hx
  refine ⟨Iio (x+1), isOpen_Iio, by simp, ?_⟩
  have hx' : 1 ≤ x := hx
  exact (h (x+1) (by linarith)).mono (fun _ hz=>⟨hz.1,hz.2.le⟩)

end
end SuperPolyChar2.Part55OrdinaryClassicalProfiles

#print axioms SuperPolyChar2.Part55OrdinaryClassicalProfiles.upper_delay
#print axioms SuperPolyChar2.Part55OrdinaryClassicalProfiles.lower_delay
#print axioms SuperPolyChar2.Part55OrdinaryClassicalProfiles.lower_first

#print axioms SuperPolyChar2.Part55OrdinaryClassicalProfiles.upper_eq_normalizedF
#print axioms SuperPolyChar2.Part55OrdinaryClassicalProfiles.lower_eq_normalizedf
