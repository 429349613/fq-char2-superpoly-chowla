import SuperPolyChar2.Part51Weyl
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Numerical cutoffs and error accounting for the Type I argument -/

namespace SuperPolyChar2.Part51Schedule

open Filter
open scoped Topology

noncomputable def scale (n : ℕ) : ℝ :=
  Real.sqrt ((n : ℝ) * Real.log ((n : ℝ)+1))

noncomputable def pivotCutoff (C : ℝ) (m n : ℕ) : ℕ :=
  ⌈C * ((m : ℝ) + scale n)⌉₊

noncomputable def tailCutoff (q : ℝ) (n : ℕ) : ℕ :=
  ⌈2 * Real.log ((n : ℝ)+1) / Real.log q⌉₊

theorem scale_nonneg (n : ℕ) : 0 ≤ scale n := Real.sqrt_nonneg _

theorem scale_le_sqrt_log {n : ℕ} (hn : 2 ≤ n) :
    scale n ≤ 2 * Real.sqrt ((n : ℝ)*Real.log n) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : Real.log ((n : ℝ)+1) ≤ 2 * Real.log n := calc
    _ ≤ Real.log (2*(n:ℝ)) := Real.log_le_log (by positivity) (by linarith)
    _ = Real.log 2 + Real.log n := Real.log_mul (by norm_num) (by positivity)
    _ ≤ _ := by linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) hn']
  have h : (n : ℝ)*Real.log ((n:ℝ)+1) ≤ (2 * Real.sqrt ((n:ℝ)*Real.log n))^2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    have hh := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg n)
    nlinarith only [hh, show 0 ≤ (n:ℝ)*Real.log n by positivity]
  calc
    _ ≤ Real.sqrt ((2 * Real.sqrt ((n:ℝ)*Real.log n))^2) := Real.sqrt_le_sqrt h
    _ = _ := by rw [Real.sqrt_sq (by positivity)]

theorem pivotCutoff_bounds {C : ℝ} (hC : 0 ≤ C) (m n : ℕ) :
    C*((m:ℝ)+scale n) ≤ (pivotCutoff C m n : ℝ) ∧
      (pivotCutoff C m n : ℝ) < C*((m:ℝ)+scale n)+1 := by
  exact ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (by
    exact mul_nonneg hC (add_nonneg (Nat.cast_nonneg _) (scale_nonneg _)))⟩

theorem tailCutoff_bounds {q : ℝ} (hq : 1 < q) (n : ℕ) :
    (tailCutoff q n : ℝ) < 2*Real.log ((n:ℝ)+1)/Real.log q+1 ∧
    (q ^ tailCutoff q n)⁻¹ ≤ ((n:ℝ)+1)⁻¹ ^ 2 := by
  have hlog := Real.log_pos hq
  have hq' : 0 < q := by linarith
  have hlogn : 0 ≤ Real.log ((n:ℝ)+1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  refine ⟨Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (by norm_num) hlogn) (le_of_lt hlog)), ?_⟩
  have hmul := (div_le_iff₀ hlog).mp
    (show 2*Real.log ((n:ℝ)+1)/Real.log q ≤ (tailCutoff q n:ℝ) from Nat.le_ceil _)
  let k := tailCutoff q n
  have hpow : ((n:ℝ)+1)^2 ≤ q^k := by
    rw [← Real.exp_log (show 0 < (n:ℝ)+1 by positivity), ← Real.exp_nat_mul,
      ← Real.exp_log hq', ← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by simpa [k] using hmul)
  calc
    _ ≤ (((n:ℝ)+1)^2)⁻¹ := inv_anti₀ (by positivity) hpow
    _ = _ := by rw [inv_pow]

theorem eventually_log_add_one_le (a : ℝ) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, Real.log ((n:ℝ)+1) ≤ a*n := by
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hx := tendsto_atTop_add_const_right _ 1 hn
  filter_upwards [hx.eventually (Real.isLittleO_log_id_atTop.bound (show 0 < a/2 by positivity)),
    eventually_ge_atTop (1:ℕ)] with n hn hpos
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hpos
  have hl : 0 ≤ Real.log ((n:ℝ)+1) := Real.log_nonneg (by linarith)
  change ‖Real.log ((n:ℝ)+1)‖ ≤ (a/2)*‖(n:ℝ)+1‖ at hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hl,
    abs_of_nonneg (by positivity)] at hn
  linarith only [hn, mul_nonneg (le_of_lt ha) (sub_nonneg.mpr hn1)]

theorem eventually_scale_le (a : ℝ) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, scale n ≤ a*n := by
  filter_upwards [eventually_log_add_one_le (a^2) (by positivity)] with n hn
  have hh := mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg n)
  unfold scale
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  calc
    _ ≤ (n:ℝ)*(a^2*n) := hh
    _ = _ := by ring

/-- Small conductors leave uniform positive slack in both degree cutoffs. -/
theorem eventually_cutoff_slack {C q : ℝ} (hC : 0 ≤ C) (hq : 1 < q) :
    ∀ᶠ n : ℕ in atTop, (tailCutoff q n : ℝ) ≤ n/16 ∧
      ∀ m : ℕ, (m:ℝ) ≤ n/(64*(C+1)) → (pivotCutoff C m n : ℝ) ≤ n/16 := by
  have hCp : 0 < C+1 := by linarith
  have hlog := Real.log_pos hq
  have h := eventually_log_add_one_le (Real.log q/64) (by positivity)
  filter_upwards [h, eventually_scale_le (1/(64*(C+1))) (by positivity),
    eventually_ge_atTop (32:ℕ)] with n hh hh' hn
  have hn32 : (32:ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · have hT := (tailCutoff_bounds hq n).1
    have hD : 2*Real.log ((n:ℝ)+1)/Real.log q ≤ (n:ℝ)/32 := by
      apply (div_le_iff₀ hlog).mpr
      linarith only [hh]
    linarith
  · intro m hm
    have hm' : (m:ℝ)+scale n ≤ (n:ℝ)/(32*(C+1)) := by
      calc
        _ ≤ (n:ℝ)/(64*(C+1)) + (1/(64*(C+1)))*(n:ℝ) := add_le_add hm hh'
        _ = _ := by field_simp; ring
    have hL := (pivotCutoff_bounds hC m n).2
    have hD := mul_le_mul_of_nonneg_left hm' hC
    have hc : C*((n:ℝ)/(32*(C+1))) ≤ (n:ℝ)/32 := by
      calc
        _ ≤ (C+1)*((n:ℝ)/(32*(C+1))) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by field_simp
    linarith

theorem weyl_cutoff_square {C q : ℝ} (hq : 1 < q) (hC : 0 ≤ C)
    (hc : 144/Real.log q ≤ C^2) (m n : ℕ) :
    144*(n:ℝ)*Real.log n/Real.log q ≤ (pivotCutoff C m n:ℝ)^2 := by
  by_cases hn : n = 0
  · simp [hn]
  have hn' : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hlog : 0 ≤ Real.log ((n:ℝ)+1) := Real.log_nonneg (by linarith)
  have hle := Real.log_le_log hn' (show (n:ℝ) ≤ (n:ℝ)+1 by linarith)
  have hp := (pivotCutoff_bounds hC m n).1
  have hz : C*scale n ≤ (pivotCutoff C m n:ℝ) :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Nat.cast_nonneg m)) hC).trans hp
  calc
    _ = (144/Real.log q)*((n:ℝ)*Real.log n) := by ring
    _ ≤ (144/Real.log q)*((n:ℝ)*Real.log ((n:ℝ)+1)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (le_of_lt hn')) (by
        exact div_nonneg (by norm_num) (le_of_lt (Real.log_pos hq)))
    _ ≤ C^2*((n:ℝ)*Real.log ((n:ℝ)+1)) :=
      mul_le_mul_of_nonneg_right hc (mul_nonneg (le_of_lt hn') hlog)
    _ = (C*scale n)^2 := by rw [mul_pow,scale,Real.sq_sqrt (by positivity)]
    _ ≤ _ := pow_le_pow_left₀ (mul_nonneg hC (scale_nonneg _)) hz 2

noncomputable def targetRate (m n : ℕ) : ℝ :=
  ((m:ℝ) + Real.sqrt ((n:ℝ)*Real.log n))/n

theorem targetRate_nonneg (m n : ℕ) : 0 ≤ targetRate m n := by
  unfold targetRate
  positivity

theorem targetRate_ge_inv {m n : ℕ} (hn : 2 ≤ n) (hlog : 1 ≤ Real.log n) :
    (n:ℝ)⁻¹ ≤ targetRate m n := by
  have hs : 1 ≤ Real.sqrt ((n:ℝ)*Real.log n) := by
    have hh := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg n)
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith only [hh,hn']
  change (n:ℝ)⁻¹ ≤ (((m:ℝ)+Real.sqrt ((n:ℝ)*Real.log n))/n)
  rw [← one_div]
  exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) m]) (Nat.cast_nonneg n)

theorem pivot_width_le {C : ℝ} (hC : 0 ≤ C) {m n : ℕ} (hn : 2 ≤ n) (hlog : 1 ≤ Real.log n) :
    ((pivotCutoff C m n:ℝ) + m)/n ≤ (2*C+2)*targetRate m n := by
  let t := Real.sqrt ((n:ℝ)*Real.log n)
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ht : 1 ≤ t := by
    have hh := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg n)
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    have hn'' : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith only [hh,hn'']
  have hL := (pivotCutoff_bounds hC m n).2
  have h := scale_le_sqrt_log hn
  have h' := mul_le_mul_of_nonneg_left h hC
  unfold targetRate
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (le_of_lt hn')
  change (pivotCutoff C m n:ℝ) + m ≤ (2*C+2)*((m:ℝ)+t)
  change C*scale n ≤ C*(2*t) at h'
  nlinarith only [hL,h',ht,Nat.cast_nonneg (α:=ℝ) m,
    mul_nonneg hC (Nat.cast_nonneg (α:=ℝ) m)]

/-- A conductor outside the small-degree regime is covered by the trivial unit bound. -/
theorem moderate_conductor_bound {C x : ℝ} (hC : 0 ≤ C) {m n : ℕ} (hn : 0 < n)
    (hm : (n:ℝ)/(64*(C+1)) ≤ m) (hx : |x| ≤ 1) :
    |x| ≤ 64*(C+1)*targetRate m n := by
  have hp : 0 < 64*(C+1) := by positivity
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  refine hx.trans ?_
  unfold targetRate
  rw [← mul_div_assoc,le_div_iff₀ hn',one_mul]
  calc
    _ ≤ (m:ℝ)*(64*(C+1)) := (div_le_iff₀ hp).mp hm
    _ = 64*(C+1)*(m:ℝ) := mul_comm ..
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (le_of_lt hp)

/-- Combine the two reciprocal fibre-degree errors, the two geometric
errors, and the good-fibre contribution using a single Type I rate. -/
theorem aggregate_bound {C q a b c e x : ℝ} (hC : 0 ≤ C) (hq : 1 < q)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e)
    {m n N : ℕ} (hn : 2 ≤ n) (hlog : 1 ≤ Real.log n)
    (hN : (n:ℝ)/4 ≤ N) (hH : (tailCutoff q n:ℝ) ≤ (n:ℝ)/16)
    (hx : |x| ≤ a*((pivotCutoff C m n:ℝ)+m)/N +
      b*(pivotCutoff C m n:ℝ)/((N:ℝ)-tailCutoff q n) +
      c*(q^tailCutoff q n)⁻¹ + e*(q^N)⁻¹ + 2*(n:ℝ)^(-(9/4):ℝ)) :
    |x| ≤ ((4*a+8*b)*(2*C+2)+c+e+2)*targetRate m n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let w := (pivotCutoff C m n:ℝ)+(m:ℝ)
  let H := tailCutoff q n
  let r := targetRate m n
  have hw : 0 ≤ w := by positivity
  have h1 : w/N ≤ 4*(w/n) := by
    calc
      _ ≤ w/((n:ℝ)/4) := div_le_div_of_nonneg_left hw (by positivity) hN
      _ = _ := by ring
  have hden : (n:ℝ)/8 ≤ (N:ℝ)-H := by change (H:ℝ) ≤ (n:ℝ)/16 at hH; linarith
  have h2 : (pivotCutoff C m n:ℝ)/((N:ℝ)-H) ≤ 8*(w/n) := by
    calc
      _ ≤ w/((N:ℝ)-H) := div_le_div_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg m))
        (by linarith)
      _ ≤ w/((n:ℝ)/8) := div_le_div_of_nonneg_left hw (by positivity) hden
      _ = _ := by ring
  have hr : (n:ℝ)⁻¹ ≤ r := targetRate_ge_inv hn hlog
  have hnp : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have h3 : (q^H)⁻¹ ≤ r := by
    refine (tailCutoff_bounds hq n).2.trans ?_
    apply le_trans _ hr
    rw [inv_pow]
    apply inv_anti₀ hn'
    nlinarith only [hnp, sq_nonneg (n:ℝ)]
  have hNH : H ≤ N := by
    change (H:ℝ) ≤ (n:ℝ)/16 at hH
    exact_mod_cast (show (H:ℝ) ≤ N by linarith)
  have h4 : (q^N)⁻¹ ≤ r := (inv_anti₀ (pow_pos (show 0 < q by linarith) _)
    (pow_le_pow_right₀ (le_of_lt hq) hNH)).trans h3
  have h5 : (n:ℝ)^(-(9/4):ℝ) ≤ r := calc
    _ ≤ (n:ℝ)^(-1:ℝ) := Real.rpow_le_rpow_of_exponent_le hnp (by norm_num)
    _ = (n:ℝ)⁻¹ := Real.rpow_neg_one _
    _ ≤ _ := hr
  have hwidth : w/n ≤ (2*C+2)*r := pivot_width_le hC hn hlog
  have A := mul_le_mul_of_nonneg_left (h1.trans
    (mul_le_mul_of_nonneg_left hwidth (by norm_num : (0:ℝ)≤4))) ha
  have B := mul_le_mul_of_nonneg_left (h2.trans
    (mul_le_mul_of_nonneg_left hwidth (by norm_num : (0:ℝ)≤8))) hb
  have D := mul_le_mul_of_nonneg_left h3 hc
  have E := mul_le_mul_of_nonneg_left h4 he
  have G := mul_le_mul_of_nonneg_left h5 (by norm_num : (0:ℝ)≤2)
  dsimp [r,H] at *
  rw [mul_div_assoc, mul_div_assoc] at hx
  linarith only [hx,A,B,D,E,G]

theorem tendsto_targetRate_zero (m : ℕ) : Tendsto (targetRate m) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Filter.Eventually.of_forall (fun n => ha.trans_le (targetRate_nonneg m n))
  · intro a ha
    have hs := eventually_scale_le (a/4) (by positivity)
    have hcast := tendsto_natCast_atTop_atTop (R:=ℝ)
    filter_upwards [hs,hcast.eventually_ge_atTop (4*(m:ℝ)/a),
      eventually_ge_atTop (2:ℕ)] with n hn hm hn2
    have hn' : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
    have hs' : Real.sqrt ((n:ℝ)*Real.log n) ≤ scale n := by
      apply Real.sqrt_le_sqrt
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hn' (by linarith)) (le_of_lt hn')
    have hm' := (div_le_iff₀ ha).mp hm
    unfold targetRate
    apply (div_lt_iff₀ hn').mpr
    nlinarith only [hs',hn,hm',mul_pos ha hn']

/-- The elementary small and moderate conductor cases have one constant
independent of the degree of the monic progression modulus. -/
theorem eventually_uniform_rate {C q a b c e : ℝ} (hC : 0 ≤ C) (hq : 1 < q)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e) :
    ∀ᶠ n : ℕ in atTop, ∀ (m N : ℕ) (x : ℝ), (n:ℝ)/4 ≤ N → |x| ≤ 1 →
    ((m:ℝ) ≤ n/(64*(C+1)) →
      |x| ≤ a*((pivotCutoff C m n:ℝ)+m)/N +
        b*(pivotCutoff C m n:ℝ)/((N:ℝ)-tailCutoff q n) +
        c*(q^tailCutoff q n)⁻¹ + e*(q^N)⁻¹ + 2*(n:ℝ)^(-(9/4):ℝ)) →
    |x| ≤ max (64*(C+1)) ((4*a+8*b)*(2*C+2)+c+e+2)*targetRate m n := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_cutoff_slack hC hq, hlog.eventually_ge_atTop 1,
    eventually_ge_atTop (2:ℕ)] with n hcuts hlog hn
  intro m N x hN happ hx
  by_cases hm : (m:ℝ) ≤ n/(64*(C+1))
  · exact (aggregate_bound hC hq ha hb hc he hn hlog hN hcuts.1 (hx hm)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (targetRate_nonneg m n))
  · exact (moderate_conductor_bound hC (show 0<n by omega) (le_of_lt (lt_of_not_ge hm)) happ).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (targetRate_nonneg m n))

/-- Strictly clear every fixed coefficient or exceptional-prime degree. -/
theorem eventually_pivot_gt {C : ℝ} (hC : 0 < C) (b : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, b < pivotCutoff C m n := by
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hs := Real.tendsto_sqrt_atTop.comp hn
  have hl := Real.tendsto_log_atTop.comp hn
  filter_upwards [hs.eventually_gt_atTop ((b:ℝ)/C),hl.eventually_ge_atTop 1,
    eventually_ge_atTop (1:ℕ)] with n hnr hnl hn1
  intro m
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have hs' : Real.sqrt (n:ℝ) ≤ scale n := by
    apply Real.sqrt_le_sqrt
    have hl' := hnl.trans (Real.log_le_log hn' (show (n:ℝ) ≤ (n:ℝ)+1 by linarith))
    simpa using mul_le_mul_of_nonneg_left hl' (le_of_lt hn')
  have hstrict := (div_lt_iff₀ hC).mp hnr
  have hw := (pivotCutoff_bounds (le_of_lt hC) m n).1
  have hm := mul_le_mul_of_nonneg_left
    (hs'.trans (le_add_of_nonneg_left (Nat.cast_nonneg m))) (le_of_lt hC)
  exact_mod_cast (hstrict.trans_le ((by simpa [mul_comm] using hm :
    Real.sqrt (n:ℝ)*C ≤ C*((m:ℝ)+scale n)).trans hw))

end SuperPolyChar2.Part51Schedule
