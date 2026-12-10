import SuperPolyChar2.Part39cWitnessFibre

/-! # Degree and exponent budgets for a single marked axis -/

namespace SuperPolyChar2.Part39d

open Filter
open Char2Chowla.Part29c1

/-- Choose the parity required by the monic axis degree identity. -/
def witnessRadius (k n : ℕ) : ℕ :=
  2 * (n.sqrt / (2000 * (k + 1))) + (n + 1) % 2

theorem witnessRadius_parity (k n : ℕ) :
    n + witnessRadius k n = 2 * ((n + witnessRadius k n) / 2) + 1 := by
  unfold witnessRadius
  omega

/-- A square-root lower bound, a quadratic upper budget, and room for any fixed
lower bound on the radius all hold at the same threshold. -/
theorem witnessRadius_eventually (k R : ℕ) :
    ∀ᶠ n : ℕ in atTop, R ≤ witnessRadius k n ∧
      10000 * (k + 1) * (witnessRadius k n)^2 ≤ n ∧
      Real.sqrt n ≤ (2000 * ((k : ℝ) + 1)) * witnessRadius k n := by
  let C := 2000 * (k + 1)
  have hC : 0 < C := by dsimp [C]; omega
  filter_upwards [eventually_ge_atTop ((C * (R + 1))^2)] with n hn
  have hs : C * (R + 1) ≤ n.sqrt := Nat.le_sqrt'.mpr hn
  let b := n.sqrt / C
  have hRb : R + 1 ≤ b := (Nat.le_div_iff_mul_le hC).mpr (by simpa [mul_comm] using hs)
  have hbs : b * C ≤ n.sqrt := Nat.div_mul_le_self _ _
  have hsb : n.sqrt < C * (b + 1) := Nat.lt_mul_div_succ _ hC
  have hr : witnessRadius k n ≤ 3*b := by
    change 2*b + (n+1)%2 ≤ 3*b
    omega
  have hbr : 2*b ≤ witnessRadius k n := by
    change 2*b ≤ 2*b + (n+1)%2
    omega
  refine ⟨by omega, ?_, ?_⟩
  · have hs2 := Nat.pow_le_pow_left hbs 2
    have hr2 := Nat.pow_le_pow_left hr 2
    have he : 10000*(k+1)*(3*b)^2 ≤ (b*C)^2 := by
      dsimp [C]
      nlinarith [Nat.zero_le (k^2*b^2), Nat.zero_le (k*b^2), Nat.zero_le (b^2)]
    exact (Nat.mul_le_mul_left _ hr2).trans (he.trans (hs2.trans (Nat.sqrt_le' n)))
  · have hsize : n.sqrt + 1 ≤ C * witnessRadius k n :=
      (Nat.succ_le_of_lt hsb).trans (Nat.mul_le_mul_left C (by omega))
    have hnlt := Nat.lt_succ_sqrt n
    have hsq : n ≤ (C * witnessRadius k n)^2 := by
      have h' := Nat.pow_le_pow_left hsize 2
      exact (show n ≤ (n.sqrt + 1)^2 by simpa [pow_two] using le_of_lt hnlt).trans h'
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    exact_mod_cast hsq

/-- Every fixed logarithmic multiple is eventually bounded by the square root. -/
theorem log_le_sqrt_eventually (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * Real.log n ≤ Real.sqrt n := by
  let D := max 1 (4*C)
  filter_upwards [eventually_ge_atTop (max 1 ⌈D^4⌉₊)] with n hn
  have hn1 : 1 ≤ n := (le_max_left ..).trans hn
  have hd : D^4 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right ..).trans hn)
  set t := Real.sqrt (Real.sqrt n)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hts : t^2 = Real.sqrt n := Real.sq_sqrt (Real.sqrt_nonneg _)
  have htn : (Real.sqrt (n:ℝ))^2 = n := Real.sq_sqrt (by positivity)
  have hd1 : 1 ≤ D := le_max_left _ _
  have htD : D ≤ t := by
    by_contra! h
    have h' := pow_lt_pow_left₀ h ht (by decide : 4 ≠ 0)
    nlinarith [show t^4 = n by linear_combination (t^2 + Real.sqrt n)*hts + htn]
  have ht0 : 0 < t := by linarith
  have htlog : Real.log (n:ℝ) = 4 * Real.log t := by
    dsimp [t]
    rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt (Nat.cast_nonneg _)]
    ring
  have hlog : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  rw [htlog, ← hts]
  have h1 := mul_le_mul_of_nonneg_right ((le_max_right 1 (4*C)).trans htD) hlog
  have h2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos ht0) ht
  nlinarith

theorem absorb_polynomial {P : ℕ} {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^P * Real.exp (-c * Real.sqrt n) ≤
      Real.exp (-(c/2) * Real.sqrt n) := by
  filter_upwards [log_le_sqrt_eventually (2*(P:ℝ)/c), eventually_ge_atTop 1] with n h hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [← Real.exp_log (pow_pos hn0 P), ← Real.exp_add, Real.log_pow, Real.exp_le_exp]
  have h' := mul_le_mul_of_nonneg_left h hc.le
  field_simp [hc.ne'] at h'
  nlinarith

end SuperPolyChar2.Part39d

namespace SuperPolyChar2.Part39d

/-- The geometric hypotheses used by the zero-step instance of the fibre bound.
The marker degree of index `i : Fin k` is `5*r+i+1`. -/
structure WitnessGeometry (k n r d m : ℕ) : Prop where
  odd : n + r = 2*d + 1
  split : d + m = n
  large : 48 ≤ m
  remainder : (m+1)/2 + 16*r + 128*r^2 + 1 ≤ m
  slack : 2*d + 6*(4*r) < 3*m
  quarter : 4*r ≤ m/4
  roughCut : m/3 ≤ m/2 - 4*r
  lowCut : m/3 ≤ m - 4*r
  smallDegree : r + k*(16*r+128*r^2) ≤ m/2
  pack : 2*k*d < (4*k+1)*(m-4*r+1)
  d_le : d ≤ 2*m
  gap : 16*(3*(4*k)+3) ≤ 4*r
  remaining : 4*r ≤ m - 2*(r+k*(16*r+128*r^2))
  sixteenth : 4*r ≤ m/16
  marker : 5*r+k < m/3
  crt : 2*k*(5*r+k) ≤ n/2
  m_lower : n ≤ 3*m
  m_upper : m ≤ n

theorem witness_geometry {k n r : ℕ} (hk : 1 ≤ k) (hr : 1000*(k+1) ≤ r)
    (hn : 10000*(k+1)*r^2 ≤ n) (hodd : n+r = 2*((n+r)/2)+1) :
    WitnessGeometry k n r ((n+r)/2) (n-(n+r)/2) := by
  let d := (n+r)/2
  let m := n-d
  change WitnessGeometry k n r d m
  change n+r = 2*d+1 at hodd
  have hkr : k ≤ r := by omega
  have hr2 : r ≤ r^2 := by nlinarith [Nat.zero_le ((r-1)^2), Nat.mul_le_mul_left r (by omega : 1 ≤ r)]
  have hkr2 := Nat.mul_le_mul_left k hr2
  have hkr1 := Nat.mul_le_mul_left k (by omega : 1 ≤ r)
  have hbudget : 32 * (r + k*(16*r+128*r^2) + 5*r+k+64) ≤ n := by
    nlinarith
  have hsmall : 16*r+128*r^2 ≤ k*(16*r+128*r^2) := Nat.le_mul_of_pos_left _ hk
  have hmarks : k*(5*r+k) ≤ k*(16*r+128*r^2) := Nat.mul_le_mul_left _ (by omega)
  have hrn : 128*r ≤ n := by omega
  have hsplit : d+m = n := by dsimp [m]; omega
  have hhalf : 2*d ≤ 3*(m-4*r+1) := by omega
  have hkp := Nat.mul_le_mul_left k hhalf
  have hleft : 2*k*d ≤ 3*k*(m-4*r+1) := by nlinarith
  have hp : 3*k*(m-4*r+1) < (4*k+1)*(m-4*r+1) :=
    Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  exact ⟨hodd, hsplit, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, hleft.trans_lt hp, by omega, by omega, by omega, by omega, by omega,
    by rw [Nat.mul_assoc]; omega, by omega, by omega⟩

end SuperPolyChar2.Part39d

namespace SuperPolyChar2.Part39d

open Filter
open Char2Chowla.Part29c1

/-- Slope of the existing exponent threshold as a function of the chosen order. -/
def orderSlope (k : ℕ) := 2 * 2^(3*(4*k)+1)

/-- A logarithmic budget guarantees both the VdC side condition and a
stretched-exponential gain for its output. -/
theorem witness_order {k J m : ℕ} (hm : 2 ≤ m)
    (hlog : (16 + 8*(orderSlope k : ℝ)) * Real.log m ≤ J * Real.log 2) :
    ∃ a : ℕ, (2:ℝ)^(-(J:ℤ)) ≤ (m:ℝ)^(-(vdcExpThreshold (4*k) a : ℤ)) ∧
      1/(m:ℝ)^a ≤ Real.exp (-(Real.log 2 / (8*orderSlope k)) * J) := by
  let B := orderSlope k
  have hb : (0:ℝ) < B := by dsimp [B,orderSlope]; positivity
  have hm0 : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (1:ℝ) < m := by exact_mod_cast hm
  have hl := Real.log_pos hm1
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let x := (J:ℝ) * Real.log 2 / (4*(B:ℝ)*Real.log m)
  let a := ⌊x⌋₊
  have hden : 0 < 4*(B:ℝ)*Real.log m := by positivity
  have hxnn : 0 ≤ x := by dsimp [x]; positivity
  have hfloor : (a:ℝ) * (4*(B:ℝ)*Real.log m) ≤ J*Real.log 2 :=
    (le_div_iff₀ hden).mp (Nat.floor_le hxnn)
  have hceil : (J:ℝ) * Real.log 2 < ((a:ℝ)+1) * (4*(B:ℝ)*Real.log m) :=
    (div_lt_iff₀ hden).mp (Nat.lt_floor_add_one x)
  change (16 + 8*(B:ℝ)) * Real.log m ≤ J * Real.log 2 at hlog
  have hE : vdcExpThreshold (4*k) a = B*a + 8 := by
    dsimp [vdcExpThreshold,B,orderSlope]
    ring
  refine ⟨a, ?_, ?_⟩
  · apply (Real.log_le_log_iff (zpow_pos (by norm_num : (0:ℝ)<2) _) (zpow_pos hm0 _)).mp
    rw [Real.log_zpow, Real.log_zpow, hE]
    push_cast
    nlinarith [mul_nonneg hb.le hl.le, mul_nonneg (Nat.cast_nonneg J) hl2.le]
  · apply (Real.log_le_log_iff (by positivity) (Real.exp_pos _)).mp
    rw [one_div, Real.log_inv, Real.log_pow, Real.log_exp]
    have h' : (J:ℝ)*Real.log 2 / (8*(B:ℝ)) ≤ (a:ℝ)*Real.log m := by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith
    change -((a:ℝ)*Real.log m) ≤ -(Real.log 2 / (8*(B:ℝ))) * J
    linarith [show (J:ℝ)*Real.log 2 / (8*(B:ℝ)) = Real.log 2 / (8*(B:ℝ)) * J by ring]

/-- Every fixed logarithmic cost fits inside the varying axis budget. -/
theorem witness_budget_eventually (k : ℕ) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * Real.log n ≤ witnessRadius k n * Real.log 2 := by
  let K := 2000*((k:ℝ)+1)
  have hK : 0 < K := by dsimp [K]; positivity
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [log_le_sqrt_eventually (C*K/Real.log 2), witnessRadius_eventually k 0] with n h hn
  have h' : (C*K/Real.log 2)*Real.log n ≤ K*witnessRadius k n := h.trans hn.2.2
  have he : (C*K/Real.log 2)*Real.log n = (C*Real.log n/Real.log 2)*K := by ring
  rw [he, mul_comm K] at h'
  exact (div_le_iff₀ hL).mp ((le_of_mul_le_mul_right h' hK))

end SuperPolyChar2.Part39d

namespace SuperPolyChar2.Part39d

open Filter
open Char2Chowla.Part29c1

/-- Simultaneously choose all the degree and decay parameters of a zero-step
weighted fibre, with a lower bound on the radius for any fixed shifts. -/
theorem witness_parameters_eventually (k R : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ n : ℕ in atTop,
      let r := witnessRadius k n
      let d := (n+r)/2
      let m := n-d
      R ≤ r ∧ Real.sqrt n ≤ (2000*((k:ℝ)+1))*r ∧
      WitnessGeometry k n r d m ∧
      ∃ a : ℕ, let E := vdcExpThreshold (4*k) a
        (2:ℝ)^(-((4*r:ℕ):ℤ)) ≤ (m:ℝ)^(-(E:ℤ)) ∧
        (2:ℝ)^(-((m-2*(r+k*(16*r+128*r^2)):ℕ):ℤ)) ≤ (m:ℝ)^(-(E:ℤ)) ∧
        (2:ℝ)^(-((m/16:ℕ):ℤ)) ≤ (m:ℝ)^(-(E:ℤ)) ∧
        1/(m:ℝ)^a ≤ Real.exp (-(Real.log 2 / (8*orderSlope k)) * (4*r:ℕ)) := by
  let C := 16 + 8*(orderSlope k:ℝ)
  filter_upwards [witnessRadius_eventually k (max R (1000*(k+1))),
    witness_budget_eventually k C] with n hrad hlog
  let r := witnessRadius k n
  let d := (n+r)/2
  let m := n-d
  have hr : 1000*(k+1) ≤ r := (le_max_right ..).trans hrad.1
  have hg : WitnessGeometry k n r d m :=
    witness_geometry hk hr hrad.2.1 (witnessRadius_parity ..)
  have hm : 2 ≤ m := by have := hg.large; omega
  have hm0 : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hmn : Real.log (m:ℝ) ≤ Real.log n := Real.log_le_log hm0 (by exact_mod_cast hg.m_upper)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hL : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hbudget : C*Real.log m ≤ (4*r:ℕ)*Real.log 2 := by
    calc C*Real.log m ≤ C*Real.log n := mul_le_mul_of_nonneg_left hmn hC
      _ ≤ (r:ℝ)*Real.log 2 := hlog
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_cast; omega) hL
  obtain ⟨a, he, ha⟩ := witness_order (k:=k) hm hbudget
  refine ⟨(le_max_left ..).trans hrad.1, hrad.2.2, hg, a, he, ?_, ?_, ha⟩
  · refine le_trans (zpow_le_zpow_right₀ (by norm_num : (1:ℝ)≤2) ?_) he
    exact neg_le_neg (by exact_mod_cast hg.remaining)
  · refine le_trans (zpow_le_zpow_right₀ (by norm_num : (1:ℝ)≤2) ?_) he
    exact neg_le_neg (by exact_mod_cast hg.sixteenth)

/-- Convert the squarefull and small-prime tail terms at the selected cutoffs
into the same exponential in the axis radius. -/
theorem witness_tails (r : ℕ) (hr : 0 < r) :
    (2:ℝ)^(-((16*r:ℕ):ℝ)/2) ≤ Real.exp (-(r:ℝ)) ∧
    (2:ℝ)^(-((128*r^2:ℕ):ℝ)/((4*r:ℕ):ℝ)) * Real.exp (2*((4*r:ℕ):ℝ))
      ≤ Real.exp (-(r:ℝ)) := by
  have hr0 : (0:ℝ)<r := by exact_mod_cast hr
  have hl : (1:ℝ)/2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
    rw [Real.log_inv] at h
    norm_num at h ⊢
    linarith
  have hlin := mul_le_mul_of_nonneg_right hl hr0.le
  constructor
  · rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2), Real.exp_le_exp]
    push_cast
    nlinarith
  · push_cast
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2), ← Real.exp_add, Real.exp_le_exp]
    have he : -((128:ℝ)*r^2)/(4*r) = -32*r := by field_simp; ring
    rw [he]
    nlinarith

end SuperPolyChar2.Part39d

namespace SuperPolyChar2.Part39d

open Filter Finset
open Char2Chowla.Part27a1 Char2Chowla.Part29c1
open SuperPolyChar2.Part39c

/-- Degree assigned to the marker for the `i`-th shift. -/
def markerDegree {k : ℕ} (r : ℕ) (i : Fin k) := 5*r + i.val + 1

theorem markerDegree_injective {k : ℕ} (r : ℕ) :
    Function.Injective (markerDegree (k:=k) r) := by
  intro i j hij
  apply Fin.ext
  unfold markerDegree at hij
  omega

/-- All inputs to the marked-fibre bound on the binary field, including the
unweighted row error. The constants precede the shift-degree threshold `R`. -/
theorem witness_certificate_eventually (k : ℕ) (hk : 1 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, ∀ᶠ n : ℕ in atTop,
      let r := witnessRadius k n
      let d := (n+r)/2
      let m := n-d
      R < r ∧ r + R ≤ 4*r ∧ Real.sqrt n ≤ (2000*((k:ℝ)+1))*r ∧
      (∀ i : Fin k, 2*r < markerDegree r i ∧
        5*r < markerDegree r i ∧ markerDegree r i < m/3) ∧
      (∑ i : Fin k, markerDegree r i) ≤ m ∧
      ∃ a : ℕ, FibreBudget (ZMod 2) k n r d m (16*r) (4*r) (128*r^2) (5*r)
          (m/3) a (vdcExpThreshold (4*k) a) ∧
        vdcPowConst (4*k) 1 (2*k) / (m:ℝ)^a +
          k * (12*(2:ℝ)^(-((16*r:ℕ):ℝ)/2) +
            (2:ℝ)^(-((128*r^2:ℕ):ℝ)/((4*r:ℕ):ℝ))*Real.exp (((4*r:ℕ):ℝ)*2))
          ≤ C*Real.exp (-c*Real.sqrt n) := by
  let L := Real.log 2/(8*(orderSlope k:ℝ))
  have hL : 0 < L := by dsimp [L,orderSlope]; positivity
  let K := 2000*((k:ℝ)+1)
  have hK : 0 < K := by dsimp [K]; positivity
  let δ := min 1 L
  have hδ : 0 < δ := lt_min (by norm_num) hL
  let V := vdcPowConst (4*k) 1 (2*k)
  refine ⟨δ/K, by positivity, |V|+13*k+1, by positivity, fun R => ?_⟩
  filter_upwards [witness_parameters_eventually k (R+1) hk] with n hn
  let r := witnessRadius k n
  let d := (n+r)/2
  let m := n-d
  obtain ⟨hr, hs, hg, a, h1, h2, h3, h4⟩ := hn
  change R+1 ≤ r at hr
  change WitnessGeometry k n r d m at hg
  have hr0 : 0 < r := by omega
  have hm0 : (0:ℝ) < m := by exact_mod_cast (by have := hg.large; omega : 0 < m)
  have hq : (qK (ZMod 2):ℝ) = 2 := by simp [qK, ZMod.card]
  have hb : FibreBudget (ZMod 2) k n r d m (16*r) (4*r) (128*r^2) (5*r)
      (m/3) a (vdcExpThreshold (4*k) a) :=
    ⟨hk, hg.odd, hg.split, hg.large, by omega, by omega, hg.remainder, hg.slack, hg.quarter,
     by omega, hg.roughCut, hg.lowCut, hg.smallDegree, hg.pack, hg.d_le, le_rfl, hg.gap,
     by simpa only [hq] using h1, by simpa only [hq] using h2, by simpa only [hq] using h3⟩
  have hmax (i : Fin k) : markerDegree r i ≤ 5*r+k := by dsimp [markerDegree]; omega
  have hsum : (∑ i : Fin k, markerDegree r i) ≤ m := by
    calc _ ≤ ∑ _ : Fin k, (5*r+k) := Finset.sum_le_sum (fun i _ => hmax i)
         _ = k*(5*r+k) := by simp
         _ ≤ m := by have := hg.crt; rw [Nat.mul_assoc] at this; have := hg.m_lower; omega
  refine ⟨by omega, by omega, hs, fun i => ⟨by dsimp [markerDegree]; omega,
    by dsimp [markerDegree]; omega, (hmax i).trans_lt hg.marker⟩, hsum, a, hb, ?_⟩
  have hscale : δ/K*Real.sqrt n ≤ δ*r := by
    change Real.sqrt n ≤ K*r at hs
    have hmul := mul_le_mul_of_nonneg_left hs (show 0 ≤ δ/K by positivity)
    calc _ ≤ δ/K*(K*r) := hmul
         _ = _ := by field_simp
  have hrow : 1/(m:ℝ)^a ≤ Real.exp (-(δ/K)*Real.sqrt n) := by
    refine h4.trans (Real.exp_le_exp.mpr ?_)
    change -L*((4*r:ℕ):ℝ) ≤ _
    push_cast
    have h := mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) L) (Nat.cast_nonneg r)
    change δ*r ≤ L*r at h
    nlinarith [mul_nonneg hL.le (Nat.cast_nonneg r)]
  have htail : Real.exp (-(r:ℝ)) ≤ Real.exp (-(δ/K)*Real.sqrt n) := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right (min_le_left (1:ℝ) L) (Nat.cast_nonneg r)
    change δ*r ≤ 1*r at h
    linarith
  obtain ⟨hsq, hsm⟩ := witness_tails r hr0
  have hv : V/(m:ℝ)^a ≤ |V| * Real.exp (-(δ/K)*Real.sqrt n) := by
    calc _ ≤ |V| * (1/(m:ℝ)^a) := by rw [mul_one_div]; exact div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
         _ ≤ _ := mul_le_mul_of_nonneg_left hrow (abs_nonneg _)
  have herr := add_le_add (mul_le_mul_of_nonneg_left (hsq.trans htail) (by norm_num : (0:ℝ)≤12))
      (hsm.trans htail)
  have hkerr := mul_le_mul_of_nonneg_left herr (Nat.cast_nonneg k)
  change V / (m:ℝ)^a + _ ≤ _
  rw [mul_comm (((4*r:ℕ):ℝ)) 2]
  nlinarith [Real.exp_pos (-(δ/K)*Real.sqrt n)]

end SuperPolyChar2.Part39d
