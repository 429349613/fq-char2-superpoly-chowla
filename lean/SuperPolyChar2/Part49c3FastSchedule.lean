import SuperPolyChar2.Part49cFastFundamental
import SuperPolyChar2.Part47fSieveSchedule

/-! # The upper mark, modulus room, and prime-count normalized strip width -/

namespace SuperPolyChar2.Part49c

open Filter
open scoped Topology

noncomputable def fastRate (n : ℕ) : ℝ :=
  (Real.log n)^2 / Real.log (Real.log n) / n

noncomputable def bvMargin (q n : ℕ) : ℕ := ⌈12 * Real.log n / Real.log q⌉₊

noncomputable def totalWidth (q H n : ℕ) : ℕ :=
  modulusBudget q n + bvMargin q n + H + 1

noncomputable def topMark (q H n : ℕ) : ℕ := n/2 - totalWidth q H n

/-- Keep both the small-modulus budget and the lower margin for a repeated
prime mark. The upper endpoint remains far enough below n/2 even on odd n. -/
theorem fast_geometry {q : ℕ} (hq : 2≤q) (H : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop,
      let z := Part47f.roughCut n
      let y := topMark q H n
      let D := modulusBudget q n
      let Δ := bvMargin q n
      cutoff q n ≤ z ∧ 2*Δ ≤ z ∧ z ≤ y ∧ 2*y < n ∧ n < 3*(y+1) ∧
      D+Δ+H+y ≤ n/2 ∧ 200*D ≤ n ∧
      ((n/2-y:ℕ):ℝ)/(n:ℝ) ≤ C*fastRate n ∧ (n:ℝ)⁻¹ ≤ fastRate n := by
  let Q := Real.log (q:ℝ)
  have hQ : 0<Q := Real.log_pos (by exact_mod_cast (show 1<q by omega))
  let C := 160/Q+12/Q+(H:ℝ)+2
  have hc : 0<C := by dsimp [C]; positivity
  refine ⟨C,hc,?_⟩
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hu := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp ht)
  have hk := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ)<1)).bound
    (show 0<1/(200*C) by positivity)
  filter_upwards [parameter_bounds hq,ht.eventually hk,hu.eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 2,
    Part47f.cutoff_geometry (C:=0) le_rfl,eventually_ge_atTop 20] with n param htiny hel hL2 geom hn
  let L := Real.log (n:ℝ)
  let ℓ := Real.log L
  have hL : 0<L := by change 2≤L at hL2;linarith
  have hell : 1≤ℓ := hel
  have ep : 0<ℓ := by linarith
  have hle : ℓ≤L := (Real.log_le_sub_one_of_pos hL).trans (by linarith)
  let T := L^2/ℓ
  have hLT : L≤T := (le_div_iff₀ ep).mpr (by nlinarith [mul_le_mul_of_nonneg_left hle hL.le])
  have hT : 1≤T := by change 2≤L at hL2; linarith
  have hTsq : T≤L^2 := (div_le_iff₀ ep).mpr (by nlinarith [mul_le_mul_of_nonneg_left hell (sq_nonneg L)])
  have hlogBound : L^2 ≤ (1/(200*C))*(n:ℝ) := by
    change ‖L^(2:ℝ)‖ ≤ (1/(200*C))*‖(n:ℝ)^(1:ℝ)‖ at htiny
    simpa only [Real.rpow_two,Real.rpow_one,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg L),
      abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ)≤n)] using htiny
  have hdelta : (bvMargin q n:ℝ) ≤ (12/Q+1)*T := by
    have hp : 0≤12*L/Q := by positivity
    have hround := Nat.ceil_lt_add_one hp
    change (bvMargin q n:ℝ) < 12*L/Q+1 at hround
    have := mul_le_mul_of_nonneg_left hLT (show 0≤12/Q by positivity)
    rw [show 12*L/Q=12/Q*L by ring] at hround
    linarith
  have hbudget : (modulusBudget q n:ℝ) ≤ (160/Q)*T := by
    exact param.2.2.2.2.2.trans_eq (by dsimp [T,L,ℓ,Q];ring)
  have hgwidth : (totalWidth q H n:ℝ) ≤ C*T := by
    unfold totalWidth
    push_cast
    have := mul_le_mul_of_nonneg_left hT (show (0:ℝ)≤H by positivity)
    dsimp only [C]
    linarith
  have ht200 : 200*totalWidth q H n ≤ n := by
    have p := mul_le_mul_of_nonneg_left hTsq hc.le
    have := (le_div_iff₀ (by positivity : 0<200*C)).mp (hlogBound.trans_eq (by ring) : L^2≤(n:ℝ)/(200*C))
    exact_mod_cast (by nlinarith only [hgwidth,p,this] : 200*(totalWidth q H n:ℝ)≤n)
  have hk1 : 1≤depth n := by
    have h := param.2.2.1
    change 7*L/ℓ≤(depth n:ℝ) at h
    have h7 : 1≤7*L/ℓ := (le_div_iff₀ ep).mpr (by linarith)
    exact_mod_cast h7.trans h
  have hzbudget : cutoff q n ≤ modulusBudget q n :=
    by simpa only [one_mul,modulusBudget] using Nat.mul_le_mul_right (cutoff q n) hk1
  obtain ⟨hz,_,_,_,h4,_,_,_,_,_,_⟩ := geom
  have h3 : 3*Part47f.roughCut n ≤ n := by unfold Part47f.roughCut;omega
  have htform : totalWidth q H n = modulusBudget q n + bvMargin q n + H + 1 := rfl
  have hyform : topMark q H n = n/2-totalWidth q H n := rfl
  have hwidth : n/2-topMark q H n=totalWidth q H n := by omega
  have hr : ((n/2-topMark q H n:ℕ):ℝ)/(n:ℝ) ≤ C*fastRate n := by
    rw [hwidth]
    have := div_le_div_of_nonneg_right hgwidth (Nat.cast_nonneg n : (0:ℝ)≤n)
    calc
      _ ≤ (C*T)/(n:ℝ) := this
      _ = _ := by unfold fastRate;dsimp only [T,ℓ,L];ring
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,hr,?_⟩
  change (n:ℝ)⁻¹ ≤ T/(n:ℝ)
  rw [←one_div]
  exact div_le_div_of_nonneg_right hT (Nat.cast_nonneg n)

/-- The margin includes all integer rounding in the exponential
saving q^(-Delta). -/
theorem margin_saving {q n : ℕ} (hq : 2≤q) (hn : 0<n) :
    ((q:ℝ)^(bvMargin q n))⁻¹ ≤ ((n:ℝ)^12)⁻¹ := by
  have hQ : 0 < Real.log (q:ℝ) := Real.log_pos (by exact_mod_cast (show 1<q by omega))
  have qp : 0 < (q:ℝ) := by exact_mod_cast (show 0<q by omega)
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  apply inv_anti₀ (pow_pos np _)
  apply (Real.log_le_log_iff (pow_pos np _) (pow_pos qp _)).mp
  rw [Real.log_pow,Real.log_pow]
  exact (div_le_iff₀ hQ).mp (Nat.le_ceil _)

end SuperPolyChar2.Part49c
