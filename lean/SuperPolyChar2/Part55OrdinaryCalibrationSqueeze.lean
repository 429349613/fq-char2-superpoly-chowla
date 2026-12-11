import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Passing the uniform parity-calibration envelope through both limits -/
namespace SuperPolyChar2.Part55OrdinaryCalibrationSqueeze
open Filter
open scoped Topology

/-- For one fixed level loss, pass from two relative finite sieve
brackets (each with its own vanishing error) to the limiting parity mass.
The common exponential envelope may come from a finite path estimate;
no convergence of the sieve masses themselves is required. -/
theorem fixed_level_loss {f l u el eu r : ℕ → ℝ} {v C s : ℝ}
    (hf : Tendsto f atTop (𝓝 v)) (hr : Tendsto r atTop (𝓝 s))
    (hl : Tendsto el atTop (𝓝 0)) (hu : Tendsto eu atTop (𝓝 0))
    (H : ∀ᶠ n in atTop,
      1-C*Real.exp (-(r n)) ≤ l n ∧ u n ≤ 1+C*Real.exp (-(r n)) ∧
      l n-el n ≤ f n ∧ f n ≤ u n+eu n) :
    |v-1| ≤ C*Real.exp (-s) := by
  have E := (hr.neg.rexp).const_mul C
  have lb : Tendsto (fun n => 1-C*Real.exp (-(r n))-el n) atTop
      (𝓝 (1-C*Real.exp (-s))) := by
    simpa only [sub_zero] using (tendsto_const_nhds.sub E).sub hl
  have ub : Tendsto (fun n => 1+C*Real.exp (-(r n))+eu n) atTop
      (𝓝 (1+C*Real.exp (-s))) := by
    simpa only [add_zero] using (tendsto_const_nhds.add E).add hu
  have vlo := le_of_tendsto_of_tendsto lb hf (H.mono (fun n h =>
    (sub_le_sub_right h.1 _).trans h.2.2.1))
  have vhi := le_of_tendsto_of_tendsto hf ub (H.mono (fun n h =>
    h.2.2.2.trans (add_le_add_left h.2.1 _)))
  exact abs_le.mpr ⟨by linarith only [vlo], by linarith only [vhi]⟩

/-- Remove the level loss after taking the n-limit at each fixed δ.
The only uniformity here is the SAME constant C in all the limiting
bounds; convergence in n need not be uniform in δ or in the roughness
parameter u. The argument works for either calibration sign. -/
theorem remove_level_loss {u u₀ C v : ℝ} (strict : u₀<u)
    (H : ∀ δ : ℝ, 0<δ → δ<1 → u₀ ≤ (1-δ)*u →
      |v-1| ≤ C*Real.exp (-((1-δ)*u))) :
    |v-1| ≤ C*Real.exp (-u) := by
  let δ (m : ℕ) : ℝ := ((m:ℝ)+1)⁻¹
  have dpos (m : ℕ) : 0<δ m := by dsimp only [δ]; positivity
  have grows : Tendsto (fun m : ℕ => (m:ℝ)+1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [tendsto_atTop.mp (tendsto_natCast_atTop_atTop (R:=ℝ)) b] with m hm
    linarith
  have dlim : Tendsto δ atTop (𝓝 0) := tendsto_inv_atTop_zero.comp grows
  have time : Tendsto (fun m => (1-δ m)*u) atTop (𝓝 u) := by
    simpa only [sub_zero,one_mul] using ((tendsto_const_nhds (x:=(1:ℝ))).sub dlim).mul_const u
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (time.neg.rexp.const_mul C)
  filter_upwards [dlim.eventually_lt_const (zero_lt_one (α:=ℝ)),
      time.eventually_const_le strict] with m h1 h2
  exact H (δ m) (dpos m) h1 h2

/-- Single reusable parity handoff. For each fixed δ the table and errors
may be chosen independently, while the unshifted parity mass f is fixed.
Used at u₀=2, where upper and lower recurrence states are both available. -/
theorem calibration {f : ℕ → ℝ} {u u₀ C v : ℝ}
    (strict : u₀<u) (hf : Tendsto f atTop (𝓝 v))
    (H : ∀ δ : ℝ, 0<δ → δ<1 → u₀ ≤ (1-δ)*u →
      ∃ l ub el eu r : ℕ → ℝ,
        Tendsto r atTop (𝓝 ((1-δ)*u)) ∧
        Tendsto el atTop (𝓝 0) ∧ Tendsto eu atTop (𝓝 0) ∧
        (∀ᶠ n in atTop,
          1-C*Real.exp (-(r n)) ≤ l n ∧ ub n ≤ 1+C*Real.exp (-(r n)) ∧
          l n-el n ≤ f n ∧ f n ≤ ub n+eu n)) :
    |v-1| ≤ C*Real.exp (-u) := by
  apply remove_level_loss strict
  intro δ d0 d1 dh
  obtain ⟨l,ub,el,eu,r,hr,hl,hu,H⟩ := H δ d0 d1 dh
  exact fixed_level_loss hf hr hl hu H

end SuperPolyChar2.Part55OrdinaryCalibrationSqueeze
#print axioms SuperPolyChar2.Part55OrdinaryCalibrationSqueeze.fixed_level_loss
#print axioms SuperPolyChar2.Part55OrdinaryCalibrationSqueeze.remove_level_loss
#print axioms SuperPolyChar2.Part55OrdinaryCalibrationSqueeze.calibration


