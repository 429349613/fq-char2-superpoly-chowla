import SuperPolyChar2.Part55OrdinaryRIProfile
import SuperPolyChar2.Part55UniversalMertens

/-! Uniform absolute size of actual unmarked ordinary RI main masses. -/
namespace SuperPolyChar2.Part54CRIUpperMass

open Filter Polynomial Part55OrdinaryActualTables Part55OrdinaryRosserTable
open Part55OrdinaryRIActualRecurrence Part55OrdinaryRIClassicalTail
open Part55SwitchProfile
open scoped Topology Classical
set_option maxHeartbeats 1200000
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- The actual reduced-class model mass of the unmarked RI weights. -/
noncomputable def mass (h : K[X]) (z R : ℕ) (b : Bool) : ℝ :=
  Part55OrdinaryProfile.localMass (support (places z h) R b)
    (coefficient (places z h) R b)

theorem mass_factor (h : K[X]) (z R : ℕ) (b : Bool) :
    mass h z R b = localSieveProduct z h *
      (if b then 1 + upEval R (places z h) else 1 - lowEval R (places z h)) := by
  rw [mass, Part55OrdinaryActualModel.model_identity]
  have hp := (Part55OrdinaryRIActualSource.Vpos h z).ne'
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    unfold lowEval Part55OrdinaryRINormalized.lower Part55OrdinaryRosserMass.defect
    rw [Part55OrdinaryActualModel.euler_identity]
    field_simp
    ring
  · simp only [ite_true]
    unfold upEval Part55OrdinaryRINormalized.upper Part55OrdinaryRosserMass.defect
    rw [Part55OrdinaryActualModel.euler_identity]
    field_simp
    ring

/-- Both actual model masses are O(1/n) on any of these moving linear
cutoffs. This bounds the absolute signed lower mass too. -/
theorem mass_bound (h : K[X]) (hh : h ≠ 0)
    (R Z : ℕ → ℕ) (a s : ℝ) (ha : 0 < a) (hs : 2 ≤ s)
    (zg : Tendsto Z atTop atTop)
    (fit : ∀ᶠ n in atTop, 1 ≤ Z n ∧ 2 * Z n ≤ R n)
    (zn : Tendsto (fun n : ℕ => (Z n : ℝ) / n) atTop (𝓝 a))
    (rz : Tendsto (fun n : ℕ => (R n : ℝ) / Z n) atTop (𝓝 s)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ b : Bool, |mass h (Z n) (R n) b| ≤ C / n := by
  have H := Part55OrdinaryRIProfile.profile_limits h hh
  have zRu : ∀ᶠ n in atTop, 1≤Z n ∧ Z n≤R n :=
    fit.mono (fun _ q => ⟨q.1, by omega⟩)
  have ut := H.1 R Z s (by linarith) zg zRu rz
  have vt := H.2 R Z s hs zg fit rz
  let U0 := |1+U s|+1
  let V0 := |1-V s|+1
  let M0 := Real.exp (-Real.eulerMascheroniConstant)+1
  have complete : ∃ C0 : ℝ, 0≤C0 ∧ ∀ z, localSieveProduct z h ≤ C0*universalMertensProduct K z := by
    refine ⟨_, ?_, fun z => localSieveProduct_le_universal z h hh⟩
    positivity
  obtain ⟨C0,C00,complete⟩ := complete
  let C : ℝ := C0*M0*(U0+V0)/(a/2)
  refine ⟨C, by dsimp [C,M0,U0,V0]; positivity, ?_⟩
  have UB := (ut.const_add 1).abs.eventually_lt_const (show |1+U s|<U0 by dsimp [U0]; linarith)
  have VB := ((tendsto_const_nhds (x := (1:ℝ))).sub vt).abs.eventually_lt_const
    (show |1-V s|<V0 by dsimp [V0]; linarith)
  have MB := (Part55UniversalMertens.universal_mertens (K:=K)).comp zg
  have th := MB.eventually_lt_const (show Real.exp (-Real.eulerMascheroniConstant)<M0 by dsimp [M0]; linarith)
  have za := zn.eventually_const_lt (show a/2<a by linarith)
  filter_upwards [fit, UB, VB, th, za, eventually_gt_atTop (0:ℕ)] with n fn u v t za n0 b
  have z0 : (0:ℝ) < Z n := by exact_mod_cast (show 0<Z n by omega)
  have nn : (0:ℝ) < n := by exact_mod_cast n0
  have zN : (a/2)*(n:ℝ) ≤ Z n := ((lt_div_iff₀ nn).mp za).le
  have Mm : localSieveProduct (Z n) h ≤ C0*(M0/(Z n:ℝ)) := by
    exact (complete (Z n)).trans
      (mul_le_mul_of_nonneg_left ((le_div_iff₀ z0).mpr (by simpa [mul_comm] using t.le))
        C00)
  have bp : |if b then 1+upEval (R n) (places (Z n) h) else 1-lowEval (R n) (places (Z n) h)| ≤ U0+V0 := by
    cases b
    · simpa only [Bool.false_eq_true, ite_false] using
        v.le.trans (le_add_of_nonneg_left (by dsimp [U0]; positivity : 0≤U0))
    · simpa only [ite_true] using
        u.le.trans (le_add_of_nonneg_right (by dsimp [V0]; positivity : 0≤V0))
  rw [mass_factor, abs_mul, abs_of_nonneg (localSieveProduct_nonneg _ _)]
  calc
    _ ≤ (C0*(M0/(Z n:ℝ)))*(U0+V0) :=
      mul_le_mul Mm bp (abs_nonneg _) (by dsimp [M0]; positivity)
    _ ≤ (C0*(M0/((a/2)*(n:ℝ))))*(U0+V0) := by
      apply mul_le_mul_of_nonneg_right _ (by dsimp [U0,V0]; positivity)
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by dsimp [M0]; positivity) (by positivity) zN)
        C00
    _ = C/n := by dsimp [C]; ring

theorem mass_bound_one_hundred (h : K[X]) (hh : h ≠ 0) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ n in atTop, ∀ b : Bool, |mass h (n/100) (n/20) b| ≤ C/n := by
  have zg : Tendsto (fun n : ℕ => n/100) atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [eventually_ge_atTop (100*k)] with n hn
    omega
  have zn : Tendsto (fun n : ℕ => ((n/100:ℕ):ℝ)/n) atTop (𝓝 (1/100)) := by
    simpa only [one_mul, Nat.cast_one, Nat.cast_ofNat] using Part55SwitchDegreeLimit.nat_floor_ratio 1 100 (by decide)
  have rn : Tendsto (fun n : ℕ => ((n/20:ℕ):ℝ)/n) atTop (𝓝 (1/20)) := by
    simpa only [one_mul, Nat.cast_one, Nat.cast_ofNat] using Part55SwitchDegreeLimit.nat_floor_ratio 1 20 (by decide)
  have rz : Tendsto (fun n : ℕ => ((n/20:ℕ):ℝ)/(n/100:ℕ)) atTop (𝓝 5) := by
    have H := rn.div zn (by norm_num : (1/100:ℝ) ≠ 0)
    norm_num at H
    apply H.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have nn : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    exact div_div_div_cancel_right₀ nn _ _
  apply mass_bound h hh (fun n=>n/20) (fun n=>n/100) (1/100) 5 (by norm_num) (by norm_num)
    zg _ zn rz
  filter_upwards [eventually_ge_atTop (100:ℕ)] with n hn
  exact ⟨by omega,by omega⟩

end SuperPolyChar2.Part54CRIUpperMass

#print axioms SuperPolyChar2.Part54CRIUpperMass.mass_bound_one_hundred
