import SuperPolyChar2.Part53GeneralRoughRay

/-! # General-u logarithmic-window scalar decay -/
namespace SuperPolyChar2.Part53GeneralRoughWindow
open Filter Part53GeneralRoughRay Part53ActualBandResidual
open Part53GeneralPooledLimit (strictCut)
open scoped Topology
noncomputable section
set_option maxHeartbeats 850000

def strictWindowError (u : ℝ) (D n : ℕ) : ℝ :=
  (2:ℝ)^D * (factorError D (strictCut u n) n/(n:ℝ) +
    generalRoughBudget ⌈u⌉₊ n (strictCut u n) (factorError D (strictCut u n) n))

theorem generalRoughBudget_nonneg {B n z : ℕ} {δ : ℝ} (hδ : 0≤δ) :
    0≤generalRoughBudget B n z δ := by
  unfold generalRoughBudget
  apply add_nonneg _ (by positivity)
  apply Finset.sum_nonneg
  intro r _
  split <;> positivity

theorem strictWindowError_nonneg (u : ℝ) (D n : ℕ) : 0 ≤ strictWindowError u D n := by
  unfold strictWindowError
  exact mul_nonneg (by positivity) (add_nonneg
    (div_nonneg (factorError_nonneg _ _ _) (by positivity))
    (generalRoughBudget_nonneg (factorError_nonneg _ _ _)))

/-- The actual logarithmic-window loss goes to zero at every fixed
strict u>1. It uses no extra arithmetic estimate beyond factorError. -/
theorem general_window_residual_vanish {u : ℝ} (hu : 1<u) (D : ℕ→ℕ) (B : ℕ)
    (dpos : ∀ᶠ n : ℕ in atTop, 1≤D n)
    (dsmall : ∀ᶠ n : ℕ in atTop, (D n:ℝ)≤Real.sqrt (n:ℝ))
    (logcap : ∀ᶠ n : ℕ in atTop, (2:ℝ)^(D n)≤(n:ℝ)^B) :
    Tendsto (fun n : ℕ => (n:ℝ)^4*(((D n:ℝ)+1)^2*((2:ℝ)^(D n))^2) *
      (strictWindowError u (D n) n)^4) atTop (𝓝 0) := by
  let R : ℕ := ⌈u⌉₊
  let z := strictCut u
  let c : ℝ := 1/u
  let C : ℝ := 1+((R+1:ℕ):ℝ)*(2:ℝ)^R+2*(R+2:ℝ)
  have cp : 0<c := by dsimp [c]; positivity
  have cb : ∀ᶠ n : ℕ in atTop, c*(n:ℝ)≤z n := by
    apply Eventually.of_forall
    intro n
    have H := Nat.lt_floor_add_one ((n:ℝ)/u)
    dsimp [c,z,strictCut]
    push_cast
    linarith only [H,show (1/u:ℝ)*(n:ℝ)=(n:ℝ)/u by ring]
  have δ := factorError_beats_powers D z 0 cp dpos dsmall cb
  have δ0 : Tendsto (fun n=>factorError (D n) (z n) n) atTop (𝓝 0) := by
    simpa only [pow_zero,one_mul] using δ
  have E := actual_window_losses_vanish D z B (4+4*R) cp dpos dsmall cb logcap
  have major : Tendsto (fun n : ℕ => C^4*((n:ℝ)^(4+4*R)*windowMultiplicity (D n)*
      (factorError (D n) (z n) n)^4)) atTop (𝓝 0) := by
    simpa only [mul_zero] using E.const_mul (C^4)
  refine squeeze_zero' (Eventually.of_forall fun _=>by positivity) ?_ major
  filter_upwards [δ0.eventually_lt_const (by norm_num : (0:ℝ)<1),
    eventually_gt_atTop (0:ℕ)] with n hδ hn
  let f := factorError (D n) (z n) n
  have f0 : 0≤f := factorError_nonneg _ _ _
  have n1 : (1:ℝ)≤n := by exact_mod_cast hn
  have nR : (1:ℝ)≤(n:ℝ)^R := one_le_pow₀ n1
  have cap := general_budget_nonexception_le (B:=R) hn (show 0<z n from Nat.succ_pos _) hδ.le
  have pown : (n+1:ℝ)^R≤(2:ℝ)^R*(n:ℝ)^R := by
    rw [←mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have majorF : f/(n:ℝ)+generalRoughBudget R n (z n) f≤C*(n:ℝ)^R*f := by
    have E1 := div_le_self f0 n1
    have E2 := mul_le_mul_of_nonneg_left pown (show 0≤((R+1:ℕ):ℝ) by positivity)
    have L : 1+((R+1:ℕ):ℝ)*(n+1:ℝ)^R+2*(R+2:ℝ)≤C*(n:ℝ)^R := by
      unfold C
      nlinarith only [E2,nR,mul_le_mul_of_nonneg_left nR (show 0≤2*(R+2:ℝ) by positivity)]
    have F := mul_le_mul_of_nonneg_right L f0
    nlinarith only [E1,cap,F]
  have capW : strictWindowError u (D n) n≤(2:ℝ)^(D n)*(C*(n:ℝ)^R*f) :=
    mul_le_mul_of_nonneg_left majorF (by positivity)
  have bound := pow_le_pow_left₀ (strictWindowError_nonneg u (D n) n) capW 4
  calc
    _ ≤ (n:ℝ)^4*(((D n:ℝ)+1)^2*((2:ℝ)^(D n))^2) *
        ((2:ℝ)^(D n)*(C*(n:ℝ)^R*f))^4 :=
      mul_le_mul_of_nonneg_left bound (by positivity)
    _ = _ := by
      unfold windowMultiplicity
      rw [pow_add,pow_mul]
      ring

end
end SuperPolyChar2.Part53GeneralRoughWindow
#print axioms SuperPolyChar2.Part53GeneralRoughWindow.general_window_residual_vanish
