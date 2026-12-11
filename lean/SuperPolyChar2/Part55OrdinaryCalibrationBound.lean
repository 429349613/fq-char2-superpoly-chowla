import SuperPolyChar2.Part55OrdinaryCalibrationConnection

/-! # Closing unshifted parity calibration under the finite RI envelope -/
namespace SuperPolyChar2.Part55OrdinaryCalibrationBound
open Filter Polynomial
open Char2Chowla.Part27a1
open Part53GeneralPooledLimit Part53DickmanBuchstab
open Part55OrdinaryCalibrationLimit Part55OrdinaryCalibrationRate
open Part55OrdinaryCalibrationConnection Part55OrdinaryCalibrationTables
open Part55OrdinaryRosserTable Part55OrdinaryRosserMass Part55OrdinaryRINormalized
open Part55SwitchProfile Part55UniversalMertens
open scoped Topology Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

def normalizedMass (K : Type*) [Field K] [Fintype K] [CharP K 2] (z D : ℕ) (b : Bool) : ℝ :=
  localMass natDegree residueRecip D 0 b (places K z)/universalMertensProduct K z

private theorem normalize_lower (z D : ℕ) :
    normalizedMass K z D false = 1-lower natDegree residueRecip D 0 (places K z) := by
  unfold normalizedMass lower defect
  rw [euler_identity]
  field_simp [(universal_positive (K:=K) z).ne']
  ring

private theorem normalize_upper (z D : ℕ) :
    normalizedMass K z D true = 1+upper natDegree residueRecip D 0 (places K z) := by
  unfold normalizedMass upper defect
  rw [euler_identity]
  field_simp [(universal_positive (K:=K) z).ne']
  ring

private theorem level_fit {δ u s : ℝ} (δ1 : δ≤1) (up : 0<u) (h : 2<s)
    (hs : s≤(1-δ)*u) :
    ∀ᶠ n in atTop, 2*strictCut u n≤level δ n ∧ strictCut u n<level δ n := by
  have t : 2<(1-δ)*u := h.trans_le hs
  filter_upwards [(level_div_strictCut δ1 up).eventually_const_lt t] with n hn
  have z0 : (0:ℝ)<strictCut u n := by
    exact_mod_cast (show 0<strictCut u n by unfold strictCut; omega)
  have a := (lt_div_iff₀ z0).mp hn
  have b : 2*strictCut u n<level δ n := by exact_mod_cast a
  omega

theorem normalization_error {δ u c : ℝ} (δ0 : 0<δ) (δ1 : δ≤1) (up : 0<u)
    (fit : ∀ᶠ n in atTop, strictCut u n < level δ n) (hc : |c|≤1) (b : Bool) :
    Tendsto (fun n =>
      |sieved (K:=K) n (strictCut u n) (level δ n) b c /
        ((qK K:ℝ)^n*universalMertensProduct K (strictCut u n)) -
        normalizedMass K (strictCut u n) (level δ n) b|) atTop (𝓝 0) := by
  let T (n : ℕ) := support (places K (strictCut u n)) (level δ n) b
  let w (n : ℕ) (m : K[X]) := (coefficient (places K (strictCut u n)) (level δ n) b m:ℂ)
  have hT : ∀ᶠ n in atTop, ∀ m∈T n, m.Monic ∧ m.natDegree≤level δ n ∧ ‖w n m‖≤1 := by
    filter_upwards [fit] with n hn m hm
    obtain ⟨pm,dm,cm⟩ := support_row hn b hm
    exact ⟨pm,dm.le,by simpa [w,Complex.norm_real,Real.norm_eq_abs] using cm⟩
  have hh : ‖(c:ℂ)‖≤1 := by simpa [Complex.norm_real,Real.norm_eq_abs] using hc
  have H := Part55OrdinaryCalibrationError.weighted_relative_tendsto δ0 δ1 up T w hh hT
  apply H.congr'
  filter_upwards [hT] with n hn
  let V := universalMertensProduct K (strictCut u n)
  let q := (qK K:ℝ)
  have q0 : 0<q := by dsimp [q,qK]; exact_mod_cast (Fintype.card_pos (α:=K))
  have V0 : 0<V := universal_positive _
  have sD m (hm : m∈T n) : m.natDegree≤n := (hn m hm).2.1.trans (level_le δ δ0.le n)
  have W := weighted_real (K:=K) n (strictCut u n) (level δ n) b c
  have M := model_real (K:=K) n (strictCut u n) (level δ n) b sD
  unfold Part55OrdinaryCalibrationError.remainder
  dsimp only [T,w]
  rw [W,M,←Complex.ofReal_pow,←Complex.ofReal_mul,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have eDiv (a : ℝ) : |a|/(q^n*V)=|a/(q^n*V)| := by
    rw [abs_div,abs_of_pos (mul_pos (pow_pos q0 _) V0)]
  rw [eDiv]
  congr 1
  unfold normalizedMass
  dsimp only [q,V] at q0 V0 ⊢
  field_simp [(pow_pos q0 n).ne', V0.ne']

/-- This uses the same fixed-field exponential constant across δ and u,
not a uniform-in-δ convergence of the finite parity remainders. -/
theorem classical_parity_envelope {C : ℝ}
    (H : ∀ᶠ z : ℕ in atTop, ∀ D : ℕ, 2*z≤D →
      lower natDegree residueRecip D 0 (places K z)≤C*Real.exp (-(D:ℝ)/(z:ℝ)) ∧
      upper natDegree residueRecip D 0 (places K z)≤C*Real.exp (-(D:ℝ)/(z:ℝ)))
    {u c : ℝ} (u2 : 2<u) (hc : |c|≤1) :
    |Real.exp Real.eulerMascheroniConstant*(buchstab u-c*dickman (u-1)/u)-1| ≤
      C*Real.exp (-u) := by
  let a := (u+2)/2
  have a2 : 2<a := by dsimp [a]; linarith
  have au : a<u := by dsimp [a]; linarith
  have up : 0<u := by linarith
  apply Part55OrdinaryCalibrationSqueeze.calibration au (parityMass_tendsto K (by linarith) c)
  intro δ δ0 δ1 hh
  let z n := strictCut u n
  let D := level δ
  let den n := (qK K:ℝ)^n*universalMertensProduct K (z n)
  let model (b : Bool) (n : ℕ) := normalizedMass K (z n) (D n) b
  let err (b : Bool) (n : ℕ) := |sieved (K:=K) n (z n) (D n) b c /den n-model b n|
  have fit := level_fit δ1.le up a2 hh
  have e (b : Bool) : Tendsto (err b) atTop (𝓝 0) :=
    normalization_error δ0 δ1.le up (fit.mono (fun _ h => h.2)) hc b
  refine ⟨model false,model true,err false,err true,
    (fun n => (D n:ℝ)/(z n:ℝ)),level_div_strictCut δ1.le up,e false,e true,?_⟩
  filter_upwards [fit,(strictCut_tendsto up).eventually H] with n fn hn
  have E := hn (D n) fn.1
  simp only [neg_div] at E
  constructor
  · change 1-C*Real.exp (-((D n:ℝ)/(z n:ℝ))) ≤ normalizedMass K (z n) (D n) false
    rw [normalize_lower]
    linarith only [E.1]
  constructor
  · change normalizedMass K (z n) (D n) true ≤ 1+C*Real.exp (-((D n:ℝ)/(z n:ℝ)))
    rw [normalize_upper]
    linarith only [E.2]
  have q0 : 0<(qK K:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K))
  have d0 : 0<den n := mul_pos (pow_pos q0 _) (universal_positive _)
  obtain ⟨A,B⟩ := sieved_brackets (K:=K) hc n (z n) (D n)
  have A' := div_le_div_of_nonneg_right A d0.le
  have B' := div_le_div_of_nonneg_right B d0.le
  change model false n-err false n≤ rawParity K n (z n) c/den n ∧
    rawParity K n (z n) c/den n≤ model true n+err true n
  constructor
  · have bound := neg_abs_le (sieved (K:=K) n (z n) (D n) false c/den n-model false n)
    dsimp only [err]
    linarith only [bound,A']
  · have bound := le_abs_self (sieved (K:=K) n (z n) (D n) true c/den n-model true n)
    dsimp only [err]
    linarith only [bound,B']

end
end SuperPolyChar2.Part55OrdinaryCalibrationBound
#print axioms SuperPolyChar2.Part55OrdinaryCalibrationBound.normalization_error
#print axioms SuperPolyChar2.Part55OrdinaryCalibrationBound.classical_parity_envelope





