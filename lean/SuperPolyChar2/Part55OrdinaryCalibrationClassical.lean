import SuperPolyChar2.Part55OrdinaryCalibrationBound
import SuperPolyChar2.Part55OrdinaryRIClassicalTail

/-! # All-domain upper/lower envelopes supplied by calibrated parity -/
namespace SuperPolyChar2.Part55OrdinaryCalibrationClassical
open Filter Polynomial Part53DickmanBuchstab Part55SwitchProfile
open Part55OrdinaryCalibrationTables Part55OrdinaryCalibrationBound
open scoped Topology
noncomputable section
set_option maxHeartbeats 1000000
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

open Part55OrdinaryRIClassicalTail in
/-- Only the unshifted discrete envelope remains as input; no Laplace
normalization of the Buchstab profile is needed. -/
theorem classical_full_envelopes {C : ℝ}
    (H : ∀ᶠ z : ℕ in atTop, ∀ D : ℕ, 2*z≤D →
      Part55OrdinaryRINormalized.lower natDegree residueRecip D 0 (places K z)≤
        C*Real.exp (-(D:ℝ)/(z:ℝ)) ∧
      Part55OrdinaryRINormalized.upper natDegree residueRecip D 0 (places K z)≤
        C*Real.exp (-(D:ℝ)/(z:ℝ))) :
    ∃ A : ℝ, 0≤A ∧ (∀ s ≥ 1, |U s|≤A*Real.exp (-s)) ∧
      (∀ s ≥ 2, |V s|≤A*Real.exp (-s)) := by
  let M : ℝ := 2*Real.exp Real.eulerMascheroniConstant+1
  let A := max C (M*Real.exp 2)
  have Mp : 0≤M := by dsimp [M]; positivity
  have M1 : 1≤M := by dsimp [M]; linarith [Real.exp_pos Real.eulerMascheroniConstant]
  have base (s : ℝ) (s2 : s≤2) : M≤A*Real.exp (-s) := by
    calc
      M = M*Real.exp 0 := by rw [Real.exp_zero,mul_one]
      _ ≤ M*Real.exp (2-s) := mul_le_mul_of_nonneg_left (Real.exp_monotone (by linarith)) Mp
      _ = (M*Real.exp 2)*Real.exp (-s) := by rw [sub_eq_add_neg,Real.exp_add,mul_assoc]
      _ ≤ A*Real.exp (-s) := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  have cA (s : ℝ) : C*Real.exp (-s) ≤ A*Real.exp (-s) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  refine ⟨A,(mul_nonneg Mp (Real.exp_pos _).le).trans (le_max_right _ _),?_,?_⟩
  · intro s hs
    by_cases s2 : 2<s
    · have E := classical_parity_envelope (K:=K) H (u:=s) (c:=(-1:ℝ)) s2 (by norm_num)
      have eq : U s = Real.exp Real.eulerMascheroniConstant*
          (buchstab s-(-1:ℝ)*dickman (s-1)/s)-1 := by
        unfold U Part55OrdinaryClassicalProfiles.upper buchstab dickman
        rw [sub_add_cancel]
        ring
      rw [eq]
      exact E.trans (cA s)
    · have t : s≤2 := le_of_not_gt s2
      have x0 : 0≤Real.exp Real.eulerMascheroniConstant*(2/s) := by positivity
      have x2 : Real.exp Real.eulerMascheroniConstant*(2/s) ≤
          2*Real.exp Real.eulerMascheroniConstant := by
        have B : 2/s ≤ (2:ℝ) := (div_le_iff₀ (by linarith)).mpr (by linarith)
        simpa only [mul_comm] using mul_le_mul_of_nonneg_left B (Real.exp_pos _).le
      apply le_trans _ (base s t)
      unfold U
      rw [Part55OrdinaryClassicalProfiles.upper_initial hs (by linarith)]
      exact abs_le.mpr ⟨by dsimp [M]; linarith,by dsimp [M]; linarith⟩
  · intro s hs
    by_cases s2 : 2<s
    · have E := classical_parity_envelope (K:=K) H (u:=s) (c:=(1:ℝ)) s2 (by norm_num)
      have eq : -V s = Real.exp Real.eulerMascheroniConstant*
          (buchstab s-(1:ℝ)*dickman (s-1)/s)-1 := by
        unfold V Part55OrdinaryClassicalProfiles.lower buchstab dickman
        rw [sub_add_cancel]
        ring
      rw [←abs_neg,eq]
      exact E.trans (cA s)
    · have e : s=2 := le_antisymm (le_of_not_gt s2) hs
      subst s
      have v : V (2:ℝ)=1 := by
        simp [V,Part55OrdinaryClassicalProfiles.lower_zero (by norm_num : (1:ℝ)≤2) le_rfl]
      rw [v,abs_one]
      exact M1.trans (base 2 le_rfl)

end
end SuperPolyChar2.Part55OrdinaryCalibrationClassical
#print axioms SuperPolyChar2.Part55OrdinaryCalibrationClassical.classical_full_envelopes

