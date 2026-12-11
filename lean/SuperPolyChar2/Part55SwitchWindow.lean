import SuperPolyChar2.Part55UniversalMertens
import SuperPolyChar2.Part55SwitchWeightedBV

/-! # Switching cutoff comparison and ordered tuple windows -/
namespace SuperPolyChar2.Part55SwitchWindow
open Polynomial Finset Filter
open Part32a Part55UniversalMertens Part55SwitchProfile Part55SwitchSieveAssembly
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical Topology

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
set_option linter.unusedSectionVars false

theorem profile_cutoff_stable (h : K[X]) {z u L : ℕ} (hz : L<z) (hu : L<u) :
    profile z L h = profile u L h := by
  have eq : supports z L h = supports u L h := by
    ext S
    simp only [supports,mem_filter,mem_powerset]
    constructor
    · rintro ⟨sb,hL⟩
      refine ⟨fun p hp => ?_,hL⟩
      have H := single_le_sum (f:=fun p=>p.natDegree)
        (fun _ _ => Nat.zero_le _) hp
      rw [sievePlaces_filter] at *
      obtain ⟨ha,hb⟩ := mem_filter.mp (sb hp)
      exact mem_filter.mpr ⟨mem_allPlaces.mpr
        ⟨(mem_allPlaces.mp ha).1,(mem_allPlaces.mp ha).2.1,(H.trans hL).trans_lt hu⟩,hb⟩
    · rintro ⟨sb,hL⟩
      refine ⟨fun p hp => ?_,hL⟩
      have H := single_le_sum (f:=fun p=>p.natDegree)
        (fun _ _ => Nat.zero_le _) hp
      rw [sievePlaces_filter] at *
      obtain ⟨ha,hb⟩ := mem_filter.mp (sb hp)
      exact mem_filter.mpr ⟨mem_allPlaces.mpr
        ⟨(mem_allPlaces.mp ha).1,(mem_allPlaces.mp ha).2.1,(H.trans hL).trans_lt hz⟩,hb⟩
  rw [profile,profile,eq]

/-- The two local products at different linear cutoffs have the same
h-dependent constant; compare through one common exact J. -/
theorem local_product_ratio (h : K[X]) (hn : h≠0) (u z : ℕ→ℕ)
    (ut : Tendsto u atTop atTop) (zt : Tendsto z atTop atTop)
    (hz : ∀ᶠ n in atTop, u n ≤ z n)
    {r : ℝ} (rat : Tendsto (fun n : ℕ=>(u n:ℝ)/(z n:ℝ)) atTop (𝓝 r)) :
    Tendsto (fun n : ℕ=>localSieveProduct (z n) h / localSieveProduct (u n) h) atTop (𝓝 r) := by
  let L (n : ℕ) := u n-1
  have h1 : ∀ᶠ n in atTop,L n<u n := by
    filter_upwards [ut.eventually_ge_atTop 1] with n nn
    dsimp [L]
    omega
  have h2 : ∀ᶠ n in atTop,L n<z n := by
    filter_upwards [h1,hz] with n h₁ h₂
    exact h₁.trans_le h₂
  have Rz : Tendsto (fun n : ℕ=>((L n:ℝ)+1)/(z n:ℝ)) atTop (𝓝 r) := by
    apply rat.congr'
    filter_upwards [ut.eventually_ge_atTop 1] with n nn
    dsimp [L]
    rw [←Nat.cast_add_one,Nat.sub_add_cancel nn]
  have Ru : Tendsto (fun n : ℕ=>((L n:ℝ)+1)/(u n:ℝ)) atTop (𝓝 1) := by
    apply (tendsto_const_nhds (x:=(1:ℝ))).congr'
    filter_upwards [ut.eventually_ge_atTop 1] with n nn
    dsimp [L]
    rw [←Nat.cast_add_one,Nat.sub_add_cancel nn,div_self]
    exact_mod_cast (show u n≠0 by omega)
  have Bu := actual_switch_profile_limit h hn u L ut h1 Ru
  have Bz := actual_switch_profile_limit h hn z L zt h2 Rz
  have t := Bz.div Bu (mul_ne_zero one_ne_zero (Real.exp_pos _).ne')
  rw [one_mul,mul_div_cancel_right₀ _ (Real.exp_pos _).ne'] at t
  apply t.congr'
  filter_upwards [h1,h2] with n h₁ h₂
  change (profile (z n) (L n) h * localSieveProduct (z n) h) /
    (profile (u n) (L n) h * localSieveProduct (u n) h) = _
  rw [profile_cutoff_stable h h₂ h₁]
  have J := (support_profile_weights (u n) (L n) h).1
  exact mul_div_mul_left _ _ J.ne'

end SuperPolyChar2.Part55SwitchWindow
