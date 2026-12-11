import SuperPolyChar2.Part55OrdinaryRIRescaledMesh

/-! # Actual integer cutoffs entering the sequential driver -/
namespace SuperPolyChar2.Part55OrdinaryRICutoffs

open Filter
open Part55OrdinaryMesh
open scoped Topology

theorem reciprocal_tendsto {Z : ℕ→ℕ} (hz : Tendsto Z atTop atTop) :
    Tendsto (fun n => (Z n:ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hz)

theorem floor_lower_tendsto {Z : ℕ→ℕ} (hz : Tendsto Z atTop atTop)
    {a : ℝ} (a0 : 0≤ a) :
    Tendsto (fun n=>mesh (Z n) (⌊a*(Z n:ℝ)⌋₊+1)) atTop (𝓝 a) := by
  have hc : Tendsto (fun _ : ℕ=>a) atTop (𝓝 a) := tendsto_const_nhds
  have high := hc.add (reciprocal_tendsto (Z:=Z) hz)
  simp only [add_zero] at high
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds high
  · filter_upwards [hz.eventually_ge_atTop 1] with n hn
    have zp : (0:ℝ)< Z n := by exact_mod_cast (show 0< Z n by omega)
    apply (le_div_iff₀ zp).mpr
    exact (Nat.lt_floor_add_one _).le.trans_eq (Nat.cast_add ..).symm
  · filter_upwards [hz.eventually_ge_atTop 1] with n hn
    have zp : (0:ℝ)< Z n := by exact_mod_cast (show 0< Z n by omega)
    apply (div_le_iff₀ zp).mpr
    rw [Nat.cast_add,Nat.cast_one,add_mul,inv_mul_cancel₀ zp.ne']
    exact add_le_add_left (Nat.floor_le (by positivity : 0≤ a*(Z n:ℝ))) _

theorem upper_grid_tendsto {R Z : ℕ→ℕ} (hz : Tendsto Z atTop atTop)
    {s : ℝ} (sr : Tendsto (fun n => (R n:ℝ)/Z n) atTop (𝓝 s))
    (r0 : ∀ᶠ n in atTop, 1≤ R n) :
    Tendsto (fun n=>mesh (Z n) (min (Z n) ((R n-1)/3+1))) atTop (𝓝 (min 1 (s/3))) := by
  have base : Tendsto (fun n=>(R n:ℝ)/Z n/3) atTop (𝓝 (s/3)) := sr.div_const 3
  have high := base.add (reciprocal_tendsto (Z:=Z) hz)
  simp only [add_zero] at high
  have mid : Tendsto (fun n=>mesh (Z n) ((R n-1)/3+1)) atTop (𝓝 (s/3)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' base high
    · filter_upwards [hz.eventually_ge_atTop 1,r0] with n zn rn
      have zp : (0:ℝ)< Z n := by exact_mod_cast (show 0< Z n by omega)
      have E : (R n:ℝ)≤ 3*((((R n-1)/3+1:ℕ)):ℝ) := by exact_mod_cast (show R n≤3*((R n-1)/3+1) by omega)
      unfold mesh
      apply (le_div_iff₀ zp).mpr
      rw [show ((R n:ℝ)/Z n/3)*(Z n:ℝ)=(R n:ℝ)/3 by field_simp [zp.ne']]
      linarith only [E]
    · filter_upwards [hz.eventually_ge_atTop 1,r0] with n zn rn
      have zp : (0:ℝ)< Z n := by exact_mod_cast (show 0< Z n by omega)
      have E : 3*((((R n-1)/3+1:ℕ)):ℝ)≤(R n:ℝ)+3 := by
        exact_mod_cast (show 3*((R n-1)/3+1)≤ R n+3 by omega)
      unfold mesh
      apply (div_le_iff₀ zp).mpr
      rw [show (((R n:ℝ)/Z n/3)+(Z n:ℝ)⁻¹)*(Z n:ℝ)=(R n:ℝ)/3+1 by field_simp [zp.ne']]
      linarith only [E]
  have H := (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(1:ℝ)) _ _).min mid
  apply H.congr'
  filter_upwards [hz.eventually_ge_atTop 1] with n zn
  have zp : (0:ℝ)< Z n := by exact_mod_cast (show 0< Z n by omega)
  by_cases h : Z n≤(R n-1)/3+1
  · rw [min_eq_left h,min_eq_left]
    · exact (div_self zp.ne').symm
    · apply (le_div_iff₀ zp).mpr
      simpa using (show (Z n:ℝ)≤(((R n-1)/3+1:ℕ):ℝ) by exact_mod_cast h)
  · have k : (R n-1)/3+1≤ Z n := by omega
    have E : mesh (Z n) ((R n-1)/3+1) ≤ 1 := (div_le_one zp).mpr (by exact_mod_cast k)
    rw [min_eq_right k,min_eq_right E]

end SuperPolyChar2.Part55OrdinaryRICutoffs

#print axioms SuperPolyChar2.Part55OrdinaryRICutoffs.floor_lower_tendsto
#print axioms SuperPolyChar2.Part55OrdinaryRICutoffs.upper_grid_tendsto
