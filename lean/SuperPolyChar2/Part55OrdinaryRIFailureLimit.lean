import SuperPolyChar2.Part55OrdinaryRIFailureActual

/-! # The exact failure source has the classical forcing limit -/
namespace SuperPolyChar2.Part55OrdinaryRIFailureLimit
open Polynomial Filter
open Part55OrdinaryRIFailureActual Part55OrdinaryRIActualSplit Part55OrdinaryRIWindows
open Part55OrdinaryRIEulerUniform Part55SwitchSieveAssembly
open Part55OrdinaryRosserMass Part55OrdinaryRINormalized
open scoped Classical Topology
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

private theorem cut_limits (w : ℕ) (R Z : ℕ → ℕ) {s : ℝ} (hs : 1 ≤ s)
    (zz : Tendsto Z atTop atTop) (hR : Tendsto (fun n=>(R n:ℝ)/Z n) atTop (𝓝 s)) :
    let d := fun n=>min (cut w (R n)) (Z n)
    Tendsto d atTop atTop ∧
      Tendsto (fun n => (d n:ℝ)/Z n) atTop (𝓝 (min (s/3) 1)) := by
  let d := fun n=>min (cut w (R n)) (Z n)
  change Tendsto d atTop atTop ∧
    Tendsto (fun n => (d n:ℝ)/Z n) atTop (𝓝 (min (s/3) 1))
  have hZ : Tendsto (fun n=>(Z n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp zz
  have hcut : Tendsto (fun n => (cut w (R n):ℝ)/Z n) atTop (𝓝 (s/3)) := by
    have small := (tendsto_inv_atTop_zero.comp hZ).const_mul ((w:ℝ)+1)
    have lo := hR.div_const 3
    have hi := lo.add small
    simp only [mul_zero,add_zero] at hi
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
    · filter_upwards [zz.eventually (eventually_gt_atTop (0:ℕ))] with n zn
      have zp : (0:ℝ)<Z n := by exact_mod_cast zn
      have aa : (R n:ℝ)  ≤ 3*(cut w (R n):ℝ) := by
        exact_mod_cast (show R n ≤ 3*cut w (R n) by unfold cut; omega)
      have b : ((R n:ℝ)/3) ≤ cut w (R n) :=
        (div_le_iff₀ (by norm_num : (0:ℝ)<3)).mpr (by linarith only [aa])
      calc
        _ = ((R n:ℝ)/3)/Z n := by ring
        _ ≤ _ := div_le_div_of_nonneg_right b zp.le
    · filter_upwards [zz.eventually (eventually_gt_atTop (0:ℕ))] with n zn
      have zp : (0:ℝ)<Z n := by exact_mod_cast zn
      have aa : 3*(cut w (R n):ℝ)  ≤ (R n:ℝ)+3*(w:ℝ)+3 := by
        exact_mod_cast (show 3*cut w (R n) ≤ R n+3*w+3 by unfold cut; omega)
      change (cut w (R n):ℝ)/Z n  ≤ ((R n:ℝ)/Z n)/3+((w:ℝ)+1)*(Z n:ℝ)⁻¹
      field_simp [zp.ne']
      nlinarith
  have T : Tendsto (fun n => (d n:ℝ)/Z n) atTop (𝓝 (min (s/3) 1)) := by
    apply (hcut.min tendsto_const_nhds).congr'
    filter_upwards [zz.eventually (eventually_gt_atTop (0:ℕ))] with n zn
    have zp : (0:ℝ)<Z n := by exact_mod_cast zn
    dsimp [d]
    rw [Nat.cast_min]
    by_cases b : (cut w (R n):ℝ) ≤ Z n
    · rw [min_eq_left b,min_eq_left ((div_le_one zp).mpr b)]
    · have bz : (Z n:ℝ) ≤ cut w (R n) := le_of_not_ge b
      rw [min_eq_right bz,min_eq_right ((le_div_iff₀ zp).mpr (by simpa using bz)),div_self zp.ne']
  refine ⟨tendsto_atTop.mpr (fun m=>?_ ),T⟩
  have mp : 0 < min (s/3) 1 := lt_min (by linarith) (by norm_num)
  have H : ∀ᶠ n in atTop, (m:ℝ) ≤ (min (s/3) 1/2)*(Z n:ℝ) :=
    (hZ.const_mul_atTop (by linarith : 0 < min (s/3) 1/2)).eventually_ge_atTop _
  filter_upwards [H,T.eventually_const_le (by linarith : min (s/3) 1/2 < min (s/3) 1),
    zz.eventually (eventually_gt_atTop (0:ℕ))] with n mn rn zn
  have zp : (0:ℝ)<Z n := by exact_mod_cast zn
  exact_mod_cast mn.trans ((le_div_iff₀ zp).mp rn)

theorem force_tendsto (h : K[X]) (hn : h≠0) (w : ℕ)
    (R Z : ℕ → ℕ) (P : ℕ → List K[X]) {s : ℝ} (hs : 1 ≤ s)
    (zz : Tendsto Z atTop atTop) (hR : Tendsto (fun n=>(R n:ℝ)/Z n) atTop (𝓝 s))
    (valid : ∀ᶠ n in atTop, (P n).Nodup ∧
      (P n).Pairwise (fun x y=>y.natDegree ≤ x.natDegree) ∧ IsEulerWindow h (Z n) (P n)) :
    Tendsto (fun n=>force w (R n) (P n)) atTop (𝓝 (max 0 (3/s-1))) := by
  let d := fun n=>min (cut w (R n)) (Z n)
  let Q := fun n=>lowSuffix (cut w (R n)) (P n)
  have ⟨dg,dt⟩ := cut_limits w R Z hs zz hR
  change Tendsto d atTop atTop at dg
  change Tendsto (fun n=>(d n:ℝ)/Z n) atTop (𝓝 (min (s/3) 1)) at dt
  have pinfo : ∀ᶠ n in atTop, (P n).Nodup ∧ IsEulerWindow h (Z n) (P n) ∧
      (Q n).Nodup ∧ IsEulerWindow h (d n) (Q n) := by
    filter_upwards [valid] with n pv
    have sub : List.Sublist (Q n) (P n) := by dsimp [Q,lowSuffix]; exact List.dropWhile_sublist _
    exact ⟨pv.1,pv.2.2,pv.1.sublist sub,low_window pv.2.1 pv.2.2⟩
  let num := fun n=>(d n:ℝ)*euler localDensity (Q n)
  let den := fun n=>(Z n:ℝ)*euler localDensity (P n)
  have rt : Tendsto (fun n=>num n/den n) atTop (𝓝 1) := by
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    have e : 0<ε/2 := by linarith
    obtain ⟨N,H⟩ := suffix_scaled_uniform h hn (ε/2) e
    filter_upwards [pinfo,dg.eventually (eventually_ge_atTop N),
      zz.eventually (eventually_gt_atTop (0:ℕ))] with n nx nd np
    have zpos : (0:ℝ)<Z n := by exact_mod_cast np
    have de : 0<den n := mul_pos zpos
      (euler_pos_of_lt_one _ (window_density_lt_one nx.2.1))
    obtain ⟨a,b⟩ := H (d n) (Z n) nd (min_le_right ..) nx.1 nx.2.2.1 nx.2.1 nx.2.2.2
    have a' : num n/den n ≤ 1+ε/2 := (div_le_iff₀ de).mpr a
    have b' : 1 ≤ (1+ε/2)*(num n/den n) := by
      have H' : 1 ≤ ((1+ε/2)*num n)/den n :=
        (le_div_iff₀ de).mpr (by rw [one_mul]; exact b)
      simpa only [mul_div_assoc] using H'
    rw [Real.dist_eq]
    apply abs_lt.mpr
    constructor
    · by_contra! J
      have J₁ : num n/den n ≤ 1 := by linarith
      have J₂ := mul_le_mul_of_nonneg_left J₁ e.le
      nlinarith only [J,J₂,b',ep]
    · linarith only [a',ep]
  have tp : 0 < min (s/3) 1 := lt_min (by linarith) (by norm_num)
  have U := (rt.div dt tp.ne').sub_const 1
  have A : 1/min (s/3) 1-1 = max 0 (3/s-1) := by
    have sp : 0<s := by linarith
    by_cases ss : s ≤ 3
    · have k : 0 ≤ 3/s-1 := sub_nonneg.mpr ((le_div_iff₀ sp).mpr (by simpa using ss))
      rw [min_eq_left ((div_le_iff₀ (by norm_num : (0:ℝ)<3)).mpr (by simpa using ss)),
        max_eq_right k]
      field_simp [sp.ne']
    · have b : 3 ≤ s := le_of_not_ge ss
      have k : 3/s-1 ≤ 0 := sub_nonpos.mpr ((div_le_one sp).mpr b)
      rw [min_eq_right ((le_div_iff₀ (by norm_num : (0:ℝ)<3)).mpr (by simpa using b)),
        max_eq_left k]
      norm_num
  rw [A] at U
  apply U.congr'
  filter_upwards [valid, dg.eventually (eventually_gt_atTop (0:ℕ)),
    zz.eventually (eventually_gt_atTop (0:ℕ))] with n V dp zp
  rw [exact_force w (R n) (P n) V.1 V.2.1 (window_density_lt_one V.2.2)]
  have ED := (euler_pos_of_lt_one _ (window_density_lt_one V.2.2)).ne'
  have dn : (d n:ℝ)≠0 := by exact_mod_cast dp.ne'
  have zn : (Z n:ℝ)≠0 := by exact_mod_cast zp.ne'
  change (num n/den n)/((d n:ℝ)/Z n)-1 =
    euler localDensity (Q n)/euler localDensity (P n)-1
  dsimp [num,den]
  field_simp [ED,dn,zn]

end
end SuperPolyChar2.Part55OrdinaryRIFailureLimit

#print axioms SuperPolyChar2.Part55OrdinaryRIFailureLimit.force_tendsto
