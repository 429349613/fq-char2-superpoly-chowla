import SuperPolyChar2.Part55OrdinaryRICompleteCohort
import SuperPolyChar2.Part55OrdinaryRIRescaledMesh

/-! # Actual complete-cohort kernel converges to the continuous mesh -/
namespace SuperPolyChar2.Part55OrdinaryRICohortMesh

open Finset Filter Polynomial MeasureTheory Set
open Part55OrdinaryMesh Part55OrdinaryRIRescaledMesh Part55OrdinaryRIWindows
open Part55OrdinaryRICompleteCohort Part55OrdinaryRITransitions
open scoped Classical Topology

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000

theorem cohort_relative (h : K[X]) (hn : h≠0) (η : ℝ) (hp : 0<η) :
    ∃ N : ℕ, ∀ d z : ℕ, N≤ d → d< z → ∀ P : List K[X], P.Nodup →
      P.Pairwise (fun x y=>y.natDegree≤ x.natDegree) → IsEulerWindow h z P →
      |degreeCoefficient P d (fun _=>True)-(z:ℝ)/(d:ℝ)^2| ≤ η*((z:ℝ)/(d:ℝ)^2) := by
  let δ : ℝ := min (1/4) (η/10)
  have dp : 0<δ := lt_min (by norm_num) (by positivity)
  have d1 : δ≤1/4 := min_le_left _ _
  have de : δ≤η/10 := min_le_right _ _
  obtain ⟨N,H⟩ := complete_cohort_ratio h hn δ dp
  refine ⟨max N (⌈1/δ⌉₊),?_⟩
  intro d z nD dz P nd sort win
  obtain ⟨lower,upper⟩ := H d z ((le_max_left _ _).trans nD) dz P nd sort win
  have zp : (0:ℝ)< z := by exact_mod_cast (show 0< z by omega)
  have Z : (1:ℝ)/δ≤ z := (Nat.le_ceil _).trans
    (by exact_mod_cast (((le_max_right N (⌈1/δ⌉₊:ℕ)).trans nD).trans dz.le))
  have zδ : (z:ℝ)+1≤(1+δ)*(z:ℝ) := by
    have E := (div_le_iff₀ dp).mp Z
    nlinarith only [E]
  have A : (1+δ)^3≤1+η := by
    have U := mul_le_mul_of_nonneg_left d1 dp.le
    have V := mul_le_mul_of_nonneg_left d1 (sq_nonneg δ)
    nlinarith only [U,V,de,dp]
  have A' : 1-η≤((1+δ)^2)⁻¹ := by
    have P : 0<(1+δ)^2 := by positivity
    rw [←one_div]
    apply (le_div_iff₀ P).mpr
    have H1 := mul_nonneg hp.le (sq_nonneg δ)
    have H2 := mul_nonneg hp.le dp.le
    have H3 := mul_le_mul_of_nonneg_left d1 dp.le
    nlinarith only [H1,H2,H3,de,dp]
  let scale := (z:ℝ)/(d:ℝ)^2
  have pos : 0≤ scale := by dsimp [scale]; positivity
  have U : degreeCoefficient P d (fun _=>True) ≤ (1+η)*scale := by
    calc _ ≤ _ := upper
         _ ≤ ((1+δ)^2*((1+δ)*(z:ℝ)))/(d:ℝ)^2 :=
           div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left zδ (sq_nonneg _)) (by positivity)
         _ = (1+δ)^3*scale := by dsimp [scale]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_right A pos
  have L : (1-η)*scale ≤ degreeCoefficient P d (fun _=>True) := by
    calc _ ≤ ((1+δ)^2)⁻¹*scale := mul_le_mul_of_nonneg_right A' pos
         _ = _ := by dsimp [scale]; ring
         _ ≤ _ := lower
  exact abs_le.mpr ⟨by linarith only [L],by linarith only [U]⟩

/-- The genuine contracted-tail transition of a degree window separated
from t=0 converges to the (parameter-dependent) continuous kernel. The
same-degree cohort d=z is omitted in this statement, and costs O(1/z)
by actual_degree_envelope. -/
theorem cohort_mesh_tendsto (h : K[X]) (hn : h≠0) (F : ℝ×ℝ→ℝ)
    (s : ℕ→ℝ) (Z l u : ℕ→ℕ) (P : ℕ→List K[X])
    {S T A B σ a b M : ℝ} (Ap : 0< A) (AB : A≤ B) (B1 : B≤1)
    (cf : ContinuousOn F (Set.Icc S T ×ˢ Set.Icc A B))
    (bF : ∀ x ∈ Set.Icc S T ×ˢ Set.Icc A B, |F x|≤ M) (M0 : 0≤ M)
    (sm : σ∈Set.Icc S T) (ha : a∈Set.Icc A B) (hb : b∈Set.Icc A B)
    (st : Tendsto s atTop (𝓝 σ)) (sf : ∀ᶠ n in atTop,s n∈Set.Icc S T)
    (zt : Tendsto Z atTop atTop)
    (lt : Tendsto (fun n=>mesh (Z n) (l n)) atTop (𝓝 a))
    (ut : Tendsto (fun n=>mesh (Z n) (u n)) atTop (𝓝 b))
    (fit : ∀ᶠ n in atTop, l n≤ u n ∧ A≤ mesh (Z n) (l n) ∧ mesh (Z n) (u n)≤ B)
    (data : ∀ᶠ n in atTop, (P n).Nodup ∧
      (P n).Pairwise (fun x y=>y.natDegree≤ x.natDegree) ∧ IsEulerWindow h (Z n) (P n)) :
    Tendsto (fun n=>∑ d∈Finset.Ico (l n) (u n),
         degreeCoefficient (P n) d (fun _=>True)*F (s n,mesh (Z n) d))
      atTop (𝓝 (∫ t in a..b, F (σ,t)/t^2)) := by
  let G (x : ℝ×ℝ) := F x/x.2^2
  have cg : ContinuousOn G (Set.Icc S T ×ˢ Set.Icc A B) :=
    cf.div (continuous_snd.continuousOn.pow 2)
      (fun x hx=>pow_ne_zero 2 (Ap.trans_le hx.2.1).ne')
  have meshLim := rescaled_parameter_mesh_tendsto G s Z l u zt AB cg sm ha hb st sf lt ut fit
  let err (n : ℕ) := ∑ d∈Finset.Ico (l n) (u n),
    (degreeCoefficient (P n) d (fun _=>True)-(Z n:ℝ)/(d:ℝ)^2)*F (s n,mesh (Z n) d)
  have err0 : Tendsto err atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    let η : ℝ := ε*A^2/(1+M)
    have hp : 0<η := by dsimp [η]; positivity
    obtain ⟨W,C⟩ := cohort_relative h hn η hp
    filter_upwards [fit,data,sf,zt.eventually_ge_atTop (max 1 (⌈(W:ℝ)/A⌉₊))] with n ft dat sn zn
    have Zp : (0:ℝ)< Z n := by exact_mod_cast (show 0< Z n by omega)
    have mono : Monotone (mesh (Z n)) := fun i j h=>div_le_div_of_nonneg_right (by exact_mod_cast h) Zp.le
    have next (d : ℕ) (hd : d∈Finset.Ico (l n) (u n)) :
        W≤ d ∧ d< Z n ∧ mesh (Z n) d∈Set.Icc A B := by
      have D := mem_Ico.mp hd
      have td : mesh (Z n) d∈Set.Icc A B :=
        ⟨ft.2.1.trans (mono D.1),(mono D.2.le).trans ft.2.2⟩
      have dw : W≤ d := by
        have WZ : (W:ℝ)/A ≤ (Z n:ℝ) := (Nat.le_ceil ((W:ℝ)/A)).trans (by exact_mod_cast (le_max_right 1 _).trans zn)
        have L := (div_le_iff₀ Ap).mp WZ
        have U := (le_div_iff₀ Zp).mp td.1
        have E : (W:ℝ)≤(d:ℝ) := L.trans (by simpa only [mul_comm] using U)
        exact_mod_cast E
      have uZ : u n≤ Z n := by
        have Q : (u n:ℝ)/(Z n:ℝ)≤1 := ft.2.2.trans B1
        have Q := (div_le_iff₀ Zp).mp Q
        exact_mod_cast (show (u n:ℝ)≤(Z n:ℝ) by simpa using Q)
      exact ⟨dw,D.2.trans_le uZ,td⟩
    have U : u n≤ Z n := by
      have Q : (u n:ℝ)/(Z n:ℝ)≤1 := ft.2.2.trans B1
      exact_mod_cast (show (u n:ℝ)≤(Z n:ℝ) by simpa using (div_le_iff₀ Zp).mp Q)
    have ample : (∑ _d ∈ Finset.Ico (l n) (u n), η*M/(A^2*(Z n:ℝ))) ≤ η*M/A^2 := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Ico]
      have u' : (((u n-l n:ℕ):ℝ))≤(Z n:ℝ) := by exact_mod_cast (Nat.sub_le (u n) (l n)).trans U
      calc _ ≤ (Z n:ℝ)*(η*M/(A^2*(Z n:ℝ))) := mul_le_mul_of_nonneg_right u' (by positivity)
           _ = _ := by field_simp [Ap.ne',Zp.ne']
    rw [Real.dist_eq,sub_zero]
    unfold err
    calc _ ≤ ∑ d∈Finset.Ico (l n) (u n), |(degreeCoefficient (P n) d (fun _=>True)-(Z n:ℝ)/(d:ℝ)^2)*F (s n,mesh (Z n) d)| :=
           abs_sum_le_sum_abs _ _
         _ ≤ ∑ _d∈Finset.Ico (l n) (u n), η*M/(A^2*(Z n:ℝ)) := by
           apply sum_le_sum
           intro d hd
           have H := next d hd
           have xd : 0<(d:ℝ) := (mul_pos Ap Zp).trans_le ((le_div_iff₀ Zp).mp H.2.2.1)
           have C := C d (Z n) H.1 H.2.1 (P n) dat.1 dat.2.1 dat.2.2
           have E := bF (s n,mesh (Z n) d) ⟨sn,H.2.2⟩
           have scale : (Z n:ℝ)/(d:ℝ)^2 ≤ 1/(A^2*(Z n:ℝ)) := by
             have D := pow_le_pow_left₀ (mul_pos Ap Zp).le ((le_div_iff₀ Zp).mp H.2.2.1) 2
             apply (div_le_div_iff₀ (pow_pos xd _) (by positivity)).mpr
             nlinarith only [D]
           rw [abs_mul]
           exact (mul_le_mul C E (abs_nonneg _) (by positivity)).trans
             (by rw [show η*M/(A^2*(Z n:ℝ))=η*(1/(A^2*(Z n:ℝ)))*M by ring];
                 exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left scale hp.le) M0)
         _ ≤ _ := ample
         _ < ε := by dsimp [η]; apply (div_lt_iff₀ (by positivity : 0< A^2)).mpr
                     rw [div_mul_eq_mul_div]; apply (div_lt_iff₀ (by positivity : 0<1+M)).mpr
                     nlinarith [mul_pos ep (sq_pos_of_pos Ap)]
  have H := err0.add meshLim
  simp only [zero_add] at H
  apply H.congr'
  filter_upwards [fit,zt.eventually_ge_atTop 1] with n ft zn
  unfold err meshSum G
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  have Zp : (0:ℝ)< Z n := by exact_mod_cast (show 0< Z n by omega)
  have td : A≤ mesh (Z n) d := ft.2.1.trans
    (div_le_div_of_nonneg_right (by exact_mod_cast (mem_Ico.mp hd).1) Zp.le)
  have dp : 0<(d:ℝ) := (mul_pos Ap Zp).trans_le ((le_div_iff₀ Zp).mp td)
  unfold mesh
  field_simp [dp.ne',Zp.ne']
  ring

end SuperPolyChar2.Part55OrdinaryRICohortMesh

#print axioms SuperPolyChar2.Part55OrdinaryRICohortMesh.cohort_relative
#print axioms SuperPolyChar2.Part55OrdinaryRICohortMesh.cohort_mesh_tendsto
