import SuperPolyChar2.Part55OrdinaryMarkedIntegral
import SuperPolyChar2.Part55ActualSwitched

/-! # Actual marked prime quadrature converges to the certified real integral -/
namespace SuperPolyChar2.Part55OrdinaryMarkedLimit
open Set Finset Filter Polynomial
open Part55ChenThreshold Part55OrdinaryMesh Part55OrdinaryMarkedIntegral
open Part55OrdinaryDegreeMeasure Part55OrdinaryProfile Part55OrdinaryActualTables
open Part55ActualSwitched Char2Chowla.Part27a1
open scoped Classical Topology
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- The exact finite prime weights can be replaced by harmonic weights
throughout the actual moving marked window for a continuous kernel. -/
theorem measure_replacement (w : ℝ → ℝ) (wc : ContinuousOn w (Icc (9/100:ℝ) (2/5))) :
    Tendsto (fun n : ℕ =>
      (∑ d∈Finset.Ico (zDegree n) (yDegree n),w (mesh n d)*densityMass K d) -
      (∑ d∈Finset.Ico (zDegree n) (yDegree n),w (mesh n d)/(d:ℝ))) atTop (𝓝 0) := by
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (9/100:ℝ) (2/5)).Nonempty from ⟨9/100,by norm_num⟩) wc.norm
  let L := ‖w t‖
  let M := 100*L/9
  have Ml : 0≤M := by dsimp [M,L]; positivity
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  let e : ℝ := ε/(1+M)
  have ee : 0<e := div_pos ep (by linarith)
  obtain ⟨N,HN⟩ := replace_density (K:=K) e ee
  filter_upwards [actual_fit,tendsto_atTop.mp ordinary_tends N,eventually_gt_atTop (0:ℕ)]
    with n hn Hcut np
  let S := Finset.Ico (zDegree n) (yDegree n)
  have NR : (0:ℝ)<n := by exact_mod_cast np
  have hS (d : ℕ) (hd : d∈S) : N≤d :=
    Hcut.trans (Finset.mem_Ico.mp hd).1
  have B := HN S hS (fun d => w (mesh n d))
  have width : (S.card:ℝ)≤n := by
    dsimp [S]
    rw [Nat.card_Ico]
    exact_mod_cast (show yDegree n-zDegree n≤n by unfold yDegree; omega)
  have U : (∑ d∈S, |w (mesh n d)|/(d:ℝ)) ≤ M := by
    calc
      _ ≤ ∑ _d∈S,L/((9/100:ℝ)*(n:ℝ)) := by
        apply sum_le_sum
        intro d hd
        obtain ⟨dl,du⟩ := Finset.mem_Ico.mp hd
        have lo : (9/100:ℝ)≤ mesh n d :=
          hn.2.1.trans (div_le_div_of_nonneg_right (by exact_mod_cast dl) NR.le)
        have hi : mesh n d ≤ (2/5:ℝ) :=
          (div_le_div_of_nonneg_right (by exact_mod_cast du.le) NR.le).trans hn.2.2
        have H : |w (mesh n d)|≤L := by
          change |w (mesh n d)|≤‖w t‖
          rw [←Real.norm_eq_abs]
          exact hmax ⟨lo,hi⟩
        have lowD : (9/100:ℝ)*(n:ℝ)≤d := (le_div_iff₀ NR).mp lo
        have rp : 0<(9/100:ℝ)*(n:ℝ) := by positivity
        exact (div_le_div_of_nonneg_left (abs_nonneg _) rp lowD).trans
          (div_le_div_of_nonneg_right H rp.le)
      _ ≤ (n:ℝ)*(L/((9/100:ℝ)*(n:ℝ))) := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right width (by unfold L; positivity)
      _ = M := by unfold M; field_simp [NR.ne']
  rw [Real.dist_eq,sub_zero]
  refine (B.trans (mul_le_mul_of_nonneg_left U ee.le)).trans_lt ?_
  unfold e
  rw [div_mul_eq_mul_div]
  apply (div_lt_iff₀ (by linarith : 0<1+M)).mpr
  nlinarith only [ep]

/-- No quadrature hypothesis remains for the actual marked prime band. -/
theorem actual_bandQuadrature_tendsto (h : K[X]) :
    Tendsto (fun n=>bandQuadrature (actualTables h n) n) atTop (𝓝 (middleModel normalizedF)) := by
  have E := (measure_replacement (K:=K) markWeight markWeight_cont).add harmonic_marked_tendsto
  simp only [sub_add_cancel,zero_add] at E
  exact E.congr (fun n => (actual_marked_degree_sum h n).symm)

end
end SuperPolyChar2.Part55OrdinaryMarkedLimit
#print axioms SuperPolyChar2.Part55OrdinaryMarkedLimit.measure_replacement
#print axioms SuperPolyChar2.Part55OrdinaryMarkedLimit.actual_bandQuadrature_tendsto
