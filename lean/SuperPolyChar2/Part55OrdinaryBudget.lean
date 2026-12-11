import SuperPolyChar2.Part55OrdinaryMarkedLimit

/-! # Merge uniform unmarked and marked Rosser mass bounds without a band-budget premise -/
namespace SuperPolyChar2.Part55OrdinaryBudget
open Polynomial Finset Filter
open Part55ChenThreshold Part55OrdinaryProfile Part55OrdinaryMesh
open Part55OrdinaryMarkedIntegral Part55OrdinaryMarkedLimit Part55OrdinaryDegreeMeasure
open Part55OrdinaryActualTables Part55ActualSwitched Char2Chowla.Part27a1 Char2Chowla.Part27b2A Part47e Part48e Part46l5
open scoped Classical Topology
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

theorem band_weight_degree_sum (h : K[X]) (n : ℕ) :
    bandWeight (actualTables h n) =
      ∑ d ∈ Finset.Ico (zDegree n) (yDegree n), (1/2:ℝ)*densityMass K d := by
  unfold bandWeight
  change (1/2:ℝ)*(∑ p ∈ band n, 1/(residueUnitCount p:ℝ)) = _
  have hh (p : K[X]) (hp : p∈band n) : p.natDegree∈Finset.Ico (zDegree n) (yDegree n) :=
    Finset.mem_Ico.mpr ((band_mem.mp hp).2.2)
  let f (p : K[X]) : ℝ := 1/(residueUnitCount p:ℝ)
  have F := sum_fiberwise_of_maps_to (s:=band (K:=K) n)
    (t:=Finset.Ico (zDegree n) (yDegree n)) (g:=Polynomial.natDegree) hh f
  change (1/2:ℝ)*(∑ p∈band n,f p) = _
  rw [←F,mul_sum]
  apply sum_congr rfl
  intro d hd
  have eq : (band (K:=K) n).filter (fun p=>p.natDegree=d) = monicIrredFinsetK K d := by
    ext p
    rw [Finset.mem_filter,band_mem,mem_monicIrredFinsetK_iff]
    constructor
    · rintro ⟨⟨hm,hi,_⟩,e⟩
      exact ⟨hm,hi,e⟩
    · rintro ⟨hm,hi,e⟩
      exact ⟨⟨hm,hi,by rw [e]; exact (Finset.mem_Ico.mp hd).1,
      by rw [e]; exact (Finset.mem_Ico.mp hd).2⟩,e⟩
  rw [eq,densityMass]
  simp only [f,Part55SwitchSieveAssembly.localDensity,one_div]

theorem eventually_band_weight_le (h : K[X]) :
    ∀ᶠ n in atTop, bandWeight (actualTables h n) ≤ 7 := by
  have T := measure_replacement (K:=K) (fun _ => (1/2:ℝ)) continuousOn_const
  have H := Metric.tendsto_nhds.mp T 1 (by norm_num)
  filter_upwards [H,actual_fit,eventually_gt_atTop (0:ℕ)] with n hd hn np
  have NR : (0:ℝ)<n := by exact_mod_cast np
  let S := Finset.Ico (zDegree n) (yDegree n)
  have width : (S.card:ℝ) ≤ n := by
    dsimp [S]
    rw [Nat.card_Ico]
    exact_mod_cast (show yDegree n-zDegree n≤n by unfold yDegree; omega)
  have U : (∑ d∈S, (1/2:ℝ)/(d:ℝ)) ≤ 50/9 := by
    calc
      _ ≤ ∑ _d∈S, (1/2:ℝ)/((9/100:ℝ)*(n:ℝ)) := by
        apply sum_le_sum
        intro d dd
        have dl := (Finset.mem_Ico.mp dd).1
        have lo : (9/100:ℝ) ≤ mesh n d :=
          hn.2.1.trans (div_le_div_of_nonneg_right (by exact_mod_cast dl) NR.le)
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) ((le_div_iff₀ NR).mp lo)
      _ ≤ (n:ℝ)*((1/2:ℝ)/((9/100:ℝ)*(n:ℝ))) := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right width (by positivity)
      _ = 50/9 := by field_simp [NR.ne']; ring
  rw [Real.dist_eq,sub_zero] at hd
  rw [band_weight_degree_sum]
  linarith only [U,(abs_lt.mp hd).2]


/-- Uniform actual mass bounds alone imply the ordinary prime-model budget:
the marked quadrature and finite amplification no longer occur as hypotheses. -/
theorem eventually_ordinary_main
    (h : K[X]) (V : ℕ → ℝ)
    (vnonneg : ∀ n, 0 ≤ V n)
    (mass : ∀ᶠ n in atTop, let T := actualTables h n
      V n*(normalizedf (level/z0)-tolerance/20) ≤ localMass T.lowerSupport T.lowerCoeff ∧
      (∀ p ∈ T.band, localMass (T.upperSupport p) (T.upperCoeff p) ≤
        V n*(normalizedF ((level-(p.natDegree:ℝ)/n)/z0)+tolerance/20))) :
    ∀ᶠ n in atTop, let T := actualTables h n
      (normalizedf (level/z0)-middleModel normalizedF-tolerance/2) *
        ((Iq K n:ℝ)*V n) ≤ ∑ m ∈ T.support, T.coeff m*primeModel n m := by
  have nt : 0 < tolerance/20 := by norm_num [tolerance]
  have Q := Metric.tendsto_nhds.mp (actual_bandQuadrature_tendsto h) _ nt
  filter_upwards [mass,Q,eventually_band_weight_le h,eventually_ge_atTop (100:ℕ)]
    with n mn q bw hn
  rw [Real.dist_eq] at q
  refine ordinary_main_of_actual_profile (actualTables h n) (actual_good h hn) (vnonneg n)
    (lowerErr:=tolerance/20) (rowErr:=tolerance/20) (integralErr:=tolerance/20)
    mn.1 mn.2 (by linarith only [(abs_lt.mp q).2]) ?_
  norm_num [tolerance] at *
  linarith only [bw]

end
end SuperPolyChar2.Part55OrdinaryBudget

#print axioms SuperPolyChar2.Part55OrdinaryBudget.eventually_band_weight_le

#print axioms SuperPolyChar2.Part55OrdinaryBudget.eventually_ordinary_main
