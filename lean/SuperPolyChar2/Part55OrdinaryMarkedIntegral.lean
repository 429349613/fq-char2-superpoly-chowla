import SuperPolyChar2.Part55OrdinaryMesh
import SuperPolyChar2.Part55SwitchDegreeLimit
import SuperPolyChar2.Part55OrdinaryDegreeMeasure

/-! # True marked ordinary integral of the actual polynomial prime measure -/
namespace SuperPolyChar2.Part55OrdinaryMarkedIntegral
open Set Finset Filter MeasureTheory Polynomial
open Part55ChenThreshold Part55ChenRemainingIntegrals Part55OrdinaryMesh
open Part55OrdinaryActualTables Part55OrdinaryProfile Part55OrdinaryDegreeMeasure
open Part55SwitchSieveAssembly Char2Chowla.Part27a1 Char2Chowla.Part27b2A Part47e Part48e Part46l5
open scoped Classical Topology Interval
noncomputable section

def markWeight (t : ℝ) : ℝ := normalizedF ((level-t)/z0)/2
def markKernel (t : ℝ) : ℝ := markWeight t/t

theorem markWeight_cont : ContinuousOn markWeight (Icc (9/100:ℝ) (2/5)) := by
  have inner : Continuous (fun t : ℝ => (level-t)/z0) := by fun_prop
  have image : MapsTo (fun t : ℝ => (level-t)/z0) (Icc (9/100:ℝ) (2/5)) (Icc (1:ℝ) 5) := by
    intro t ht
    obtain ⟨ht₁,ht₂⟩ := ht
    constructor
    · apply (le_div_iff₀ (by norm_num [z0])).mpr
      norm_num [level,z0] at *
      linarith
    · apply (div_le_iff₀ (by norm_num [z0])).mpr
      norm_num [level,z0] at *
      linarith
  exact (normalizedF_cont_on.comp inner.continuousOn image).div continuousOn_const
    (fun _ _ => by norm_num)

theorem actual_limits :
    Tendsto (fun n=>mesh n (zDegree n)) atTop (𝓝 z0) ∧
    Tendsto (fun n=>mesh n (yDegree n)) atTop (𝓝 y0) := by
  exact ⟨Part55SwitchDegreeLimit.nat_floor_ratio 98 1000 (by decide),
    Part55SwitchDegreeLimit.nat_floor_ratio 386 1000 (by decide)⟩

theorem actual_fit :
    ∀ᶠ n : ℕ in atTop, zDegree n ≤ yDegree n ∧ (9/100:ℝ) ≤ mesh n (zDegree n) ∧
      mesh n (yDegree n)≤2/5 := by
  filter_upwards [actual_limits.1.eventually_const_le (by norm_num [z0] : (9/100:ℝ)<z0),
    actual_limits.2.eventually_le_const (by norm_num [y0] : y0<(2/5:ℝ))] with n hn hu
  exact ⟨Nat.div_le_div_right (Nat.mul_le_mul_right n (by decide)),hn,hu⟩

theorem harmonic_marked_tendsto :
    Tendsto (fun n : ℕ=>∑ d∈Finset.Ico (zDegree n) (yDegree n),markWeight (mesh n d)/(d:ℝ))
      atTop (𝓝 (middleModel normalizedF)) := by
  have mc : ContinuousOn markKernel (Icc (9/100:ℝ) (2/5)) := markWeight_cont.div continuousOn_id
    (fun x hx=>by have hh := hx.1; linarith)
  have H := meshSum_tendsto markKernel zDegree yDegree (by norm_num) mc
    (by norm_num [z0]) (by norm_num [y0]) actual_limits.1 actual_limits.2 actual_fit
  have E : (∫ x in z0..y0,markKernel x)=middleModel normalizedF := by
    unfold middleModel
    apply intervalIntegral.integral_congr
    intro x _
    unfold markKernel markWeight
    rw [div_div]
  rw [E] at H
  apply H.congr
  intro n
  unfold meshSum
  apply sum_congr rfl
  intro d hd
  unfold markKernel mesh
  by_cases hn : n=0
  · subst n; simp [zDegree,yDegree] at hd
  · have nn : (n:ℝ)≠0 := by exact_mod_cast hn
    rw [div_div,div_mul_cancel₀ _ nn]

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

theorem actual_marked_degree_sum (h : K[X]) (n : ℕ) :
    bandQuadrature (actualTables h n) n =
      ∑ d∈Finset.Ico (zDegree n) (yDegree n),markWeight (mesh n d)*densityMass K d := by
  unfold bandQuadrature
  change (1/2:ℝ)*(∑ p ∈ band n,
    normalizedF ((level-(p.natDegree:ℝ)/n)/z0)/(residueUnitCount p:ℝ)) = _
  have hh (p : K[X]) (hp : p∈band n) : p.natDegree∈Finset.Ico (zDegree n) (yDegree n) :=
    Finset.mem_Ico.mpr ((band_mem.mp hp).2.2)
  let f (p : K[X]) := normalizedF ((level-(p.natDegree:ℝ)/n)/z0)/(residueUnitCount p:ℝ)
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
  rw [eq,densityMass,mul_sum,mul_sum]
  apply sum_congr rfl
  intro p hp
  obtain ⟨_,_,pd⟩ := mem_monicIrredFinsetK_iff.mp hp
  unfold f markWeight mesh localDensity
  rw [pd]
  ring

end
end SuperPolyChar2.Part55OrdinaryMarkedIntegral

#print axioms SuperPolyChar2.Part55OrdinaryMarkedIntegral.harmonic_marked_tendsto
#print axioms SuperPolyChar2.Part55OrdinaryMarkedIntegral.actual_marked_degree_sum
