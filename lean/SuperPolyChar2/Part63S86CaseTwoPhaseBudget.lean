import SuperPolyChar2.Part63S86CaseTwoPhase
import SuperPolyChar2.Part63S86CaseTwoDensity
import SuperPolyChar2.Part52LocalDensity

/-! Every unit-interval and total relaxation obligation in the merged
sieve is discharged for the actual two Fourier factors. -/

namespace SuperPolyChar2.Part63.S86CaseTwo
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open EulerRelative Part52LocalDensity
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

theorem sum_relax_linear (h : K[X]) (L R : Finset K[X])
    {zF zY : ℕ} {a b : ℝ}
    (ma : 0≤a) (mb : 0≤b)
    (Lp : ∀ P∈L,P.Monic ∧ Irreducible P ∧ P.natDegree≤zF)
    (Rp : ∀ P∈R,P.Monic ∧ Irreducible P ∧ P.natDegree≤zY)
    (f y : K[X]→ℝ)
    (fL : ∀ P∈L,f P≤a*(P.natDegree:ℝ))
    (yR : ∀ P∈R,y P≤b*(P.natDegree:ℝ)) :
    (∑ P∈L∪R,relax h L R f y P)≤a*zF+b*zY := by
  have hP (P : K[X]) :
      relax h L R f y P ≤ (if P∈L then bump h a P else 0) + (if P∈R then bump h b P else 0) := by
    unfold relax bump
    have hQ : 0 < size P := by unfold size; exact pow_pos qK_cast_pos _
    by_cases hh : P∣h
    · simp [hh]
    · by_cases hL : P∈L <;> by_cases hR : P∈R
      · simp only [hh,hL,hR,ite_false,ite_true,←add_div]
        exact div_le_div_of_nonneg_right (add_le_add (fL P hL) (yR P hR)) hQ.le
      · simp only [hh,hL,hR,ite_false,ite_true,add_zero]
        exact div_le_div_of_nonneg_right (fL P hL) hQ.le
      · simp only [hh,hL,hR,ite_false,ite_true,zero_add]
        exact div_le_div_of_nonneg_right (yR P hR) hQ.le
      · simp [hh,hL,hR]
  apply (sum_le_sum fun P _ => hP P).trans
  rw [sum_add_distrib, ←sum_filter,←sum_filter,filter_mem_eq_inter,filter_mem_eq_inter,
    inter_eq_right.mpr (subset_union_left : L⊆L∪R),inter_eq_right.mpr (subset_union_right : R⊆L∪R)]
  exact add_le_add (sum_bump_le h ma (fun P hp=>(Lp P hp).1)
    (fun P hp=>(Lp P hp).2.1) (fun P hp=>(Lp P hp).2.2))
    (sum_bump_le h mb (fun P hp=>(Rp P hp).1)
    (fun P hp=>(Rp P hp).2.1) (fun P hp=>(Rp P hp).2.2))

omit [CharP K 2] in
private theorem band_properties {z : ℕ} {P : K[X]} (hp : P∈primeBand K 2 z) :
    P.Monic ∧ Irreducible P ∧ P.natDegree≤z := by
  obtain ⟨d,hd,hP⟩ := mem_biUnion.mp hp
  obtain ⟨hm,hi,he⟩ := mem_monicIrredFinsetK_iff.mp hP
  exact ⟨hm,hi,he ▸ (mem_Icc.mp hd).2⟩

private theorem slope_times_cut {x : ℝ} (hx : 0<x) (t : ℝ) :
    (|t|/x)*(freqCut x t:ℝ) ≤ 1/1000 := by
  have H := (le_div_iff₀ (by positivity : 0<(1000:ℝ)*(1+|t|))).mp (freqCut_fit (t:=t) hx.le)
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hx).mpr
  nlinarith only [H,show (0:ℝ)≤freqCut x t by positivity]

theorem actual_relaxation_budget (h : K[X]) {x N : ℝ} (hx : 0<x) (hN : 0<N) (ξ t : ℝ) :
    let zF := freqCut x ξ
    let zY := freqCut N t
    let L := primeBand K 2 zF
    let R := primeBand K 2 zY
    let f := fun P : K[X] => min 1 (rankinFreq x ξ P.natDegree)
    let y := fun P : K[X] => min 1 (freqWeight N t P.natDegree)
    (∑ P ∈ L∪R,relax h L R f y P) ≤ 24/1000 := by
  intro zF zY L R f y
  have H := sum_relax_linear h L R
    (a:=16*|ξ|/x) (b:=8*|t|/N) (by positivity) (by positivity)
    (fun _ hp => band_properties hp) (fun _ hp => band_properties hp) f y
    (fun P _ => (min_le_right _ _).trans ((rankinFreq_le_linear hx ξ P.natDegree).trans_eq (by ring)))
    (fun P _ => (min_le_right _ _).trans ((freqWeight_le_linear hN t P.natDegree).trans_eq (by ring)))
  apply H.trans
  dsimp [zF,zY]
  have qF := mul_le_mul_of_nonneg_left (slope_times_cut hx ξ) (show (0:ℝ)≤16 by norm_num)
  have qY := mul_le_mul_of_nonneg_left (slope_times_cut hN t) (show (0:ℝ)≤8 by norm_num)
  ring_nf at qF qY ⊢
  linarith only [qF,qY]

end
end SuperPolyChar2.Part63.S86CaseTwo

#print axioms SuperPolyChar2.Part63.S86CaseTwo.actual_relaxation_budget
