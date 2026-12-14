import SuperPolyChar2.Part63S86CaseOneModel
namespace SuperPolyChar2.Part63.S86.CaseOne
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open SuperPolyChar2.Part63.S86CaseTwo
open SuperPolyChar2.Part52BinMoments SuperPolyChar2.Part52JointBinBound
open SuperPolyChar2.Part52BinnedEventPolynomial SuperPolyChar2.Part52JointEventPolynomial
open SuperPolyChar2.Part52InputBins SuperPolyChar2.Part52LocalDensity
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]


open SuperPolyChar2.Part63.EulerRelative
open SuperPolyChar2.Part47e
variable [CharP K 2]

def exception (D P : K[X]) : ℝ := if P∣D then charge P else 1

theorem charge_ge_one {P : K[X]} (hi : Irreducible P) : 1 ≤ charge P := by
  have hs := size_two hi
  rw [charge, le_div_iff₀ (by linarith : 0 < size P - 1)]
  linarith

theorem exception_ge_one (D : K[X]) {P : K[X]} (hi : Irreducible P) :
    1 ≤ exception D P := by
  unfold exception; split
  · exact charge_ge_one hi
  · exact le_rfl

theorem shift_charge {h : K[X]} (h0 : h ≠ 0) (hadm : qK K = 2 → X*(X+1) ∣ h)
    (z : ℕ) :
    (∏ P∈primeBand K 2 z, exception h P) ≤ 9 * movingSingular h := by
  let S := (primeBand K 2 z).filter (fun P => P ∣ h)
  have hp (P) (hp : P ∈ S) : P.Monic ∧ Irreducible P :=
    ⟨(band_spec (mem_filter.mp hp).1).1,(band_spec (mem_filter.mp hp).1).2.1⟩
  apply le_trans _ (finite_sigma_le_actual h0 hadm hp)
  simp only [exception, ← prod_filter]
  exact le_of_eq (prod_congr rfl (fun P hp => by simp [charge,sigma,(mem_filter.mp hp).2]))

theorem ratio_ge_one {U : K[X]} (hu : U.Monic) :
    1 ≤ size U / (residueUnitCount U : ℝ) := by
  rw [unit_ratio hu]
  rw [←prod_empty (f := fun P : K[X] => charge P)]
  exact prod_le_prod_of_subset_of_one_le₀ (empty_subset _)
    (fun _ h => False.elim (notMem_empty _ h))
    (fun _ hp _ => charge_ge_one (irreducible_of_mem_irredSuppK hp))

theorem cofactor_charge {U : K[X]} (hu : U.Monic) (z : ℕ) :
    (∏ P∈primeBand K 2 z, exception U P) ≤ (size U / (residueUnitCount U : ℝ))^2 := by
  have he : (primeBand K 2 z).filter (fun P => P∣U) ⊆ irredSuppK U := by
    intro P hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    obtain ⟨hm,hi,_⟩ := band_spec hp
    exact (mem_irredSuppK_iff hu.ne_zero).mpr ⟨hm,hi,hd⟩
  apply le_trans _ (le_self_pow₀ (ratio_ge_one hu) (by decide : (2:ℕ) ≠ 0))
  rw [unit_ratio hu]
  simp only [exception, ← prod_filter]
  apply prod_le_prod_of_subset_of_one_le₀ he
  · intro P hp
    exact zero_le_one.trans (charge_ge_one (irreducible_of_mem_irredSuppK (he hp)))
  · intro P hp _
    exact charge_ge_one (irreducible_of_mem_irredSuppK hp)

theorem base_nonneg {P : K[X]} (hi : Irreducible P) : 0 ≤ 1 - 1/size P := by
  have hs := size_two hi
  exact sub_nonneg.mpr ((div_le_iff₀ (by linarith : 0 < size P)).mpr (by linarith))

theorem base_hit {P : K[X]} (hi : Irreducible P) : (1 - 1/size P)*charge P = 1 := by
  have hs := size_two hi
  have hq : 0 < size P := by linarith
  have hh : 0 < size P - 1 := by linarith
  rw [charge]
  field_simp

theorem low_local {P : K[X]} (hi : Irreducible P) (hd : 2 ≤ P.natDegree)
    (h U : K[X]) {u : K[X] → ℝ} (hu1 : u P ≤ 1)
    {a : ℝ} (ha : 0 ≤ a) (hlin : u P ≤ a * P.natDegree) :
    1-lowProb (h*U) u P ≤
      (1-1/size P)*exception h P*exception U P*Real.exp (bump h (2*a) P) := by
  have hs := size_two hi
  have hq : 0 < size P := by linarith
  have hn : 0 < size P - 1 := by linarith
  have eb : 1 ≤ Real.exp (bump h (2*a) P) :=
    Real.one_le_exp (bump_nonneg h P (by positivity))
  by_cases hh : P ∣ h
  · have dv : P ∣ h*U := dvd_mul_of_dvd_left hh _
    have eh : exception h P = charge P := ite_eq_left hh
    rw [eh,base_hit hi,one_mul]
    have eq : lowProb (h*U) u P = 0 := by simp [lowProb,retained,dv]
    rw [eq,sub_zero]
    exact one_le_mul_of_one_le_of_one_le (exception_ge_one U hi) eb
  by_cases hU : P ∣ U
  · have dv : P ∣ h*U := dvd_mul_of_dvd_right hU _
    have eh : exception h P = 1 := ite_eq_right hh
    have eu : exception U P = charge P := ite_eq_left hU
    rw [eh,eu,mul_one,base_hit hi,one_mul]
    have eq : lowProb (h*U) u P = 0 := by simp [lowProb,retained,dv]
    rwa [eq,sub_zero]
  have hdv : ¬ P ∣ h*U := fun h => (hi.prime.dvd_or_dvd h).elim hh hU
  have he : lowProb (h*U) u P = (1-u P) / (size P-1) := by
    simp [lowProb,retained,hd,hdv,ν,min_eq_right hu1,div_eq_mul_inv]
  have he' : exception h P = 1 := ite_eq_right hh
  have eu : exception U P = 1 := ite_eq_right hU
  rw [he,he',eu,mul_one,mul_one]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (base_nonneg hi))
  have hd' := div_le_div_of_nonneg_left (sub_nonneg.mpr hu1) hn (sub_le_self _ zero_le_one)
  apply (sub_le_sub_left hd' 1).trans
  rw [bump,ite_eq_right hh]
  have hn' : 0 ≤ a * P.natDegree := by positivity
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hlin hq.le,
    mul_nonneg (sub_nonneg.mpr hs) hn']


theorem low_main {h U : K[X]} (h0 : h ≠ 0) (hadm : qK K = 2 → X*(X+1) ∣ h)
    (hum : U.Monic) {z : ℕ} {u : K[X] → ℝ} (hu : ∀ P, 0 ≤ u P)
    (hu1 : ∀ P ∈ primeBand K 2 z, u P ≤ 1)
    {a : ℝ} (ha : 0 ≤ a) (hlin : ∀ P ∈ primeBand K 2 z, u P ≤ a * P.natDegree)
    (budget : 2*a*z ≤ 1) :
    binModel (h*U) z u ≤
      (2*Real.exp 4 / ((z:ℝ)+1)) * (9*movingSingular h) *
      (size U / (residueUnitCount U:ℝ))^2 * Real.exp 1 * (1+rate 4 1) := by
  let S := primeBand K 2 z
  have hi (P) (hp : P ∈ S) := (band_spec hp).2.1
  have e0 (D : K[X]) : 0 ≤ ∏ P∈S, exception D P :=
    prod_nonneg fun P hp => zero_le_one.trans (exception_ge_one D (hi P hp))
  have s0 := zero_le_one.trans (show (1:ℝ) ≤ 9*movingSingular h by
    linarith [movingSingular_ge_ninth hadm])
  apply (binModel_upper (h*U) z hu).trans
  apply mul_le_mul_of_nonneg_right _ (by unfold rate; dsimp; positivity)
  have hupper (P) (hp : P ∈ S) := low_local (hi P hp) (band_spec hp).2.2.1 h U
    (hu1 P hp) ha (hlin P hp)
  apply (prod_le_prod₀ (fun P _ => sub_nonneg.mpr
    ((prob_bounds (h*U) hu P).2.2.trans (by norm_num))) hupper).trans
  rw [prod_mul_distrib,prod_mul_distrib,prod_mul_distrib,←Real.exp_sum]
  refine mul_le_mul ?_ (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le ?_
  · refine mul_le_mul ?_ (cofactor_charge hum z) (e0 U) (mul_nonneg (by positivity) s0)
    exact mul_le_mul (degreeTwo_mertens z) (shift_charge h0 hadm z) (e0 h) (by positivity)
  · exact (sum_bump_le h (by positivity : 0 ≤ 2*a) (fun _ hp => (band_spec hp).1)
      hi (fun _ hp => (band_spec hp).2.2.2)).trans budget
  · exact mul_nonneg (mul_nonneg (by positivity) s0) (sq_nonneg _)

end
end SuperPolyChar2.Part63.S86.CaseOne

#print axioms SuperPolyChar2.Part63.S86.CaseOne.charge_ge_one
#print axioms SuperPolyChar2.Part63.S86.CaseOne.exception_ge_one
#print axioms SuperPolyChar2.Part63.S86.CaseOne.shift_charge
#print axioms SuperPolyChar2.Part63.S86.CaseOne.ratio_ge_one
#print axioms SuperPolyChar2.Part63.S86.CaseOne.cofactor_charge
#print axioms SuperPolyChar2.Part63.S86.CaseOne.base_nonneg
#print axioms SuperPolyChar2.Part63.S86.CaseOne.base_hit
#print axioms SuperPolyChar2.Part63.S86.CaseOne.low_local
#print axioms SuperPolyChar2.Part63.S86.CaseOne.low_main