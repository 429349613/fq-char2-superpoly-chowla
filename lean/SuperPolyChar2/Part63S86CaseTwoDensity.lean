import SuperPolyChar2.Part63S86CaseTwoMergedCRT
import SuperPolyChar2.Part63MovingSingular

/-! An asymmetric pair of actual prime bands gives exactly one singular
factor. This also covers an empty band, primorial moving targets, and primes
forced by a packed divisor; no product of duplicated forbidden classes. -/

namespace SuperPolyChar2.Part63.S86CaseTwo
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open EulerRelative
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

def leftBad (h : K[X]) (F : Finset K[X]) (f : K[X] → ℝ) (P : K[X]) : ℝ :=
  if P∣h then 1 else if P∈F then 1-f P else 0

def rightBad (h : K[X]) (Y : Finset K[X]) (y : K[X] → ℝ) (P : K[X]) : ℝ :=
  if P∣h then 0 else if P∈Y then 1-y P else 0

def relax (h : K[X]) (F Y : Finset K[X]) (f y : K[X] → ℝ) (P : K[X]) : ℝ :=
  (if P∣h then 0 else ((if P∈F then f P else 0) + (if P∈Y then y P else 0))) / size P

def baseSurvive (h : K[X]) (F Y : Finset K[X]) (P : K[X]) : ℝ :=
  (if P∈F then 1-1/size P else 1) * (if P∈Y then 1-1/size P else 1) *
      (if P∈F∩Y then sigma (size P) (P∣h) else 1)

omit [Fintype K] [CharP K 2] in
theorem bad_left_unit {h : K[X]} (F : Finset K[X]) {f : K[X]→ℝ}
    (f0 : ∀ P, 0 ≤ f P) (f1 : ∀ P, f P ≤ 1) (P : K[X]) :
    0 ≤ leftBad h F f P ∧ leftBad h F f P ≤ 1 := by
  unfold leftBad
  by_cases hh : P∣h <;> by_cases hf : P∈F <;> simp [hh,hf,f0 P,f1 P]

omit [Fintype K] [CharP K 2] in
theorem bad_right_unit {h : K[X]} (Y : Finset K[X]) {y : K[X]→ℝ}
    (y0 : ∀ P, 0 ≤ y P) (y1 : ∀ P, y P ≤ 1) (P : K[X]) :
    0 ≤ rightBad h Y y P ∧ rightBad h Y y P ≤ 1 := by
  unfold rightBad
  by_cases hh : P∣h <;> by_cases hy : P∈Y <;> simp [hh,hy,y0 P,y1 P]

omit [CharP K 2] in
theorem half_baseSurvive {h : K[X]} {F Y : Finset K[X]} {P : K[X]}
    (hQ : 4 ≤ size P) : (1:ℝ)/2 ≤ baseSurvive h F Y P := by
  unfold baseSurvive
  have hQ0 : 0 < size P := by linarith
  have h1 : 1/size P ≤ (1:ℝ)/4 := by
    apply (div_le_iff₀ hQ0).mpr
    linarith
  have h2 : 2/size P ≤ (1:ℝ)/2 := by
    apply (div_le_iff₀ hQ0).mpr
    linarith
  simp only [one_div] at h1
  by_cases hp : P∈F <;> by_cases hy : P∈Y
  · simp only [hp,hy,mem_inter, and_self,ite_true]
    rw [← pow_two, ← survive_eq (by linarith : (2:ℝ)≤size P)]
    by_cases hh : P∣h <;> simp [survive,hh] <;> linarith
  · simp [hp,hy]
    linarith
  · simp [hp,hy]
    linarith
  · norm_num [hp,hy]

omit [CharP K 2] in
theorem relaxed_survival {h : K[X]} {F Y : Finset K[X]} {f y : K[X]→ℝ} {P : K[X]}
    (hp : P ∈ F∪Y) (hQ : 2 ≤ size P) :
    1 - (leftBad h F f P + rightBad h Y y P)/size P =
      baseSurvive h F Y P + relax h F Y f y P := by
  unfold leftBad rightBad baseSurvive relax
  by_cases hf : P∈F <;> by_cases hy : P∈Y
  · simp only [hf,hy,mem_inter,and_self,ite_true]
    rw [←pow_two,←survive_eq hQ]
    by_cases hh : P∣h <;> simp [survive,hh]
    ring
  · by_cases hh : P∣h <;> simp [hf,hy,hh]; ring
  · by_cases hh : P∣h <;> simp [hf,hy,hh]; ring
  · simp [hf,hy] at hp

/-- Any finite selection of monic irreducibles has a singular-factor
product at most nine times the actual infinite moving target factor. -/
theorem finite_sigma_le_actual {h : K[X]} (h0 : h ≠ 0)
    (hadm : qK K = 2 → X*(X+1) ∣ h) {S : Finset K[X]}
    (sp : ∀ P∈S, P.Monic ∧ Irreducible P) :
    (∏ P∈S,sigma (size P) (P∣h)) ≤ 9*movingSingular h := by
  apply (div_le_iff₀' (by norm_num : (0:ℝ)<9)).mp
  apply le_ciInf
  intro k
  let g := S.sup natDegree
  let T := movingPrimePrefix K (h.natDegree+(k+g))
  have sub : S ⊆ T := fun P hp => mem_movingPrimePrefix.mpr
    ⟨(sp P hp).1,(sp P hp).2,(le_sup hp).trans (by dsimp [g]; omega)⟩
  have H := prod_sigma_le_nine sub (fun P hp => (mem_movingPrimePrefix.mp hp).1)
    (fun P hp => allowed_of_irreducible (mem_movingPrimePrefix.mp hp).2.1
      (hit_at_two (mem_movingPrimePrefix.mp hp).1 (mem_movingPrimePrefix.mp hp).2.1 hadm))
  have L := movingPrefixProduct_antitone_after h0 hadm (show k≤k+g by omega)
  apply (div_le_iff₀' (by norm_num : (0:ℝ)<9)).mpr
  exact H.trans (mul_le_mul_of_nonneg_left L (by norm_num))

/-- Exact comparison for the full unequal bands before dropping any
remainders. The one merged sieve pays both Mertens factors but just one
copy of the moving singular series. -/
theorem asymmetric_density {h : K[X]} (h0 : h ≠ 0)
    (hadm : qK K = 2 → X*(X+1) ∣ h) {F Y : Finset K[X]}
    (sp : ∀ P ∈ F∪Y, P.Monic ∧ Irreducible P)
    (hq : ∀ P ∈ F∪Y, (4:ℝ) ≤ size P) {f y : K[X]→ℝ}
    (f0 : ∀ P, 0≤f P) (y0 : ∀ P, 0≤y P)
    (sumrel : (∑ P ∈ F∪Y, relax h F Y f y P) ≤ 1/4) :
    (∏ P ∈ (F∪Y), (1-(leftBad h F f P + rightBad h Y y P)/size P)) ≤
      18*(∏ P ∈ F, (1-1/size P))*(∏ P ∈ Y, (1-1/size P))*movingSingular h := by
  rw [prod_congr rfl (fun P hp => relaxed_survival hp (by linarith only [hq P hp]))]
  have r0 (P : K[X]) (hp : P∈F∪Y) : 0≤relax h F Y f y P := by
    unfold relax
    apply div_nonneg _ (by linarith only [hq P hp])
    split_ifs <;> linarith only [f0 P,y0 P]
  apply (prod_relax_le_two (fun P hp => half_baseSurvive (hq P hp)) r0 sumrel).trans
  unfold baseSurvive
  rw [prod_mul_distrib,prod_mul_distrib]
  simp only [prod_ite,filter_mem_eq_inter,
    inter_eq_right.mpr (subset_union_left : F⊆F∪Y),
    inter_eq_right.mpr (subset_union_right : Y⊆F∪Y),
    inter_eq_right.mpr (inter_subset_left.trans (subset_union_left : F⊆F∪Y)),
    prod_const_one,mul_one]
  have m0 (S : Finset K[X]) (ss : S⊆F∪Y) :
      0≤∏ P∈S, (1-1/size P) := by
    apply prod_nonneg
    intro P hp
    refine sub_nonneg.mpr ((div_le_iff₀ (by linarith only [hq P (ss hp)])).mpr ?_)
    linarith only [hq P (ss hp)]
  have H := finite_sigma_le_actual h0 hadm
    (S:=F∩Y) (fun P hp => sp P (mem_union.mpr (Or.inl (mem_inter.mp hp).1)))
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left H
    (mul_nonneg (m0 F subset_union_left) (m0 Y subset_union_right))) (by norm_num)).trans_eq
  ring

end
end SuperPolyChar2.Part63.S86CaseTwo

#print axioms SuperPolyChar2.Part63.S86CaseTwo.finite_sigma_le_actual
#print axioms SuperPolyChar2.Part63.S86CaseTwo.asymmetric_density
