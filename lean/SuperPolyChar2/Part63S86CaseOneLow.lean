import SuperPolyChar2.Part63S86CaseOneFourier
import SuperPolyChar2.Part63S86CaseTwoSharedBin
import SuperPolyChar2.Part63S86CaseTwoPairPacking

namespace SuperPolyChar2.Part63.S86.CaseOne
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open SuperPolyChar2.Part63.S86CaseTwo
open SuperPolyChar2.Part52BinMoments SuperPolyChar2.Part52JointBinBound
open SuperPolyChar2.Part52BinnedEventPolynomial SuperPolyChar2.Part52JointEventPolynomial
open SuperPolyChar2.Part52InputBins SuperPolyChar2.Part52LocalDensity
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]


/-- Omit linear primes and primes dividing hU from the fractional sieve.
The deletion is in the mask itself, rather than a heuristic density. -/
def retained (D : K[X]) (u : K[X] → ℝ) (P : K[X]) : ℝ :=
  if 2 ≤ P.natDegree ∧ ¬ P ∣ D then min 1 (u P) else 1

omit [Fintype K] in
theorem retained_range (D : K[X]) {u : K[X] → ℝ} (hu : ∀ P, 0 ≤ u P) (P : K[X]) :
    0 ≤ retained D u P ∧ retained D u P ≤ 1 := by
  unfold retained
  split
  · exact ⟨le_min (by norm_num) (hu P),min_le_left _ _⟩
  · norm_num

def lowCoeff (D : K[X]) (z : ℕ) (u : K[X] → ℝ) (S : Finset K[X]) : ℝ :=
  binCoeff (range (z+1)) (inputBin K z) (depth 1) S * ∏ P ∈ S, (1-retained D u P)

def lowSets (D : K[X]) (z : ℕ) (u : K[X] → ℝ) : Finset (Finset K[X]) :=
  (primeBand K 1 z).powerset.filter fun S => lowCoeff D z u S ≠ 0

theorem lowCoeff_abs (D : K[X]) (z : ℕ) {u : K[X] → ℝ}
    (hu : ∀ P, 0 ≤ u P) (S : Finset K[X]) : |lowCoeff D z u S| ≤ 1 :=
  abs_fractional_coeff_le_one _ _ _ _ _ (fun P _ => (retained_range D hu P).1)
    (fun P _ => (retained_range D hu P).2)

theorem band_spec {P : K[X]} {a b : ℕ} (hp : P∈primeBand K a b) :
    P.Monic ∧ Irreducible P ∧ a ≤ P.natDegree ∧ P.natDegree ≤ b := by
  obtain ⟨d,hd,hP⟩ := mem_biUnion.mp hp
  obtain ⟨hm,hi,he⟩ := mem_monicIrredFinsetK_iff.mp hP
  rw [he]
  exact ⟨hm,hi,mem_Icc.mp hd⟩

theorem lowSets_spec {D : K[X]} {z : ℕ} {u : K[X] → ℝ} {S : Finset K[X]}
    (hs : S∈lowSets D z u) :
    (∀ P∈S, P.Monic ∧ Irreducible P ∧ 2 ≤ P.natDegree ∧ P.natDegree ≤ z ∧ ¬ P∣D) ∧
      (∑ P ∈ S, P.natDegree) ≤ 12*z := by
  obtain ⟨hs,hc⟩ := mem_filter.mp hs
  have sub := mem_powerset.mp hs
  constructor
  · intro P hp
    obtain ⟨hm,hi,_,hd⟩ := band_spec (sub hp)
    have ok : 2 ≤ P.natDegree ∧ ¬ P ∣ D := by
      by_contra bad
      have stop : 1-retained D u P = 0 := by simp [retained,bad]
      exact hc (by rw [lowCoeff, prod_eq_zero hp stop, mul_zero])
    exact ⟨hm,hi,ok.1,hd,ok.2⟩
  · have hb : binCoeff (range (z+1)) (inputBin K z) (depth 1) S ≠ 0 :=
      left_ne_zero_of_mul hc
    apply input_support_degree z 1 S sub
    intro j hj
    let c := letI : DecidableEq K[X] := Classical.decEq _; S ∩ inputBin K z j
    have e : c = S ∩ inputBin K z j := by ext P; simp only [c,mem_inter]
    have H := binCoeff_cap hb hj
    change c.card ≤ 2*(1+j)+2 at H
    rwa [e] at H

theorem band_two (K : Type*) [Field K] [Fintype K] (z : ℕ) :
    (primeBand K 1 z).filter (fun P => 2 ≤ P.natDegree) = primeBand K 2 z := by
  ext P
  rw [mem_filter]
  constructor
  · rintro ⟨hp,h2⟩
    obtain ⟨d,hd,hP⟩ := mem_biUnion.mp hp
    rw [(mem_monicIrredFinsetK_iff.mp hP).2.2] at h2
    exact mem_biUnion.mpr ⟨d,mem_Icc.mpr ⟨h2,(mem_Icc.mp hd).2⟩,hP⟩
  · intro hp
    obtain ⟨d,hd,hP⟩ := mem_biUnion.mp hp
    have h := mem_Icc.mp hd
    rw [(mem_monicIrredFinsetK_iff.mp hP).2.2]
    exact ⟨mem_biUnion.mpr ⟨d,mem_Icc.mpr ⟨by omega,h.2⟩,hP⟩,h.1⟩

theorem lowModel (D : K[X]) (z : ℕ) (u p : K[X] → ℝ) :
    (∑ S ∈ lowSets D z u, lowCoeff D z u S * ∏ P ∈ S, p P) =
      modelPoly (primeBand K 1 z) (binCoeff (range (z+1)) (inputBin K z) (depth 1))
        (fun P => (1-retained D u P) * p P) := by
  rw [← fractional_polynomial_eval,modelPoly]
  unfold lowSets
  rw [sum_filter]
  apply sum_congr rfl
  intro S _
  change (if _ then _ else 0) = lowCoeff D z u S * _
  split
  · rfl
  · next h => rw [not_ne_iff.mp h,zero_mul]

theorem low_dyadic (z : ℕ) (p : K[X] → ℝ)
    (p0 : ∀ P, 0 ≤ p P) (p1 : ∀ P, p P ≤ 1) :
    (∏ P∈primeBand K 1 z, (1-p P)) ≤
      modelPoly (primeBand K 1 z) (binCoeff (range (z+1)) (inputBin K z) (depth 1)) p := by
  let S := letI : DecidableEq K[X] := Classical.decEq _;
    (range (z+1)).biUnion (inputBin K z)
  have e : S = primeBand K 1 z := by
    rw [← bins_partition]
    ext P
    simp only [S, mem_biUnion]
  have H := fractional_dyadic_pointwise (range (z+1)) (inputBin K z)
    (fun _ _ _ _ h => bins_disjoint K z h) 1 p p0 p1
  change (∏ P∈S, (1-p P)) ≤ modelPoly S _ p at H
  rwa [e] at H

/-- Bonferroni is applied before averaging in Y. No independent-divisibility
assumption is made, and the coefficient retains its sign. -/
theorem low_pointwise (D Y : K[X]) (z : ℕ) {u : K[X] → ℝ}
    (hu : ∀ P, 0 ≤ u P) (hsmall : ∀ P ∈ primeBand K 2 z, u P ≤ 1) :
    (∏ P∈primeBand K 2 z,divFactor u Y P) ≤
      ∑ S∈lowSets D z u, if tagPoly S ∣ Y then lowCoeff D z u S else 0 := by
  let b (P : K[X]) : ℝ := if P ∣ Y then 1 else 0
  let p (P : K[X]) := (1-retained D u P) * b P
  have p0 (P) : 0 ≤ p P := mul_nonneg (sub_nonneg.mpr (retained_range D hu P).2)
    (by unfold b; split <;> norm_num)
  have p1 (P) : p P ≤ 1 := by
    unfold p b
    split
    · rw [mul_one]
      exact sub_le_self _ (retained_range D hu P).1
    · simp
  calc
    _ ≤ ∏ P ∈ primeBand K 1 z, (1-p P) := by
      rw [← band_two, prod_filter]
      apply prod_le_prod₀
      · intro P _
        split
        · unfold divFactor; split; exact hu P; norm_num
        · norm_num
      intro P hp
      by_cases h2 : 2 ≤ P.natDegree
      · have H := hsmall P (by rw [←band_two]; exact mem_filter.mpr ⟨hp,h2⟩)
        rw [ite_eq_left h2]
        by_cases hY : P ∣ Y
        · by_cases hD : P ∣ D
          · simpa [divFactor,hY,p,b,retained,hD] using H
          · simp [divFactor,hY,p,b,retained,h2,hD,min_eq_right H]
        · simp [divFactor,hY,p,b]
      · simp [h2,p,retained]
    _ ≤ _ := low_dyadic z p p0 p1
    _ = ∑ S∈lowSets D z u, lowCoeff D z u S * ∏ P∈S, b P := (lowModel D z u b).symm
    _ = _ := by
      apply sum_congr rfl
      intro S hS
      have ho := (lowSets_spec hS).1
      have hi := prod_monic_primes_dvd_iff_K (S:=S) (fun P hp => (ho P hp).1)
        (fun P hp => (ho P hp).2.1.prime) Y
      unfold b tagPoly
      rw [Finset.prod_ite_zero,prod_const_one,hi]
      split <;> simp


end
end SuperPolyChar2.Part63.S86.CaseOne

#print axioms SuperPolyChar2.Part63.S86.CaseOne.retained_range
#print axioms SuperPolyChar2.Part63.S86.CaseOne.lowCoeff_abs
#print axioms SuperPolyChar2.Part63.S86.CaseOne.band_spec
#print axioms SuperPolyChar2.Part63.S86.CaseOne.lowSets_spec
#print axioms SuperPolyChar2.Part63.S86.CaseOne.band_two
#print axioms SuperPolyChar2.Part63.S86.CaseOne.lowModel
#print axioms SuperPolyChar2.Part63.S86.CaseOne.low_dyadic
#print axioms SuperPolyChar2.Part63.S86.CaseOne.low_pointwise