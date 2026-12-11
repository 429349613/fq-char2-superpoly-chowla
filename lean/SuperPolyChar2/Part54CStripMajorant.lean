import SuperPolyChar2.Part55OrdinaryActualTables

/-! Local nonnegative and finite probability ingredients for the balanced strip. -/
namespace SuperPolyChar2.Part54CStripMajorant
open Polynomial Finset UniqueFactorizationMonoid
open Part55ChenThreshold Part55ChenDivisorBudgets
open Part55OrdinaryActualTables Part55OrdinaryRosserTable Part55OrdinaryRosser
open scoped Classical BigOperators

theorem abs_weighted_le {ι : Type*} (band : Finset ι) (lo hi χ : ℝ) (u : ι → ℝ)
    (hhi : 0 ≤ hi) (hlo : lo ≤ hi) (hu : ∀ p ∈ band, 0 ≤ u p) (hχ : |χ| ≤ 1) :
    |Part55Chen.weighted lo band u * χ| ≤
      (2 * hi - lo) + (1/2 : ℝ) * ∑ p ∈ band, u p := by
  have hs : 0 ≤ (1/2 : ℝ) * ∑ p ∈ band, u p := by
    exact mul_nonneg (by norm_num) (sum_nonneg hu)
  rw [abs_mul]
  apply (mul_le_of_le_one_right (abs_nonneg _) hχ).trans
  unfold Part55Chen.weighted
  apply abs_le.mpr
  constructor <;> linarith

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

private theorem local_form (h : K[X]) (z D : ℕ) (b : Bool) {M : K[X]} (hM : M ≠ 0) :
    divisorWeight (support (places z h) D b) (coefficient (places z h) D b) M =
      riMass natDegree D 0 b (hitList (places z h) M) := by
  unfold divisorWeight
  rw [← sum_filter]
  apply polynomial_divisor_sum _ (places_nodup _ _) _ _ _ _ hM
  · intro p hp
    have E := places_mem.mp hp
    rw [Part55SwitchProfile.sievePlaces_filter] at E
    exact (Part55SwitchProfile.mem_allPlaces.mp (Finset.mem_filter.mp E).1).2.1
  · intro p hp
    have E := places_mem.mp hp
    rw [Part55SwitchProfile.sievePlaces_filter] at E
    exact (Part55SwitchProfile.mem_allPlaces.mp (Finset.mem_filter.mp E).1).1

noncomputable def upperFull (h M : K[X]) (n : ℕ) : ℝ :=
  divisorWeight (support (places (zDegree n) h) (ordinaryLevelDegree n) true)
    (coefficient (places (zDegree n) h) (ordinaryLevelDegree n) true) M

noncomputable def majorant (h M : K[X]) (n : ℕ) : ℝ :=
  2 * upperFull h M n - (actualTables h n).lower M +
    (1/2 : ℝ) * ∑ p ∈ Part55Chen.polyBand (zDegree n) (yDegree n) M, (actualTables h n).upper M p

theorem actual_majorant (h M : K[X]) (n : ℕ) (hM : M ≠ 0) :
    |chenWeight n (actualTables h n).lower (actualTables h n).upper M *
        Part55Chen.polyLiouvilleR M| ≤ majorant h M n := by
  unfold chenWeight majorant
  apply abs_weighted_le
  · unfold upperFull
    rw [local_form _ _ _ _ hM]
    exact le_trans (by split <;> norm_num) (polynomial_pointwise _ _ _).2
  · change divisorWeight _ _ _ ≤ upperFull h M n
    simp only [actualTables, upperFull]
    rw [local_form _ _ _ _ hM, local_form _ _ _ _ hM]
    exact (polynomial_pointwise _ _ _).1.trans (polynomial_pointwise _ _ _).2
  · intro p hp
    have F : p ∈ normalizedFactors M := Multiset.mem_of_mem_filter (Multiset.mem_toFinset.mp hp)
    obtain ⟨_,pm,pd⟩ := (Polynomial.mem_normalizedFactors_iff hM).mp F
    obtain ⟨Q,hQ⟩ := pd
    have Qne : Q ≠ 0 := by intro hz; apply hM; simp [hQ,hz]
    have Qeq : M /ₘ p = Q := by rw [hQ,mul_divByMonic_cancel_left _ pm]
    change 0 ≤ divisorWeight _ _ (M /ₘ p)
    simp only [actualTables]
    rw [Qeq,local_form _ _ _ _ Qne]
    exact le_trans (by split <;> norm_num) (polynomial_pointwise _ _ _).2
  · simp [Part55Chen.polyLiouvilleR, Part55Chen.liouvilleR, abs_pow]

/-- The sharp local density ratio of the three hit bits is at most
1+8u² when u≤1/4.  No cutoff or asymptotic is used here. -/
theorem atom_ratio_polynomial {u : ℝ} (hu : 0 ≤ u) (hU : u ≤ 1/4) :
    (1-u)^4 ≤ (1+8*u^2)*(1-2*u)^2 := by
  have d : (1/4 : ℝ) ≤ (1-2*u)^2 := by nlinarith [sq_nonneg (1/2-2*u)]
  have U := mul_nonneg (sq_nonneg u) (show 0 ≤ (1-2*u)^2 - 1/4 by linarith)
  have Z := mul_nonneg (pow_nonneg hu 3) (show 0 ≤ 4-u by linarith)
  nlinarith



def hitMass (u : ℝ) : Bool → Bool → Bool → ℝ
  | false, false, false => (1-u)*(1-2*u)
  | false, false, true => u*(1-u)
  | false, true, false => u*(1-u)
  | true, false, false => u*(1-u)
  | true, true, false => u^2
  | _, _, _ => 0

noncomputable def bernMass (u : ℝ) : Bool → ℝ
  | false => 1-u/(1-u)
  | true => u/(1-u)

noncomputable def atomRatioFactor (u : ℝ) : Bool → Bool → Bool → ℝ
  | false, false, false => 1
  | false, false, true => 1
  | false, true, false => 1
  | true, false, false => 1
  | true, true, false => (1-2*u)/(1-u)
  | _, _, _ => 0

theorem exact_atom_factor {u : ℝ} (hu : u ≤ 1/4) (x y z : Bool) :
    hitMass u x y z =
      ((1-u)^4/(1-2*u)^2) * atomRatioFactor u x y z *
        (bernMass u x * bernMass u y * bernMass u z) := by
  have h1 : (1-u) ≠ 0 := by linarith
  have h2 : (1-2*u) ≠ 0 := by linarith
  have h2' : 1-u*2 ≠ 0 := by simpa only [mul_comm u] using h2
  have h2sq : 1-u*4+u^2*4 ≠ 0 := by
    rw [show 1-u*4+u^2*4 = (1-2*u)^2 by ring]
    exact pow_ne_zero _ h2
  cases x <;> cases y <;> cases z <;>
    simp only [hitMass, atomRatioFactor, bernMass] <;>
    field_simp [h1, h2, h2', h2sq] <;> ring_nf

theorem bern_nonnegative {u : ℝ} (hu : 0 ≤ u) (hU : u ≤ 1/4) (x : Bool) :
    0 ≤ bernMass u x := by
  have h1 : 0 < 1-u := by linarith
  cases x
  · change 0 ≤ 1-u/(1-u)
    exact sub_nonneg.mpr ((div_le_one h1).mpr (by linarith))
  · exact div_nonneg hu h1.le

theorem atom_dominated {u : ℝ} (hu : 0 ≤ u) (hU : u ≤ 1/4) (x y z : Bool) :
    hitMass u x y z ≤ (1+8*u^2) * (bernMass u x * bernMass u y * bernMass u z) := by
  have h1 : 0 < 1-u := by linarith
  have hs : 0 < (1-2*u)^2 := sq_pos_of_ne_zero (by linarith)
  have hR : (1-u)^4/(1-2*u)^2 ≤ 1+8*u^2 :=
    (div_le_iff₀ hs).mpr (atom_ratio_polynomial hu hU)
  have hR0 : 0 ≤ (1-u)^4/(1-2*u)^2 := by positivity
  have hA : atomRatioFactor u x y z ≤ 1 := by
    cases x <;> cases y <;> cases z <;> simp [atomRatioFactor]
    exact (div_le_one h1).mpr (by linarith)
  have hB : 0 ≤ bernMass u x * bernMass u y * bernMass u z :=
    mul_nonneg (mul_nonneg (bern_nonnegative hu hU x) (bern_nonnegative hu hU y))
      (bern_nonnegative hu hU z)
  rw [exact_atom_factor hU x y z]
  exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right hR0 hA).trans hR) hB

/-- Finite tensor domination for a nonnegative function of the whole residue
assignment.  Apply before any alternating divisor expansion. -/
theorem finite_model_domination {ι α : Type*} (I : Finset ι) (S : Finset α)
    (f : α → ℝ) (actual independent : ι → α → ℝ) (C : ι → ℝ)
    (hf : ∀ x ∈ S, 0 ≤ f x)
    (ha : ∀ i ∈ I, ∀ x ∈ S, 0 ≤ actual i x)
    (hbound : ∀ i ∈ I, ∀ x ∈ S, actual i x ≤ C i * independent i x) :
    (∑ x ∈ S, f x * ∏ i ∈ I, actual i x) ≤
      (∏ i ∈ I, C i) * ∑ x ∈ S, f x * ∏ i ∈ I, independent i x := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x hx
  have H := Finset.prod_le_prod₀ (fun i hi => ha i hi x hx) (fun i hi => hbound i hi x hx)
  rw [Finset.prod_mul_distrib] at H
  calc
    _ ≤ f x * ((∏ i ∈ I, C i) * ∏ i ∈ I, independent i x) :=
      mul_le_mul_of_nonneg_left H (hf x hx)
    _ = _ := by ring

/-- No arithmetic cutoff was optimized to squeeze the exponent to 1. -/
theorem completion_exponent :
    (3/2 : ℚ) * (5207/10000) + 1/10 = 17621/20000 ∧ (17621/20000 : ℚ) < 1 := by
  norm_num

end SuperPolyChar2.Part54CStripMajorant

#print axioms SuperPolyChar2.Part54CStripMajorant.abs_weighted_le
#print axioms SuperPolyChar2.Part54CStripMajorant.actual_majorant
#print axioms SuperPolyChar2.Part54CStripMajorant.atom_ratio_polynomial
#print axioms SuperPolyChar2.Part54CStripMajorant.finite_model_domination
#print axioms SuperPolyChar2.Part54CStripMajorant.completion_exponent
#print axioms SuperPolyChar2.Part54CStripMajorant.exact_atom_factor
#print axioms SuperPolyChar2.Part54CStripMajorant.atom_dominated
