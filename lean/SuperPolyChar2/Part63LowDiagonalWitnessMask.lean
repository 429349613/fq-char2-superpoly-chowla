import SuperPolyChar2.Part63LowDiagonalWitnessCRT
import SuperPolyChar2.Part63CompactLongAxis

/-! The actual low-diagonal π∤AB mask. Everything here is averaged on
the full original monic Z layer, independently of the h-unit gate. -/
namespace SuperPolyChar2.Part63
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A Part32a
open scoped Classical BigOperators
noncomputable section
attribute [local instance] fintypeMonicDegK
variable {K : Type*} [Field K] [Fintype K]

theorem compactLow_axis_affine_incidence {a r : ℕ} {π L b : K[X]}
    (hp : IsMonicOfDegree π r) (hc : IsCoprime L π) (hr : r ≤ a) :
    (𝔼 Z : MonicDegK K a, if π ∣ L*Z.val+b then (1:ℝ) else 0) =
      1/(qK K:ℝ)^r := by
  have h := Part33a.card_monicDegK_ap_dvd (N := a) (C := b) hp.monic hc
    ((hp.natDegree_eq).symm ▸ hr)
  rw [hp.natDegree_eq] at h
  rw [expect_eq_sum_div_card,← sum_filter,sum_const,nsmul_eq_mul,mul_one,h,
    card_univ,card_monicDegK]
  push_cast
  have hq : 0 < (qK K:ℝ) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  have hqexp : (qK K:ℝ)^a = (qK K:ℝ)^(a-r)*(qK K:ℝ)^r := by
    rw [← pow_add,Nat.sub_add_cancel hr]
  rw [hqexp]
  field_simp

/-- The real mask π∣(MZ+a₀)(DZ+a₁) costs at most two classes.
No divisibility restriction on either offset, in particular a₁=0,
and no multiplication by the number of h-classes is used. -/
theorem compactLow_axis_mask_prob {a r : ℕ} {π D M e f : K[X]}
    (hp : IsMonicOfDegree π r) (hπ : Irreducible π)
    (hDM : ¬ π ∣ D*M) (hr : r ≤ a) :
    (𝔼 Z : MonicDegK K a, if π ∣ (M*Z.val+e)*(D*Z.val+f) then (1:ℝ) else 0) ≤
      2/(qK K:ℝ)^r := by
  have h1 : IsCoprime M π := ((hπ.coprime_iff_not_dvd.mpr
    (fun hm => hDM (hm.trans (dvd_mul_left M D)))).symm)
  have h2 : IsCoprime D π := ((hπ.coprime_iff_not_dvd.mpr
    (fun hd => hDM (hd.trans (dvd_mul_right D M)))).symm)
  calc
    _ ≤ 𝔼 Z : MonicDegK K a,
        ((if π ∣ M*Z.val+e then (1:ℝ) else 0)+(if π ∣ D*Z.val+f then (1:ℝ) else 0)) := by
      apply expect_le_expect
      intro Z _
      by_cases he : π ∣ M*Z.val+e <;> by_cases hf : π ∣ D*Z.val+f
      · simp [dvd_mul_of_dvd_left he _,he,hf]
      · simp [dvd_mul_of_dvd_left he _,he,hf]
      · simp [dvd_mul_of_dvd_right hf _,he,hf]
      · have hz : ¬ π ∣ (M*Z.val+e)*(D*Z.val+f) := fun h =>
          (hπ.prime.dvd_or_dvd h).elim he hf
        simp [he,hf,hz]
    _ = _ := by
      rw [expect_add_distrib,compactLow_axis_affine_incidence hp h1 hr,
        compactLow_axis_affine_incidence hp h2 hr,← add_div]
      norm_num

/-- Jensen comparison for removing a mask in the input to the normalized
witness. The mask is paid on its own full input layer. -/
private theorem compactLow_mask_jensen {I X : Type*} (A : Finset I) (S : Finset X)
    (hA : A.Nonempty) (bad : I → X → Prop) [DecidableRel bad]
    (f : I → X → ℝ) (p : ℝ) {B δ : ℝ}
    (hf : ∀ i ∈ A, ∀ x ∈ S, |f i x| ≤ B)
    (hb : ∀ i ∈ A, (𝔼 x ∈ S, if bad i x then (1:ℝ) else 0) ≤ δ) :
    (𝔼 x ∈ S, (axisWitness A p f x -
      axisWitness A p (fun i y => if bad i y then 0 else f i y) x)^2) ≤
      B^2 * δ / p^2 := by
  let g (i : I) (x : X) : ℝ := if bad i x then f i x else 0
  have heq (x : X) : axisWitness A p f x -
      axisWitness A p (fun i y => if bad i y then 0 else f i y) x =
      (𝔼 i ∈ A, g i x)/p := by
    simp only [axisWitness,← sub_div,← expect_sub_distrib]
    congr 1
    apply expect_congr rfl
    intro i _
    by_cases hh : bad i x <;> simp [g,hh]
  have hJ (x : X) : (𝔼 i ∈ A,g i x)^2 ≤ 𝔼 i ∈ A,(g i x)^2 := by
    simpa only [one_mul,one_pow,expect_const hA] using
      expect_mul_sq_le_sq_mul_sq A (fun _ => (1:ℝ)) (fun i => g i x)
  have hg (i : I) (hi : i ∈ A) : (𝔼 x ∈ S,(g i x)^2) ≤ B^2*δ := by
    calc
      _ ≤ 𝔼 x ∈ S,B^2 * (if bad i x then (1:ℝ) else 0) := by
        apply expect_le_expect
        intro x hx
        by_cases h : bad i x
        · simp only [g,h,ite_true,mul_one]
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hf i hi x hx) _
        · simp [g,h]
      _ ≤ _ := by
        rw [← mul_expect]
        exact mul_le_mul_of_nonneg_left (hb i hi) (sq_nonneg _)
  simp_rw [heq,div_pow]
  calc
    _ ≤ 𝔼 x ∈ S,(𝔼 i ∈ A,(g i x)^2)/p^2 :=
      expect_le_expect fun x _ => div_le_div_of_nonneg_right (hJ x) (sq_nonneg _)
    _ = (𝔼 i ∈ A,𝔼 x ∈ S,(g i x)^2)/p^2 := by rw [← expect_div,expect_comm]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      calc
        _ ≤ 𝔼 _i ∈ A,B^2*δ := expect_le_expect hg
        _ = _ := expect_const hA _

private theorem compactLow_count_bound {ρ : ℕ} {F D M : K[X]}
    (hρ : 1 ≤ ρ) (hF : F ≠ 0) :
    |compactLowWitnessCount (compactLowWitnessPool ρ D M) F| ≤
      ((F.natDegree/ρ:ℕ):ℝ) := by
  let T := (compactLowWitnessPool ρ D M).filter (· ∣ F)
  have heq : compactLowWitnessCount (compactLowWitnessPool ρ D M) F = (T.card:ℝ) := by
    unfold compactLowWitnessCount
    rw [← sum_filter]
    simp only [T,sum_const,nsmul_eq_mul,mul_one]
  rw [heq,abs_of_nonneg (by positivity)]
  have hsub : T ⊆ (monicIrredFinsetK K ρ).filter (· ∣ F) := by
    intro P hP
    obtain ⟨hp,hd⟩ := mem_filter.mp hP
    exact mem_filter.mpr ⟨(mem_lowDiagonalWitnessSet.mp hp).1,hd⟩
  exact_mod_cast (card_le_card hsub).trans (Part33a.card_irred_dvd_le hF hρ)

def compactLowWitnessCap (k ρ σ : ℕ) (s₀ Q₀ s₁ Q₁ : K[X]) : ℝ :=
  (((s₀.natDegree+Q₀.natDegree+k)/ρ:ℕ):ℝ)*(((s₁.natDegree+Q₁.natDegree+k)/σ:ℕ):ℝ)

/-- Envelope for the two genuine conductor counts, with their arithmetic
degree ratios instead of a hypothetical bound on their values. -/
theorem compactLow_conductor_witness_bound [CharP K 2] {a r k ρ σ : ℕ}
    {π D M s₀ Q₀ e s₁ Q₁ f : K[X]} (hp : IsMonicOfDegree π r) (hk : r+a=2*k+1)
    (hρ : 0 < ρ) (hσ : 0 < σ)
    (hs₀ : s₀.Monic) (hQ₀ : Q₀.Monic) (hs₁ : s₁.Monic) (hQ₁ : Q₁.Monic)
    (he : e.degree < ((2*s₀.natDegree+Q₀.natDegree+a:ℕ):WithBot ℕ))
    (hf : f.degree < ((2*s₁.natDegree+Q₁.natDegree+a:ℕ):WithBot ℕ))
    (Z : MonicDegK K a) :
    |compactLowConductorWitness ρ σ D M s₀ Q₀ e s₁ Q₁ f π (axisD π Z.val)| ≤
      compactLowWitnessCap k ρ σ s₀ Q₀ s₁ Q₁ := by
  have hZ : IsMonicOfDegree Z.val a := ⟨Z.property.2,Z.property.1⟩
  have hπZ := axisD_monic_and_deg_of_odd_prod hp.monic Z.property.1
    ((hp.mul hZ).natDegree_eq.trans hk)
  let U : MonicDegK K k := ⟨axisD π Z.val,hπZ.1,hπZ.2.1⟩
  have h0 := compact_axis_conductor_degree hs₀ hQ₀ hp U hk he
  have h1 := compact_axis_conductor_degree hs₁ hQ₁ hp U hk hf
  unfold compactLowConductorWitness compactLowWitnessCap
  rw [abs_mul]
  exact mul_le_mul
    ((compactLow_count_bound hρ h0.monic.ne_zero).trans_eq (by rw [h0.natDegree_eq]))
    ((compactLow_count_bound hσ h1.monic.ne_zero).trans_eq (by rw [h1.natDegree_eq]))
    (abs_nonneg _) (by positivity)

def compactLowRawValue [CharP K 2] {a : ℕ} (ρ σ : ℕ)
    (D M s₀ Q₀ e s₁ Q₁ f π : K[X]) (Z : MonicDegK K a) : ℝ :=
  compactLowConductorWitness ρ σ D M s₀ Q₀ e s₁ Q₁ f π (axisD π Z.val)

def compactLowMaskedValue [CharP K 2] {a : ℕ} (ρ σ : ℕ)
    (D M s₀ Q₀ e s₁ Q₁ f π : K[X]) (Z : MonicDegK K a) : ℝ :=
  if π ∣ (M*Z.val+e)*(D*Z.val+f) then 0 else compactLowRawValue ρ σ D M s₀ Q₀ e s₁ Q₁ f π Z

/-- The actual finite mask comparison, before any restriction by J_h. -/
theorem compactLow_actual_mask_error [CharP K 2] {a r k ρ σ : ℕ}
    {D M s₀ Q₀ e s₁ Q₁ f : K[X]} (Axes : Finset K[X]) (hAxes : Axes.Nonempty)
    (hP : ∀ π ∈ Axes, IsMonicOfDegree π r ∧ Irreducible π ∧ ¬ π ∣ D*M)
    (hr : r ≤ a) (hk : r+a=2*k+1) (hρ : 0 < ρ) (hσ : 0 < σ)
    (hs₀ : s₀.Monic) (hQ₀ : Q₀.Monic) (hs₁ : s₁.Monic) (hQ₁ : Q₁.Monic)
    (he : e.degree < ((2*s₀.natDegree+Q₀.natDegree+a:ℕ):WithBot ℕ))
    (hf : f.degree < ((2*s₁.natDegree+Q₁.natDegree+a:ℕ):WithBot ℕ)) :
    let C := compactLowWitnessDensity ρ D M * compactLowWitnessDensity σ D M
    let B := compactLowWitnessCap k ρ σ s₀ Q₀ s₁ Q₁
    (𝔼 Z : MonicDegK K a,
      (axisWitness Axes C (compactLowRawValue ρ σ D M s₀ Q₀ e s₁ Q₁ f) Z -
      axisWitness Axes C (compactLowMaskedValue ρ σ D M s₀ Q₀ e s₁ Q₁ f) Z)^2) ≤
      2*B^2/(C^2*(qK K:ℝ)^r) := by
  intro C B
  have h := compactLow_mask_jensen Axes (univ : Finset (MonicDegK K a)) hAxes
    (fun π Z => π ∣ (M*Z.val+e)*(D*Z.val+f)) (compactLowRawValue ρ σ D M s₀ Q₀ e s₁ Q₁ f) C
    (B := B) (fun p hp z _ =>
      compactLow_conductor_witness_bound (hP p hp).1 hk hρ hσ hs₀ hQ₀ hs₁ hQ₁ he hf z)
    (fun p hp => compactLow_axis_mask_prob (hP p hp).1 (hP p hp).2.1 (hP p hp).2.2 hr)
  exact h.trans_eq (by ring)


/-- True low-diagonal witness variance with the cofactor mask restored.
The first term is the actual axis diagonal. The second is the cost
of π∣AB, with no h-residue loss. -/
theorem compactLow_actual_masked_variance [CharP K 2] {a m r k ρ σ : ℕ}
    {D M s₀ Q₀ e s₁ Q₁ f : K[X]} (Axes : Finset K[X]) (hAxes : Axes.Nonempty)
    (hP : ∀ π ∈ Axes, IsMonicOfDegree π r ∧ Irreducible π ∧ ¬ π ∣ D*M)
    (hr : 0 < r) (hra : r ≤ a) (hm : r+2*m = a+1) (hk : r+a=2*k+1)
    (hρ : r ≤ ρ) (hσ : r ≤ σ) (hne : ρ ≠ σ) (hfit : ρ+σ ≤ m)
    (hs₀ : s₀.Monic) (hQ₀ : Q₀.Monic) (hs₁ : s₁.Monic) (hQ₁ : Q₁.Monic)
    (hM : M = s₀^2*Q₀) (hD : D = s₁^2*Q₁)
    (he : e.degree < ((2*s₀.natDegree+Q₀.natDegree+a:ℕ):WithBot ℕ))
    (hf : f.degree < ((2*s₁.natDegree+Q₁.natDegree+a:ℕ):WithBot ℕ))
    (hC : compactLowWitnessDensity ρ D M * compactLowWitnessDensity σ D M ≠ 0) :
    let C := compactLowWitnessDensity ρ D M * compactLowWitnessDensity σ D M
    let B := compactLowWitnessCap k ρ σ s₀ Q₀ s₁ Q₁
    (𝔼 Z : MonicDegK K a,
      (axisWitness Axes C (compactLowMaskedValue ρ σ D M s₀ Q₀ e s₁ Q₁ f) Z - 1)^2) ≤
      2*(B+C)^2/((Axes.card:ℝ)*C^2) + 4*B^2/(C^2*(qK K:ℝ)^r) := by
  intro C B
  let W₀ := compactLowRawValue (a := a) ρ σ D M s₀ Q₀ e s₁ Q₁ f
  let W := compactLowMaskedValue (a := a) ρ σ D M s₀ Q₀ e s₁ Q₁ f
  let X := axisWitness Axes C W₀
  let Y := axisWitness Axes C W
  have hCard : (0:ℝ) < Axes.card := by exact_mod_cast (card_pos.mpr hAxes)
  have hC₀ : 0 ≤ C := by
    unfold C compactLowWitnessDensity
    positivity
  have hB : 0 ≤ B := by unfold B compactLowWitnessCap; positivity
  have hcne : C ≠ 0 := hC
  have hm' : (𝔼 Z : MonicDegK K a, (X Z-Y Z)^2) ≤ 2*B^2/(C^2*(qK K:ℝ)^r) :=
    compactLow_actual_mask_error Axes hAxes hP hra hk (hr.trans_le hρ) (hr.trans_le hσ)
      hs₀ hQ₀ hs₁ hQ₁ he hf
  have hdiag : (∑ π ∈ Axes, 𝔼 Z : MonicDegK K a, (W₀ π Z-C)^2) ≤
      (Axes.card:ℝ)*(B+C)^2 := by
    calc
      _ ≤ ∑ _π ∈ Axes,(B+C)^2 := by
        apply sum_le_sum
        intro π hπ
        have hAll : (univ : Finset (MonicDegK K a)).Nonempty :=
          ⟨⟨Polynomial.X^a,(monic_X (R := K)).pow _,by simp⟩,mem_univ _⟩
        rw [← expect_const hAll ((B+C)^2)]
        apply expect_le_expect
        intro Z _
        have hz : |W₀ π Z| ≤ B := compactLow_conductor_witness_bound (hP π hπ).1 hk
          (hr.trans_le hρ) (hr.trans_le hσ) hs₀ hQ₀ hs₁ hQ₁ he hf Z
        have hy : |W₀ π Z-C| ≤ B+C := by
          rw [sub_eq_add_neg]
          exact (abs_add_le _ _).trans (by rw [abs_neg,abs_of_nonneg hC₀]; exact add_le_add hz le_rfl)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hy _
      _ = _ := by simp
  have hvar : (𝔼 Z : MonicDegK K a, (X Z-1)^2) ≤ (B+C)^2/((Axes.card:ℝ)*C^2) := by
    have hEq := compactLow_unmasked_variance (ρ := ρ) (σ := σ) Axes hAxes
      (fun p hp => ⟨(hP p hp).1,(hP p hp).2.1⟩) hr hm hM hD hρ hσ hne hfit hC e f
    change (𝔼 Z : MonicDegK K a, (X Z-1)^2) =
      (∑ π ∈ Axes, 𝔼 Z : MonicDegK K a, (W₀ π Z-C)^2) / ((Axes.card:ℝ)*C)^2 at hEq
    rw [hEq]
    exact (div_le_div_of_nonneg_right hdiag (sq_nonneg _)).trans_eq (by field_simp)
  calc
    _ ≤ 𝔼 Z : MonicDegK K a, (2*(X Z-1)^2 + 2*(X Z-Y Z)^2) := by
      apply expect_le_expect
      intro z _
      change (Y z-1)^2 ≤ 2*(X z-1)^2 + 2*(X z-Y z)^2
      nlinarith only [sq_nonneg ((X z-1)+(X z-Y z))]
    _ = 2*(𝔼 Z : MonicDegK K a, (X Z-1)^2) + 2*(𝔼 Z : MonicDegK K a, (X Z-Y Z)^2) := by
      simp only [expect_add_distrib,← mul_expect]
    _ ≤ _ := (add_le_add (mul_le_mul_of_nonneg_left hvar (by norm_num))
      (mul_le_mul_of_nonneg_left hm' (by norm_num))).trans_eq (by ring)


end
end SuperPolyChar2.Part63
