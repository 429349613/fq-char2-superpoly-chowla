import SuperPolyChar2.Part64LowTraceAxes
import SuperPolyChar2.Part63LowDiagonalWitnessMask

/-!
# Actual masked variance on the opposite-parity low diagonal

The CRT calculation sees the actual affine conductor `longConductor`
on both rows. Its degree cap uses the monic odd row and the nonmonic
even row whose degree is certified by the trace restriction. The
cofactor mask is imposed on the true product, not on a proxy row.
-/
namespace SuperPolyChar2.Part64
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part32a Part63
open scoped Classical BigOperators
noncomputable section
attribute [local instance] fintypeMonicDegK
variable {K : Type*} [Field K] [Fintype K]

private theorem allowed_witness_count_le {ρ : ℕ} {F D M : K[X]}
    (hρ : 0<ρ) (hF : F≠0) :
    |compactLowWitnessCount (compactLowWitnessPool ρ D M) F| ≤
      ((F.natDegree/ρ:ℕ):ℝ) := by
  let T := (compactLowWitnessPool ρ D M).filter (·∣F)
  have he : compactLowWitnessCount (compactLowWitnessPool ρ D M) F = (T.card:ℝ) := by
    unfold compactLowWitnessCount
    rw [← sum_filter]
    simp only [T,sum_const,nsmul_eq_mul,mul_one]
  rw [he, abs_of_nonneg (by positivity)]
  have hsub : T ⊆ (monicIrredFinsetK K ρ).filter (·∣F) := by
    intro P hP
    obtain ⟨hp,hd⟩ := mem_filter.mp hP
    obtain ⟨pm,pi,pd,_⟩ := compactLowWitnessPool_spec.mp hp
    exact mem_filter.mpr ⟨mem_monicIrredFinsetK_iff.mpr ⟨pm,pi,pd⟩,hd⟩
  exact_mod_cast (card_le_card hsub).trans (Part33a.card_irred_dvd_le hF hρ)

/-- This is the actual raw count used before multiplication by the
indicator that the axis divides neither cofactor. -/
theorem goldbachLow_two_conductor_raw_cap [CharP K 2] {a r k ρ σ : ℕ}
    {π D M s₀ Q₀ e s₁ Q₁ f : K[X]} (hπ : IsMonicOfDegree π r)
    (ht : coeffTrace π ≠ lowForbiddenTrace Q₁ f) (hk : r+a=2*k+1)
    (hρ : 0<ρ) (hσ : 0<σ)
    (hs₀ : s₀.Monic) (hQ₀ : Q₀.Monic) (hs₁ : s₁.Monic) (hQ₁ : Q₁.Monic)
    (he : e.degree < ((2*s₀.natDegree+Q₀.natDegree+a:ℕ):WithBot ℕ))
    (hf : f.IsMonicOfDegree (2*s₁.natDegree+Q₁.natDegree+a+1))
    (Z : MonicDegK K a) :
    |compactLowRawValue ρ σ D M s₀ Q₀ e s₁ Q₁ f π Z| ≤
      compactLowWitnessCap k ρ σ s₀ Q₀ s₁ Q₁ := by
  have hZ : IsMonicOfDegree Z.val a := ⟨Z.property.2,Z.property.1⟩
  have hπZ := axisD_monic_and_deg_of_odd_prod hπ.monic Z.property.1
    ((hπ.mul hZ).natDegree_eq.trans hk)
  let U : MonicDegK K k := ⟨axisD π Z.val,hπZ.1,hπZ.2.1⟩
  have h0 := compact_axis_conductor_degree hs₀ hQ₀ hπ U hk he
  obtain ⟨h1, hd1, _⟩ := goldbachLow_even_conductor hπ hs₁ hQ₁ hf hk ht U
  unfold compactLowRawValue compactLowConductorWitness compactLowWitnessCap
  rw [abs_mul]
  exact mul_le_mul
    ((allowed_witness_count_le hρ h0.monic.ne_zero).trans_eq (by rw [h0.natDegree_eq]))
    ((allowed_witness_count_le hσ h1).trans_eq (by rw [hd1]))
    (abs_nonneg _) (by positivity)

/-- Jensen for the actual exceptional events. This only uses their
individual incidence, and pays no number of simultaneous CRT classes. -/
private theorem mask_difference_sq {I X : Type*} (A : Finset I) (S : Finset X)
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
  have hg (i : I) (hi : i∈A) : (𝔼 x ∈ S,(g i x)^2) ≤ B^2*δ := by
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

theorem goldbachLow_actual_mask_error [CharP K 2] {a r k ρ σ : ℕ}
    {D M s₀ Q₀ e s₁ Q₁ f : K[X]} (Axes : Finset K[X]) (hAxes : Axes.Nonempty)
    (hP : ∀ π∈Axes, IsMonicOfDegree π r ∧ Irreducible π ∧ ¬π∣D*M ∧
      coeffTrace π ≠ lowForbiddenTrace Q₁ f)
    (hr : r≤a) (hk : r+a=2*k+1) (hρ : 0<ρ) (hσ : 0<σ)
    (hs₀ : s₀.Monic) (hQ₀ : Q₀.Monic) (hs₁ : s₁.Monic) (hQ₁ : Q₁.Monic)
    (he : e.degree < ((2*s₀.natDegree+Q₀.natDegree+a:ℕ):WithBot ℕ))
    (hf : f.IsMonicOfDegree (2*s₁.natDegree+Q₁.natDegree+a+1)) :
    let C := compactLowWitnessDensity ρ D M * compactLowWitnessDensity σ D M
    let B := compactLowWitnessCap k ρ σ s₀ Q₀ s₁ Q₁
    (𝔼 Z : MonicDegK K a,
      (axisWitness Axes C (compactLowRawValue ρ σ D M s₀ Q₀ e s₁ Q₁ f) Z -
      axisWitness Axes C (compactLowMaskedValue ρ σ D M s₀ Q₀ e s₁ Q₁ f) Z)^2) ≤
      2*B^2/(C^2*(qK K:ℝ)^r) := by
  intro C B
  have h := mask_difference_sq Axes (univ : Finset (MonicDegK K a)) hAxes
    (fun π Z => π ∣ (M*Z.val+e)*(D*Z.val+f)) (compactLowRawValue ρ σ D M s₀ Q₀ e s₁ Q₁ f) C
    (B := B) (fun p hp z _ =>
      goldbachLow_two_conductor_raw_cap (hP p hp).1 (hP p hp).2.2.2 hk hρ hσ
        hs₀ hQ₀ hs₁ hQ₁ he hf z)
    (fun p hp => compactLow_axis_mask_prob (hP p hp).1 (hP p hp).2.1 (hP p hp).2.2.1 hr)
  exact h.trans_eq (by ring)

/-- The actual opposite-parity variance uses exactly the same CRT
off-diagonal as the equal-degree proof and the new degree cap. -/
theorem goldbachLow_actual_masked_variance [CharP K 2] {a m r k ρ σ : ℕ}
    {D M s₀ Q₀ e s₁ Q₁ f : K[X]} (Axes : Finset K[X]) (hAxes : Axes.Nonempty)
    (hP : ∀ π∈Axes, IsMonicOfDegree π r ∧ Irreducible π ∧ ¬π∣D*M ∧
      coeffTrace π ≠ lowForbiddenTrace Q₁ f)
    (hr : 0<r) (hra : r≤a) (hm : r+2*m=a+1) (hk : r+a=2*k+1)
    (hρ : r≤ρ) (hσ : r≤σ) (hne : ρ≠σ) (hfit : ρ + σ ≤ m)
    (hs₀ : s₀.Monic) (hQ₀ : Q₀.Monic) (hs₁ : s₁.Monic) (hQ₁ : Q₁.Monic)
    (hM : M=s₀^2*Q₀) (hD : D=s₁^2*Q₁)
    (he : e.degree < ((2*s₀.natDegree+Q₀.natDegree+a:ℕ):WithBot ℕ))
    (hf : f.IsMonicOfDegree (2*s₁.natDegree+Q₁.natDegree+a+1))
    (hC : compactLowWitnessDensity ρ D M*compactLowWitnessDensity σ D M≠0) :
    let C := compactLowWitnessDensity ρ D M*compactLowWitnessDensity σ D M
    let B := compactLowWitnessCap k ρ σ s₀ Q₀ s₁ Q₁
    (𝔼 Z : MonicDegK K a,
      (axisWitness Axes C (compactLowMaskedValue ρ σ D M s₀ Q₀ e s₁ Q₁ f) Z-1)^2) ≤
      2*(B+C)^2/((Axes.card:ℝ)*C^2) + 4*B^2/(C^2*(qK K:ℝ)^r) := by
  intro C B
  let W₀ := compactLowRawValue (a := a) ρ σ D M s₀ Q₀ e s₁ Q₁ f
  let W := compactLowMaskedValue (a := a) ρ σ D M s₀ Q₀ e s₁ Q₁ f
  let X := axisWitness Axes C W₀
  let Y := axisWitness Axes C W
  have hCard : (0:ℝ) < Axes.card := by exact_mod_cast (card_pos.mpr hAxes)
  have hC₀ : 0 ≤ C := by unfold C compactLowWitnessDensity; positivity
  have hcne : C ≠ 0 := hC
  have hm' : (𝔼 Z : MonicDegK K a, (X Z-Y Z)^2) ≤ 2*B^2/(C^2*(qK K:ℝ)^r) :=
    goldbachLow_actual_mask_error Axes hAxes hP hra hk (hr.trans_le hρ) (hr.trans_le hσ)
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
        have hz : |W₀ π Z| ≤ B :=
          goldbachLow_two_conductor_raw_cap (hP π hπ).1 (hP π hπ).2.2.2 hk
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


/-- The unrestricted physical marked-witness pool already has density
at least 1/(4s), since it contains a P5 pool. Its defining exclusion
stays DM, even though the outer axes exclude DMH. -/
theorem goldbachLow_witness_density_lower {s : ℕ} (hs : 7 ≤ s) {D M : K[X]}
    (hDM : D*M≠0) (hsize : 8*(D*M).natDegree ≤ qK K^s) :
    (1:ℝ)/(4*(s:ℝ)) ≤ compactLowWitnessDensity s D M := by
  have hG := (goldbachLow_axes_lower (K:=K) (Q:=(1:K[X])) (b:=1) hs hDM hsize).2
  have hsub : goldbachLowAxes s (1:K[X]) 1 (D*M) ⊆ compactLowWitnessPool s D M := by
    intro P hP
    obtain ⟨pm, pi, hnot, _⟩ := goldbachLow_axes_stats hP
    exact compactLowWitnessPool_spec.mpr ⟨pm.monic,pi,pm.natDegree_eq,hnot⟩
  have hcount : qK K^s ≤ 4*(s*(compactLowWitnessPool s D M).card) :=
    hG.trans (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left s (card_le_card hsub)))
  have hcount' :
      (qK K:ℝ)^s ≤ 4*((s:ℝ)*(compactLowWitnessPool s D M).card) := by exact_mod_cast hcount
  have sp : (0:ℝ)<s := by exact_mod_cast (show 0<s by omega)
  rw [compactLowWitnessDensity]
  have qp : 0<(qK K:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K))
  apply (div_le_div_iff₀ (by positivity : 0<4*(s:ℝ)) (pow_pos qp _)).mpr
  convert hcount' using 1 <;> ring

/-- Variance on the actual fixed trace-restricted axis pool. Both its
size and the positive normalizer of the two inner witness pools are
proved, not extra inputs. -/
theorem goldbachLow_fixed_axes_masked_variance [CharP K 2] {a m r k ρ σ : ℕ}
    {H D M s₀ Q₀ e s₁ Q₁ f : K[X]} (hH : H≠0) (hr : 7≤r)
    (hsize : 8*(D*M*H).natDegree ≤ qK K^r)
    (hra : r≤a) (hm : r+2*m=a+1) (hk : r+a=2*k+1)
    (hρ : r≤ρ) (hσ : r≤σ) (hne : ρ≠σ) (hfit : ρ + σ ≤ m)
    (hs₀ : s₀.Monic) (hQ₀ : Q₀.Monic) (hs₁ : s₁.Monic) (hQ₁ : Q₁.Monic)
    (hM : M=s₀^2*Q₀) (hD : D=s₁^2*Q₁)
    (he : e.degree < ((2*s₀.natDegree+Q₀.natDegree+a:ℕ):WithBot ℕ))
    (hf : f.IsMonicOfDegree (2*s₁.natDegree+Q₁.natDegree+a+1)) :
    let A := goldbachLowAxes r Q₁ f (D*M*H)
    let C := compactLowWitnessDensity ρ D M*compactLowWitnessDensity σ D M
    let B := compactLowWitnessCap k ρ σ s₀ Q₀ s₁ Q₁
    (𝔼 Z : MonicDegK K a,
      (axisWitness A C (compactLowMaskedValue ρ σ D M s₀ Q₀ e s₁ Q₁ f) Z-1)^2) ≤
      (8*(r:ℝ)*(B+C)^2+4*B^2)/(C^2*(qK K:ℝ)^r) := by
  intro A C B
  have qr : 0<r := by omega
  have hDM : D*M ≠ 0 := by
    rw [hD,hM]
    exact (((hs₁.pow _).mul hQ₁).mul ((hs₀.pow _).mul hQ₀)).ne_zero
  have hdv : (D*M).natDegree ≤ (D*M*H).natDegree :=
    natDegree_le_of_dvd (dvd_mul_right (D*M) H) (mul_ne_zero hDM hH)
  have hs0 : 8*(D*M).natDegree ≤ qK K^r := (Nat.mul_le_mul_left 8 hdv).trans hsize
  have hd (s : ℕ) (hrS : r ≤ s) : 0<compactLowWitnessDensity s D M := by
    have hsp : (0:ℝ)<s := by exact_mod_cast (show 0<s by omega)
    have hsz := hs0.trans (Nat.pow_le_pow_right (Fintype.card_pos (α:=K)) hrS)
    exact (show (0:ℝ)<1/(4*(s:ℝ)) by positivity).trans_le
      (goldbachLow_witness_density_lower (hr.trans hrS) hDM hsz)
  have hCp : 0<C := mul_pos (hd ρ hρ) (hd σ hσ)
  have hA : A.Nonempty ∧ qK K^r ≤ 4*(r*A.card) := goldbachLow_axes_lower hr (mul_ne_zero hDM hH) hsize
  have hAi : (0:ℝ)<A.card := by exact_mod_cast card_pos.mpr hA.1
  have haP (π) (hπ : π∈A) :
      IsMonicOfDegree π r ∧ Irreducible π ∧ ¬π∣D*M ∧
        coeffTrace π≠lowForbiddenTrace Q₁ f := by
    obtain ⟨pm,pi,hnot,ht⟩ := goldbachLow_axes_stats hπ
    exact ⟨pm,pi,fun h => hnot (h.trans (dvd_mul_right (D*M) H)),ht⟩
  have hva := goldbachLow_actual_masked_variance A hA.1 haP qr hra hm hk hρ hσ hne hfit
    hs₀ hQ₀ hs₁ hQ₁ hM hD he hf hCp.ne'
  have hAi' : (qK K:ℝ)^r ≤ 4*((r:ℝ)*A.card) := by exact_mod_cast hA.2
  have hdg : 2*(B+C)^2/((A.card:ℝ)*C^2) ≤
      8*(r:ℝ)*(B+C)^2/(C^2*(qK K:ℝ)^r) := by
    have qp : 0<(qK K:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K))
    apply (div_le_div_iff₀ (mul_pos hAi (pow_pos hCp _))
      (mul_pos (pow_pos hCp _) (pow_pos qp _))).mpr
    convert mul_le_mul_of_nonneg_left hAi' (show 0≤2*(B+C)^2*C^2 by positivity) using 1 <;> ring
  refine hva.trans ?_
  rw [add_div]
  exact add_le_add hdg le_rfl


end
end SuperPolyChar2.Part64

#print axioms SuperPolyChar2.Part64.goldbachLow_two_conductor_raw_cap
#print axioms SuperPolyChar2.Part64.goldbachLow_actual_mask_error
#print axioms SuperPolyChar2.Part64.goldbachLow_actual_masked_variance

#print axioms SuperPolyChar2.Part64.goldbachLow_witness_density_lower
#print axioms SuperPolyChar2.Part64.goldbachLow_fixed_axes_masked_variance
