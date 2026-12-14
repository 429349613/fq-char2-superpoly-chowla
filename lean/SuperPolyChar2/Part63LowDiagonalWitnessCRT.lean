import SuperPolyChar2.Part63AxisFibers
import SuperPolyChar2.Part63ConductorCongruence
import SuperPolyChar2.Part63S85AxisCornerContract
import SuperPolyChar2.Part63LowDiagonalEndpoints
import SuperPolyChar2.Part33aSelberg1DApModQ

/-! Exact low-diagonal two-witness weight, prior to imposing the
h-unit gate or removing the axes that divide the long cofactors.
The matched axes use square translations on Z; counting witnesses
takes place in the linear coordinates on the row and column. -/

namespace SuperPolyChar2.Part63
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A Part32a
open scoped Classical BigOperators
noncomputable section
variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK

omit [Fintype K] in
private theorem compactLow_affine_dvd {P L : K[X]} (hc : IsCoprime L P) (e : K[X]) :
    ∃ b : K[X], ∀ X : K[X], P ∣ L*X+e ↔ P ∣ X+b := by
  obtain ⟨a,b,h⟩ := hc
  refine ⟨a*e,?_⟩
  intro X
  constructor
  · intro hx
    have he : X + a*e = a*(L*X+e)+P*(b*X) := by linear_combination -X*h
    rw [he]
    exact dvd_add (dvd_mul_of_dvd_right hx _) (dvd_mul_right ..)
  · intro hx
    have he : L*X+e = L*(X+a*e)+P*(b*e) := by linear_combination -e*h
    rw [he]
    exact dvd_add (dvd_mul_of_dvd_right hx _) (dvd_mul_right ..)

omit [Fintype K] in
private theorem compactLow_two_witness_residue {P Q L N : K[X]}
    (hpq : IsCoprime P Q) (hp : IsCoprime L P) (hq : IsCoprime N Q) (e f : K[X]) :
    ∃ b : K[X], ∀ X : K[X], (P ∣ L*X+e ∧ Q ∣ N*X+f) ↔ P*Q ∣ X+b := by
  obtain ⟨c,hc⟩ := compactLow_affine_dvd hp e
  obtain ⟨d,hd⟩ := compactLow_affine_dvd hq f
  have he₀ := hpq
  obtain ⟨a,b,he⟩ := he₀
  let z := a*P*d+b*Q*c
  have h₀ : z = c+P*(a*(d-c)) := by dsimp only [z]; linear_combination c*he
  have h₁ : z = d+Q*(b*(c-d)) := by dsimp only [z]; linear_combination d*he
  refine ⟨z,?_⟩
  intro X
  rw [hc,hd]
  constructor
  · rintro ⟨hP,hQ⟩
    apply hpq.mul_dvd
    · rw [h₀,← add_assoc]
      exact dvd_add hP (dvd_mul_right ..)
    · rw [h₁,← add_assoc]
      exact dvd_add hQ (dvd_mul_right ..)
  · intro h
    have hP : P ∣ X+z := (dvd_mul_right P Q).trans h
    have hQ : Q ∣ X+z := (dvd_mul_left Q P).trans h
    constructor
    · rw [h₀,← add_assoc] at hP
      simpa using dvd_sub hP (dvd_mul_right P (a*(d-c)))
    · rw [h₁,← add_assoc] at hQ
      simpa using dvd_sub hQ (dvd_mul_right Q (b*(c-d)))

theorem compactLow_two_witness_CRT {m : ℕ} {P Q L N : K[X]}
    (hmP : P.Monic) (hmQ : Q.Monic)
    (hpq : IsCoprime P Q) (hp : IsCoprime L P) (hq : IsCoprime N Q)
    (hfit : P.natDegree+Q.natDegree ≤ m) (e f : K[X]) :
    (𝔼 x : degreeLT K m, if P ∣ L*x.val+e ∧ Q ∣ N*x.val+f then (1:ℝ) else 0) =
      1/(qK K:ℝ)^(P.natDegree+Q.natDegree) := by
  obtain ⟨b,hb⟩ := compactLow_two_witness_residue hpq hp hq e f
  simp only [hb,expect_eq_sum_div_card,← sum_filter,sum_const,nsmul_eq_mul,mul_one,card_univ]
  have hPQm := hmP.mul hmQ
  have hPQn := hmP.natDegree_mul hmQ
  have hh := Part33a.card_degreeLTK_ap_dvd (N := m) (C := b) hPQm
    (isCoprime_one_left : IsCoprime (1 : K[X]) (P*Q)) (by omega)
  simp only [one_mul,hPQn] at hh
  rw [hh,card_degreeLTK]
  push_cast
  have hq : (0:ℝ) < qK K := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  have hpow : (qK K:ℝ)^m =
      (qK K:ℝ)^(m-(P.natDegree+Q.natDegree))*(qK K:ℝ)^(P.natDegree+Q.natDegree) := by
    rw [← pow_add,Nat.sub_add_cancel hfit]
  rw [hpow]
  field_simp

/-- The witness pool excludes P∣DM, not P∣h. -/
def compactLowWitnessPool (ρ : ℕ) (D M : K[X]) : Finset K[X] :=
  lowDiagonalWitnessSet (monicIrredFinsetK K ρ) D M

def compactLowWitnessCount (S : Finset K[X]) (F : K[X]) : ℝ :=
  ∑ P ∈ S, if P ∣ F then 1 else 0

def compactLowWitnessDensity (ρ : ℕ) (D M : K[X]) : ℝ :=
  ((compactLowWitnessPool ρ D M).card:ℝ)/(qK K:ℝ)^ρ

theorem compactLowWitnessPool_spec {P D M : K[X]} {ρ : ℕ} :
    P ∈ compactLowWitnessPool ρ D M ↔
      P.Monic ∧ Irreducible P ∧ P.natDegree = ρ ∧ ¬ P ∣ D*M := by
  rw [compactLowWitnessPool,mem_lowDiagonalWitnessSet,mem_monicIrredFinsetK]
  tauto

omit [Fintype K] in
private theorem compactLow_witness_slope_coprime {P L Δ D M : K[X]} (hp : Irreducible P)
    (hP : ¬ P ∣ D*M) (hL : L ∣ D*M) (hΔ : Δ ≠ 0) (hg : Δ.natDegree < P.natDegree) :
    IsCoprime (L*Δ) P := by
  apply IsCoprime.symm
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  rcases hp.prime.dvd_or_dvd h with h | h
  · exact hP (h.trans hL)
  · exact (not_le_of_gt hg) (natDegree_le_of_dvd h hΔ)

/-- Exact low-diagonal witness density on a *linear* label fibre. No
field-linearity is claimed for the square translations in the original
Z coordinate. Offsets e,f are entirely unrestricted. -/
theorem compactLow_pair_label_expect {m ρ σ : ℕ} {D M L N Δ : K[X]}
    (hL : L ∣ D*M) (hN : N ∣ D*M) (hΔ : Δ ≠ 0) (hρ : Δ.natDegree < ρ)
    (hσ : Δ.natDegree < σ) (hne : ρ ≠ σ) (hfit : ρ+σ ≤ m) (e f : K[X]) :
    (𝔼 x : degreeLT K m,
      (compactLowWitnessCount (compactLowWitnessPool ρ D M) (L*Δ*x.val+e)) *
      (compactLowWitnessCount (compactLowWitnessPool σ D M) (N*Δ*x.val+f))) =
        compactLowWitnessDensity ρ D M * compactLowWitnessDensity σ D M := by
  let S := compactLowWitnessPool ρ D M
  let T := compactLowWitnessPool σ D M
  have hs :
      (𝔼 x : degreeLT K m, compactLowWitnessCount S (L*Δ*x.val+e) *
        compactLowWitnessCount T (N*Δ*x.val+f)) =
          ∑ P ∈ S, ∑ Q ∈ T, 𝔼 x : degreeLT K m,
            if P ∣ L*Δ*x.val+e ∧ Q ∣ N*Δ*x.val+f then (1:ℝ) else 0 := by
    unfold compactLowWitnessCount
    simp only [sum_mul_sum,expect_sum_comm]
    apply sum_congr rfl
    intro P _
    apply sum_congr rfl
    intro Q _
    apply expect_congr rfl
    intro X _
    by_cases hP : P ∣ L*Δ*X.val+e <;> by_cases hQ : Q ∣ N*Δ*X.val+f <;> simp [hP,hQ]
  calc
    _ = _ := hs
    _ = ∑ P ∈ S, ∑ Q ∈ T, 1/(qK K:ℝ)^(ρ+σ) := by
      apply sum_congr rfl
      intro P hp
      apply sum_congr rfl
      intro Q hq
      obtain ⟨hmP,hP,hdP,hPd⟩ := compactLowWitnessPool_spec.mp hp
      obtain ⟨hmQ,hQ,hdQ,hQd⟩ := compactLowWitnessPool_spec.mp hq
      have hc : IsCoprime P Q := hP.coprime_iff_not_dvd.mpr fun h =>
        hne (hdP.symm.trans ((congrArg natDegree
          (eq_of_monic_of_associated hmP hmQ (hP.associated_of_dvd hQ h))).trans hdQ))
      rw [compactLow_two_witness_CRT hmP hmQ hc
        (compactLow_witness_slope_coprime hP hPd hL hΔ (hdP ▸ hρ))
        (compactLow_witness_slope_coprime hQ hQd hN hΔ (hdQ ▸ hσ))
        (by omega) e f,hdP,hdQ]
    _ = _ := by
      simp only [sum_const,nsmul_eq_mul,compactLowWitnessDensity]
      rw [pow_add,div_mul_div_comm]
      simp only [mul_one,← mul_div_assoc]
      rfl

private theorem compactLow_axisDet_deg_lt [CharP K 2] {π τ : K[X]} {r : ℕ}
    (hr : 0<r) (hπ : π.natDegree = r) (hτ : τ.natDegree = r) :
    (axisDet π τ).natDegree < r := by
  have hd : axisDet π τ = split1K (π*τ) := (axisD_eq π τ).symm
  rw [hd]
  by_cases hz : split1K (π*τ) = 0
  · simpa only [hz,Polynomial.natDegree_zero] using hr
  by_contra! hbig
  have hprod := Polynomial.natDegree_mul_le (p := π) (q := τ)
  have hzero : (split1K (π*τ)).coeff (split1K (π*τ)).natDegree = 0 := by
    rw [coeff_split1K,Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),map_zero]
  rw [Polynomial.coeff_natDegree] at hzero
  exact (Polynomial.leadingCoeff_ne_zero.mpr hz) hzero

/-- The actual two-conductor count on a common odd coordinate U. -/
def compactLowConductorWitness [CharP K 2] (ρ σ : ℕ)
    (D M s₀ Q₀ a₀ s₁ Q₁ a₁ π U : K[X]) : ℝ :=
  compactLowWitnessCount (compactLowWitnessPool ρ D M) (longConductor π s₀ Q₀ a₀ U) *
    compactLowWitnessCount (compactLowWitnessPool σ D M) (longConductor π s₁ Q₁ a₁ U)

/-- This is the actual label mass for C_i=s_i Q_i U+∂₁(πQ_i e_i).
The square translation geometry does not occur inside CRT. -/
theorem compactLow_conductor_label_expect [CharP K 2] {m ρ σ : ℕ}
    {D M s₀ Q₀ s₁ Q₁ Δ : K[X]}
    (hM : M = s₀^2*Q₀) (hD : D = s₁^2*Q₁)
    (hΔ : Δ ≠ 0) (hρ : Δ.natDegree < ρ) (hσ : Δ.natDegree < σ)
    (hne : ρ ≠ σ) (hfit : ρ+σ ≤ m) (π a₀ a₁ U : K[X]) :
    (𝔼 x : degreeLT K m,
      compactLowConductorWitness ρ σ D M s₀ Q₀ a₀ s₁ Q₁ a₁ π (U+Δ*x.val)) =
        compactLowWitnessDensity ρ D M * compactLowWitnessDensity σ D M := by
  have hL : s₀*Q₀ ∣ D*M := ⟨D*s₀,by rw [hM]; ring⟩
  have hN : s₁*Q₁ ∣ D*M := ⟨s₁*M,by rw [hD]; ring⟩
  calc
    _ = 𝔼 x : degreeLT K m,
        (compactLowWitnessCount (compactLowWitnessPool ρ D M)
          ((s₀*Q₀)*Δ*x.val+(s₀*Q₀*U+axisD (π*Q₀) a₀))) *
        (compactLowWitnessCount (compactLowWitnessPool σ D M)
          ((s₁*Q₁)*Δ*x.val+(s₁*Q₁*U+axisD (π*Q₁) a₁))) := by
      apply expect_congr rfl
      intro X _
      simp only [compactLowConductorWitness,longConductor]
      rw [show s₀*Q₀*(U+Δ*X.val)+axisD (π*Q₀) a₀ =
        s₀*Q₀*Δ*X.val+(s₀*Q₀*U+axisD (π*Q₀) a₀) by ring,
        show s₁*Q₁*(U+Δ*X.val)+axisD (π*Q₁) a₁ =
        s₁*Q₁*Δ*X.val+(s₁*Q₁*U+axisD (π*Q₁) a₁) by ring]
    _ = _ := compactLow_pair_label_expect hL hN hΔ hρ hσ hne hfit _ _

/-- The symbol 𝔼 on Z is always the original full qᵃ normalization,
not the smaller unit-gated sample or either of the affine labels. -/
theorem compactLow_full_expect (a : ℕ) (f : MonicDegK K a → ℝ) :
    (𝔼 Z : MonicDegK K a, f Z) = (∑ Z : MonicDegK K a, f Z)/(qK K:ℝ)^a := by
  rw [expect_eq_sum_div_card,card_univ,card_monicDegK,Nat.cast_pow]

/-- The true low-diagonal double witness has exact unmasked average
p₀p₁ on each axis and zero off-diagonal centered covariance on all Z.
The labels are supplied by the proven bijection with
Z=Z_l+τ x²+π y², not postulated independent directions. -/
theorem compactLow_full_axis_pair [CharP K 2] {a m r ρ σ : ℕ}
    {π τ D M s₀ Q₀ s₁ Q₁ : K[X]}
    (hp : IsMonicOfDegree π r) (ht : IsMonicOfDegree τ r)
    (hπ : Irreducible π) (hτ : Irreducible τ) (hpτ : π ≠ τ)
    (hr : 0 < r) (hm : r+2*m = a+1)
    (hM : M = s₀^2*Q₀) (hD : D = s₁^2*Q₁)
    (hρ : r ≤ ρ) (hσ : r ≤ σ) (hne : ρ ≠ σ) (hfit : ρ+σ ≤ m)
    (a₀ a₁ : K[X]) :
    let F π U := compactLowConductorWitness ρ σ D M s₀ Q₀ a₀ s₁ Q₁ a₁ π U
    let C := compactLowWitnessDensity ρ D M * compactLowWitnessDensity σ D M
    (𝔼 Z : MonicDegK K a, F π (axisD π Z.val)) = C ∧
    (𝔼 Z : MonicDegK K a, F τ (axisD τ Z.val)) = C ∧
    (𝔼 Z : MonicDegK K a, (F π (axisD π Z.val)-C) * (F τ (axisD τ Z.val)-C)) = 0 := by
  intro F C
  obtain ⟨_,hcov⟩ := axisD_matched_covariance hp ht hπ hτ hpτ hr hm
  have hΔ := axisDet_ne_zero_of_monic_irred_ne hp.monic hπ ht.monic hτ hpτ
  have hd := compactLow_axisDet_deg_lt hr hp.natDegree_eq ht.natDegree_eq
  have hu : (univ : Finset (degreeLT K m)).Nonempty := ⟨0,mem_univ _⟩
  have hz : (univ : Finset (MonicDegK K a)).Nonempty :=
    ⟨⟨X^a,(monic_X (R := K)).pow _,by simp⟩,mem_univ _⟩
  have hlabel (p U : K[X]) :
      (𝔼 x : degreeLT K m, (F p (U+axisDet π τ*x.val)-C)) = 0 := by
    rw [expect_sub_distrib,expect_const hu]
    unfold F C
    rw [compactLow_conductor_label_expect hM hD hΔ (hd.trans_le hρ)
      (hd.trans_le hσ) hne hfit,sub_self]
  have hcπ (g : K[X] → ℝ) :
      (𝔼 Z : MonicDegK K a, (F π (axisD π Z.val)-C) * (g (axisD τ Z.val)-C)) = 0 := by
    rw [hcov]
    apply expect_eq_zero
    intro l _
    rw [hlabel,zero_mul]
  have hcτ (f : K[X] → ℝ) :
      (𝔼 Z : MonicDegK K a, (f (axisD π Z.val)-C) * (F τ (axisD τ Z.val)-C)) = 0 := by
    rw [hcov]
    apply expect_eq_zero
    intro l _
    rw [hlabel,mul_zero]
  have hc1 : C+1-C=1 := by ring
  refine ⟨?_,?_,hcπ (F τ)⟩
  · have h := hcπ (fun _ => C+1)
    rw [show (𝔼 Z : MonicDegK K a, (F π (axisD π Z.val)-C)*(C+1-C)) =
      (𝔼 Z : MonicDegK K a, F π (axisD π Z.val))-C by
      simp only [hc1,mul_one,expect_sub_distrib, expect_const hz]] at h
    exact sub_eq_zero.mp h
  · have h := hcτ (fun _ => C+1)
    rw [show (𝔼 Z : MonicDegK K a, (C+1-C)*(F τ (axisD τ Z.val)-C)) =
      (𝔼 Z : MonicDegK K a, F τ (axisD τ Z.val))-C by
      simp only [hc1,one_mul,expect_sub_distrib, expect_const hz]] at h
    exact sub_eq_zero.mp h

omit [Fintype K] in
/-- P4: D=1 and deg h<deg M produce the valid offset b₀=0. -/
theorem compactLow_right_row_zero [CharP K 2] {M h : K[X]}
    (hM : M.Monic) (hd : h.degree < M.degree) :
    h %ₘ M = h ∧ ((1 : K[X])*(h %ₘ M)+h) /ₘ M = 0 := by
  exact ⟨(modByMonic_eq_self_iff hM).mpr hd,(lowDiagonal_left_one_exact_charTwo hM hd).2⟩


/-- Only the actual diagonal survives the unmasked variance. This is an
identity on all monic Z and all fixed distinct prime axes in the pool,
before any h-unit or π∤AB restriction. -/
theorem compactLow_unmasked_variance [CharP K 2] {a m r ρ σ : ℕ}
    {D M s₀ Q₀ s₁ Q₁ : K[X]} (Axes : Finset K[X]) (hAxes : Axes.Nonempty)
    (hP : ∀ π ∈ Axes, IsMonicOfDegree π r ∧ Irreducible π)
    (hr : 0 < r) (hm : r+2*m = a+1)
    (hM : M = s₀^2*Q₀) (hD : D = s₁^2*Q₁)
    (hρ : r ≤ ρ) (hσ : r ≤ σ) (hne : ρ ≠ σ) (hfit : ρ+σ ≤ m)
    (hC : compactLowWitnessDensity ρ D M * compactLowWitnessDensity σ D M ≠ 0)
    (a₀ a₁ : K[X]) :
    let W (π : K[X]) (Z : MonicDegK K a) :=
      compactLowConductorWitness ρ σ D M s₀ Q₀ a₀ s₁ Q₁ a₁ π (axisD π Z.val)
    let C := compactLowWitnessDensity ρ D M * compactLowWitnessDensity σ D M
    (𝔼 Z : MonicDegK K a, (axisWitness Axes C W Z-1)^2) =
      (∑ π ∈ Axes, 𝔼 Z : MonicDegK K a, (W π Z-C)^2) / ((Axes.card:ℝ)*C)^2 := by
  intro W C
  rw [axisWitness_variance Axes univ C W hAxes hC]
  have hzero : (∑ π ∈ Axes, ∑ τ ∈ Axes.erase π, 𝔼 Z : MonicDegK K a,
      (W π Z-C)*(W τ Z-C)) = 0 := by
    apply sum_eq_zero
    intro π hπ
    apply sum_eq_zero
    intro τ hτ
    obtain ⟨hnτ,hτ⟩ := mem_erase.mp hτ
    have h := compactLow_full_axis_pair (hP π hπ).1 (hP τ hτ).1
      (hP π hπ).2 (hP τ hτ).2 hnτ.symm hr hm hM hD hρ hσ hne hfit a₀ a₁
    exact h.2.2
  rw [hzero,add_zero]


end
end SuperPolyChar2.Part63
