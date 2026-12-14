
import SuperPolyChar2.Part63CompactLongAxis
import SuperPolyChar2.Part63LowDiagonalWitnessCRT

/-! A deterministic choice of low-diagonal witness degrees and a
quantitative cardinal lower bound for the actual, pruned pools.
The ρ-witnesses are not pruned by h. -/
namespace SuperPolyChar2.Part63
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical BigOperators
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

theorem compactLow_witness_card_lower {r : ℕ} {D M : K[X]} (hDM : D*M ≠ 0)
    (hr : 0 < r) (hSize : 4*(D*M).natDegree ≤ qK K^r) :
    qK K^r ≤ 4*(r*(compactLowWitnessPool r D M).card) := by
  have hEq : compactLowWitnessPool r D M =
      (monicIrredFinsetK K r).filter (fun P => ¬ P ∣ D*M) := by
    ext P
    rw [compactLowWitnessPool_spec,mem_filter,mem_monicIrredFinsetK]
    tauto
  rw [hEq]
  exact compact_axis_layer_lower hDM hr hSize

theorem compactLow_witness_density_lower {r : ℕ} {D M : K[X]} (hDM : D*M ≠ 0)
    (hr : 0 < r) (hSize : 4*(D*M).natDegree ≤ qK K^r) :
    1 ≤ (4*(r:ℝ))*compactLowWitnessDensity r D M := by
  unfold compactLowWitnessDensity
  rw [← mul_div_assoc,le_div_iff₀ (pow_pos (qK_cast_pos (K := K)) _),one_mul]
  rw [mul_assoc]
  exact_mod_cast compactLow_witness_card_lower hDM hr hSize

theorem compactLow_axes_card_lower {r : ℕ} {D M h : K[X]} (hD : D.Monic)
    (hM : M.Monic) (hh : h ≠ 0) (hr : 0 < r)
    (hSize : 4*(D*M*h).natDegree ≤ qK K^r) :
    ∃ Axes : Finset K[X], Axes.Nonempty ∧ qK K^r ≤ 4*(r*Axes.card) ∧
      ∀ π ∈ Axes, IsMonicOfDegree π r ∧ Irreducible π ∧ IsCoprime π (D*M*h) := by
  let Axes := compactLowWitnessPool r (D*M) h
  have hCard := compactLow_witness_card_lower (mul_ne_zero (hD.mul hM).ne_zero hh) hr hSize
  have hNe : Axes.Nonempty := by
    apply card_pos.mp
    by_contra! h0
    have hp : 0 < qK K^r := pow_pos Fintype.card_pos _
    change Axes.card ≤ 0 at h0
    have H : Axes.card = 0 := by omega
    change qK K^r ≤ 4*(r*Axes.card) at hCard
    rw [H,mul_zero,mul_zero] at hCard
    exact (not_le_of_gt hp) hCard
  refine ⟨Axes,hNe,hCard,?_⟩
  intro π hp
  obtain ⟨hm,hi,hd,hnd⟩ := compactLowWitnessPool_spec.mp hp
  exact ⟨⟨hd,hm⟩,hi,hi.coprime_iff_not_dvd.mpr hnd⟩

/-- Explicit low-row heights for every box i,j ≤ .11 n. The parameter r
can be polylogarithmic; this lemma only uses the weak upper bound
r ≤ n/500 and the mandatory parity of the physical axes. -/
theorem compactLow_geometry {n i j r : ℕ} (hn : 20000 ≤ n) (hi : 100*i ≤ 11*n)
    (hj : 100*j ≤ 11*n) (hr : 0 < r) (hrn : 500*r ≤ n)
    (hParity : (n-i-j+r)%2=1) :
    let a := n-i-j
    let k := (a+r)/2
    let m := (a+1-r)/2
    let H := n/1000
    let u := H/3
    let ρ₀ := 12*n/100
    let ρ₁ := 13*n/100
    a+i+j=n ∧ n/1000 ≤ a ∧ 1 ≤ k ∧ 1 ≤ H ∧ r ≤ a ∧
      r+2*m=a+1 ∧ r+a=2*k+1 ∧
      i+r+6*H+2 ≤ ρ₁ ∧ j+r+6*H+2 ≤ ρ₀ ∧
      2*ρ₀+5*H+2 ≤ m ∧ ρ₁+6*H+2 ≤ m ∧ ρ₀+ρ₁ ≤ m ∧
      ρ₀ < ρ₁ ∧ ρ₁ ≤ n ∧ n/3 ≤ k ∧ n/3 ≤ m ∧ n/10 ≤ ρ₀ ∧
      3*u ≤ k ∧ 3*u ≤ H ∧ i+2*u ≤ k ∧ j+2*u ≤ k ∧
      n/5000 ≤ u-n/12000 := by
  dsimp only
  repeat' apply And.intro
  all_goals omega

end
end SuperPolyChar2.Part63
