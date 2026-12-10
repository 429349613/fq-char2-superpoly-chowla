import SuperPolyChar2.Part47jCharacterWeights
import SuperPolyChar2.Part47kCharacterTypeI
import Mathlib.RingTheory.PowerSeries.Trunc

/-! # Vaughan decompositions on actual polynomial character layers

The Möbius and Liouville series use the uniform monic layers. In the
Liouville case the truncated square term is retained exactly; the character
vanishing argument applies only to the term with the full L series.
-/

namespace SuperPolyChar2.Part48a

open Polynomial PowerSeries Finset Char2Chowla.Part27a1 Part47j Part47c Part47a
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] {m : K[X]}

/-- Keep every coefficient of degree at most `u`. -/
noncomputable def cut (u : ℕ) (f : PowerSeries ℂ) : PowerSeries ℂ :=
  (PowerSeries.trunc (u+1) f : ℂ[X])

noncomputable def squareSeries (χ : PolynomialCharacter m) :=
  PowerSeries.expand 2 (by decide) (LSeries (Part46l.sqChar χ))

theorem vaughan_mobius (χ : PolynomialCharacter m) (u v : ℕ) :
    let M := weightedSeries χ muK
    let L := LSeries χ
    M = cut u M + cut v M - L * cut u M * cut v M +
      (M-cut u M)*(1-L*cut v M) := by
  intro M L
  have h : M*L=1 := mobius_series_mul_L χ
  linear_combination cut v M * h

theorem vaughan_liouville [CharP K 2] (χ : PolynomialCharacter m) (u v : ℕ) :
    let M := weightedSeries χ muK
    let A := weightedSeries χ lambdaK
    let L := LSeries χ
    let S := squareSeries χ
    A = cut v A + cut u M*S - L*cut u M*cut v A +
      (M-cut u M)*(S-L*cut v A) := by
  intro M A L S
  have h : M*L=1 := mobius_series_mul_L χ
  have hS : A=S*M := liouville_series χ
  linear_combination hS + cut v A*h

theorem coeff_cut (f : PowerSeries ℂ) (u n : ℕ) :
    PowerSeries.coeff n (cut u f) = if n≤u then PowerSeries.coeff n f else 0 := by
  simp only [cut,Polynomial.coeff_coe,PowerSeries.coeff_trunc,Nat.lt_succ_iff]

/-- The ordinary L factor annihilates every truncated Type I term for a
nonprincipal character, primitive or imprimitive. -/
theorem nonprincipal_typeI_zero (χ : PolynomialCharacter m) (hm : m.Monic)
    (hnp : ¬χ.IsPrincipal) {u v n : ℕ} (hbudget : m.natDegree+u+v ≤ n)
    (a b : PowerSeries ℂ) :
    PowerSeries.coeff n (LSeries χ * cut u a * cut v b) = 0 := by
  have vanishes : ∀ i j k : ℕ, i+j+k=n →
      χ.monicSum i * PowerSeries.coeff j (cut u a) * PowerSeries.coeff k (cut v b) = 0 := by
    intro i j k hsum
    rw [coeff_cut,coeff_cut]
    split_ifs with hj hk hk
    · rw [Part46l.monic_sum_zero hm χ hnp (by omega),zero_mul,zero_mul]
    all_goals ring
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro xy hxy
  rw [PowerSeries.coeff_mul,Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro ij hij
  have hx := Finset.mem_antidiagonal.mp hxy
  have hi := Finset.mem_antidiagonal.mp hij
  simpa only [LSeries,PowerSeries.coeff_mk] using vanishes ij.1 ij.2 xy.2 (by omega)

/-- At degree `n` the surviving Möbius term has both long factors. -/
theorem mobius_high_coefficient (χ : PolynomialCharacter m) (hm : m.Monic)
    (hnp : ¬χ.IsPrincipal) {u v n : ℕ} (hu : u<n) (hv : v<n)
    (hbudget : m.natDegree+u+v ≤ n) :
    weightedCoeff χ muK n =
      PowerSeries.coeff n ((weightedSeries χ muK-cut u (weightedSeries χ muK)) *
        (1-LSeries χ*cut v (weightedSeries χ muK))) := by
  have H := congrArg (PowerSeries.coeff n) (vaughan_mobius χ u v)
  simpa only [map_add,map_sub,coeff_weightedSeries,coeff_cut,ite_eq_right hu.not_ge,
    ite_eq_right hv.not_ge,nonprincipal_typeI_zero χ hm hnp hbudget,zero_add,sub_zero] using H

/-- The square term involves the squared character, which may be principal.
Its coefficient is retained in addition to the long-factor convolution. -/
theorem liouville_high_coefficient [CharP K 2] (χ : PolynomialCharacter m) (hm : m.Monic)
    (hnp : ¬χ.IsPrincipal) {u v n : ℕ} (hv : v<n) (hbudget : m.natDegree+u+v ≤ n) :
    weightedCoeff χ lambdaK n =
      PowerSeries.coeff n (cut u (weightedSeries χ muK) * squareSeries χ) +
      PowerSeries.coeff n ((weightedSeries χ muK-cut u (weightedSeries χ muK)) *
        (squareSeries χ-LSeries χ*cut v (weightedSeries χ lambdaK))) := by
  have H := congrArg (PowerSeries.coeff n) (vaughan_liouville χ u v)
  simpa only [map_add,map_sub,coeff_weightedSeries,coeff_cut,ite_eq_right hv.not_ge,
    nonprincipal_typeI_zero χ hm hnp hbudget,zero_add,sub_zero] using H

/-- Both remainders have the required strict lower cutoff in their second
factor; the second identity also covers principal squared characters. -/
theorem short_remainders_zero [CharP K 2] (χ : PolynomialCharacter m) {k v : ℕ} (hk : k≤v) :
    PowerSeries.coeff k (1-LSeries χ*cut v (weightedSeries χ muK)) = 0 ∧
      PowerSeries.coeff k (squareSeries χ-LSeries χ*cut v (weightedSeries χ lambdaK)) = 0 := by
  have same (f : PowerSeries ℂ) : PowerSeries.coeff k (LSeries χ*cut v f) =
      PowerSeries.coeff k (LSeries χ*f) := by
    simp only [PowerSeries.coeff_mul]
    apply sum_congr rfl
    intro ij hij
    have hi := Finset.mem_antidiagonal.mp hij
    rw [coeff_cut,ite_eq_left (by omega)]
  constructor
  · rw [map_sub,same,mul_comm,mobius_series_mul_L,sub_self]
  · have he : LSeries χ * weightedSeries χ lambdaK = squareSeries χ := by
      rw [liouville_series,mul_left_comm,mul_comm (LSeries χ),mobius_series_mul_L,mul_one]
      rfl
    rw [map_sub,same,he,sub_self]

/-- The arithmetic degree in the nonunit case is reduced by the actual gcd;
the mask in the Möbius sum uses the original modulus, of degree deg(g m').
The margin shown suffices for both quarter truncations even when deg(g)>0. -/
theorem p4_degree_budget {n M H g Δ : ℕ} (hg : g≤H) (hmod : M+Δ+H ≤ n/2) :
    let n' := n-g
    M + n'/4+n'/4 ≤ n' ∧ M≤n' ∧ g+n'=n := by
  dsimp
  omega

/-- Exact nonunit progression reduction together with the quarter-cutoffs at
the reduced degree. For Möbius the extra coprimality mask has modulus `g`. -/
theorem p4_progression_reduction {m h : K[X]} (hm : m.Monic) (hh : h ≠ 0)
    (n Δ : ℕ) (hbudget : m.natDegree+Δ+h.natDegree≤n/2) :
    let g := Char2Chowla.Part29b.monicGcdK m h
    let M := m /ₘ g
    let a := h /ₘ g
    let n' := n-g.natDegree
    IsCoprime M a ∧ m=g*M ∧ m.natDegree+n'/4+n'/4≤n' ∧
      progressionSum n m h muK = muK g*progressionSum n' M a
        (fun F => if IsCoprime g F then muK F else 0) ∧
      progressionSum n m h lambdaK = lambdaK g*progressionSum n' M a lambdaK := by
  intro g M a n'
  obtain ⟨hg,_hm,hmg,hhg,hcop⟩ := Part36b2a.coprime_quotient_by_monicGcdK (b:=h) hm
  change g.Monic at hg
  change m=g*M at hmg
  change h=g*a at hhg
  have budget := p4_degree_budget (g:=g.natDegree) (natDegree_le_of_dvd ⟨a,hhg⟩ hh) hbudget
  refine ⟨hcop,hmg,budget.1,?_,?_⟩
  · simpa only [←hmg,←hhg,budget.2.2,n'] using mobius_progression_common_factor hg n' M a
  · simpa only [←hmg,←hhg,budget.2.2,n'] using liouville_progression_common_factor hg n' M a

private theorem long_coeff (χ : PolynomialCharacter m) (B : PowerSeries ℂ)
    (n u v : ℕ) (hz : ∀ k≤v, PowerSeries.coeff k B=0) :
    PowerSeries.coeff n ((weightedSeries χ muK-cut u (weightedSeries χ muK))*B) =
      ∑ A ∈ (range (n+1)).filter (fun A => u<A ∧ v<n-A),
        weightedCoeff χ muK A * PowerSeries.coeff (n-A) B := by
  rw [PowerSeries.coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_filter]
  apply sum_congr rfl
  intro A _
  rw [map_sub,coeff_cut,coeff_weightedSeries]
  by_cases ha : A≤u
  · simp [ha,not_lt.mpr ha]
  · by_cases hb : n-A≤v
    · simp [not_lt.mpr hb,hz _ hb]
    · simp [ha,lt_of_not_ge ha,lt_of_not_ge hb]

/-- Explicit bilinear degree ranges, ready for the large sieve. -/
theorem mobius_bilinear_layers [CharP K 2] (χ : PolynomialCharacter m) (hm : m.Monic)
    (hnp : ¬χ.IsPrincipal) {u v n : ℕ} (hu : u<n) (hv : v<n)
    (hbudget : m.natDegree+u+v ≤ n) :
    weightedCoeff χ muK n =
      ∑ A ∈ (range (n+1)).filter (fun A => u<A ∧ v<n-A),
        weightedCoeff χ muK A * PowerSeries.coeff (n-A)
          (1-LSeries χ*cut v (weightedSeries χ muK)) := by
  rw [mobius_high_coefficient χ hm hnp hu hv hbudget]
  exact long_coeff χ _ n u v (fun k hk => (short_remainders_zero χ hk).1)

theorem liouville_bilinear_layers [CharP K 2] (χ : PolynomialCharacter m) (hm : m.Monic)
    (hnp : ¬χ.IsPrincipal) {u v n : ℕ} (hv : v<n) (hbudget : m.natDegree+u+v ≤ n) :
    weightedCoeff χ lambdaK n =
      PowerSeries.coeff n (cut u (weightedSeries χ muK)*squareSeries χ) +
      ∑ A ∈ (range (n+1)).filter (fun A => u<A ∧ v<n-A),
        weightedCoeff χ muK A * PowerSeries.coeff (n-A)
          (squareSeries χ-LSeries χ*cut v (weightedSeries χ lambdaK)) := by
  rw [liouville_high_coefficient χ hm hnp hv hbudget]
  congr 1
  exact long_coeff χ _ n u v (fun k hk => (short_remainders_zero χ hk).2)

/-- Exact finite square term; its coefficient may be nonzero. -/
theorem square_coefficient (χ : PolynomialCharacter m) (n u : ℕ) :
    PowerSeries.coeff n (cut u (weightedSeries χ muK)*squareSeries χ) =
      ∑ A ∈ (range (n+1)).filter (fun A => A≤u ∧ 2∣n-A),
        weightedCoeff χ muK A * (Part46l.sqChar χ).monicSum ((n-A)/2) := by
  rw [PowerSeries.coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_filter]
  apply sum_congr rfl
  intro A _
  simp only [coeff_cut,squareSeries,PowerSeries.coeff_expand,coeff_weightedSeries,LSeries,PowerSeries.coeff_mk]
  by_cases hA : A≤u <;> by_cases he : 2∣n-A <;> simp [hA,he]

end SuperPolyChar2.Part48a
