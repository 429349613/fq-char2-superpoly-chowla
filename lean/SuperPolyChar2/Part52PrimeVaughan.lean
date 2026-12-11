import SuperPolyChar2.Part48a2VaughanWeights
import SuperPolyChar2.Part47iEulerIdentity

/-!
# Vaughan's identity for the polynomial von Mangoldt trace

The monic Euler recurrence supplies the exact generating series identity.
For a nonprincipal character, the low-factor terms then vanish on a
complete degree layer.
-/

namespace SuperPolyChar2.Part52PrimeVaughan

open Polynomial PowerSeries Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part46f Part46h1 Part47c Part47j Part48a
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] {m : K[X]}

noncomputable def traceSeries (χ : PolynomialCharacter m) : PowerSeries ℂ :=
  PowerSeries.mk χ.eulerTrace

noncomputable def degreeSeries (χ : PolynomialCharacter m) : PowerSeries ℂ :=
  PowerSeries.mk (fun n => (n:ℂ)*χ.monicSum n)

private theorem translate_sum (n : ℕ) (f : ℕ → ℂ) :
    (∑ j ∈ Icc 1 n, f j) = ∑ j ∈ range n, f (j+1) := by
  refine sum_bij' (fun j _ => j-1) (fun j _ => j+1) ?_ ?_ ?_ ?_ ?_
  · intro j hj; obtain ⟨_,_⟩ := mem_Icc.mp hj; exact mem_range.mpr (by omega)
  · intro j hj; rw [mem_range] at hj; exact mem_Icc.mpr (by omega)
  · intro j hj; obtain ⟨_,_⟩ := mem_Icc.mp hj; omega
  · intro j _; omega
  · intro j hj; obtain ⟨_,_⟩ := mem_Icc.mp hj; congr 1; omega

/-- The actual Euler trace times the monic L series differentiates the
latter coefficientwise by degree, without any analytic assumptions. -/
theorem trace_mul_L (χ : PolynomialCharacter m) :
    traceSeries χ * LSeries χ = degreeSeries χ := by
  ext n
  rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [traceSeries, LSeries, degreeSeries, PowerSeries.coeff_mk]
  rw [sum_range_succ']
  have zero : χ.eulerTrace 0 = 0 := by simp [PolynomialCharacter.eulerTrace]
  rw [zero,zero_mul,add_zero,Part47i.monicSum_recurrence,translate_sum]

/-- A finite exact Vaughan decomposition of the genuine Euler trace. -/
theorem vaughan_trace (χ : PolynomialCharacter m) (u v : ℕ) :
    let E := traceSeries χ
    let M := weightedSeries χ muK
    let L := LSeries χ
    E = cut u E + cut v M * degreeSeries χ - L*cut v M*cut u E +
      ((M-cut v M)*L)*(E-cut u E) := by
  intro E M L
  have h : M*L=1 := mobius_series_mul_L χ
  have he : E*L=degreeSeries χ := trace_mul_L χ
  have h' : (M-cut v M)*L = 1-L*cut v M := by
    rw [sub_mul,h,mul_comm (cut v M) L]
  rw [←he,h']
  ring

/-- On sufficiently long complete nonprincipal layers, the two truncated
products and the direct small trace vanish. -/
theorem high_trace_coefficient (χ : PolynomialCharacter m) (hm : m.Monic)
    (hχ : ¬χ.IsPrincipal) {u v n : ℕ} (hu : u<n) (budget : m.natDegree+u+v≤n) :
    χ.eulerTrace n = PowerSeries.coeff n
      (((weightedSeries χ muK-cut v (weightedSeries χ muK))*LSeries χ)*
        (traceSeries χ-cut u (traceSeries χ))) := by
  have T : PowerSeries.coeff n (cut v (weightedSeries χ muK) * degreeSeries χ) = 0 := by
    rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply sum_eq_zero
    intro i hi
    rw [coeff_cut]
    split_ifs with hiv
    · have hi' := mem_range.mp hi
      rw [degreeSeries, PowerSeries.coeff_mk,
        Part46l.monic_sum_zero hm χ hχ (by omega),mul_zero,mul_zero]
    · rw [zero_mul]
  have V : PowerSeries.coeff n (LSeries χ * cut v (weightedSeries χ muK) *
      cut u (traceSeries χ)) = 0 :=
    nonprincipal_typeI_zero χ hm hχ (by omega : m.natDegree+v+u≤n) _ _
  have Z := congrArg (PowerSeries.coeff n) (vaughan_trace χ u v)
  simp only [map_add,map_sub] at Z
  rw [T,V,add_zero,sub_zero,coeff_cut,ite_eq_right hu.not_ge,zero_add] at Z
  simpa only [traceSeries, PowerSeries.coeff_mk] using Z

/-- The first long factor has no coefficients through the Möbius cutoff. -/
theorem low_coeff_tail_mul (M L : PowerSeries ℂ) {v n : ℕ} (h : n≤v) :
    PowerSeries.coeff n ((M-cut v M)*L) = 0 := by
  rw [PowerSeries.coeff_mul]
  apply sum_eq_zero
  intro p hp
  have hp' := mem_antidiagonal.mp hp
  simp only [map_sub, coeff_cut, ite_true, sub_self, zero_mul,
    show p.1≤v by omega]

/-- Both convolution factors in the high-degree identity are genuinely
long: no terms at or below either lower cutoff remain. -/
theorem high_trace_long_layers (χ : PolynomialCharacter m) (hm : m.Monic)
    (hχ : ¬χ.IsPrincipal) {u v n : ℕ} (hu : u<n) (budget : m.natDegree+u+v≤n) :
    χ.eulerTrace n =
      ∑ p ∈ (Finset.antidiagonal n).filter (fun p => v<p.1 ∧ u<p.2),
        PowerSeries.coeff p.1 ((weightedSeries χ muK-cut v (weightedSeries χ muK))*LSeries χ) *
          χ.eulerTrace p.2 := by
  classical
  rw [high_trace_coefficient χ hm hχ hu budget, PowerSeries.coeff_mul, sum_filter]
  apply sum_congr rfl
  intro p _
  rw [map_sub, coeff_cut]
  by_cases hv : p.1≤v
  · rw [low_coeff_tail_mul _ _ hv]
    simp [not_lt.mpr hv]
  · by_cases hu' : p.2≤u
    · simp [hu', not_lt.mpr hu']
    · simp [hu', Nat.lt_of_not_ge hv, Nat.lt_of_not_ge hu', traceSeries]

/-- The first long factor has the same character-independent short
divisor weight already used for the Möbius Type II estimate. -/
theorem prime_left_long_weight (χ : PolynomialCharacter m) (v B : ℕ) (hB : 0<B) :
    PowerSeries.coeff B ((weightedSeries χ muK-cut v (weightedSeries χ muK))*LSeries χ) =
      weightedCoeff χ (fun F => -(divisorCut muK v F)) B := by
  rw [sub_mul,mobius_series_mul_L,mul_comm (cut v (weightedSeries χ muK))]
  exact long_weights χ B v hB

/-- Character-independent weight for the prime-power trace on a
fixed monic degree layer. -/
noncomputable def primePowerWeight (n : ℕ) (F : K[X]) : ℤ :=
  ∑ d ∈ n.divisors, ∑ P ∈ monicIrredFinsetK K d, if P^(n/d) ∣ F then (d:ℤ) else 0

/-- The weight is nonnegative and at most the ambient degree on monics. -/
theorem primePowerWeight_bounds {n : ℕ} (hn : 0<n) {F : K[X]}
    (hm : F.Monic) (hd : F.natDegree=n) :
    0 ≤ primePowerWeight n F ∧ primePowerWeight n F ≤ (n:ℤ) := by
  let term (j : ℕ) : ℕ :=
    ∑ d ∈ j.divisors, ∑ P ∈ monicIrredFinsetK K d, if P^(j/d) ∣ F then d else 0
  have eq : primePowerWeight n F = (term n:ℤ) := by
    simp only [primePowerWeight, term, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
  have total := Part47i.prime_power_degree hm
  rw [hd] at total
  have max : term n ≤ n :=
    (single_le_sum (f:=term) (fun _ _ => Nat.zero_le _) (mem_Icc.mpr ⟨hn,le_rfl⟩)).trans_eq total
  exact ⟨by rw [eq]; positivity, by rw [eq]; exact_mod_cast max⟩

/-- The actual Euler trace equals the character sum on the monic layer
with the preceding character-independent prime-power weight. -/
theorem primePowerWeight_trace (χ : PolynomialCharacter m) (n : ℕ) :
    weightedCoeff χ (primePowerWeight n) n = χ.eulerTrace n := by
  classical
  simp only [weightedCoeff, primePowerWeight, PolynomialCharacter.eulerTrace, Int.cast_sum, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  rw [sum_comm]
  apply sum_congr rfl
  intro P hP
  obtain ⟨pm,_,pd⟩ := mem_monicIrredFinsetK_iff.mp hP
  have deg : (P^(n/d)).natDegree=n := by
    rw [pm.natDegree_pow,pd,Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)]
  have mem : P^(n/d) ∈ monics K n := mem_monic_layer.mpr ⟨pm.pow _,deg⟩
  have iff_f (F) (hF : F∈monics K n) : P^(n/d) ∣ F ↔ F=P^(n/d) := by
    obtain ⟨Fm,Fd⟩ := mem_monic_layer.mp hF
    exact ⟨fun h => eq_of_monic_of_dvd_of_natDegree_le (pm.pow _) Fm h ((Fd.trans deg.symm).le),
      fun h => h ▸ dvd_refl _⟩
  calc
    _ = ∑ F ∈ monics K n, if F=P^(n/d) then χ.value F*(d:ℂ) else 0 := by
      apply sum_congr rfl
      intro F hF
      simp only [iff_f F hF, Int.cast_ite, Int.cast_natCast, Int.cast_zero, mul_ite, mul_zero]
    _ = _ := by simp [mem, map_pow, mul_comm]

end SuperPolyChar2.Part52PrimeVaughan

#print axioms SuperPolyChar2.Part52PrimeVaughan.trace_mul_L
#print axioms SuperPolyChar2.Part52PrimeVaughan.vaughan_trace
#print axioms SuperPolyChar2.Part52PrimeVaughan.high_trace_coefficient

#print axioms SuperPolyChar2.Part52PrimeVaughan.high_trace_long_layers
#print axioms SuperPolyChar2.Part52PrimeVaughan.prime_left_long_weight
#print axioms SuperPolyChar2.Part52PrimeVaughan.primePowerWeight_bounds
#print axioms SuperPolyChar2.Part52PrimeVaughan.primePowerWeight_trace
