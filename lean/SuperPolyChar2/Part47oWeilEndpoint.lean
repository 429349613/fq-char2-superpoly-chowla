import SuperPolyChar2.Part47i4MobiusCoefficients
import SuperPolyChar2.Part47nPrincipalBounds
import SuperPolyChar2.Part47kCharacterTypeI
import SuperPolyChar2.Part47hSinglePrime

/-! # Fixed-shift prime cancellation from the Dirichlet reciprocal-root bound -/

namespace SuperPolyChar2.Part47o

open Polynomial Filter Asymptotics Char2Chowla.Part27a1
open Part47c Part47e Part47f Part47h Part47j Part47k
open scoped Topology
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- A single degree threshold covers both arithmetic functions and all characters,
including the principal character of the unit modulus. -/
theorem twisted_of_weil (W : Weil1948Inputs K) : TwistedLayerTypeI K := by
  refine ⟨6, by norm_num, ?_⟩
  filter_upwards [Part47i.nonprincipal_mobius_coefficients W,
    Part47i.nonprincipal_liouville_coefficients W, Part47n.principal_mobius_coefficients (K:=K),
    Part47n.principal_liouville_coefficients (K:=K), polynomial_costs] with n M L MP LP cost
  intro m hm hmn d hd _ χ f hf
  have hdeg : m.natDegree ≤ n := by omega
  have hq : (1:ℝ) ≤ qK K := by linarith [qK_cast_ge_two (K:=K)]
  have hdn : (d:ℝ) ≤ n := by exact_mod_cast hd
  have hr : 0 ≤ rate n := (inv_nonneg.mpr (Nat.cast_nonneg n)).trans cost.2.2
  have cap {C : ℝ} (hC : C ≤ 6) :
      (qK K:ℝ)^((d:ℝ)/2+C*n*rate n) ≤ typeIRowCap K 6 n := by
    apply Real.rpow_le_rpow_of_exponent_le hq
    change (d:ℝ)/2+C*n*rate n ≤ (n:ℝ)/2+6*n*Real.log (Real.log n)/Real.log n
    rw [show 6*(n:ℝ)*Real.log (Real.log n)/Real.log n = 6*n*rate n by unfold rate; ring]
    exact add_le_add (by linarith) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg n)) hr)
  rw [twistedLayer, ←Part47i.weightedCoeff_eq_monic_layer]
  rcases hf with rfl | rfl
  · by_cases hp : χ.IsPrincipal
    · exact (MP hm hdeg χ hp d hd).trans (cap (by norm_num))
    · exact (M hm hdeg χ hp d hd).trans (cap (by norm_num))
  · by_cases hp : χ.IsPrincipal
    · exact (LP hm hdeg χ hp d hd).trans (cap le_rfl)
    · exact (L hm hdeg χ hp d hd).trans (cap le_rfl)

/-- Single-progression Type I for all residue classes, including nonunits. -/
theorem singleProgressionTypeI_of_weil (W : Weil1948Inputs K) : SingleProgressionTypeI K :=
  singleProgressionTypeI_of_twisted (twisted_of_weil W)

/-- Degree-by-degree cancellation of the shifted Möbius function over monic primes. -/
theorem mobius_fixed_prime_shift_of_weil (W : Weil1948Inputs K) {h : K[X]} (hh : h ≠ 0) :
    (primeMean muK h =O[atTop] rate) ∧ Tendsto (primeMean muK h) atTop (𝓝 0) :=
  mobius_fixed_prime_shift (singleProgressionTypeI_of_weil W) hh

/-- Degree-by-degree cancellation of the shifted Liouville function over monic primes. -/
theorem liouville_fixed_prime_shift_of_weil (W : Weil1948Inputs K) {h : K[X]} (hh : h ≠ 0) :
    (primeMean Part34.lamK h =O[atTop] rate) ∧ Tendsto (primeMean Part34.lamK h) atTop (𝓝 0) :=
  liouville_fixed_prime_shift (singleProgressionTypeI_of_weil W) hh

end SuperPolyChar2.Part47o
