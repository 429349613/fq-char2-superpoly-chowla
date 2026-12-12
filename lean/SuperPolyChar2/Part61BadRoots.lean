import SuperPolyChar2.Part59Exceptions

/-!
# A canonical modulus for the bad critical roots

The squarefull part of the critical polynomial retains repeated factors at
their full multiplicity. The squarefull part of the multiplier also captures
a simple critical factor on a multiple root of the multiplier. We pay for
both parts, including any overlap, in the degree estimate.
-/

namespace SuperPolyChar2.Part61

open Polynomial Finset Part59
open Char2Chowla.Part27a1 Char2Chowla.Part27a3A Char2Chowla.Part27b1A
open Char2Chowla.Part27b2A
open scoped Classical

variable {K : Type*} [Field K]

/-- A monic container for the bad roots on one side of the pair. -/
noncomputable def badRootProduct (M W : K[X]) : K[X] :=
  sqfullPartK (normalize W) * sqfullPartK M

theorem badRootProduct_monic (M W : K[X]) : (badRootProduct M W).Monic :=
  (sqfullPartK_monic _).mul (sqfullPartK_monic _)

theorem badRootProduct_degree (M W : K[X]) :
    (badRootProduct M W).natDegree = rho (normalize W) + rho M :=
  (sqfullPartK_monic _).natDegree_mul (sqfullPartK_monic _)

/-- Every power of a repeated monic irreducible dividing F is retained. -/
private theorem power_in_squarefull {F P : K[X]} {i : ℕ} (hf : F ≠ 0)
    (hpm : P.Monic) (hp : Irreducible P) (h2 : P^2 ∣ F) (hi : P^i ∣ F) :
    P^i ∣ sqfullPartK F := by
  have hmem : P ∈ irredSuppK F := (mem_irredSuppK_iff hf).mpr
    ⟨hpm, hp, dvd_trans (dvd_pow_self P (by decide)) h2⟩
  have hle := (pow_dvd_iff_multK_le hpm hp.prime hf i).mp hi
  have hrep := (pow_dvd_iff_multK_le hpm hp.prime hf 2).mp h2
  exact (pow_dvd_pow P hle).trans
    (dvd_prod_of_mem (fun Q => Q ^ multK F Q) (mem_filter.mpr ⟨hmem, hrep⟩))

/-- Normalization changes no divisibility condition on W. If the factor is
simple in W, it is instead covered by the repeated part of M. -/
theorem badRootProduct_cover {M W P : K[X]} (hm : M.Monic) (hw : W ≠ 0)
    (hpm : P.Monic) (hp : Irreducible P) (hdiv : P ∣ W)
    (hbad : P^2 ∣ W ∨ P^2 ∣ M) :
    P ^ multK W P ∣ badRootProduct M W := by
  unfold badRootProduct
  by_cases h2 : P^2 ∣ W
  · have hpow := (pow_dvd_iff_multK_le hpm hp.prime hw (multK W P)).mpr le_rfl
    exact dvd_mul_of_dvd_left
      (power_in_squarefull (monic_normalize hw).ne_zero hpm hp
        (dvd_normalize_iff.mpr h2) (dvd_normalize_iff.mpr hpow)) _
  · have hpos := (dvd_iff_multK_pos hpm hp.prime hw).mp hdiv
    have hlt : ¬ 2 ≤ multK W P := mt (pow_dvd_iff_multK_le hpm hp.prime hw 2).mpr h2
    have hm2 := hbad.resolve_left h2
    rw [show multK W P = 1 by omega, pow_one]
    have hs := power_in_squarefull hm.ne_zero hpm hp hm2 hm2
    exact dvd_mul_of_dvd_right (dvd_trans (dvd_pow_self P (by decide)) hs) _

/-- Once simple factors of the multiplier have been excluded, the uncovered
critical factors are simple and coprime to the multiplier. -/
theorem outside_badRootProduct {M W P : K[X]} (hm : M.Monic) (hw : W ≠ 0)
    (hpm : P.Monic) (hp : Irreducible P) (hdiv : P ∣ W)
    (avoid : P ∣ M → ¬ P^2 ∣ M → ¬ P ∣ W) (hout : ¬ P ∣ badRootProduct M W) :
    multK W P = 1 ∧ ¬ P ∣ M := by
  have hpos := (dvd_iff_multK_pos hpm hp.prime hw).mp hdiv
  have hbad : ¬ (P^2 ∣ W ∨ P^2 ∣ M) := fun h =>
    hout (dvd_trans (dvd_pow_self P (by omega)) (badRootProduct_cover hm hw hpm hp hdiv h))
  have hlt : ¬ 2 ≤ multK W P := fun h =>
    hbad (.inl ((pow_dvd_iff_multK_le hpm hp.prime hw 2).mpr h))
  exact ⟨by omega, fun h => avoid h (fun h2 => hbad (.inr h2)) hdiv⟩

/-- Congruence modulo the square of a multiple of the container fixes
the local residue through twice the critical multiplicity. -/
theorem badRootProduct_freeze {M W P E x y : K[X]} (hm : M.Monic) (hw : W ≠ 0)
    (hpm : P.Monic) (hp : Irreducible P) (hdiv : P ∣ W)
    (hbad : P^2 ∣ W ∨ P^2 ∣ M) (hE : badRootProduct M W ∣ E)
    (hxy : E^2 ∣ x-y) : P^(2 * multK W P) ∣ x-y := by
  have he := (badRootProduct_cover hm hw hpm hp hdiv hbad).trans hE
  rw [mul_comm 2, pow_mul]
  exact (pow_dvd_pow_of_dvd he 2).trans hxy

/-- Multiplication counts even the factors shared by the two containers. -/
theorem pair_bad_degree_eq (M W M' W' : K[X]) :
    (badRootProduct M W * badRootProduct M' W').natDegree =
      rho (normalize W) + rho M + (rho (normalize W') + rho M') := by
  rw [(badRootProduct_monic M W).natDegree_mul (badRootProduct_monic M' W'),
    badRootProduct_degree, badRootProduct_degree]

/-- The two square-sieve bounds and the joint repeated-multiplier bound
pay for the full product within the prescribed slice budget. -/
theorem pair_bad_degree {M W M' W' : K[X]} {n : ℕ}
    (hm : 10000 * (rho M + rho M') ≤ n)
    (hw : 2 * rho (normalize W) ≤ 6 * ((n/60000+1)-1) + 3 * rho M)
    (hw' : 2 * rho (normalize W') ≤ 6 * ((n/60000+1)-1) + 3 * rho M') :
    2500 * (badRootProduct M W * badRootProduct M' W').natDegree ≤ n := by
  rw [pair_bad_degree_eq]
  omega

end SuperPolyChar2.Part61
