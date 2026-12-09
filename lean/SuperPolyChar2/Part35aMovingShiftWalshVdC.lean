import SuperPolyChar2.Part35a1UnifDirAndCrossColl
import SuperPolyChar2.Part32d1bAxisVdCMaster
import Char2Chowla.Part30aGlobalWalshU2Fq

/-!
# Frontier 5A-2 — Part 35a: Walsh-Twisted Good-Fibre VdC & Moving-Shift Explicit-$d$ Master Inequality

Building on `Part35a1UnifDirAndCrossColl` (`exists_generic_directions_unif`, `cross_collision_avg_le_unif`)
and `Part32b2` (`genLam_vdc_walsh_avg_le_of_params_pow`), this module proves:

1. **Walsh-Twisted Good-Fibre VdC (`good_fibre_avg_le_genLam_walsh`)**:
   - For `j ≥ 1`, `deltaListR us` collapses the additive phase `(-1)^{γ(X^n + x)}` into a
     `v`-independent `±1` constant, reducing directly to `Part32d.good_fibre_avg_le_genLam`.
   - For `j = 0`, the character pulls back to `χ := walshPullbackFrobNorm πj γ` on `K[X] × K[X]`
     and is eliminated at step 0 of `weightedIteratedSubgroupCS` via
     `Part32b.genLam_vdc_walsh_avg_le_of_params_pow`.
2. **Explicit-$d$ Moving-Shift Walsh Master Inequality (`abs_fullSpaceWalshCorrK_le_of_params_unif`)**:
   - Valid uniformly for all moving shifts `∀ i, (h i).natDegree < n` and all additive characters
     `γ : K[X] →+ ZMod 2`, with ZERO `Hmax` hypotheses.
-/

namespace SuperPolyChar2.Part35

open Polynomial Finset
open Char2Chowla.Part1
open Char2Chowla.Part27a1
open Char2Chowla.Part27a2A
open Char2Chowla.Part27a2B
open Char2Chowla.Part27a3A
open Char2Chowla.Part27b1A
open Char2Chowla.Part27b1
open Char2Chowla.Part27b2A
open Char2Chowla.Part27b2C
open Char2Chowla.Part27b2D
open Char2Chowla.Part29c1
open Char2Chowla.Part30a
open SuperPolyChar2.Part32a
open SuperPolyChar2.Part32b
open SuperPolyChar2.Part32c
open SuperPolyChar2.Part32d
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable local instance (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Fintype (degreeLT F n) := fintypeDegreeLTK F n

noncomputable local instance (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Fintype (MonicDegK F n) := fintypeMonicDegK F n

/-! ## Section 1: Walsh-Twisted Good-Fibre VdC (`good_fibre_avg_le_genLam_walsh`) -/

/-- Real-valued Walsh-twisted Chowla integrand on `degreeLT K n`. -/
noncomputable def walshCorrIntegrandK {k : ℕ} (h : Fin k → K[X]) (n : ℕ)
    (γ : K[X] →+ ZMod 2) (x : degreeLT K n) : ℝ :=
  corrIntegrandK h n x * (signZ2 (γ (monicOfDegLT (K := K) n x).1) : ℝ)

omit [Fintype K] in
theorem abs_walshCorrIntegrandK_le_one {k : ℕ} (h : Fin k → K[X]) (n : ℕ)
    (γ : K[X] →+ ZMod 2) (x : degreeLT K n) :
    |walshCorrIntegrandK h n γ x| ≤ 1 := by
  unfold walshCorrIntegrandK
  rw [abs_mul]
  have hs : |(signZ2 (γ (monicOfDegLT (K := K) n x).1) : ℝ)| = 1 := by
    exact_mod_cast abs_signZ2_K (γ (monicOfDegLT (K := K) n x).1)
  rw [hs, mul_one]
  exact abs_corrIntegrandK_le_one h n x

omit [Fintype K] in
theorem walshCorrIntegrandK_eq_zero_of_not_eventS {k : ℕ} {h : Fin k → K[X]} {n : ℕ}
    (γ : K[X] →+ ZMod 2) {x : degreeLT K n}
    (hns : ¬ eventS h (monicOfDegLT (K := K) n x).1) :
    walshCorrIntegrandK h n γ x = 0 := by
  unfold walshCorrIntegrandK
  rw [corrIntegrandK_eq_zero_of_not_eventS hns, zero_mul]

theorem fullSpaceWalshCorrK_eq_avg_degLT {k : ℕ} (h : Fin k → K[X]) (n : ℕ)
    (γ : K[X] →+ ZMod 2) :
    fullSpaceWalshCorrK K h n γ =
      (∑ x : degreeLT K n, walshCorrIntegrandK h n γ x) / (Fintype.card (degreeLT K n) : ℝ) := by
  unfold fullSpaceWalshCorrK fullSpacePhaseCorrK walshCorrIntegrandK corrIntegrandK
  rw [card_degreeLTK, Nat.cast_pow, one_div, inv_mul_eq_div]
  congr 1
  rw [Int.cast_sum]
  symm
  refine Fintype.sum_equiv (monicOfDegLT (K := K) n) _ _ (fun x => ?_)
  push_cast; rfl

theorem abs_fullSpaceWalshCorrK_le_one {k : ℕ} (h : Fin k → K[X]) (n : ℕ)
    (γ : K[X] →+ ZMod 2) :
    |fullSpaceWalshCorrK K h n γ| ≤ 1 := by
  rw [fullSpaceWalshCorrK_eq_avg_degLT]
  have hGpos : (0 : ℝ) < (Fintype.card (degreeLT K n) : ℝ) := by
    rw [card_degreeLTK, Nat.cast_pow]; exact pow_pos (qK_cast_pos (K := K)) n
  rw [abs_div, abs_of_pos hGpos, div_le_one hGpos]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (fun x _ => abs_walshCorrIntegrandK_le_one h n γ x)).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]))

/-- Additive pullback `y ↦ γ (π * frobNormMapK y ^ 2)` on `K[X] × K[X]`. -/
noncomputable def walshPullbackFrobNorm (π : K[X]) (γ : K[X] →+ ZMod 2) :
    (K[X] × K[X]) →+ ZMod 2 where
  toFun y := γ (π * (frobNormMapK y) ^ 2)
  map_zero' := by
    have h0 : frobNormMapK (0 : K[X] × K[X]) = 0 := by unfold frobNormMapK; simp
    rw [h0, zero_pow (by decide), mul_zero, map_zero]
  map_add' y₁ y₂ := by
    have hadd : frobNormMapK (y₁ + y₂) = frobNormMapK y₁ + frobNormMapK y₂ := by
      unfold frobNormMapK
      change (y₁.1 + y₂.1) ^ 2 + Polynomial.X * (y₁.2 + y₂.2) ^ 2 = _
      rw [CharTwo.add_sq, CharTwo.add_sq]; ring
    rw [hadd, CharTwo.add_sq, mul_add, map_add]

private theorem deltaListR_mul_eq {G : Type*} [AddCommMonoid G] (l : List G) (f g : G → ℝ) (x : G) :
    deltaListR l (fun u => f u * g u) x = deltaListR l f x * deltaListR l g x := by
  rw [deltaListR_eq_prod_bits, deltaListR_eq_prod_bits, deltaListR_eq_prod_bits, Finset.prod_mul_distrib]

private theorem deltaListR_const_sign_eq {G : Type*} [AddCommMonoid G] (l : List G) {c : ℝ}
    (hc : |c| = 1) :
    ∃ c' : ℝ, |c'| = 1 ∧ ∀ x : G, deltaListR l (fun _ => c) x = c' := by
  induction l generalizing c with
  | nil => exact ⟨c, hc, fun _ => rfl⟩
  | cons d l ih =>
    have hc2 : |c * c| = 1 := by rw [abs_mul, hc, mul_one]
    obtain ⟨c', hc', hconst⟩ := ih hc2
    refine ⟨c', hc', fun x => ?_⟩
    simp only [deltaListR]
    have hstep : deltaOneR d (fun _ => c) = fun _ => c * c := rfl
    rw [hstep]
    exact hconst x

omit [Fintype K] in
private theorem deltaListR_walsh_const_of_ne_nil {n : ℕ} (γ : K[X] →+ ZMod 2)
    {us : List (degreeLT K n)} (hne : us ≠ []) :
    ∃ c : ℝ, |c| = 1 ∧ ∀ x : degreeLT K n,
      deltaListR us (fun u => (signZ2 (γ (monicOfDegLT (K := K) n u).1) : ℝ)) x = c := by
  cases us with
  | nil => exact absurd rfl hne
  | cons u₀ us' =>
    have hstep : deltaOneR u₀ (fun u => (signZ2 (γ (monicOfDegLT (K := K) n u).1) : ℝ)) =
        fun _ => (signZ2 (γ u₀.1) : ℝ) := by
      ext u
      unfold deltaOneR; dsimp only
      rw [monicOfDegLT_add, ← Int.cast_mul, ← signZ2_add, map_add]
      have hadd : γ (monicOfDegLT (K := K) n u).1 + (γ (monicOfDegLT (K := K) n u).1 + γ u₀.1) = γ u₀.1 := by
        rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
      rw [hadd]
    have hc0 : |(signZ2 (γ u₀.1) : ℝ)| = 1 := by exact_mod_cast abs_signZ2_K (γ u₀.1)
    obtain ⟨c, hc, hconst⟩ := deltaListR_const_sign_eq us' hc0
    refine ⟨c, hc, fun x => ?_⟩
    simp only [deltaListR, hstep]
    exact hconst x

omit [Fintype K] [CharP K 2] in
private theorem multK_div_irred_le_35a {D π : K[X]} (hDm : D.Monic) (hπm : π.Monic)
    (hπD : π ∣ D) (P : K[X]) :
    multK (D /ₘ π) P ≤ multK D P := by
  by_cases hmem : P ∈ irredSuppK (D /ₘ π)
  · have hPm := monic_of_mem_irredSuppK hmem
    have hPr := prime_of_mem_irredSuppK hmem
    have hmul : π * (D /ₘ π) = D := by
      have h1 := Polynomial.modByMonic_add_div D π
      rw [(Polynomial.modByMonic_eq_zero_iff_dvd hπm).mpr hπD, zero_add] at h1; exact h1
    have hq0 : D /ₘ π ≠ 0 := fun h0 => hDm.ne_zero (by rw [← hmul, h0, mul_zero])
    exact (pow_dvd_iff_multK_le hPm hPr hDm.ne_zero (multK (D /ₘ π) P)).mp
      (dvd_trans ((pow_dvd_iff_multK_le hPm hPr hq0 (multK (D /ₘ π) P)).mpr (le_refl _))
        ⟨π, by rw [mul_comm, hmul]⟩)
  · have h0 : multK (D /ₘ π) P = 0 := by
      unfold multK
      exact Multiset.count_eq_zero.mpr (fun hm => hmem (Multiset.mem_toFinset.mpr hm))
    rw [h0]; exact Nat.zero_le _

omit [Fintype K] [CharP K 2] in
private theorem j0SmoothSqfK_monic_35a (j₀ : ℕ) (M : K[X]) : (j0SmoothSqfK j₀ M).Monic :=
  Polynomial.monic_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)

omit [Fintype K] [CharP K 2] in
private theorem sqfull_mul_j0smooth_deg_le_of_div_35a {D π : K[X]} {j₀ : ℕ}
    (hDm : D.Monic) (hπm : π.Monic) (hπD : π ∣ D) :
    (sqfullPartK (D /ₘ π)).natDegree + (j0SmoothSqfK j₀ (D /ₘ π)).natDegree ≤
      (sqfullPartK D).natDegree + (j0SmoothSqfK j₀ D).natDegree := by
  have hmul : π * (D /ₘ π) = D := by
    have h1 := Polynomial.modByMonic_add_div D π
    rw [(Polynomial.modByMonic_eq_zero_iff_dvd hπm).mpr hπD, zero_add] at h1; exact h1
  have hqm : (D /ₘ π).Monic := by
    rw [Polynomial.Monic]
    have hlc := congrArg Polynomial.leadingCoeff hmul
    rw [Polynomial.leadingCoeff_mul, hπm.leadingCoeff, one_mul, hDm.leadingCoeff] at hlc; exact hlc
  set A := sqfullPartK (D /ₘ π) * j0SmoothSqfK j₀ (D /ₘ π)
  set B := sqfullPartK D * j0SmoothSqfK j₀ D
  have hAm : A.Monic := (sqfullPartK_monic _).mul (j0SmoothSqfK_monic_35a j₀ _)
  have hBm : B.Monic := (sqfullPartK_monic _).mul (j0SmoothSqfK_monic_35a j₀ _)
  have hAB : A ∣ B := by
    rw [monic_eq_prod_irredSuppK hAm]
    refine Finset.prod_dvd_of_coprime ?_ (fun P hP => ?_)
    · intro P hP Q hQ hne
      exact ((irreducible_of_mem_irredSuppK hP).coprime_iff_not_dvd.mpr (fun hd =>
        hne (monic_prime_dvd_prime_eq (monic_of_mem_irredSuppK hP) (monic_of_mem_irredSuppK hQ)
          (prime_of_mem_irredSuppK hP) (prime_of_mem_irredSuppK hQ) hd))).pow_left.pow_right
    · have hPm := monic_of_mem_irredSuppK hP
      have hPi := irreducible_of_mem_irredSuppK hP
      have hPr := prime_of_mem_irredSuppK hP
      have hPA : P ∣ A := ((mem_irredSuppK_iff hAm.ne_zero).mp hP).2.2
      have hAq : A ∣ D /ₘ π := by
        have h1 : j0SmoothSqfK j₀ (D /ₘ π) ∣ sqfreePartK (D /ₘ π) := by
          unfold j0SmoothSqfK
          rw [prod_monic_primes_dvd_iff_K
            (fun Q hQ => monic_of_mem_irredSuppK (Finset.mem_filter.mp hQ).1)
            (fun Q hQ => prime_of_mem_irredSuppK (Finset.mem_filter.mp hQ).1)]
          intro Q hQ
          exact ((mem_irredSuppK_iff (sqfreePartK_monic _).ne_zero).mp (Finset.mem_filter.mp hQ).1).2.2
        have h2 : sqfullPartK (D /ₘ π) * j0SmoothSqfK j₀ (D /ₘ π) ∣
            sqfullPartK (D /ₘ π) * sqfreePartK (D /ₘ π) := mul_dvd_mul_left _ h1
        rw [mul_comm (sqfullPartK (D /ₘ π)) (sqfreePartK (D /ₘ π)),
          ← monic_eq_sqfreePartK_mul_sqfullPartK hqm] at h2
        exact h2
      have hmA_le : multK A P ≤ multK (D /ₘ π) P :=
        (pow_dvd_iff_multK_le hPm hPr hqm.ne_zero _).mp
          (dvd_trans ((pow_dvd_iff_multK_le hPm hPr hAm.ne_zero _).mpr (le_refl _)) hAq)
      have hm_le : multK (D /ₘ π) P ≤ multK D P := multK_div_irred_le_35a hDm hπm hπD P
      have hP_in_D : P ∈ irredSuppK D :=
        (mem_irredSuppK_iff hDm.ne_zero).mpr ⟨hPm, hPi, dvd_trans (dvd_trans hPA hAq) ⟨π, by rw [mul_comm, hmul]⟩⟩
      by_cases h2D : 2 ≤ multK D P
      · have hPsq : P ^ multK D P ∣ sqfullPartK D :=
          Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hP_in_D, h2D⟩)
        exact dvd_trans (pow_dvd_pow P (hmA_le.trans hm_le)) (dvd_mul_of_dvd_left hPsq _)
      · have hmD1 : multK D P = 1 := by have := multK_pos_of_mem_irredSuppK hP_in_D; omega
        have hmA1 : multK A P = 1 := by have := multK_pos_of_mem_irredSuppK hP; omega
        have hnd_sqf : ¬ (P ∣ sqfullPartK (D /ₘ π)) := by
          intro hdsq
          have h2q : 2 ≤ multK (D /ₘ π) P := by
            unfold sqfullPartK at hdsq
            have hex : ∃ Q ∈ (irredSuppK (D /ₘ π)).filter (fun Q => 2 ≤ multK (D /ₘ π) Q),
                P ∣ Q ^ multK (D /ₘ π) Q := by
              by_contra hall; push Not at hall
              have hcop : IsCoprime P (∏ Q ∈ (irredSuppK (D /ₘ π)).filter (fun Q => 2 ≤ multK (D /ₘ π) Q),
                  Q ^ multK (D /ₘ π) Q) := IsCoprime.prod_right (fun Q hQ =>
                hPi.coprime_iff_not_dvd.mpr (hall Q hQ))
              exact hPr.not_isUnit (hcop.isUnit_of_dvd' dvd_rfl hdsq)
            obtain ⟨Q, hQ, hPQ⟩ := hex
            have heq := monic_prime_dvd_prime_eq hPm (monic_of_mem_irredSuppK (Finset.mem_filter.mp hQ).1)
              hPr (prime_of_mem_irredSuppK (Finset.mem_filter.mp hQ).1) (hPr.dvd_of_dvd_pow hPQ)
            rw [heq]; exact (Finset.mem_filter.mp hQ).2
          omega
        have hPsm : P ∣ j0SmoothSqfK j₀ (D /ₘ π) := (hPr.dvd_or_dvd hPA).resolve_left hnd_sqf
        have hPdeg : P.natDegree ≤ j₀ := by
          unfold j0SmoothSqfK at hPsm
          have hex : ∃ Q ∈ (irredSuppK (sqfreePartK (D /ₘ π))).filter (fun Q => Q.natDegree ≤ j₀), P ∣ Q := by
            by_contra hall; push Not at hall
            have hcop : IsCoprime P (∏ Q ∈ (irredSuppK (sqfreePartK (D /ₘ π))).filter (fun Q => Q.natDegree ≤ j₀), Q) :=
              IsCoprime.prod_right (fun Q hQ => hPi.coprime_iff_not_dvd.mpr (hall Q hQ))
            exact hPr.not_isUnit (hcop.isUnit_of_dvd' dvd_rfl hPsm)
          obtain ⟨Q, hQ, hPQ⟩ := hex
          have heq := monic_prime_dvd_prime_eq hPm (monic_of_mem_irredSuppK (Finset.mem_filter.mp hQ).1)
            hPr (prime_of_mem_irredSuppK (Finset.mem_filter.mp hQ).1) hPQ
          rw [heq]; exact (Finset.mem_filter.mp hQ).2
        have hPmemB : P ∈ (irredSuppK (sqfreePartK D)).filter (fun Q => Q.natDegree ≤ j₀) :=
          Finset.mem_filter.mpr ⟨mem_irredSuppK_sqfreePartK.mpr ⟨hP_in_D, hmD1⟩, hPdeg⟩
        rw [hmA1, pow_one]
        exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hPmemB) _
  have hdeg := Polynomial.natDegree_le_of_dvd hAB hBm.ne_zero
  dsimp only [A, B] at hdeg
  rw [Polynomial.natDegree_mul (sqfullPartK_monic _).ne_zero (j0SmoothSqfK_monic_35a j₀ _).ne_zero,
    Polynomial.natDegree_mul (sqfullPartK_monic _).ne_zero (j0SmoothSqfK_monic_35a j₀ _).ne_zero] at hdeg
  exact hdeg

omit [Fintype K] [CharP K 2] in
private theorem not_dvd_sqfullPartK_of_multK_one_35a {M Q : K[X]}
    (hQm : Q.Monic) (hQi : Irreducible Q) (hmult1 : multK M Q = 1) :
    ¬ (Q ∣ sqfullPartK M) := by
  intro hd
  have hQpr : Prime Q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hQi
  have hQ2 : 2 ≤ multK M Q := by
    unfold sqfullPartK at hd
    have hex : ∃ P ∈ (irredSuppK M).filter (fun P => 2 ≤ multK M P), Q ∣ P ^ multK M P := by
      by_contra hall; push Not at hall
      exact hQpr.not_isUnit
        ((IsCoprime.prod_right (fun P hP => hQi.coprime_iff_not_dvd.mpr (hall P hP))).isUnit_of_dvd' dvd_rfl hd)
    obtain ⟨P, hP, hQP⟩ := hex
    have heq := monic_prime_dvd_prime_eq hQm (monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)
      hQpr (prime_of_mem_irredSuppK (Finset.mem_filter.mp hP).1) (hQpr.dvd_of_dvd_pow hQP)
    rw [heq]; exact (Finset.mem_filter.mp hP).2
  omega

private theorem sum_biUnion_le_nat_35a {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β)
    (f : β → ℕ) : (∑ x ∈ s.biUnion t, f x) ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hun : (∑ x ∈ t a ∪ s.biUnion t, f x) ≤ (∑ x ∈ t a, f x) + ∑ x ∈ s.biUnion t, f x := by
      have h1 := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      omega
    exact hun.trans (Nat.add_le_add_left ih _)

set_option maxHeartbeats 800000 in
/-- **Walsh-Twisted Good Non-Colliding Fibre Power-Saving Bound (`good_fibre_avg_le_genLam_walsh`)**:
Uniformly for EVERY additive character `γ : K[X] →+ ZMod 2` and EVERY `j : ℕ`:
- For `j ≥ 1`, `deltaListR us` annihilates the additive phase `(-1)^{γ(X^n + x)}` into a `v`-independent
  `±1` sign, reducing directly to `Part32d.good_fibre_avg_le_genLam`.
- For `j = 0`, the character pulls back to `χ := walshPullbackFrobNorm πj γ` on `K[X] × K[X]` and is
  eliminated at step 0 of `weightedIteratedSubgroupCS` via `Part32b.genLam_vdc_walsh_avg_le_of_params_pow`. -/
theorem good_fibre_avg_le_genLam_walsh {k n j r₀ dD mW hstar j₀ D₀ Wstar y_min A E_A : ℕ}
    (hk : 1 ≤ k) (hodd : n + r₀ = 2 * dD + 1) (hmW : dD + mW = n) (hmW48 : 48 ≤ mW)
    (hj01 : 1 ≤ j₀) (hr0j0 : r₀ ≤ j₀)
    (hDrem_lo : (mW + 1) / 2 + hstar + D₀ + 1 ≤ mW)
    (hslack : 2 * dD + 6 * j₀ < 3 * mW)
    (hj0_qtr : j₀ ≤ mW / 4)
    (hWstar : r₀ + j₀ ≤ Wstar) (hymin : y_min ≤ mW / 2 - j₀) (hymin_hi : y_min ≤ mW - j₀)
    (hRdeg_bd : r₀ + (k * 2 ^ j) * (hstar + D₀) ≤ mW / 2)
    (hpack_bd : 2 * (k * 2 ^ j) * dD < (4 * (k * 2 ^ j) + 1) * (mW - j₀ + 1))
    (hdD_le : dD ≤ 2 * mW)
    (hE_thresh : vdcExpThreshold (4 * (k * 2 ^ j)) A ≤ E_A)
    (hB2_gap : 16 * (3 * (4 * (k * 2 ^ j)) + 3) ≤ j₀)
    (hj0_m : (qK K : ℝ) ^ (-(j₀ : ℤ)) ≤ (mW : ℝ) ^ (-(E_A : ℤ)))
    (hR_m : (qK K : ℝ) ^ (-((mW - 2 * (r₀ + (k * 2 ^ j) * (hstar + D₀)) : ℕ) : ℤ)) ≤
      (mW : ℝ) ^ (-(E_A : ℤ)))
    (hmW16_m : (qK K : ℝ) ^ (-((mW / 16 : ℕ) : ℤ)) ≤ (mW : ℝ) ^ (-(E_A : ℤ)))
    (πj : K[X]) (hπm : πj.Monic) (hπi : Irreducible πj) (hπd : πj.natDegree = r₀)
    (h : Fin k → K[X]) (hh_lt : ∀ i, (h i).natDegree < n)
    (γ : K[X] →+ ZMod 2)
    (us : List (degreeLT K n)) (hus : us.length = j) (x : degreeLT K n)
    (hgood : ∀ ε : Fin j → Bool, ∀ _i : Fin k,
      ¬ isAxisBadK πj h hstar j₀ D₀ Wstar y_min (monicOfDegLT (K := K) n (x + bitShiftSum us (ε ∘ Fin.cast hus))).1)
    (hnocoll : ¬ hasCrossCollK πj h j₀ us hus x) :
    let hdeg : πj.natDegree + 2 * mW ≤ n + 1 := by rw [hπd]; omega
    let K_eff := k * 2 ^ j
    |(1 / (subgroupCard (axisSubgroupK πj hdeg) : ℝ)) *
      ∑ v ∈ (univ : Finset (degreeLT K n)).filter (· ∈ axisSubgroupK πj hdeg),
        deltaListR us (walshCorrIntegrandK h n γ) (x + v)| ≤
      vdcPowConst (4 * K_eff) 1 (2 * K_eff) / (mW : ℝ) ^ A := by
  intro hdeg K_eff
  by_cases hj0_case : j = 0
  · have hus_nil : us = [] := List.eq_nil_of_length_eq_zero (hus.trans hj0_case)
    have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
    have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K))
    have hKeff1 : 1 ≤ K_eff := Nat.mul_pos hk (Nat.pos_of_ne_zero (by positivity))
    let Idx := (Fin j → Bool) × Fin k
    have hcard_Idx : Fintype.card Idx = K_eff := by
      dsimp only [Idx, K_eff]
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin, mul_comm]
    let F_of : Idx → K[X] := fun r =>
      (monicOfDegLT (K := K) n (x + bitShiftSum us (r.1 ∘ Fin.cast hus))).1 + h r.2
    let D_of : Idx → K[X] := fun r => axisD πj (F_of r)
    let E_of : Idx → K[X] := fun r => axisE πj (F_of r)
    have hDE_deg : ∀ r : Idx, (D_of r).Monic ∧ (D_of r).natDegree = dD ∧ (E_of r).natDegree ≤ dD := by
      intro r
      let F0 := monicOfDegLT (K := K) n (x + bitShiftSum us (r.1 ∘ Fin.cast hus))
      obtain ⟨hm, hd'⟩ := monic_add_shift_of_lt F0.2.1 F0.2.2 (hh_lt r.2)
      have hmul : (πj * F_of r).natDegree = 2 * dD + 1 := by
        rw [Polynomial.natDegree_mul hπm.ne_zero hm.ne_zero, hπd, hd']; omega
      exact axisD_monic_and_deg_of_odd_prod hπm hm hmul
    have hgood_r : ∀ r : Idx,
        (sqfullPartK (D_of r)).natDegree ≤ hstar ∧
        (j0SmoothSqfK j₀ (D_of r)).natDegree ≤ D₀ ∧
        ¬ isRoughEventK Wstar y_min (D_of r) := by
      intro r
      have hnb := hgood r.1 r.2
      unfold isAxisBadK at hnb; push Not at hnb
      obtain ⟨h1, h2, h3⟩ := hnb r.2
      exact ⟨h1, h2, h3⟩
    let M_of : Idx → K[X] := fun r => if πj ∣ D_of r then D_of r /ₘ πj else D_of r
    let Lam_of : Idx → K[X] := fun r => if πj ∣ D_of r then 1 else πj
    let caff_of : Idx → K[X] × K[X] := fun r =>
      if πj ∣ D_of r then splitPairK (E_of r /ₘ πj) else splitPairK (E_of r)
    let eps_of : Idx → ℤ := fun r =>
      if πj ∣ D_of r then -(oddInfSignK K (mW - 1)) else -(oddInfSignK K dD)
    let ind_of : Idx → (K[X] × K[X]) → ℤ := fun r y =>
      if πj ∣ D_of r then case2IndicatorK πj (E_of r /ₘ πj) (D_of r /ₘ πj) (frobNormMapK y) else 1
    have hM_props : ∀ r : Idx,
        (M_of r).Monic ∧ M_of r ∣ D_of r ∧ mW - 1 ≤ (M_of r).natDegree ∧ (M_of r).natDegree ≤ dD ∧
        (sqfullPartK (M_of r)).natDegree + (j0SmoothSqfK j₀ (M_of r)).natDegree ≤ hstar + D₀ := by
      intro r
      have hD := hDE_deg r
      have hg := hgood_r r
      dsimp only [M_of]
      split_ifs with hπD
      · have hmul : πj * (D_of r /ₘ πj) = D_of r := by
          have h1 := Polynomial.modByMonic_add_div (D_of r) πj
          rw [(Polynomial.modByMonic_eq_zero_iff_dvd hπm).mpr hπD, zero_add] at h1; exact h1
        have hqm : (D_of r /ₘ πj).Monic := by
          rw [Polynomial.Monic]
          have hlc := congrArg Polynomial.leadingCoeff hmul
          rw [Polynomial.leadingCoeff_mul, hπm.leadingCoeff, one_mul, hD.1.leadingCoeff] at hlc; exact hlc
        have hqd : (D_of r /ₘ πj).natDegree = mW - 1 := by
          have hd := congrArg Polynomial.natDegree hmul
          rw [Polynomial.natDegree_mul hπm.ne_zero hqm.ne_zero, hπd, hD.2.1] at hd; omega
        have hsum_deg := sqfull_mul_j0smooth_deg_le_of_div_35a (j₀ := j₀) hD.1 hπm hπD
        exact ⟨hqm, ⟨πj, by rw [mul_comm, hmul]⟩, by omega, by omega, by omega⟩
      · exact ⟨hD.1, dvd_rfl, by omega, by omega, by omega⟩
    set α := (mW + 1) / 2
    set β := mW / 2
    have hbal : α = β ∨ α = β + 1 := by dsimp only [α, β]; omega
    have hαβ : α + β = mW := by dsimp only [α, β]; omega
    have hmu_fact : ∀ (r : Idx) (y : K[X] × K[X]), y ∈ subBoxK α β 0 →
        muK (F_of r + πj * (frobNormMapK y) ^ 2) =
          (eps_of r * ind_of r y * chiSingleHcanK (M_of r) 0 (genLamAffineK (Lam_of r) (caff_of r) y)) *
            ∏ P ∈ irredSuppK (sqfreePartK (M_of r)),
              chiMultiPK_genLam (Lam_of r) (caff_of r) (M_of r) {0} P y := by
      intro r y hy
      have hWmem : frobNormMapK y ∈ degreeLT K mW := by
        have := (mem_subBoxK_zero_iff_frobNormMapK_mem hbal y).mp hy; rwa [hαβ] at this
      have hWdeg : (frobNormMapK y).natDegree ≤ mW - 1 := by
        by_cases h0 : frobNormMapK y = 0
        · rw [h0, Polynomial.natDegree_zero]; exact Nat.zero_le _
        · have := natDegree_lt_of_mem_degreeLTK hWmem h0; omega
      have hD := hDE_deg r
      dsimp only [M_of, Lam_of, caff_of, eps_of, ind_of]
      split_ifs with hπD
      · rw [muK_axis_case2 hπm hπi hπD (frobNormMapK y)]
        have hEmul : πj * (E_of r /ₘ πj) = E_of r := by
          have h1 := Polynomial.modByMonic_add_div (E_of r) πj
          rw [(Polynomial.modByMonic_eq_zero_iff_dvd hπm).mpr (axis_case2_dvd_E hπi hπD), zero_add] at h1; exact h1
        have hEdeg : (E_of r /ₘ πj).natDegree ≤ mW - 1 := by
          by_cases h0 : E_of r /ₘ πj = 0
          · rw [h0, Polynomial.natDegree_zero]; exact Nat.zero_le _
          · have hd := congrArg Polynomial.natDegree hEmul
            rw [Polynomial.natDegree_mul hπm.ne_zero h0, hπd] at hd; omega
        have hGeq : E_of r /ₘ πj + frobNormMapK y =
            frobNormMapK (genLamAffineK 1 (splitPairK (E_of r /ₘ πj)) y) + 0 := by
          rw [add_zero]; exact axis_case2_frobNorm_eq πj (F_of r) y
        have hGdeg : (frobNormMapK (genLamAffineK 1 (splitPairK (E_of r /ₘ πj)) y) + 0).natDegree ≤ mW - 1 := by
          rw [← hGeq]; exact (Polynomial.natDegree_add_le _ _).trans (max_le hEdeg hWdeg)
        have hDmul : πj * (D_of r /ₘ πj) = D_of r := by
          have h1 := Polynomial.modByMonic_add_div (D_of r) πj
          rw [(Polynomial.modByMonic_eq_zero_iff_dvd hπm).mpr hπD, zero_add] at h1; exact h1
        have hDm' : (D_of r /ₘ πj).Monic := by
          rw [Polynomial.Monic]
          have hlc := congrArg Polynomial.leadingCoeff hDmul
          rw [Polynomial.leadingCoeff_mul, hπm.leadingCoeff, one_mul, hD.1.leadingCoeff] at hlc; exact hlc
        have hDd' : (D_of r /ₘ πj).natDegree = mW - 1 := by
          have hd := congrArg Polynomial.natDegree hDmul
          rw [Polynomial.natDegree_mul hπm.ne_zero hDm'.ne_zero, hπd, hD.2.1] at hd; omega
        rw [hGeq]
        have hcrt := single_crt_split_of_sign_K (M := D_of r /ₘ πj) (u := 0) hDm'
          (genLamAffineK 1 (splitPairK (E_of r /ₘ πj)) y) (oddInfSignK K (mW - 1))
          (fun W hcop hW => muK_frob_single_odd (by omega) hGdeg hDm' hDd' hcop hW)
        rw [hcrt]; unfold chiMultiPK_genLam; ring
      · rw [muK_axis_case1 hπi hπD (frobNormMapK y)]
        have hGeq : E_of r + πj * frobNormMapK y =
            frobNormMapK (genLamAffineK πj (splitPairK (E_of r)) y) + 0 := by
          rw [add_zero]; exact axis_case1_frobNorm_eq πj (F_of r) y
        have hπWdeg : (πj * frobNormMapK y).natDegree ≤ dD :=
          Polynomial.natDegree_mul_le.trans (by rw [hπd]; omega)
        have hGdeg : (frobNormMapK (genLamAffineK πj (splitPairK (E_of r)) y) + 0).natDegree ≤ dD := by
          rw [← hGeq]; exact (Polynomial.natDegree_add_le _ _).trans (max_le hD.2.2 hπWdeg)
        rw [hGeq]
        have hcrt := single_crt_split_of_sign_K (M := D_of r) (u := 0) hD.1
          (genLamAffineK πj (splitPairK (E_of r)) y) (oddInfSignK K dD)
          (fun W hcop hW => muK_frob_single_odd (by omega) hGdeg hD.1 hD.2.1 hcop hW)
        rw [hcrt]; unfold chiMultiPK_genLam; ring
    let r0_idx : Idx := (fun _ => false, ⟨0, hk⟩)
    let S_lg : Idx → Finset K[X] := fun r => (irredSuppK (sqfreePartK (M_of r))).filter (fun P => j₀ < P.natDegree)
    let S_sm : Idx → Finset K[X] := fun r => (irredSuppK (sqfreePartK (M_of r))).filter (fun P => P.natDegree ≤ j₀)
    have hSlg_disj : ∀ r₁ r₂ : Idx, r₁ ≠ r₂ → Disjoint (S_lg r₁) (S_lg r₂) := by
      intro r₁ r₂ hne
      rw [Finset.disjoint_left]; intro P hP1 hP2
      have h1 := Finset.mem_filter.mp hP1
      have hPm := monic_of_mem_irredSuppK h1.1
      have hPi := irreducible_of_mem_irredSuppK h1.1
      have hP_D : ∀ r, P ∈ S_lg r → P ∣ D_of r := fun r hPr => by
        have hm := (Finset.mem_filter.mp hPr).1
        have h1' : P ∣ sqfreePartK (M_of r) := ((mem_irredSuppK_iff (sqfreePartK_monic _).ne_zero).mp hm).2.2
        have h2' : sqfreePartK (M_of r) ∣ M_of r :=
          ⟨sqfullPartK (M_of r), monic_eq_sqfreePartK_mul_sqfullPartK (hM_props r).1⟩
        exact dvd_trans (dvd_trans h1' h2') (hM_props r).2.1
      exact hnocoll ⟨r₁, r₂, hne, P, hPm, hPi, h1.2, hP_D r₁ hP1, hP_D r₂ hP2⟩
    have hSlg_deg_le : ∀ r : Idx, ∀ P ∈ S_lg r, P.natDegree ≤ mW - j₀ := by
      intro r P hP
      by_contra hgt; push Not at hgt
      have hPm := monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1
      have hPi := irreducible_of_mem_irredSuppK (Finset.mem_filter.mp hP).1
      have hPD : P ∣ D_of r := by
        have h1' : P ∣ sqfreePartK (M_of r) := ((mem_irredSuppK_iff (sqfreePartK_monic _).ne_zero).mp (Finset.mem_filter.mp hP).1).2.2
        exact dvd_trans (dvd_trans h1' ⟨sqfullPartK (M_of r), monic_eq_sqfreePartK_mul_sqfullPartK (hM_props r).1⟩) (hM_props r).2.1
      set A_r := D_of r /ₘ P
      have hPA : P * A_r = D_of r := by
        have h1 := Polynomial.modByMonic_add_div (D_of r) P
        rw [(Polynomial.modByMonic_eq_zero_iff_dvd hPm).mpr hPD, zero_add] at h1; exact h1
      have hAm : A_r.Monic := by
        rw [Polynomial.Monic]
        have hlc := congrArg Polynomial.leadingCoeff hPA
        rw [Polynomial.leadingCoeff_mul, hPm.leadingCoeff, one_mul, (hDE_deg r).1.leadingCoeff] at hlc; exact hlc
      have hAD : A_r ∣ D_of r := ⟨P, by rw [mul_comm, hPA]⟩
      have hAdeg : A_r.natDegree ≤ Wstar := by
        have hd := congrArg Polynomial.natDegree hPA
        rw [Polynomial.natDegree_mul hPm.ne_zero hAm.ne_zero, (hDE_deg r).2.1] at hd; omega
      have hdivA : D_of r /ₘ A_r = P := by
        have h1 := Polynomial.modByMonic_add_div (D_of r) A_r
        rw [(Polynomial.modByMonic_eq_zero_iff_dvd hAm).mpr hAD, zero_add] at h1
        exact mul_left_cancel₀ hAm.ne_zero (by rw [h1, mul_comm, hPA])
      have hrough : isRoughEventK Wstar y_min (D_of r) := by
        refine ⟨A_r, hAm, hAD, hAdeg, fun Q hQ => ?_⟩
        rw [hdivA] at hQ
        have hQP : Q = P := monic_prime_dvd_prime_eq (monic_of_mem_irredSuppK hQ) hPm
          (prime_of_mem_irredSuppK hQ) (UniqueFactorizationMonoid.irreducible_iff_prime.mp hPi)
          ((mem_irredSuppK_iff hPm.ne_zero).mp hQ).2.2
        rw [hQP]; omega
      exact (hgood_r r).2.2 hrough
    set Drem := ∏ P ∈ S_lg r0_idx, P
    have hDrem_m : Drem.Monic := Polynomial.monic_prod_of_monic _ _ (fun P hP =>
      monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)
    have hDrem_dvdM : Drem ∣ sqfreePartK (M_of r0_idx) := by
      dsimp only [Drem]
      rw [prod_monic_primes_dvd_iff_K
        (fun P hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)
        (fun P hP => prime_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)]
      intro P hP
      exact ((mem_irredSuppK_iff (sqfreePartK_monic _).ne_zero).mp (Finset.mem_filter.mp hP).1).2.2
    have hDrem_sqf : Squarefree Drem := (sqfreePartK_squarefree (M_of r0_idx)).squarefree_of_dvd hDrem_dvdM
    have hDrem_dvdD : Drem ∣ D_of r0_idx :=
      dvd_trans (dvd_trans hDrem_dvdM ⟨sqfullPartK (M_of r0_idx),
        monic_eq_sqfreePartK_mul_sqfullPartK (hM_props r0_idx).1⟩) (hM_props r0_idx).2.1
    have hDrem_supp : irredSuppK Drem = S_lg r0_idx :=
      irredSuppK_prod_monic_primes _ (fun P hP =>
        ⟨monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1,
          prime_of_mem_irredSuppK (Finset.mem_filter.mp hP).1⟩)
    have hDrem_deg : (mW + 1) / 2 ≤ Drem.natDegree := by
      have hsplit : sqfreePartK (M_of r0_idx) = j0SmoothSqfK j₀ (M_of r0_idx) * Drem := by
        have heq := eq_prod_irredSuppK_of_monic_sqf (sqfreePartK_monic (M_of r0_idx))
          (sqfreePartK_squarefree (M_of r0_idx))
        conv_lhs => rw [heq]
        rw [← Finset.prod_filter_mul_prod_filter_not (irredSuppK (sqfreePartK (M_of r0_idx)))
          (fun P => P.natDegree ≤ j₀)]
        congr 1; exact Finset.prod_congr (by ext P; simp [S_lg, not_le]) (fun _ _ => rfl)
      have hM_eq := monic_eq_sqfreePartK_mul_sqfullPartK (hM_props r0_idx).1
      rw [hsplit] at hM_eq
      have hsm_m : (j0SmoothSqfK j₀ (M_of r0_idx)).Monic := j0SmoothSqfK_monic_35a j₀ _
      have hd := congrArg Polynomial.natDegree hM_eq
      rw [Polynomial.natDegree_mul (hsm_m.mul hDrem_m).ne_zero (sqfullPartK_monic _).ne_zero,
        Polynomial.natDegree_mul hsm_m.ne_zero hDrem_m.ne_zero] at hd
      have hMp0 := hM_props r0_idx
      omega
    have hnotRough_r0 : ¬ isRoughEventK Wstar (mW / 2 - j₀) (D_of r0_idx) := fun ⟨A, hAm, hAD, hAd, hAr⟩ =>
      (hgood_r r0_idx).2.2 ⟨A, hAm, hAD, hAd, fun P hP => le_trans hymin (hAr P hP)⟩
    obtain ⟨Qstar, hQmon, hQsqf, hQdvd, hQlo, hQhi, hQ3⟩ := exists_three_case_target_of_not_rough
      (hDE_deg r0_idx).1 hDrem_m hDrem_sqf hDrem_dvdD
      (fun P hP => by rw [hDrem_supp] at hP; exact (Finset.mem_filter.mp hP).2)
      hDrem_deg (by rw [(hDE_deg r0_idx).2.1]; exact hslack) hj0_qtr (by omega)
      (by rw [(hDE_deg r0_idx).2.1]; omega) hnotRough_r0
    have hQsub : irredSuppK Qstar ⊆ S_lg r0_idx := by
      intro P hP
      rw [← hDrem_supp]
      exact (mem_irredSuppK_iff hDrem_m.ne_zero).mpr
        ⟨monic_of_mem_irredSuppK hP, irreducible_of_mem_irredSuppK hP,
          dvd_trans ((mem_irredSuppK_iff hQmon.ne_zero).mp hP).2.2 hQdvd⟩
    set AllLg := (univ : Finset Idx).biUnion S_lg
    set U_lg := AllLg \ irredSuppK Qstar
    have hUlg_mon : ∀ P ∈ U_lg.toList, P.Monic := fun P hP => by
      obtain ⟨r, _, hPr⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp (Finset.mem_toList.mp hP)).1
      exact monic_of_mem_irredSuppK (Finset.mem_filter.mp hPr).1
    have hUlg_pr : ∀ P ∈ U_lg.toList, Prime P := fun P hP => by
      obtain ⟨r, _, hPr⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp (Finset.mem_toList.mp hP)).1
      exact prime_of_mem_irredSuppK (Finset.mem_filter.mp hPr).1
    have hUlg_cap : ∀ P ∈ U_lg.toList, P.natDegree ≤ mW - j₀ := fun P hP => by
      obtain ⟨r, _, hPr⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp (Finset.mem_toList.mp hP)).1
      exact hSlg_deg_le r P hPr
    have hUlg_deg_sum : (U_lg.toList.map Polynomial.natDegree).sum ≤ K_eff * dD := by
      have hsum1 : (U_lg.toList.map Polynomial.natDegree).sum = ∑ P ∈ U_lg, P.natDegree := by
        rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
      rw [hsum1]
      calc ∑ P ∈ U_lg, P.natDegree ≤ ∑ P ∈ AllLg, P.natDegree :=
            Finset.sum_le_sum_of_subset Finset.sdiff_subset
        _ ≤ ∑ r : Idx, ∑ P ∈ S_lg r, P.natDegree := sum_biUnion_le_nat_35a univ S_lg Polynomial.natDegree
        _ ≤ ∑ _r : Idx, dD := Finset.sum_le_sum (fun r _ => by
            have hpr_dvd : (∏ P ∈ S_lg r, P) ∣ D_of r := by
              have h1 : (∏ P ∈ S_lg r, P) ∣ sqfreePartK (M_of r) := by
                rw [prod_monic_primes_dvd_iff_K
                  (fun P hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)
                  (fun P hP => prime_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)]
                intro P hP
                exact ((mem_irredSuppK_iff (sqfreePartK_monic _).ne_zero).mp (Finset.mem_filter.mp hP).1).2.2
              exact dvd_trans (dvd_trans h1 ⟨sqfullPartK (M_of r),
                monic_eq_sqfreePartK_mul_sqfullPartK (hM_props r).1⟩) (hM_props r).2.1
            have hle := Polynomial.natDegree_le_of_dvd hpr_dvd (hDE_deg r).1.ne_zero
            rw [Polynomial.natDegree_prod_of_monic _ _ (fun P hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1),
              (hDE_deg r).2.1] at hle
            exact hle)
        _ = K_eff * dD := by rw [Finset.sum_const, Finset.card_univ, hcard_Idx, smul_eq_mul]
    set Bs := greedyBinPackK (mW - j₀) U_lg.toList
    have hBs_len : Bs.length ≤ 4 * K_eff := by
      have hpack' : 2 * (U_lg.toList.map Polynomial.natDegree).sum < (2 * (2 * K_eff) + 1) * (mW - j₀ + 1) := by
        have h1 : 2 * (U_lg.toList.map Polynomial.natDegree).sum ≤ 2 * (K_eff * dD) := Nat.mul_le_mul_left 2 hUlg_deg_sum
        have h2 : 2 * (K_eff * dD) = 2 * (k * 2 ^ j) * dD := by dsimp only [K_eff]; ring
        have h3 : 2 * (2 * K_eff) + 1 = 4 * (k * 2 ^ j) + 1 := by dsimp only [K_eff]; ring
        rw [h3]; omega
      have h1 := card_greedyBinPackK_le_two_mul_s (W := mW - j₀) (s := 2 * K_eff) (by omega) hUlg_mon hpack'
      have hmul : 2 * (2 * K_eff) = 4 * K_eff := by ring
      dsimp only [Bs]; omega
    let owner : K[X] → Idx := fun P =>
      if hP : ∃ r : Idx, P ∈ S_lg r then Classical.choose hP else r0_idx
    have howner_eq : ∀ (r : Idx) (P : K[X]), P ∈ S_lg r → owner P = r := by
      intro r P hPr
      have hex : ∃ r' : Idx, P ∈ S_lg r' := ⟨r, hPr⟩
      dsimp only [owner]; rw [dite_eq_left hex]
      have hch := Classical.choose_spec hex
      by_contra hne
      exact Finset.disjoint_left.mp (hSlg_disj _ _ hne) hch hPr
    set R := πj * (∏ r : Idx, sqfullPartK (M_of r)) * (∏ r : Idx, j0SmoothSqfK j₀ (M_of r))
    have h1m : (∏ r : Idx, sqfullPartK (M_of r)).Monic :=
      Polynomial.monic_prod_of_monic _ _ (fun r _ => sqfullPartK_monic _)
    have h2m : (∏ r : Idx, j0SmoothSqfK j₀ (M_of r)).Monic :=
      Polynomial.monic_prod_of_monic _ _ (fun r _ => j0SmoothSqfK_monic_35a j₀ _)
    have hRm : R.Monic := (hπm.mul h1m).mul h2m
    have hRdeg : R.natDegree ≤ r₀ + K_eff * (hstar + D₀) := by
      have hd1 : (∏ r : Idx, sqfullPartK (M_of r)).natDegree = ∑ r : Idx, (sqfullPartK (M_of r)).natDegree :=
        Polynomial.natDegree_prod_of_monic _ _ (fun r _ => sqfullPartK_monic _)
      have hd2 : (∏ r : Idx, j0SmoothSqfK j₀ (M_of r)).natDegree = ∑ r : Idx, (j0SmoothSqfK j₀ (M_of r)).natDegree :=
        Polynomial.natDegree_prod_of_monic _ _ (fun r _ => j0SmoothSqfK_monic_35a j₀ _)
      dsimp only [R]
      rw [Polynomial.natDegree_mul (hπm.mul h1m).ne_zero h2m.ne_zero,
        Polynomial.natDegree_mul hπm.ne_zero h1m.ne_zero, hπd, hd1, hd2,
        add_assoc, ← Finset.sum_add_distrib]
      refine Nat.add_le_add_left ?_ r₀
      calc ∑ r : Idx, ((sqfullPartK (M_of r)).natDegree + (j0SmoothSqfK j₀ (M_of r)).natDegree)
          ≤ ∑ _r : Idx, (hstar + D₀) := Finset.sum_le_sum (fun r _ => (hM_props r).2.2.2.2)
        _ = K_eff * (hstar + D₀) := by rw [Finset.sum_const, Finset.card_univ, hcard_Idx, smul_eq_mul]
    have hcopRQ : IsCoprime R Qstar := by
      have hcop_P : ∀ Q ∈ irredSuppK Qstar, IsCoprime R Q := by
        intro Q hQ
        have hQm := monic_of_mem_irredSuppK hQ
        have hQi := irreducible_of_mem_irredSuppK hQ
        have hQ_r0 := hQsub hQ
        have hQj0 : j₀ < Q.natDegree := (Finset.mem_filter.mp hQ_r0).2
        have hcop1 : IsCoprime πj Q := (hQi.coprime_iff_not_dvd.mpr (fun hd => by
          have := Polynomial.natDegree_le_of_dvd hd hπm.ne_zero; rw [hπd] at this; omega)).symm
        have hcop2 : IsCoprime (∏ r : Idx, sqfullPartK (M_of r)) Q := IsCoprime.prod_left (fun r _ =>
          (hQi.coprime_iff_not_dvd.mpr (fun hd => by
            by_cases hrr : r = r0_idx
            · rw [hrr] at hd
              have hQ1 : multK (M_of r0_idx) Q = 1 :=
                (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hQ_r0).1).2
              exact not_dvd_sqfullPartK_of_multK_one_35a hQm hQi hQ1 hd
            · have hQD_r : Q ∣ D_of r :=
                dvd_trans (dvd_trans hd ⟨sqfreePartK (M_of r),
                  by rw [mul_comm, ← monic_eq_sqfreePartK_mul_sqfullPartK (hM_props r).1]⟩) (hM_props r).2.1
              have hQD_r0 : Q ∣ D_of r0_idx :=
                dvd_trans (dvd_trans ((mem_irredSuppK_iff (sqfreePartK_monic _).ne_zero).mp
                  (Finset.mem_filter.mp hQ_r0).1).2.2
                  ⟨sqfullPartK (M_of r0_idx), monic_eq_sqfreePartK_mul_sqfullPartK (hM_props r0_idx).1⟩)
                  (hM_props r0_idx).2.1
              exact hnocoll ⟨r, r0_idx, hrr, Q, hQm, hQi, hQj0, hQD_r, hQD_r0⟩)).symm)
        have hcop3 : IsCoprime (∏ r : Idx, j0SmoothSqfK j₀ (M_of r)) Q := IsCoprime.prod_left (fun r _ =>
          IsCoprime.prod_left (fun P hP => (hQi.coprime_iff_not_dvd.mpr (fun hd => by
            have hPm := monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1
            have := Polynomial.natDegree_le_of_dvd hd hPm.ne_zero
            have := (Finset.mem_filter.mp hP).2; omega)).symm))
        exact (hcop1.mul_left hcop2).mul_left hcop3
      rw [eq_prod_irredSuppK_of_monic_sqf hQmon hQsqf]
      exact IsCoprime.prod_right hcop_P
    let fR : (K[X] × K[X]) → ℤ := fun y =>
      ∏ r : Idx, (eps_of r * ind_of r y *
        chiSingleHcanK (M_of r) 0 (genLamAffineK (Lam_of r) (caff_of r) y) *
        ∏ P ∈ S_sm r, chiMultiPK_genLam (Lam_of r) (caff_of r) (M_of r) {0} P y)
    have hfR_abs : ∀ y, |fR y| ≤ 1 := by
      intro y; dsimp only [fR]; rw [Finset.abs_prod]
      refine (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun r _ => ?_)).trans_eq Finset.prod_const_one
      rw [abs_mul, abs_mul, abs_mul]
      have h1 : |eps_of r| ≤ 1 := by
        dsimp only [eps_of]; split_ifs <;> rw [abs_neg, abs_oddInfSignK]
      have h2 : |ind_of r y| ≤ 1 := by
        dsimp only [ind_of]; split_ifs
        · exact abs_case2IndicatorK_le_one _ _ _ _
        · norm_num
      have h3 : |chiSingleHcanK (M_of r) 0 (genLamAffineK (Lam_of r) (caff_of r) y)| ≤ 1 :=
        abs_chiSingleHcanK_le_one _ _ _
      have h4 : |∏ P ∈ S_sm r, chiMultiPK_genLam (Lam_of r) (caff_of r) (M_of r) {0} P y| ≤ 1 := by
        rw [Finset.abs_prod]
        exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
          (fun P _ => abs_chiMultiPK_genLam_le_one _ _ _ _ _ _)).trans_eq Finset.prod_const_one
      have ha : |eps_of r| * |ind_of r y| ≤ 1 :=
        (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
      have hb : |eps_of r| * |ind_of r y| * |chiSingleHcanK (M_of r) 0 (genLamAffineK (Lam_of r) (caff_of r) y)| ≤ 1 :=
        (mul_le_mul ha h3 (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
      exact (mul_le_mul hb h4 (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
    have hfR_inv : ∀ y t₁ t₂, fR (y.1 + R * t₁, y.2 + R * t₂) = fR y := by
      intro y t₁ t₂
      dsimp only [fR]
      refine Finset.prod_congr rfl (fun r _ => ?_)
      have hπR : πj ∣ R := dvd_mul_of_dvd_left (dvd_mul_right πj _) _
      have hsqR : sqfullPartK (M_of r) ∣ R :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ r)) _) _
      have hsmR : j0SmoothSqfK j₀ (M_of r) ∣ R :=
        dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ r)) _
      have hind_eq : ind_of r (y.1 + R * t₁, y.2 + R * t₂) = ind_of r y := by
        dsimp only [ind_of]; split_ifs
        · have hfn : frobNormMapK (y.1 + R * t₁, y.2 + R * t₂) =
              frobNormMapK y + R ^ 2 * frobNormMapK (t₁, t₂) := by
            unfold frobNormMapK; rw [CharTwo.add_sq, CharTwo.add_sq]; ring
          rw [hfn]
          obtain ⟨qR, hqR⟩ := hπR
          rw [show R ^ 2 * frobNormMapK (t₁, t₂) = πj * (πj * qR ^ 2 * frobNormMapK (t₁, t₂)) by rw [hqR]; ring]
          exact case2IndicatorK_periodic _ _ _ _ _
        · rfl
      have hchiH_eq : chiSingleHcanK (M_of r) 0 (genLamAffineK (Lam_of r) (caff_of r) (y.1 + R * t₁, y.2 + R * t₂)) =
          chiSingleHcanK (M_of r) 0 (genLamAffineK (Lam_of r) (caff_of r) y) := by
        have hyadd : (y.1 + R * t₁, y.2 + R * t₂) = y + (R * (t₁, t₂).1, R * (t₁, t₂).2) := rfl
        rw [hyadd, genLamAffineK_add, genLamLinearK_smul (Lam_of r) R (t₁, t₂)]
        exact chiSingleHcanK_periodic hsqR _ _ (dvd_mul_right R _) (dvd_mul_right R _)
      have hsm_eq : (∏ P ∈ S_sm r, chiMultiPK_genLam (Lam_of r) (caff_of r) (M_of r) {0} P (y.1 + R * t₁, y.2 + R * t₂)) =
          ∏ P ∈ S_sm r, chiMultiPK_genLam (Lam_of r) (caff_of r) (M_of r) {0} P y := by
        refine Finset.prod_congr rfl (fun P hP => ?_)
        have hPm := monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1
        have hPR : P ∣ R := dvd_trans (Finset.dvd_prod_of_mem _ hP) hsmR
        rw [chiMultiPK_genLam_modByMonic _ _ _ _ hPm (y.1 + R * t₁, y.2 + R * t₂),
          chiMultiPK_genLam_modByMonic _ _ _ _ hPm y]
        have h1 : (y.1 + R * t₁) %ₘ P = y.1 %ₘ P :=
          modByMonic_eq_of_dvd_sub_K hPm (by rw [add_sub_cancel_left]; exact dvd_mul_of_dvd_left hPR t₁)
        have h2 : (y.2 + R * t₂) %ₘ P = y.2 %ₘ P :=
          modByMonic_eq_of_dvd_sub_K hPm (by rw [add_sub_cancel_left]; exact dvd_mul_of_dvd_left hPR t₂)
        rw [h1, h2]
      rw [hind_eq, hchiH_eq, hsm_eq]
    let data : GenLamFibreSplitDataK K :=
      { α := α
        β := β
        hbal := hbal
        x₀ := 0
        L := 1
        t := Bs.length
        j₀ := j₀
        R := R
        B := fun idx => Bs[idx]
        Qstar := Qstar
        fR := fR
        compLam := fun P => Lam_of (owner P)
        compCaff := fun P => caff_of (owner P)
        compM := fun P => M_of (owner P)
        compU := fun _ => {0}
        hRm := hRm
        hRdegA := by dsimp only [α, K_eff] at *; omega
        hRdegB := by dsimp only [β, K_eff] at *; omega
        hfR_abs := hfR_abs
        hfR_inv := hfR_inv
        hBm := fun idx => greedyBinPackK_monic hUlg_mon Bs[idx] (List.getElem_mem idx.2)
        hBdeg := fun idx => by
          have := greedyBinPackK_cap hUlg_mon hUlg_cap Bs[idx] (List.getElem_mem idx.2); omega
        hQmon := hQmon
        hQsqf := hQsqf
        hQdegA := by dsimp only [α]; omega
        hQdegB := by dsimp only [β]; omega
        hQdeg_lt := by omega
        hQdeg1 := by omega
        hcopRQ := hcopRQ
        hcopBQ := fun idx => greedyBinPackK_isCoprime_of_all (W := mW - j₀) (Q := Qstar) (fun P hP => by
          have hPnd : P ∉ irredSuppK Qstar := (Finset.mem_sdiff.mp (Finset.mem_toList.mp hP)).2
          have hPm := hUlg_mon P hP; have hPr := hUlg_pr P hP
          exact hPr.irreducible.coprime_iff_not_dvd.mpr (fun hd =>
            hPnd ((mem_irredSuppK_iff hQmon.ne_zero).mpr ⟨hPm, hPr.irreducible, hd⟩))) Bs[idx] (List.getElem_mem idx.2)
        hQ_lam := fun P hP => by
          have hPr0 := hQsub hP
          rw [howner_eq r0_idx P hPr0]
          dsimp only [Lam_of]; split_ifs
          · exact (irreducible_of_mem_irredSuppK hP).not_isUnit ∘ isUnit_of_dvd_one
          · intro hd; have hPle := Polynomial.natDegree_le_of_dvd hd hπm.ne_zero
            have hPgt := (Finset.mem_filter.mp hPr0).2; rw [hπd] at hPle; omega
        hB_lam := fun idx P hP => by
          have hPin := greedyBinPackK_irredSuppK_subset hUlg_mon hUlg_pr Bs[idx] (List.getElem_mem idx.2) P hP
          obtain ⟨r, _, hPr⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp (Finset.mem_toList.mp hPin)).1
          rw [howner_eq r P hPr]
          dsimp only [Lam_of]; split_ifs
          · exact (irreducible_of_mem_irredSuppK hP).not_isUnit ∘ isUnit_of_dvd_one
          · intro hd; have hPle := Polynomial.natDegree_le_of_dvd hd hπm.ne_zero
            have hPgt := (Finset.mem_filter.mp hPr).2; rw [hπd] at hPle; omega
        hQ_good := fun P hP => by
          have hPr0 := hQsub hP
          rw [howner_eq r0_idx P hPr0]
          have hPm := monic_of_mem_irredSuppK hP
          have hPr := prime_of_mem_irredSuppK hP
          have hsq := mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hPr0).1
          refine ⟨((mem_irredSuppK_iff (hM_props r0_idx).1.ne_zero).mp hsq.1).2.2, ?_,
            (Finset.mem_filter.mp hPr0).2, Finset.singleton_nonempty 0, by simp,
            fun u₁ hu₁ u₂ hu₂ hne => absurd ((Finset.mem_singleton.mp hu₁).trans (Finset.mem_singleton.mp hu₂).symm) hne⟩
          intro h2
          have hle := (pow_dvd_iff_multK_le hPm hPr (hM_props r0_idx).1.ne_zero 2).mp h2
          omega
        hB_U := fun _ _ _ => by simp }
    let χ : (K[X] × K[X]) →+ ZMod 2 := walshPullbackFrobNorm πj γ
    have hsum_eq : (∑ v ∈ (univ : Finset (degreeLT K n)).filter (· ∈ axisSubgroupK πj hdeg),
        deltaListR us (walshCorrIntegrandK h n γ) (x + v)) =
        (signZ2 (γ (monicOfDegLT (K := K) n x).1) : ℝ) * (subBoxSumK_genLam_walsh data χ : ℝ) := by
      rw [sum_axisSubgroupK_eq hπm.ne_zero hdeg]
      have hbij : (∑ W : degreeLT K mW, deltaListR us (walshCorrIntegrandK h n γ) (x + axisShiftEl πj hdeg W)) =
          ∑ y ∈ subBoxK data.α data.β data.x₀,
            (signZ2 (γ (monicOfDegLT (K := K) n x).1) : ℝ) *
            ((signZ2 (χ y) * data.fR y *
              (∏ idx : Fin data.t, chiProdK_genLam data.compLam data.compCaff data.compM data.compU (data.B idx) y) *
              chiProdK_genLam data.compLam data.compCaff data.compM data.compU data.Qstar y : ℤ) : ℝ) := by
        refine Finset.sum_bij (fun W _ => splitPairK W.1)
          (fun W _ => (mem_subBoxK_zero_iff_frobNormMapK_mem hbal (splitPairK W.1)).mpr
            (by rw [frobNormMapK_splitPairK, hαβ]; exact W.2))
          (fun W₁ _ W₂ _ heq => Subtype.ext (by
            have := congrArg frobNormMapK heq; rwa [frobNormMapK_splitPairK, frobNormMapK_splitPairK] at this))
          (fun y hy => ⟨⟨frobNormMapK y, by
              have := (mem_subBoxK_zero_iff_frobNormMapK_mem hbal y).mp hy; rwa [hαβ] at this⟩,
            Finset.mem_univ _, frobNormMapK_injective (frobNormMapK_splitPairK _)⟩)
          (fun W _ => ?_)
        set y := splitPairK W.1
        have hy : y ∈ subBoxK α β 0 :=
          (mem_subBoxK_zero_iff_frobNormMapK_mem hbal y).mpr (by rw [frobNormMapK_splitPairK, hαβ]; exact W.2)
        unfold walshCorrIntegrandK
        rw [deltaListR_mul_eq]
        have hphase_eq : deltaListR us (fun u => (signZ2 (γ (monicOfDegLT (K := K) n u).1) : ℝ))
            (x + axisShiftEl πj hdeg W) =
            (signZ2 (γ (monicOfDegLT (K := K) n x).1) : ℝ) * (signZ2 (χ y) : ℝ) := by
          rw [hus_nil]; simp only [deltaListR]
          rw [monicOfDegLT_add]
          change (signZ2 (γ ((monicOfDegLT (K := K) n x).1 + πj * W.1 ^ 2)) : ℝ) = _
          rw [map_add, signZ2_add, Int.cast_mul]
          congr 2; dsimp only [χ, walshPullbackFrobNorm, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
          rw [frobNormMapK_splitPairK]
        rw [hphase_eq]
        rw [deltaListR_eq_prod_bits]
        let eB : (Fin us.length → Bool) ≃ (Fin j → Bool) := Equiv.arrowCongr (finCongr hus) (Equiv.refl Bool)
        have hprod_id : (∏ ε : Fin us.length → Bool, corrIntegrandK h n (x + axisShiftEl πj hdeg W + bitShiftSum us ε)) =
            ((∏ r : Idx, muK (F_of r + πj * (frobNormMapK y) ^ 2) : ℤ) : ℝ) := by
          rw [Int.cast_prod, Fintype.prod_prod_type]
          refine Fintype.prod_equiv eB _ _ (fun ε => ?_)
          unfold corrIntegrandK; rw [Int.cast_prod]
          refine Finset.prod_congr rfl (fun i _ => ?_)
          congr 2
          have hbit : eB ε ∘ Fin.cast hus = ε := by funext l; simp [eB]
          dsimp only [F_of]; rw [hbit]
          change (monicOfDegLT (K := K) n (x + axisShiftEl πj hdeg W + bitShiftSum us ε)).1 + h i =
            (monicOfDegLT (K := K) n (x + bitShiftSum us ε)).1 + h i + πj * (frobNormMapK (splitPairK W.1)) ^ 2
          rw [frobNormMapK_splitPairK, show x + axisShiftEl πj hdeg W + bitShiftSum us ε =
              (x + bitShiftSum us ε) + axisShiftEl πj hdeg W by abel, monicOfDegLT_add]
          change _ + (πj * W.1 ^ 2) + h i = _; ring
        rw [hprod_id]
        have hfactor : (∏ r : Idx, muK (F_of r + πj * (frobNormMapK y) ^ 2)) =
            fR y * ∏ P ∈ AllLg, chiMultiPK_genLam (data.compLam P) (data.compCaff P) (data.compM P) (data.compU P) P y := by
          simp_rw [hmu_fact _ y hy]
          have hsplit_r : ∀ r : Idx,
              (∏ P ∈ irredSuppK (sqfreePartK (M_of r)),
                chiMultiPK_genLam (Lam_of r) (caff_of r) (M_of r) {0} P y) =
              (∏ P ∈ S_sm r, chiMultiPK_genLam (Lam_of r) (caff_of r) (M_of r) {0} P y) *
              (∏ P ∈ S_lg r, chiMultiPK_genLam (Lam_of r) (caff_of r) (M_of r) {0} P y) := fun r => by
            rw [← Finset.prod_filter_mul_prod_filter_not (irredSuppK (sqfreePartK (M_of r))) (fun P => P.natDegree ≤ j₀)]
            congr 1; exact Finset.prod_congr (by ext P; simp [S_lg, not_le]) (fun _ _ => rfl)
          simp_rw [hsplit_r, ← mul_assoc]
          rw [Finset.prod_mul_distrib]
          congr 1
          symm
          rw [Finset.prod_biUnion (fun r₁ _ r₂ _ hne => hSlg_disj r₁ r₂ hne)]
          refine Finset.prod_congr rfl (fun r _ => Finset.prod_congr rfl (fun P hP => ?_))
          dsimp only [data]; rw [howner_eq r P hP]
        have hAllLg_split : (∏ P ∈ AllLg, chiMultiPK_genLam (data.compLam P) (data.compCaff P) (data.compM P) (data.compU P) P y) =
            (∏ idx : Fin data.t, chiProdK_genLam data.compLam data.compCaff data.compM data.compU (data.B idx) y) *
            chiProdK_genLam data.compLam data.compCaff data.compM data.compU data.Qstar y := by
          have h1 : (∏ P ∈ AllLg, chiMultiPK_genLam (data.compLam P) (data.compCaff P) (data.compM P) (data.compU P) P y) =
              (∏ P ∈ U_lg, chiMultiPK_genLam (data.compLam P) (data.compCaff P) (data.compM P) (data.compU P) P y) *
              chiProdK_genLam data.compLam data.compCaff data.compM data.compU data.Qstar y := by
            unfold chiProdK_genLam
            have hQsubA : irredSuppK Qstar ⊆ AllLg :=
              hQsub.trans (Finset.subset_biUnion_of_mem S_lg (Finset.mem_univ r0_idx))
            rw [← Finset.prod_sdiff hQsubA]
          rw [h1]; congr 1
          have hBs_pw : Bs.Pairwise IsCoprime :=
            greedyBinPackK_pairwise_coprime hUlg_mon hUlg_pr (Finset.nodup_toList U_lg)
          have hBs_disj : ∀ (i₁ i₂ : Fin Bs.length), i₁ ≠ i₂ →
              Disjoint (irredSuppK Bs[i₁]) (irredSuppK Bs[i₂]) := by
            intro i₁ i₂ hne
            have hcop : IsCoprime Bs[i₁] Bs[i₂] := by
              rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
              · exact List.pairwise_iff_getElem.mp hBs_pw i₁.1 i₂.1 i₁.2 i₂.2 hlt
              · exact (List.pairwise_iff_getElem.mp hBs_pw i₂.1 i₁.1 i₂.2 i₁.2 hgt).symm
            rw [Finset.disjoint_left]; intro P hP1 hP2
            exact (prime_of_mem_irredSuppK hP1).not_isUnit (hcop.isUnit_of_dvd'
              ((mem_irredSuppK_iff (data.hBm i₁).ne_zero).mp hP1).2.2
              ((mem_irredSuppK_iff (data.hBm i₂).ne_zero).mp hP2).2.2)
          have hUlg_eq_biUnion : U_lg = (univ : Finset (Fin Bs.length)).biUnion (fun idx => irredSuppK Bs[idx]) := by
            ext P
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
            constructor
            · intro hP
              have hPmem : P ∈ U_lg.toList := Finset.mem_toList.mpr hP
              have hPm := hUlg_mon P hPmem; have hPr := hUlg_pr P hPmem
              have hPdvd : P ∣ Bs.prod := by rw [greedyBinPackK_prod]; exact List.dvd_prod hPmem
              have hex : ∃ idx : Fin Bs.length, P ∣ Bs[idx] := by
                have hlist : ∀ (l : List K[X]), P ∣ l.prod → ∃ idx : Fin l.length, P ∣ l[idx] := by
                  intro l; induction l with
                  | nil => intro h; exact absurd (isUnit_of_dvd_one h) hPr.not_isUnit
                  | cons a l ih =>
                    intro h; rw [List.prod_cons] at h
                    rcases hPr.dvd_or_dvd h with ha | hl
                    · exact ⟨⟨0, by simp⟩, ha⟩
                    · obtain ⟨idx, hidx⟩ := ih hl; exact ⟨idx.succ, hidx⟩
                exact hlist Bs hPdvd
              obtain ⟨idx, hidx⟩ := hex
              exact ⟨idx, (mem_irredSuppK_iff (data.hBm idx).ne_zero).mpr ⟨hPm, hPr.irreducible, hidx⟩⟩
            · rintro ⟨idx, hP⟩
              exact Finset.mem_toList.mp (greedyBinPackK_irredSuppK_subset hUlg_mon hUlg_pr Bs[idx] (List.getElem_mem idx.2) P hP)
          conv_lhs => rw [hUlg_eq_biUnion]
          rw [Finset.prod_biUnion (fun i₁ _ i₂ _ hne => hBs_disj i₁ i₂ hne)]
          rfl
        rw [hfactor, hAllLg_split]; push_cast; ring
      rw [hbij, ← Finset.mul_sum, ← Int.cast_sum]; rfl
    rw [subgroupCard_axisSubgroupK hπm.ne_zero hdeg, hsum_eq, Nat.cast_pow, one_div,
      ← mul_assoc, mul_comm ((qK K : ℝ) ^ mW)⁻¹, mul_assoc, abs_mul]
    have hsx : |(signZ2 (γ (monicOfDegLT (K := K) n x).1) : ℝ)| = 1 := by
      exact_mod_cast abs_signZ2_K (γ (monicOfDegLT (K := K) n x).1)
    rw [hsx, one_mul, inv_mul_eq_div, abs_div, abs_of_pos (pow_pos hqpos mW)]
    have hB_cnt : (∑ idx : Fin data.t, (irredSuppK (data.B idx)).card) ≤ 2 * K_eff * mW := by
      calc ∑ idx : Fin data.t, (irredSuppK (data.B idx)).card
          ≤ ∑ idx : Fin data.t, (data.B idx).natDegree := Finset.sum_le_sum (fun idx _ =>
              card_irredSuppK_le_natDegree_35a (data.hBm idx).ne_zero)
        _ = (Bs.map Polynomial.natDegree).sum := by
            have hls : ∀ (l : List K[X]), (∑ idx : Fin l.length, l[idx].natDegree) = (l.map Polynomial.natDegree).sum := by
              intro l; induction l with
              | nil => simp
              | cons a l ih =>
                  rw [show (∑ idx : Fin (a :: l).length, (a :: l)[idx].natDegree) =
                      (∑ idx : Fin (l.length + 1), (a :: l)[idx.1].natDegree) from rfl,
                    Fin.sum_univ_succ]
                  simp
            exact hls Bs
        _ = (U_lg.toList.map Polynomial.natDegree).sum := greedyBinPackK_deg_sum hUlg_mon
        _ ≤ K_eff * dD := hUlg_deg_sum
        _ ≤ 2 * K_eff * mW := by nlinarith
    have hω_le_Q : data.omegaStar ≤ Qstar.natDegree :=
      card_irredSuppK_le_natDegree_35a hQmon.ne_zero
    have hω_j0 : data.omegaStar * j₀ ≤ mW := by
      unfold GenLamFibreSplitDataK.omegaStar
      have hQeq := eq_prod_irredSuppK_of_monic_sqf hQmon hQsqf
      have hQd : Qstar.natDegree = ∑ P ∈ irredSuppK Qstar, P.natDegree := by
        conv_lhs => rw [hQeq]; exact Polynomial.natDegree_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK hP)
      calc (irredSuppK Qstar).card * j₀ = ∑ _P ∈ irredSuppK Qstar, j₀ := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ P ∈ irredSuppK Qstar, P.natDegree :=
            Finset.sum_le_sum (fun P hP => le_of_lt (Finset.mem_filter.mp (hQsub hP)).2)
        _ = Qstar.natDegree := hQd.symm
        _ ≤ mW := by omega
    have hRterm' : (qK K : ℝ) ^ (-((data.mBox - 2 * data.R.natDegree : ℕ) : ℤ)) ≤ (mW : ℝ) ^ (-(E_A : ℤ)) := by
      refine le_trans ?_ hR_m
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (by
        have hmB : data.mBox = mW := hαβ
        rw [hmB]
        change mW - 2 * (r₀ + (k * 2 ^ j) * (hstar + D₀)) ≤ mW - 2 * R.natDegree
        dsimp only [K_eff] at hRdeg
        omega))
    have hbranch :
        (data.omegaStar ≤ 2 ∧ j₀ ≤ data.mBox - data.Qstar.natDegree ∧
          (qK K : ℝ) ^ (-(j₀ : ℤ)) ≤ (mW : ℝ) ^ (-(E_A : ℤ))) ∨
        (data.omegaStar * data.j₀ ≤ data.mBox ∧ 48 ≤ data.mBox ∧
          data.mBox / 6 - 1 ≤ data.mBox - data.Qstar.natDegree ∧
          ((2 : ℝ) ^ (3 * (4 * K_eff) + 2) * (data.L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ data.j₀ ∧
          (qK K : ℝ) ^ (-((data.mBox / 16 : ℕ) : ℤ)) ≤ (mW : ℝ) ^ (-(E_A : ℤ))) := by
      have hmB : data.mBox = mW := hαβ
      have hQd : data.Qstar = Qstar := rfl
      have hL1 : data.L = 1 := rfl
      have hj0d : data.j₀ = j₀ := rfl
      rcases hQ3 with h1 | h2 | h3
      · exact Or.inl ⟨by unfold GenLamFibreSplitDataK.omegaStar; rw [hQd]; omega,
          by rw [hmB, hQd]; omega, hj0_m⟩
      · exact Or.inl ⟨by unfold GenLamFibreSplitDataK.omegaStar; rw [hQd]; omega,
          by rw [hmB, hQd]; omega, hj0_m⟩
      · refine Or.inr ⟨by rw [hmB, hj0d]; exact hω_j0, by rw [hmB]; omega, by rw [hmB, hQd]; omega, ?_, by rw [hmB]; exact hmW16_m⟩
        rw [hL1, hj0d]
        exact bugB2_walsh_condition_of_linear_gap (K := K) (t_max := 4 * K_eff) (L_eff := 1) (j₀ := j₀)
          (by dsimp only [K_eff]; omega)
    have hvdc := genLam_vdc_walsh_avg_le_of_params_pow (K := K) (t_max := 4 * K_eff) (M_cnt := 2 * K_eff)
      (A := A) (E_A := E_A) (m := mW) (K_gap := j₀) data χ
      le_rfl (Nat.succ_le_of_lt (by dsimp only [K_eff]; positivity)) (by omega) hBs_len hE_thresh hB_cnt
      (fun idx P hP => by
        have hPin := greedyBinPackK_irredSuppK_subset hUlg_mon hUlg_pr Bs[idx] (List.getElem_mem idx.2) P hP
        obtain ⟨r, _, hPr⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp (Finset.mem_toList.mp hPin)).1
        exact (Finset.mem_filter.mp hPr).2)
      (le_trans hω_le_Q (le_trans (by omega : Qstar.natDegree ≤ mW)
        (Nat.le_mul_of_pos_left mW (by dsimp only [K_eff]; positivity))))
      (by have hmB : data.mBox = mW := hαβ; rw [hmB]; change 2 * R.natDegree ≤ mW; dsimp only [K_eff] at hRdeg; omega)
      hj0_m hRterm' hbranch
    have hmB : data.mBox = mW := hαβ
    have hL1 : data.L = 1 := rfl
    rwa [hmB, hL1] at hvdc
  · have hus_ne : us ≠ [] := fun hnil => hj0_case (by rw [← hus, hnil, List.length_nil])
    obtain ⟨c_us, hc_abs, hc_eq⟩ := deltaListR_walsh_const_of_ne_nil γ hus_ne
    have hsum_eq : (∑ v ∈ (univ : Finset (degreeLT K n)).filter (· ∈ axisSubgroupK πj hdeg),
        deltaListR us (walshCorrIntegrandK h n γ) (x + v)) =
        c_us * ∑ v ∈ (univ : Finset (degreeLT K n)).filter (· ∈ axisSubgroupK πj hdeg),
          deltaListR us (corrIntegrandK h n) (x + v) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      unfold walshCorrIntegrandK
      rw [deltaListR_mul_eq, hc_eq (x + v), mul_comm]
    rw [hsum_eq, ← mul_assoc, mul_comm (1 / (subgroupCard (axisSubgroupK πj hdeg) : ℝ)) c_us,
      mul_assoc, abs_mul, hc_abs, one_mul]
    exact good_fibre_avg_le_genLam hk hodd hmW hmW48 hj01 hr0j0 hDrem_lo hslack hj0_qtr
      hWstar hymin hymin_hi hRdeg_bd hpack_bd hdD_le hE_thresh hB2_gap hj0_m hR_m hmW16_m
      πj hπm hπi hπd h hh_lt us hus x hgood hnocoll

/-! ## Section 2: Explicit-$d$ Uniform Moving-Shift Walsh Master Inequality -/

set_option maxHeartbeats 800000 in
/-- **Frontier 5A-2 Explicit-$d$ Moving-Shift Walsh Master Inequality**:
Combines `multi_axis_telescoping_bound_support`, `prob_eventS_and_all_axisBad_le`,
`d_step_cs_direction_elim`, `cross_collision_avg_le_unif`, and `good_fibre_avg_le_genLam_walsh`
into one explicit inequality valid for ALL moving shifts `∀ i, (h i).natDegree < n` and ALL
additive characters `γ : K[X] →+ ZMod 2`. -/
theorem abs_fullSpaceWalshCorrK_le_of_params_unif
    {k d n r₀ dD mW hstar j₀ D₀ Wstar y_min Dsieve z jMin A E_A : ℕ}
    (hk : 1 ≤ k) (hd : 1 ≤ d) (hDpos : 1 ≤ Dsieve) (hmW48 : 48 ≤ mW)
    (hj01 : 1 ≤ j₀) (hjMin1 : 1 ≤ jMin) (hjz : jMin ≤ z) (hdz : 2 * d * z ≤ Dsieve)
    (hzy : z < y_min) (hbudget : 2 * (d * Wstar + 2 * Dsieve) ≤ n)
    (hjMin_gt : 2 * d < qK K ^ jMin)
    (hodd : n + r₀ = 2 * dD + 1) (hmW : dD + mW = n)
    (h2r0 : 2 * r₀ ≤ j₀)
    (hDrem_lo : (mW + 1) / 2 + hstar + D₀ + 1 ≤ mW)
    (hslack : 2 * dD + 6 * j₀ < 3 * mW)
    (hj0_qtr : j₀ ≤ mW / 4)
    (hWstar : r₀ + j₀ ≤ Wstar) (hymin : y_min ≤ mW / 2 - j₀) (hymin_hi : y_min ≤ mW - j₀)
    (hRdeg_bd : r₀ + (k * 2 ^ (d - 1)) * (hstar + D₀) ≤ mW / 2)
    (_hpack_bd : 2 * (k * 2 ^ (d - 1)) * dD < (4 * (k * 2 ^ (d - 1)) + 1) * (mW - j₀ + 1))
    (hdD_le : dD ≤ 2 * mW)
    (hE_thresh : vdcExpThreshold (4 * (k * 2 ^ (d - 1))) A ≤ E_A)
    (hB2_gap : 16 * (3 * (4 * (k * 2 ^ (d - 1))) + 3) ≤ j₀)
    (hj0_m : (qK K : ℝ) ^ (-(j₀ : ℤ)) ≤ (mW : ℝ) ^ (-(E_A : ℤ)))
    (hR_m : (qK K : ℝ) ^ (-((mW - 2 * (r₀ + (k * 2 ^ (d - 1)) * (hstar + D₀)) : ℕ) : ℤ)) ≤
      (mW : ℝ) ^ (-(E_A : ℤ)))
    (hmW16_m : (qK K : ℝ) ^ (-((mW / 16 : ℕ) : ℤ)) ≤ (mW : ℝ) ^ (-(E_A : ℤ)))
    (h : Fin k → K[X]) (hh_lt : ∀ i, (h i).natDegree < n)
    (γ : K[X] →+ ZMod 2)
    (π : Fin d → K[X])
    (hπm : ∀ j, (π j).Monic) (hπi : ∀ j, Irreducible (π j)) (hπd : ∀ j, (π j).natDegree = r₀)
    (hπ_ndvd : ∀ j : Fin d, ∀ i₁ i₂ : Fin k, i₁ ≠ i₂ → ¬ (π j ∣ h i₁ + h i₂))
    (hdet2_ne : ∀ a b : Fin d, a ≠ b → axisDet (π a) (π b) ≠ 0)
    (hdet3_ne : ∀ a b c : Fin d, a ≠ b → a ≠ c → b ≠ c →
      ∀ ia ib ic : Fin k, ia ≠ ib → ia ≠ ic → ib ≠ ic →
        axis3x3Det (π a) (π b) (π c) (h ia) (h ib) (h ic) ≠ 0) :
    let K_top := k * 2 ^ (d - 1)
    |fullSpaceWalshCorrK K h n γ| ≤
      (d : ℝ) * (((K_top : ℝ) ^ 2 * (dD : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) +
        vdcPowConst (4 * K_top) 1 (2 * K_top) / (mW : ℝ) ^ A) ^ (1 / ((2 ^ (d - 1) : ℕ) : ℝ))) +
      (d : ℝ) * (k : ℝ) * (12 * (qK K : ℝ) ^ (-(hstar : ℝ) / 2) +
        (qK K : ℝ) ^ (-(D₀ : ℝ) / (j₀ : ℝ)) * Real.exp ((j₀ : ℝ) * (qK K : ℝ))) +
      2 * ((k : ℝ) * Real.exp 7 * (jMin : ℝ) * ((Wstar + 1 : ℕ) : ℝ) / ((z + 1 : ℕ) : ℝ)) ^ d *
        Real.exp (detMertensSum K d jMin (axisDbad h π)) := by
  intro K_top
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K))
  have hdeg : ∀ l : Fin d, (π l).natDegree + 2 * mW ≤ n + 1 := fun l => by rw [hπd l]; omega
  let E : Fin d → degreeLT K n → ℝ := fun j => axisBadIndK (π j) h hstar j₀ D₀ Wstar y_min n
  rw [fullSpaceWalshCorrK_eq_avg_degLT]
  have htel := multi_axis_telescoping_bound_support d (walshCorrIntegrandK h n γ)
    (fun x => eventS h (monicOfDegLT (K := K) n x).1)
    (abs_walshCorrIntegrandK_le_one h n γ)
    (fun x hx => walshCorrIntegrandK_eq_zero_of_not_eventS γ hx)
    E (fun j x => by unfold E axisBadIndK; split_ifs <;> simp)
  have hrem_eq : (∑ x : degreeLT K n, if eventS h (monicOfDegLT (K := K) n x).1 ∧ ∀ j : Fin d, E j x = 1 then (1 : ℝ) else 0) /
      (Fintype.card (degreeLT K n) : ℝ) =
      probMonicDegK K n (fun F => eventS h F ∧ ∀ j : Fin d, isAxisBadK (π j) h hstar j₀ D₀ Wstar y_min F) := by
    rw [probMonicDegK_eq_div, card_degreeLTK, Nat.cast_pow]
    congr 1
    have hcard : (((univ : Finset (MonicDegK K n)).filter (fun F =>
        eventS h F.1 ∧ ∀ j : Fin d, isAxisBadK (π j) h hstar j₀ D₀ Wstar y_min F.1)).card : ℝ) =
        ∑ F : MonicDegK K n, if eventS h F.1 ∧ ∀ j : Fin d, isAxisBadK (π j) h hstar j₀ D₀ Wstar y_min F.1 then (1 : ℝ) else 0 := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hcard]
    refine Fintype.sum_equiv (monicOfDegLT (K := K) n) _ _ (fun x => ?_)
    have hiff : (eventS h (monicOfDegLT (K := K) n x).1 ∧ ∀ j : Fin d, E j x = 1) ↔
        (eventS h (monicOfDegLT (K := K) n x).1 ∧ ∀ j : Fin d, isAxisBadK (π j) h hstar j₀ D₀ Wstar y_min (monicOfDegLT (K := K) n x).1) := by
      constructor <;> rintro ⟨hS, hall⟩ <;> refine ⟨hS, fun j => ?_⟩
      · have hj := hall j; dsimp only [E, axisBadIndK] at hj; split_ifs at hj with h; exact h; norm_num at hj
      · dsimp only [E, axisBadIndK]; rw [ite_eq_left (hall j)]
    by_cases h1 : eventS h (monicOfDegLT (K := K) n x).1 ∧ ∀ j : Fin d, E j x = 1
    · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
    · rw [ite_eq_right h1, ite_eq_right (fun h2 => h1 (hiff.mpr h2))]
  have hrem_bd := prob_eventS_and_all_axisBad_le (hstar := hstar) (D₀ := D₀) hd hDpos hj01 hjMin1 hjz hdz hzy hbudget hjMin_gt
    hodd hmW h π hh_lt hπm hπi hπd hdet2_ne hdet3_ne
  set B_top : ℝ := (K_top : ℝ) ^ 2 * (dD : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) +
    vdcPowConst (4 * K_top) 1 (2 * K_top) / (mW : ℝ) ^ A
  have hgood_j : ∀ j : Fin d,
      |(∑ x : degreeLT K n, walshCorrIntegrandK h n γ x *
          (∏ l : Fin j.1, E ⟨l.1, Nat.lt_trans l.2 j.2⟩ x) * (1 - E j x)) /
        (Fintype.card (degreeLT K n) : ℝ)| ≤
        B_top ^ (1 / ((2 ^ (d - 1) : ℕ) : ℝ)) := by
    intro j
    have hj_le : j.1 ≤ d - 1 := by omega
    have hpow2_le : 2 ^ j.1 ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by decide) hj_le
    have hKeff_le : k * 2 ^ j.1 ≤ K_top := Nat.mul_le_mul_left k hpow2_le
    let steps : List (AddSubgroup (degreeLT K n) × (degreeLT K n → ℝ)) :=
      (List.finRange j.1).map (fun l =>
        (axisSubgroupK (π ⟨l.1, Nat.lt_trans l.2 j.2⟩) (hdeg ⟨l.1, Nat.lt_trans l.2 j.2⟩),
          E ⟨l.1, Nat.lt_trans l.2 j.2⟩))
    have hsteps_len : steps.length = j.1 := by simp [steps]
    have hcs := d_step_cs_direction_elim steps
      (fun p hp x => by
        obtain ⟨l, _, rfl⟩ := List.mem_map.mp hp
        exact abs_axisBadIndK_le_one _ _ _ _ _ _ _ _ x)
      (fun p hp x y hy => by
        obtain ⟨l, _, rfl⟩ := List.mem_map.mp hp
        exact axisBadIndK_inv _ _ _ _ _ _ _ _ x y hy)
      (axisSubgroupK (π j) (hdeg j)) (fun x => 1 - E j x) (walshCorrIntegrandK h n γ)
      (fun x y hy => by dsimp only [E]; rw [axisBadIndK_inv _ _ _ _ _ _ _ _ x y hy])
    have hprod_steps : ∀ x : degreeLT K n,
        (steps.map (fun p => p.2 x)).prod = ∏ l : Fin j.1, E ⟨l.1, Nat.lt_trans l.2 j.2⟩ x := by
      intro x
      dsimp only [steps]; rw [List.map_map]
      have hlist : ∀ (t : ℕ) (f : Fin t → ℝ), ((List.finRange t).map f).prod = ∏ l : Fin t, f l := by
        intro t; induction t with
        | zero => intro f; simp
        | succ t ih =>
          intro f; rw [List.finRange_succ, List.map_cons, List.prod_cons, Fin.prod_univ_succ, List.map_map]
          exact congrArg (f 0 * ·) (ih (fun l => f l.succ))
      exact hlist j.1 (fun l => E ⟨l.1, Nat.lt_trans l.2 j.2⟩ x)
    have hLHS_eq : (∑ x : degreeLT K n, walshCorrIntegrandK h n γ x * (∏ l : Fin j.1, E ⟨l.1, Nat.lt_trans l.2 j.2⟩ x) * (1 - E j x)) =
        ∑ x : degreeLT K n, walshCorrIntegrandK h n γ x * (1 - E j x) * (steps.map (fun p => p.2 x)).prod :=
      Finset.sum_congr rfl (fun x _ => by rw [hprod_steps x]; ring)
    rw [hLHS_eq]
    rw [hsteps_len] at hcs
    have hYs_eq : steps.map Prod.fst = (List.finRange j.1).map (fun l =>
        axisSubgroupK (π ⟨l.1, Nat.lt_trans l.2 j.2⟩) (hdeg ⟨l.1, Nat.lt_trans l.2 j.2⟩)) := by
      dsimp only [steps]; rw [List.map_map]; rfl
    set Ys := (List.finRange j.1).map (fun l =>
      axisSubgroupK (π ⟨l.1, Nat.lt_trans l.2 j.2⟩) (hdeg ⟨l.1, Nat.lt_trans l.2 j.2⟩))
    rw [hYs_eq] at hcs
    have hKeff_vdc_le : vdcPowConst (4 * (k * 2 ^ j.1)) 1 (2 * (k * 2 ^ j.1)) ≤
        vdcPowConst (4 * K_top) 1 (2 * K_top) := by
      unfold vdcPowConst vdcTailConst vdcWalshConst
      have h1 : (2 : ℝ) ^ (3 * (4 * (k * 2 ^ j.1)) + 1) ≤ (2 : ℝ) ^ (3 * (4 * K_top) + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h2 : (2 : ℝ) ^ (3 * (4 * (k * 2 ^ j.1)) + 2) ≤ (2 : ℝ) ^ (3 * (4 * K_top) + 2) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h3 : ((2 * (k * 2 ^ j.1) : ℕ) : ℝ) ≤ ((2 * K_top : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * (k * 2 ^ j.1) ≤ 2 * K_top)
      have ha : 3 * (2 : ℝ) ^ (3 * (4 * (k * 2 ^ j.1)) + 1) * (1 : ℝ) * ((2 * (k * 2 ^ j.1) : ℕ) : ℝ) ≤
          3 * (2 : ℝ) ^ (3 * (4 * K_top) + 1) * (1 : ℝ) * ((2 * K_top : ℕ) : ℝ) := by
        have := mul_le_mul h1 h3 (by positivity) (by positivity); linarith
      have hb : ((2 : ℝ) ^ (3 * (4 * (k * 2 ^ j.1)) + 2) * (1 : ℝ)) ^ 2 ≤
          ((2 : ℝ) ^ (3 * (4 * K_top) + 2) * (1 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      rw [Nat.cast_one]; linarith
    have hpt_us_x : ∀ us ∈ listProd Ys, ∀ x : degreeLT K n,
        |deltaListR us (fun x => 1 - E j x) x| *
          |(1 / (subgroupCard (axisSubgroupK (π j) (hdeg j)) : ℝ)) *
            ∑ v ∈ (univ : Finset (degreeLT K n)).filter (· ∈ axisSubgroupK (π j) (hdeg j)),
              deltaListR us (walshCorrIntegrandK h n γ) (x + v)| ≤
          (if hlen : us.length = j.1 then
            (if hasCrossCollK (π j) h j₀ us hlen x then (1 : ℝ) else 0)
          else 0) + vdcPowConst (4 * K_top) 1 (2 * K_top) / (mW : ℝ) ^ A := by
      intro us hus x
      have hlen : us.length = j.1 := by
        have := mem_listProd_length hus; simpa [Ys] using this
      rw [dite_eq_left hlen]
      have havg_le1 : |(1 / (subgroupCard (axisSubgroupK (π j) (hdeg j)) : ℝ)) *
          ∑ v ∈ (univ : Finset (degreeLT K n)).filter (· ∈ axisSubgroupK (π j) (hdeg j)),
            deltaListR us (walshCorrIntegrandK h n γ) (x + v)| ≤ 1 := by
        have hYpos : (0 : ℝ) < (subgroupCard (axisSubgroupK (π j) (hdeg j)) : ℝ) := by
          exact_mod_cast subgroupCard_pos _
        rw [abs_mul, abs_of_pos (one_div_pos.mpr hYpos)]
        calc (1 / (subgroupCard (axisSubgroupK (π j) (hdeg j)) : ℝ)) *
              |∑ v ∈ (univ : Finset (degreeLT K n)).filter (· ∈ axisSubgroupK (π j) (hdeg j)),
                deltaListR us (walshCorrIntegrandK h n γ) (x + v)|
            ≤ (1 / (subgroupCard (axisSubgroupK (π j) (hdeg j)) : ℝ)) *
              ∑ _v ∈ (univ : Finset (degreeLT K n)).filter (· ∈ axisSubgroupK (π j) (hdeg j)), (1 : ℝ) :=
              mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum (fun v _ => by
                  rw [deltaListR_eq_prod_bits, Finset.abs_prod]
                  exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
                    (fun _ _ => abs_walshCorrIntegrandK_le_one h n γ _)).trans_eq Finset.prod_const_one))) (by positivity)
          _ = 1 := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one]
              exact one_div_mul_cancel hYpos.ne'
      have hdel_le1 : |deltaListR us (fun x => 1 - E j x) x| ≤ 1 := by
        rw [deltaListR_eq_prod_bits, Finset.abs_prod]
        refine (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun _ _ => ?_)).trans_eq Finset.prod_const_one
        dsimp only [E, axisBadIndK]; split_ifs <;> norm_num
      by_cases hcc : hasCrossCollK (π j) h j₀ us hlen x
      · rw [ite_eq_left hcc]
        have h1 : |deltaListR us (fun x => 1 - E j x) x| *
            |(1 / (subgroupCard (axisSubgroupK (π j) (hdeg j)) : ℝ)) *
              ∑ v ∈ (univ : Finset (degreeLT K n)).filter (· ∈ axisSubgroupK (π j) (hdeg j)),
                deltaListR us (walshCorrIntegrandK h n γ) (x + v)| ≤ 1 :=
          (mul_le_mul hdel_le1 havg_le1 (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
        have hnn : 0 ≤ vdcPowConst (4 * K_top) 1 (2 * K_top) / (mW : ℝ) ^ A := by
          unfold vdcPowConst vdcTailConst vdcWalshConst; positivity
        linarith
      · rw [ite_eq_right hcc, zero_add]
        by_cases hgood_all : ∀ ε : Fin j.1 → Bool, ∀ i : Fin k,
            ¬ isAxisBadK (π j) h hstar j₀ D₀ Wstar y_min (monicOfDegLT (K := K) n (x + bitShiftSum us (ε ∘ Fin.cast hlen))).1
        · have hR_j : r₀ + k * 2 ^ j.1 * (hstar + D₀) ≤ mW / 2 :=
            (Nat.add_le_add_left (Nat.mul_le_mul_right (hstar + D₀) hKeff_le) r₀).trans hRdeg_bd
          have hpack_j : 2 * (k * 2 ^ j.1) * dD < (4 * (k * 2 ^ j.1) + 1) * (mW - j₀ + 1) := by
            have h1 : 2 * dD ≤ 4 * (mW - j₀ + 1) := by omega
            have h2 := Nat.mul_le_mul_left (k * 2 ^ j.1) h1
            have h3 : 2 * (k * 2 ^ j.1) * dD = k * 2 ^ j.1 * (2 * dD) := by ring
            have h4 : (4 * (k * 2 ^ j.1) + 1) * (mW - j₀ + 1) =
                k * 2 ^ j.1 * (4 * (mW - j₀ + 1)) + (mW - j₀ + 1) := by ring
            omega
          have hE_j : vdcExpThreshold (4 * (k * 2 ^ j.1)) A ≤ E_A := by
            refine le_trans ?_ hE_thresh
            unfold vdcExpThreshold
            exact Nat.add_le_add_right (Nat.mul_le_mul_left (2 * A)
              (Nat.pow_le_pow_right (by decide) (by dsimp only [K_top] at hKeff_le; omega))) 8
          have hRm_j : (qK K : ℝ) ^ (-((mW - 2 * (r₀ + k * 2 ^ j.1 * (hstar + D₀)) : ℕ) : ℤ)) ≤
              (mW : ℝ) ^ (-(E_A : ℤ)) := by
            refine le_trans ?_ hR_m
            rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
            exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1
              (Nat.sub_le_sub_left (Nat.mul_le_mul_left 2
                (Nat.add_le_add_left (Nat.mul_le_mul_right (hstar + D₀) hKeff_le) r₀)) mW))
          have hfib := good_fibre_avg_le_genLam_walsh hk hodd hmW hmW48 hj01 (by omega) hDrem_lo hslack hj0_qtr
            hWstar hymin hymin_hi hR_j hpack_j hdD_le hE_j
            (by dsimp only [K_top] at hKeff_le; omega) hj0_m hRm_j
            hmW16_m (π j) (hπm j) (hπi j) (hπd j) h hh_lt γ us hlen x hgood_all hcc
          have hfib' := hfib.trans (div_le_div_of_nonneg_right hKeff_vdc_le (by positivity))
          exact (mul_le_mul hdel_le1 hfib' (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        · push Not at hgood_all
          obtain ⟨ε, _, hbad_ε⟩ := hgood_all
          have hdel0 : deltaListR us (fun x => 1 - E j x) x = 0 := by
            rw [deltaListR_eq_prod_bits]
            refine Finset.prod_eq_zero (Finset.mem_univ (ε ∘ Fin.cast hlen)) ?_
            dsimp only [E, axisBadIndK]; rw [ite_eq_left hbad_ε]; ring
          rw [hdel0, abs_zero, zero_mul]
          unfold vdcPowConst vdcTailConst vdcWalshConst; positivity
    have hprod_nn : 0 ≤ (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod :=
      List.prod_nonneg (fun _ ha => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha; positivity)
    have hprod_one : (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod * ((listProd Ys).card : ℝ) = 1 := by
      rw [card_listProd]
      clear hcs hpt_us_x
      induction Ys with
      | nil => simp
      | cons Y Zs ih =>
        simp only [List.map_cons, List.prod_cons]
        have hYp : (0 : ℝ) < (subgroupCard Y : ℝ) := by exact_mod_cast subgroupCard_pos Y
        calc (1 / (subgroupCard Y : ℝ) * (Zs.map (fun Z => 1 / (subgroupCard Z : ℝ))).prod) *
              ((subgroupCard Y : ℝ) * (Zs.map (fun Z => (subgroupCard Z : ℝ))).prod)
            = ((1 / (subgroupCard Y : ℝ)) * (subgroupCard Y : ℝ)) *
              ((Zs.map (fun Z => 1 / (subgroupCard Z : ℝ))).prod * (Zs.map (fun Z => (subgroupCard Z : ℝ))).prod) := by ring
          _ = 1 := by rw [one_div_mul_cancel hYp.ne', ih, one_mul]
    have hGpos : (0 : ℝ) < (Fintype.card (degreeLT K n) : ℝ) := by
      rw [card_degreeLTK, Nat.cast_pow]; exact pow_pos hqpos n
    have hcc_bd := cross_collision_avg_le_unif j hodd hmW (by omega) h2r0 h hh_lt π hπm hπi hπd (hπ_ndvd j) hdet2_ne
    have hpow2_bd : |(∑ x : degreeLT K n, walshCorrIntegrandK h n γ x * (1 - E j x) * (steps.map (fun p => p.2 x)).prod) /
        (Fintype.card (degreeLT K n) : ℝ)| ^ (2 ^ j.1) ≤ B_top := by
      calc _ ≤ (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
              ∑ us ∈ listProd Ys, (1 / (Fintype.card (degreeLT K n) : ℝ)) *
                ∑ x : degreeLT K n,
                  ((if hlen : us.length = j.1 then
                      (if hasCrossCollK (π j) h j₀ us hlen x then (1 : ℝ) else 0)
                    else 0) + vdcPowConst (4 * K_top) 1 (2 * K_top) / (mW : ℝ) ^ A) :=
            hcs.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun us hus =>
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => hpt_us_x us hus x)) (by positivity))) hprod_nn)
        _ = (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
              (∑ us ∈ listProd Ys, (1 / (Fintype.card (degreeLT K n) : ℝ)) *
                ∑ x : degreeLT K n, (if hlen : us.length = j.1 then
                    (if hasCrossCollK (π j) h j₀ us hlen x then (1 : ℝ) else 0) else 0)) +
            vdcPowConst (4 * K_top) 1 (2 * K_top) / (mW : ℝ) ^ A := by
            simp_rw [Finset.sum_add_distrib, mul_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              ← mul_assoc, one_div_mul_cancel hGpos.ne', one_mul, Finset.sum_add_distrib, mul_add]
            congr 1
            rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, hprod_one, one_mul]
        _ ≤ (((k * 2 ^ j.1 : ℕ) : ℝ) ^ 2) * (dD : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) +
              vdcPowConst (4 * K_top) 1 (2 * K_top) / (mW : ℝ) ^ A :=
            add_le_add hcc_bd le_rfl
        _ ≤ B_top := by
            have hKeff_R : ((k * 2 ^ j.1 : ℕ) : ℝ) ≤ (K_top : ℝ) := Nat.cast_le.mpr hKeff_le
            exact add_le_add (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hKeff_R 2)
                (Nat.cast_nonneg _)) (zpow_nonneg hqpos.le _)) le_rfl
    set T_j := |(∑ x : degreeLT K n, walshCorrIntegrandK h n γ x * (1 - E j x) * (steps.map (fun p => p.2 x)).prod) /
        (Fintype.card (degreeLT K n) : ℝ)|
    have hTj_le1 : T_j ≤ 1 := by
      dsimp only [T_j]
      rw [abs_div, abs_of_pos hGpos, div_le_one hGpos]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun x _ => ?_)).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]))
      rw [abs_mul, abs_mul, hprod_steps x, Finset.abs_prod]
      have h1 := abs_walshCorrIntegrandK_le_one h n γ x
      have h2 : |1 - E j x| ≤ 1 := by dsimp only [E, axisBadIndK]; split_ifs <;> norm_num
      have h3 : ∏ l : Fin j.1, |E ⟨l.1, Nat.lt_trans l.2 j.2⟩ x| ≤ 1 :=
        (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
          (fun _ _ => abs_axisBadIndK_le_one _ _ _ _ _ _ _ _ x)).trans_eq Finset.prod_const_one
      have h12 : |walshCorrIntegrandK h n γ x| * |1 - E j x| ≤ 1 :=
        (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
      exact (mul_le_mul h12 h3 (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) zero_le_one).trans_eq (mul_one 1)
    have hTj_pow : T_j ^ (2 ^ (d - 1)) ≤ B_top := by
      calc T_j ^ (2 ^ (d - 1)) ≤ T_j ^ (2 ^ j.1) := pow_le_pow_of_le_one (abs_nonneg _) hTj_le1 hpow2_le
        _ ≤ B_top := hpow2_bd
    have hroot := Real.rpow_le_rpow (pow_nonneg (abs_nonneg _) _) hTj_pow
      (by positivity : (0 : ℝ) ≤ 1 / ((2 ^ (d - 1) : ℕ) : ℝ))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _),
      mul_one_div_cancel (by positivity : ((2 ^ (d - 1) : ℕ) : ℝ) ≠ 0), Real.rpow_one] at hroot
    exact hroot
  have hsum_good : (∑ j : Fin d,
      |(∑ x : degreeLT K n, walshCorrIntegrandK h n γ x *
          (∏ l : Fin j.1, E ⟨l.1, Nat.lt_trans l.2 j.2⟩ x) * (1 - E j x)) /
        (Fintype.card (degreeLT K n) : ℝ)|) ≤
      (d : ℝ) * (B_top ^ (1 / ((2 ^ (d - 1) : ℕ) : ℝ))) := by
    calc _ ≤ ∑ _j : Fin d, (B_top ^ (1 / ((2 ^ (d - 1) : ℕ) : ℝ))) :=
          Finset.sum_le_sum (fun j _ => hgood_j j)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hrem_eq] at htel
  linarith

end SuperPolyChar2.Part35
