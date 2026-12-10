import SuperPolyChar2.Part34b2aDilatedGoodFibre
import SuperPolyChar2.Part36b2a1GeneralOffDiagSteps

/-!
# Square divisors and large conductor primes of composite slopes
-/

namespace SuperPolyChar2.Part37b

open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27a3A Char2Chowla.Part27b1A
open SuperPolyChar2.Part32a SuperPolyChar2.Part33a SuperPolyChar2.Part34
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable local instance (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Fintype (MonicDegK F n) := fintypeMonicDegK F n

/-- A prime above the degrees of the axis, the fixed multiplier and the
square root of the square part cannot divide both the slope and its conductor.
The offset can have arbitrary degree if its remaining factor is coprime to the core. -/
theorem not_dvd_class_slope_of_large_dil_conductor
    {π S R P h u : K[X]} {j₀ : ℕ} (hπ : π ≠ 0) (hS : Squarefree S) (hR : R ≠ 0)
    (hh : h ≠ 0) (hSu : IsCoprime S u)
    (hπdeg : π.natDegree ≤ j₀) (hRdeg : R.natDegree ≤ j₀) (hhdeg : h.natDegree ≤ j₀)
    (hPi : Irreducible P)
    (hPdeg : j₀ < P.natDegree) (G : K[X])
    (hPD : P ∣ axisD π ((h * S * R) ^ 2 * G + S * u)) : ¬ P ∣ h * S * R := by
  intro hPc
  have hp : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hPi
  have hPhS : P ∣ h*S := (hp.dvd_or_dvd hPc).resolve_right (fun h =>
    (not_lt_of_ge ((Polynomial.natDegree_le_of_dvd h hR).trans hRdeg)) hPdeg)
  have hPS : P ∣ S := (hp.dvd_or_dvd hPhS).resolve_left (fun hz =>
    (not_lt_of_ge ((Polynomial.natDegree_le_of_dvd hz hh).trans hhdeg)) hPdeg)
  have hPu : ¬ P ∣ u := fun hz => hPi.not_isUnit (hSu.isUnit_of_dvd' hPS hz)
  have hPπ : ¬ P ∣ π := fun h =>
    (not_lt_of_ge ((Polynomial.natDegree_le_of_dvd h hπ).trans hπdeg)) hPdeg
  rw [axisD_dil] at hPD
  have hD : P ∣ axisD π (S*u) := (dvd_add_right (dvd_mul_of_dvd_left hPc _)).mp hPD
  have hE : P ∣ axisE π (S*u) := by
    apply hp.dvd_of_dvd_pow (n := 2)
    have hid := axis_frob_identity π (S*u)
    rw [show axisE π (S*u) ^ 2 = π * (S*u) - X * axisD π (S*u) ^ 2 by linear_combination -hid]
    exact dvd_sub (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hPS u) _) (dvd_mul_of_dvd_right
      (dvd_trans hD (dvd_pow_self _ (by decide))) _)
  have hsq : P ^ 2 ∣ π * (S*u) := by
    rw [axis_frob_identity π (S*u)]
    exact dvd_add (pow_dvd_pow_of_dvd hE 2)
      (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hD 2) X)
  have hsqSu : P ^ 2 ∣ S*u := (hPi.coprime_iff_not_dvd.mpr hPπ).pow_left.dvd_of_dvd_mul_left hsq
  have hsqS : P ^ 2 ∣ S := (hPi.coprime_iff_not_dvd.mpr hPu).pow_left.dvd_of_dvd_mul_right hsqSu
  exact hPi.not_isUnit (hS P (by simpa only [sq] using hsqS))

/-- On the fixed shift one fibre, the fixed multiplier and the offset factor
can both be specialized to one. -/
theorem not_dvd_slope_of_large_dil_conductor
    {π S R P : K[X]} {j₀ : ℕ} (hπ : π ≠ 0) (hS : Squarefree S) (hR : R ≠ 0)
    (hπdeg : π.natDegree ≤ j₀) (hRdeg : R.natDegree ≤ j₀) (hPi : Irreducible P)
    (hPdeg : j₀ < P.natDegree) (G : K[X])
    (hPD : P ∣ axisD π ((S * R) ^ 2 * G + S)) : ¬ P ∣ S * R := by
  simpa only [one_mul, mul_one] using not_dvd_class_slope_of_large_dil_conductor
    (h := 1) (u := 1) hπ hS hR one_ne_zero isCoprime_one_right hπdeg hRdeg
    (by simp) hPi hPdeg G (by simpa only [one_mul,mul_one] using hPD)

/-- Outside the large-square exceptional set, one factorization works on
every axis of degree at most the cutoff and at every point of its fibre. -/
theorem exists_retained_slope_of_no_large_square {b : K[X]} (hb : b.Monic) {j₀ : ℕ}
    (hkeep : ¬ ∃ d : K[X], d.Monic ∧ j₀ + 1 ≤ d.natDegree ∧ d ^ 2 ∣ b) :
    ∃ S R : K[X], S.Monic ∧ Squarefree S ∧ R.Monic ∧ b = S * R ^ 2 ∧
      R.natDegree ≤ j₀ ∧ ∀ (π G P : K[X]), π ≠ 0 → π.natDegree ≤ j₀ →
        Irreducible P → j₀ < P.natDegree →
        P ∣ axisD π ((S * R) ^ 2 * G + S) → ¬ P ∣ S * R := by
  obtain ⟨S, R, hSm, hS, hRm, hbSR⟩ :=
    SuperPolyChar2.Part36b2a.exists_monic_sqfree_core_mul_sq hb
  have hRdeg : R.natDegree ≤ j₀ := by
    by_contra! hgt
    exact hkeep ⟨R, hRm, by omega, ⟨S, by rw [hbSR, mul_comm]⟩⟩
  exact ⟨S, R, hSm, hS, hRm, hbSR, hRdeg, fun π G P hπ hπdeg hPi hPdeg hPD =>
    not_dvd_slope_of_large_dil_conductor hπ hS hRm.ne_zero hπdeg hRdeg hPi hPdeg G hPD⟩

/-- Union bound for monic square divisors of degree at least `k`, normalized
by the number of monic degree-`B` polynomials. -/
theorem density_large_square_divisor_le (B k : ℕ) :
    (((univ : Finset (MonicDegK K B)).filter
      (fun b => ∃ d : K[X], d.Monic ∧ k ≤ d.natDegree ∧ d ^ 2 ∣ b.1)).card : ℝ) /
      (qK K : ℝ) ^ B ≤ ((qK K : ℝ)⁻¹) ^ k / (1 - (qK K : ℝ)⁻¹) := by
  classical
  let q : ℝ := qK K
  have hq : 1 < q := by dsimp [q]; linarith [qK_cast_ge_two (K := K)]
  have hqp : 0 < q := by linarith
  have hi : q⁻¹ < 1 := (inv_lt_one₀ hqp).mpr hq
  let band (t : ℕ) : Finset (MonicDegK K B) :=
    (univ : Finset (MonicDegK K (k+t))).biUnion fun d =>
      univ.filter fun b => d.1 ^ 2 ∣ b.1
  have hcard (t : ℕ) : ((band t).card : ℝ) / q ^ B ≤ (q⁻¹) ^ (k+t) := by
    by_cases ht : 2 * (k+t) ≤ B
    · have hdvd (d : MonicDegK K (k+t)) :
          ((univ : Finset (MonicDegK K B)).filter (fun b => d.1 ^ 2 ∣ b.1)).card =
            qK K ^ (B - 2 * (k+t)) := by
        have hd : (d.1 ^ 2).natDegree = 2 * (k+t) := by rw [d.2.1.natDegree_pow, d.2.2]
        simpa only [one_mul, add_zero, hd] using
          (card_monicDegK_ap_dvd (K := K) (N := B) (Q := 1) (C := 0) (d.2.1.pow 2)
            (isCoprime_one_left) (hd ▸ ht))
      have hnat : (band t).card ≤ qK K ^ (k+t) * qK K ^ (B-2*(k+t)) := by
        calc (band t).card ≤ _ := Finset.card_biUnion_le
             _ = _ := by simp only [hdvd, sum_const, card_univ, card_monicDegK, smul_eq_mul]
      apply (div_le_iff₀ (pow_pos hqp B)).mpr
      calc ((band t).card : ℝ) ≤ q ^ (k+t) * q ^ (B-2*(k+t)) := by dsimp [q]; exact_mod_cast hnat
           _ = (q⁻¹) ^ (k+t) * q ^ B := by
             rw [inv_pow, inv_mul_eq_div, eq_div_iff (pow_ne_zero _ hqp.ne')]
             rw [← pow_add, ← pow_add]; congr 1; omega
    · have hempty : band t = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro b hb
        obtain ⟨d, _, hbd⟩ := Finset.mem_biUnion.mp hb
        have hle := Polynomial.natDegree_le_of_dvd (Finset.mem_filter.mp hbd).2 b.2.1.ne_zero
        rw [d.2.1.natDegree_pow, d.2.2, b.2.2] at hle
        omega
      rw [hempty]; simp; positivity
  have hcover : (univ : Finset (MonicDegK K B)).filter
      (fun b => ∃ d : K[X], d.Monic ∧ k ≤ d.natDegree ∧ d ^ 2 ∣ b.1) ⊆
        (range (B+1)).biUnion band := by
    intro b hb
    obtain ⟨d, hm, hk, hd⟩ := (mem_filter.mp hb).2
    have hle := Polynomial.natDegree_le_of_dvd hd b.2.1.ne_zero
    rw [hm.natDegree_pow, b.2.2] at hle
    refine mem_biUnion.mpr ⟨d.natDegree-k, mem_range.mpr (by omega), ?_⟩
    exact mem_biUnion.mpr ⟨⟨d, hm, by omega⟩, mem_univ _, mem_filter.mpr ⟨mem_univ _, hd⟩⟩
  calc _ ≤ (∑ t ∈ range (B+1), ((band t).card : ℝ)) / q ^ B := by
           apply div_le_div_of_nonneg_right _ (pow_nonneg hqp.le B)
           exact_mod_cast (card_le_card hcover).trans (card_biUnion_le (s := range (B+1)) (t := band))
       _ ≤ ∑ t ∈ range (B+1), (q⁻¹) ^ (k+t) := by
           rw [Finset.sum_div]; exact Finset.sum_le_sum (fun t _ => hcard t)
       _ = (q⁻¹) ^ k * ∑ t ∈ range (B+1), (q⁻¹) ^ t := by simp only [Finset.mul_sum, pow_add]
       _ ≤ (q⁻¹) ^ k * (1 / (1-q⁻¹)) := by
           apply mul_le_mul_of_nonneg_left _ (pow_nonneg (inv_nonneg.mpr hqp.le) k)
           rw [geom_sum_eq hi.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
           apply div_le_div_of_nonneg_right _ (by linarith)
           linarith [pow_nonneg (inv_nonneg.mpr hqp.le) (B+1)]
       _ = _ := by rw [mul_one_div]

end SuperPolyChar2.Part37b
