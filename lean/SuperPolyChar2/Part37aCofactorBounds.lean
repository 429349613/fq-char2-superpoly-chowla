import SuperPolyChar2.Part34aDilatedSquareReduction

/-! # Divisibility and exceptional axes for the dilated conductor -/

namespace SuperPolyChar2.Part37

open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27a3A Char2Chowla.Part27b2A
open SuperPolyChar2.Part32a SuperPolyChar2.Part34
open scoped Classical

variable {K : Type*} [Field K]

/-- The full prime powers of multiplicity at least two in a product divide a
single shared square times the squarefull part of the second factor. -/
theorem sqfullPartK_mul_dvd {g M : K[X]} (hg : g ≠ 0) (hM : M ≠ 0) :
    sqfullPartK (g * M) ∣ g ^ 2 * sqfullPartK M := by
  classical
  unfold sqfullPartK
  apply Finset.prod_dvd_of_coprime
  · intro P hP Q hQ hne
    have hP' := (Finset.mem_filter.mp hP).1
    have hQ' := (Finset.mem_filter.mp hQ).1
    have hp := prime_of_mem_irredSuppK hP'
    have hq := prime_of_mem_irredSuppK hQ'
    exact (hp.irreducible.coprime_iff_not_dvd.mpr (fun hd =>
      hne (monic_prime_dvd_prime_eq (monic_of_mem_irredSuppK hP')
        (monic_of_mem_irredSuppK hQ') hp hq hd))).pow_left.pow_right
  · intro P hP
    obtain ⟨hPs, htwo⟩ := Finset.mem_filter.mp hP
    have hp := prime_of_mem_irredSuppK hPs
    have hm := monic_of_mem_irredSuppK hPs
    rw [multK_mul hg hM] at htwo ⊢
    by_cases hPM : 2 ≤ multK M P
    · rw [pow_add]
      apply mul_dvd_mul
      · exact dvd_trans ((pow_dvd_iff_multK_le hm hp hg _).mpr le_rfl)
          (dvd_pow_self g (by decide : 2 ≠ 0))
      · apply Finset.dvd_prod_of_mem
        exact Finset.mem_filter.mpr ⟨(mem_irredSuppK_iff hM).mpr
          ⟨hm, hp.irreducible, (dvd_iff_multK_pos hm hp hM).mpr (by omega)⟩, hPM⟩
    · apply dvd_mul_of_dvd_left
      apply (pow_dvd_iff_multK_le hm hp (pow_ne_zero 2 hg) _).mpr
      rw [multK_pow hg]
      omega

/-- A small prime of multiplicity one in the product occurs either in the
shared cofactor or as a small prime of multiplicity one in the second factor. -/
theorem smoothSquarefree_mul_dvd {J : ℕ} {g M : K[X]} (hg : g ≠ 0) (hM : M ≠ 0) :
    j0SmoothSqfK J (g * M) ∣ g * j0SmoothSqfK J M := by
  classical
  unfold j0SmoothSqfK
  apply Finset.prod_dvd_of_coprime
  · intro P hP Q hQ hne
    have hp := prime_of_mem_irredSuppK (Finset.mem_filter.mp hP).1
    have hq := prime_of_mem_irredSuppK (Finset.mem_filter.mp hQ).1
    exact hp.irreducible.coprime_iff_not_dvd.mpr (fun hd =>
      hne (monic_prime_dvd_prime_eq (monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)
        (monic_of_mem_irredSuppK (Finset.mem_filter.mp hQ).1) hp hq hd))
  · intro P hP
    obtain ⟨hPs, hdeg⟩ := Finset.mem_filter.mp hP
    have hm := monic_of_mem_irredSuppK hPs
    have hp := prime_of_mem_irredSuppK hPs
    by_cases hd : P ∣ g
    · exact dvd_mul_of_dvd_left hd _
    · have hg0 : multK g P = 0 := by
        by_contra h
        exact hd ((dvd_iff_multK_pos hm hp hg).mpr (Nat.pos_of_ne_zero h))
      have hmult := (mem_irredSuppK_sqfreePartK.mp hPs).2
      rw [multK_mul hg hM, hg0, zero_add] at hmult
      apply dvd_mul_of_dvd_right
      apply Finset.dvd_prod_of_mem
      refine Finset.mem_filter.mpr ⟨mem_irredSuppK_sqfreePartK.mpr ⟨?_, hmult⟩, hdeg⟩
      exact (mem_irredSuppK_iff hM).mpr ⟨hm, hp.irreducible,
        (dvd_iff_multK_pos hm hp hM).mpr (by omega)⟩

/-- Only one monic irreducible multiplier can turn a nonzero polynomial
into a square. No bound on the degrees of the axes or the polynomial occurs. -/
theorem eq_of_two_axis_products_sq {P Q F x y : K[X]}
    (hPm : P.Monic) (hPi : Irreducible P) (hQm : Q.Monic) (hQi : Irreducible Q)
    (hF : F ≠ 0) (hx : P * F = x ^ 2) (hy : Q * F = y ^ 2) : P = Q := by
  by_contra hne
  have hp := UniqueFactorizationMonoid.irreducible_iff_prime.mp hPi
  have hq := UniqueFactorizationMonoid.irreducible_iff_prime.mp hQi
  have hx0 : x ≠ 0 := by
    intro h
    exact mul_ne_zero hPm.ne_zero hF (by simpa [h] using hx)
  have hy0 : y ≠ 0 := by
    intro h
    exact mul_ne_zero hQm.ne_zero hF (by simpa [h] using hy)
  have hQP : multK Q P = 0 := by
    by_contra h
    exact hne (monic_prime_dvd_prime_eq hPm hQm hp hq
      ((dvd_iff_multK_pos hPm hp hQm.ne_zero).mpr (Nat.pos_of_ne_zero h)))
  have ex := congrArg (fun z => multK z P) hx
  have ey := congrArg (fun z => multK z P) hy
  change multK (P * F) P = multK (x ^ 2) P at ex
  change multK (Q * F) P = multK (y ^ 2) P at ey
  rw [multK_mul hPm.ne_zero hF, multK_monic_prime_self hPm hp, multK_pow hx0] at ex
  rw [multK_mul hQm.ne_zero hF, hQP, multK_pow hy0] at ey
  omega

variable [Fintype K] [CharP K 2]

/-- At most one irreducible axis has vanishing odd coordinate after twisting
the same nonzero input. -/
theorem card_zero_conductor_axes_le_one (axes : Finset K[X])
    (haxes : ∀ P ∈ axes, P.Monic ∧ Irreducible P) {F : K[X]} (hF : F ≠ 0) :
    (axes.filter (fun P => axisD P F = 0)).card ≤ 1 := by
  classical
  refine Finset.card_le_one.mpr (fun P hP Q hQ => ?_)
  obtain ⟨hPa, hp⟩ := Finset.mem_filter.mp hP
  obtain ⟨hQa, hq⟩ := Finset.mem_filter.mp hQ
  apply eq_of_two_axis_products_sq (haxes P hPa).1 (haxes P hPa).2
    (haxes Q hQa).1 (haxes Q hQa).2 hF
  · simpa [hp] using axis_frob_identity P F
  · simpa [hq] using axis_frob_identity Q F

/-- The raw two-slope collision determinant vanishes along at most one
irreducible axis, uniformly over distinct slopes and every nonzero shift. -/
theorem card_zero_bilinear_cross_axes_le_one (axes : Finset K[X])
    (haxes : ∀ P ∈ axes, P.Monic ∧ Irreducible P) {b₁ b₂ h : K[X]}
    (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (hne : b₁ ≠ b₂) (hh : h ≠ 0) :
    (axes.filter (fun P => b₂ * axisD P (b₁ * h) + b₁ * axisD P (b₂ * h) = 0)).card ≤ 1 := by
  have hadd : b₁ + b₂ ≠ 0 := fun e => hne (add_eq_zero_iff_eq_polyK.mp e)
  have hraw : ∀ P : K[X], axisD P (b₁ * b₂ * (b₁ + b₂) * h) =
      b₂ * axisD P (b₁ * h) + b₁ * axisD P (b₂ * h) := by
    intro P
    rw [show b₁ * b₂ * (b₁ + b₂) * h =
      b₂ ^ 2 * (b₁ * h) + b₁ ^ 2 * (b₂ * h) by ring, axisD_add, axisD_mul_sq, axisD_mul_sq]
  simpa only [hraw] using card_zero_conductor_axes_le_one axes haxes
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hb₁ hb₂) hadd) hh)

/-- Clearing three square-divisor denominators on one common residue class
preserves the original three-slope determinant up to the common square.
The original slopes can be distinct, as in semiprime Liouville products. -/
theorem three_slope_determinant_after_squares
    {p q t D r d₁ d₂ d₃ c₁ c₂ c₃ b₁ b₂ b₃ a₁ a₂ a₃ h₁ h₂ h₃ : K[X]}
    (hc₁ : d₁ * c₁ = D * b₁) (hc₂ : d₂ * c₂ = D * b₂) (hc₃ : d₃ * c₃ = D * b₃)
    (ha₁ : d₁ ^ 2 * a₁ = b₁ ^ 2 * r + h₁)
    (ha₂ : d₂ ^ 2 * a₂ = b₂ ^ 2 * r + h₂)
    (ha₃ : d₃ ^ 2 * a₃ = b₃ ^ 2 * r + h₃) :
    d₁ * d₂ * d₃ * dil3x3Det p q t c₁ c₂ c₃ a₁ a₂ a₃ =
      D ^ 2 * dil3x3Det p q t b₁ b₂ b₃ h₁ h₂ h₃ := by
  have h₁' : d₁ * axisD p a₁ = axisD p (b₁ ^ 2 * r + h₁) := by rw [← axisD_mul_sq, ha₁]
  have h₂' : d₂ * axisD q a₂ = axisD q (b₂ ^ 2 * r + h₂) := by rw [← axisD_mul_sq, ha₂]
  have h₃' : d₃ * axisD t a₃ = axisD t (b₃ ^ 2 * r + h₃) := by rw [← axisD_mul_sq, ha₃]
  rw [dil3x3Det_eq_linear_comb p q t b₁ b₂ b₃ h₁ h₂ h₃ r, ← h₁', ← h₂', ← h₃']
  unfold dil3x3Det
  calc _ = (d₂*c₂) * (d₃*c₃) * axisDet q t * (d₁ * axisD p a₁) +
           (d₁*c₁) * (d₃*c₃) * axisDet p t * (d₂ * axisD q a₂) +
           (d₁*c₁) * (d₂*c₂) * axisDet p q * (d₃ * axisD t a₃) := by ring
       _ = _ := by rw [hc₁, hc₂, hc₃]; ring

end SuperPolyChar2.Part37
