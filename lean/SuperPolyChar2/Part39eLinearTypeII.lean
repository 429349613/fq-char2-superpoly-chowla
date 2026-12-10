/-
Copyright (c) 2026 Changlong Du. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import SuperPolyChar2.Part34b1aDilatedSelberg
import SuperPolyChar2.Part36b2aUnifiedOffDiagMu

set_option autoImplicit false

/-! # Arithmetic identities for medium prime divisors in bilinear Möbius sums

The raw conductor is affine on the odd Frobenius coordinate of the quotient
in a residue class. Its medium prime divisors detect those of the primitive
conductor in the general good-row estimate.
-/
namespace SuperPolyChar2.Part39

open Polynomial
open Char2Chowla.Part27a1 Char2Chowla.Part27a3A
open SuperPolyChar2.Part32a SuperPolyChar2.Part34 SuperPolyChar2.Part36a
open SuperPolyChar2.Part33b SuperPolyChar2.Part33c1 SuperPolyChar2.Part36b1a
open Char2Chowla.Part27b1A Char2Chowla.Part27b2A Char2Chowla.Part29b
open Char2Chowla.Part27b1 Char2Chowla.Part27b2C
open Char2Chowla.Part29c1
open SuperPolyChar2.Part32b SuperPolyChar2.Part36b2a
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- The same polynomial describes the conductor before choosing a residue class. -/
noncomputable def rawAxisConductor (π b h a : K[X]) : K[X] :=
  axisD π (b ^ 2 * a + b * h)

theorem rawAxisConductor_add_sq (π b h a w : K[X]) :
    rawAxisConductor π b h (a + π * w ^ 2) = rawAxisConductor π b h a := by
  unfold rawAxisConductor
  rw [show b ^ 2 * (a + π * w ^ 2) + b * h =
      (b ^ 2 * a + b * h) + π * (b * w) ^ 2 by ring, axisD_add_pi_mul_sq]

/-- A square multiple of an axis preserves all prime divisors away from the multiplier. -/
theorem rawAxisConductor_sq_mul (π b h a z : K[X]) :
    rawAxisConductor (π * z ^ 2) b h a = z * rawAxisConductor π b h a := by
  unfold rawAxisConductor axisD
  rw [show π * z ^ 2 * (b ^ 2 * a + b * h) =
      z ^ 2 * (π * (b ^ 2 * a + b * h)) by ring, split1K_mul_sq]

theorem rawAxisConductor_on_class (π b h t u : K[X]) :
    rawAxisConductor π b h (t + π * u) =
      (π * b) * split1K u + split1K ((π * b) * (b * t + h)) := by
  unfold rawAxisConductor axisD
  rw [show π * (b ^ 2 * (t + π * u) + b * h) =
    (π * b) ^ 2 * u + (π * b) * (b * t + h) by ring, split1K_add, split1K_mul_sq]

/-- The affine resultant of the two raw rows is independent of the residue. -/
theorem rawAxisConductor_cross (π b₁ b₂ h t : K[X]) :
    (π * b₂) * split1K ((π * b₁) * (b₁ * t + h)) +
      (π * b₁) * split1K ((π * b₂) * (b₂ * t + h)) =
      split1K (π ^ 3 * b₁ * b₂ * (b₁ + b₂) * h) := by
  rw [← split1K_mul_sq, ← split1K_mul_sq, ← split1K_add]
  congr 1
  linear_combination (π ^ 3 * b₁ ^ 2 * b₂ ^ 2 * t) * (two_eq_zero_polyK (K := K))

theorem rawAxisConductor_normalized {π b h t g S R h' d Q C : K[X]}
    (hl : π * b = g * (S * R ^ 2)) (hk : b * t + h = g * h')
    (hc : S * R = d * Q) (hD : split1K (S * h') = d * C) (u : K[X]) :
    rawAxisConductor π b h (t + π * u) = (g * R * d) * (Q * split1K u + C) := by
  rw [rawAxisConductor_on_class, hl, hk, show g * (S * R ^ 2) * (g * h') =
      (g * R) ^ 2 * (S * h') by ring, split1K_mul_sq, hD]
  linear_combination (g * R * split1K u) * hc

/-- Each prime away from the removed factors divides the raw row if and only
if it divides the primitive row, including when the primitive row is zero. -/
theorem rawAxisConductor_dvd_iff {π b h t g S R h' d Q C p : K[X]}
    (hl : π * b = g * (S * R ^ 2)) (hk : b * t + h = g * h')
    (hc : S * R = d * Q) (hD : split1K (S * h') = d * C)
    (hp : Prime p) (hskip : ¬ p ∣ g * R * d) (u : K[X]) :
    p ∣ rawAxisConductor π b h (t + π * u) ↔ p ∣ Q * split1K u + C := by
  rw [rawAxisConductor_normalized hl hk hc hD, hp.dvd_mul]
  simp [hskip]

/-- Actual Möbius phase on the primitive coprime branch of a residue class. -/
theorem mu_on_axis_class_of_coprime {π b h t g S R h' : K[X]}
    (hl : π * b = g * (S * R ^ 2)) (hk : b * t + h = g * h')
    (hsf : Squarefree S) (hcopS : IsCoprime S h') (u : K[X])
    (hcop : IsCoprime g (S * R ^ 2 * u + h')) :
    muK (b * (t + π * u) + h) =
      (muK g * muK S) * muK ((S * R * split0K u + split0K (S * h')) ^ 2 +
        Polynomial.X * (S * R * split1K u + split1K (S * h')) ^ 2) := by
  have hrow : b * (t + π * u) + h = g * (S * R ^ 2 * u + h') := by
    linear_combination u * hl + hk
  obtain ⟨hμ, hpoly⟩ := mobius_frob_freeze_identity_Fq (R_b := R) rfl hsf hcopS u
  rw [hrow, muK_mul_coprime hcop, hμ, hpoly, ← mul_assoc]

/-- There is at most one inadmissible square class among distinct irreducible axes. -/
theorem eq_axis_of_zero_rows {π τ F : K[X]} (hF : F ≠ 0)
    (hπm : π.Monic) (hπi : Irreducible π) (hτm : τ.Monic) (hτi : Irreducible τ)
    (hp : axisD π F = 0) (ht : axisD τ F = 0) : π = τ := by
  by_contra hne
  have hdet := axisDet_ne_zero_of_monic_irred_ne hπm hπi hτm hτi hne
  rw [axisD_eq] at hp ht
  have h₀ : axisDet π τ * split0K F = 0 := by
    unfold axisDet
    linear_combination split0K τ * hp + split0K π * ht -
      (split0K π * split0K τ * split1K F) * (two_eq_zero_polyK (K := K))
  have h₁ : axisDet π τ * split1K F = 0 := by
    unfold axisDet
    linear_combination split1K τ * hp + split1K π * ht -
      (split1K π * split1K τ * split0K F) * (two_eq_zero_polyK (K := K))
  have hz₀ := (mul_eq_zero.mp h₀).resolve_left hdet
  have hz₁ := (mul_eq_zero.mp h₁).resolve_left hdet
  apply hF
  calc F = split0K F ^ 2 + Polynomial.X * split1K F ^ 2 := frobenius_split_exists_K F
       _ = 0 := by simp [hz₀, hz₁]

omit [Fintype K] [CharP K 2] in
/-- The omitted branch of Möbius factorization has value zero. -/
theorem mu_on_axis_class_of_not_coprime {π b h t g S R h' : K[X]}
    (hl : π * b = g * (S * R ^ 2)) (hk : b * t + h = g * h')
    (u : K[X]) (hcop : ¬ IsCoprime g (S * R ^ 2 * u + h')) :
    muK (b * (t + π * u) + h) = 0 := by
  let w := S * R ^ 2 * u + h'
  have hrow : b * (t + π * u) + h = g * w := by
    dsimp only [w]; linear_combination u * hl + hk
  have hnsf : ¬ Squarefree (g * w) := by
    intro hsf
    have hgcd_ne : EuclideanDomain.gcd g w ≠ 0 := fun heq =>
      hsf.ne_zero (by rw [(EuclideanDomain.gcd_eq_zero_iff.mp heq).1, zero_mul])
    have hnu : ¬ IsUnit (EuclideanDomain.gcd g w) := by
      intro hu
      obtain ⟨v, hv⟩ := hu
      apply hcop
      refine ⟨↑v⁻¹ * EuclideanDomain.gcdA g w, ↑v⁻¹ * EuclideanDomain.gcdB g w, ?_⟩
      change _ * g + _ * w = 1
      rw [show ↑v⁻¹ * EuclideanDomain.gcdA g w * g +
          ↑v⁻¹ * EuclideanDomain.gcdB g w * w =
          (↑v⁻¹ : K[X]) * (g * EuclideanDomain.gcdA g w + w * EuclideanDomain.gcdB g w)
          by ring, ← EuclideanDomain.gcd_eq_gcd_ab, ← hv]
      exact Units.inv_mul v
    obtain ⟨p, hp, hpg⟩ := WfDvdMonoid.exists_irreducible_factor hnu hgcd_ne
    exact hp.not_isUnit (hsf p (mul_dvd_mul (dvd_trans hpg (EuclideanDomain.gcd_dvd_left _ _))
      (dvd_trans hpg (EuclideanDomain.gcd_dvd_right _ _))))
  rw [hrow]; unfold muK; rw [ite_eq_right hnsf]

/-- The substitution and both Möbius branches in the form used by the row bound. -/
theorem mu_on_axis_class {π b h t g S R h' : K[X]}
    (hl : π * b = g * (S * R ^ 2)) (hk : b * t + h = g * h')
    (hsf : Squarefree S) (hcopS : IsCoprime S h') (u : K[X]) :
    muK (b * (t + π * u) + h) =
      (muK g * muK S) * ((if IsCoprime g (S * R ^ 2 * u + h') then (1 : ℤ) else 0) *
      muK ((S * R * split0K u + split0K (S * h')) ^ 2 +
        Polynomial.X * (S * R * split1K u + split1K (S * h')) ^ 2)) := by
  by_cases hc : IsCoprime g (S * R ^ 2 * u + h')
  · simpa [hc] using mu_on_axis_class_of_coprime hl hk hsf hcopS u hc
  · simpa [hc] using mu_on_axis_class_of_not_coprime hl hk u hc

omit [Fintype K] [CharP K 2] in
/-- A medium prime divisor rules out every top-band divisor by degree alone. -/
theorem witness_excludes_top_prime {W p q : K[X]} {top D : ℕ} (hW : W ≠ 0)
    (hp : p ∣ W) (hq : Prime q) (hp_lt : p.natDegree < top)
    (htop : top ≤ q.natDegree) (hbudget : D < top + p.natDegree)
    (hdeg : W.natDegree ≤ D) : ¬ q ∣ W := by
  obtain ⟨u, hu⟩ := hp
  have hp0 : p ≠ 0 := by rintro rfl; simp [hu] at hW
  have hu0 : u ≠ 0 := by rintro rfl; simp [hu] at hW
  have hqp : ¬ q ∣ p := fun hd => by
    have := Polynomial.natDegree_le_of_dvd hd hp0; omega
  intro hd
  rw [hu, hq.dvd_mul] at hd
  have hqu := Polynomial.natDegree_le_of_dvd (hd.resolve_left hqp) hu0
  rw [hu, Polynomial.natDegree_mul hp0 hu0] at hdeg
  omega

/-- A quadratic-in-`m` bound for the three non-band single-row exceptional
events. The bound does not charge a linear modulus degree against the saving. -/
theorem density_primitive_row_tails {m D : ℕ} (P : SemiprimeParamsK K 1 m)
    (hD : D ≤ m + m / 50 + 1)
    {Q C : K[X]} (hQ : Q.Monic) (hcop : IsCoprime Q C)
    (hdeg : ∀ a : degreeLT K m, (Q * a.1 + C).natDegree ≤ D) :
    letI : Fintype (degreeLT K m) := fintypeDegreeLTK K m
    (((Finset.univ : Finset (degreeLT K m)).filter (fun a =>
        let W := Q * a.1 + C
        W = 0 ∨ W.natDegree < m + Q.natDegree - P.κ₀ ∨
          P.hstar < (sqfullPartK W).natDegree ∨
          P.D₀ < (j0SmoothSqfK P.j₀ W).natDegree)).card : ℝ) / (qK K : ℝ) ^ m ≤
      1 / (m : ℝ) ^ 5 +
        (1 - (qK K : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2 * (2 / (m : ℝ) ^ 2) +
        1 / (m : ℝ) ^ 2 := by
  let _ : Fintype (degreeLT K m) := fintypeDegreeLTK K m
  let W (a : degreeLT K m) := Q * a.1 + C
  let drop := Finset.univ.filter (fun a => W a = 0 ∨ (W a).natDegree < m + Q.natDegree - P.κ₀)
  let sqf := Finset.univ.filter (fun a => W a ≠ 0 ∧ (W a).natDegree ≤ D ∧
    P.hstar < (sqfullPartK (W a)).natDegree)
  let sm := Finset.univ.filter (fun a => W a ≠ 0 ∧ P.D₀ < (j0SmoothSqfK P.j₀ (W a)).natDegree)
  have hfit := P.hfit
  have h₀ := (density_degDrop_apModQ_le (C := C) (m := m) (ρ := P.κ₀) (by omega) hQ rfl).trans P.hqκ0
  have h₁ := density_apModQ_sqfull_tail_le_coprime (m := m) (d_max := D) (hstar := P.hstar) hcop
  have hD₀ := P.hD0_def
  have hj₀ := P.hj0_1
  have h₂ := (density_apModQ_j0_smooth_tail_le_coprime (m := m) (j₀ := P.j₀) (D₀ := P.D₀)
    (by omega) (by positivity : (0 : ℝ) < 1 / (2 * (P.j₀ : ℝ))) hcop).trans P.hrk_sm
  have hpow : (qK K : ℝ) ^ ((D : ℝ) / 2 - (m : ℝ)) ≤ 1 / (m : ℝ) ^ 2 := by
    have hupper : (D : ℝ) ≤ ((m + m / (50 * 1 ^ 2) + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by simpa using hD : D ≤ m + m / (50 * 1 ^ 2) + 1)
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith [qK_cast_ge_two (K := K)]) (by linarith)).trans P.hsqf_hi
  have h₁' : (sqf.card : ℝ) / (qK K : ℝ) ^ m ≤
      (1 - (qK K : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2 * (2 / (m : ℝ) ^ 2) :=
    h₁.trans (mul_le_mul_of_nonneg_left ((add_le_add P.hqhst hpow).trans_eq (by ring)) (sq_nonneg _))
  have hcard : ((Finset.univ : Finset (degreeLT K m)).filter (fun a =>
      W a = 0 ∨ (W a).natDegree < m + Q.natDegree - P.κ₀ ∨
      P.hstar < (sqfullPartK (W a)).natDegree ∨ P.D₀ < (j0SmoothSqfK P.j₀ (W a)).natDegree)).card ≤
      drop.card + sqf.card + sm.card := by
    refine (Finset.card_le_card (t := (drop ∪ sqf) ∪ sm) ?_).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    intro a ha
    have hb := (Finset.mem_filter.mp ha).2
    by_cases hz : W a = 0
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Or.inl hz⟩))
    rcases hb with h | h | h | h
    · exact (hz h).elim
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Or.inr h⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hz, hdeg a, h⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz, h⟩)
  have hq : 0 < (qK K : ℝ) := qK_cast_pos
  exact (div_le_div_of_nonneg_right (by exact_mod_cast hcard :
    (_ : ℝ) ≤ (drop.card : ℝ) + sqf.card + sm.card) (by positivity)).trans (by
      rw [add_div, add_div]
      exact add_le_add (add_le_add h₀ h₁') h₂)

/-- On rows selected by a medium divisor, the entire single-conductor
bad predicate costs only the quadratic tails and the narrow midpoint band. -/
theorem density_witness_bad_rows {m D top lo hi : ℕ} (P : SemiprimeParamsK K 1 m)
    (hD : D ≤ m + m / 50 + 1) (hlo : 1 ≤ lo) (hhi : hi ≤ m)
    {Q C : K[X]} (hQ : Q.Monic) (hcop : IsCoprime Q C)
    (hdeg : ∀ a : degreeLT K m, (Q * a.1 + C).natDegree ≤ D)
    (S : Finset (degreeLT K m))
    (hwit : ∀ a ∈ S, ∃ p : K[X], p ∣ Q * a.1 + C ∧ p.natDegree < top ∧ D < top + p.natDegree) :
    letI : Fintype (degreeLT K m) := fintypeDegreeLTK K m
    ((S.filter (fun a => isBadSingleCondK (m + Q.natDegree - P.κ₀) D P.j₀ P.hstar P.D₀
      top D lo hi (Q * a.1 + C))).card : ℝ) / (qK K : ℝ) ^ m ≤
      1 / (m : ℝ) ^ 5 + (1 - (qK K : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2 *
        (2 / (m : ℝ) ^ 2) + 1 / (m : ℝ) ^ 2 + ((hi + 1 - lo : ℕ) : ℝ) / (lo : ℝ) := by
  let _ : Fintype (degreeLT K m) := fintypeDegreeLTK K m
  let W (a : degreeLT K m) := Q * a.1 + C
  let tails := Finset.univ.filter (fun a => W a = 0 ∨ (W a).natDegree < m + Q.natDegree - P.κ₀ ∨
      P.hstar < (sqfullPartK (W a)).natDegree ∨ P.D₀ < (j0SmoothSqfK P.j₀ (W a)).natDegree)
  let mid := Finset.univ.filter (fun a => ∃ p ∈ irredSuppK (W a), lo ≤ p.natDegree ∧ p.natDegree ≤ hi)
  have hsub : S.filter (fun a => isBadSingleCondK (m + Q.natDegree - P.κ₀) D P.j₀ P.hstar P.D₀
        top D lo hi (W a)) ⊆ tails ∪ mid := by
    intro a ha
    obtain ⟨haS, hb⟩ := Finset.mem_filter.mp ha
    unfold isBadSingleCondK at hb
    by_cases h0 : W a = 0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h0⟩)
    rcases hb with hz | hd | hsf | hsm | htop | hmid
    · exact (h0 hz).elim
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inl hd)⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inr (Or.inl hsf))⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inr (Or.inr hsm))⟩)
    · obtain ⟨q, hq, hqt, _⟩ := htop
      obtain ⟨p, hp, hpt, hd⟩ := hwit a haS
      exact (witness_excludes_top_prime h0 hp (prime_of_mem_irredSuppK hq) hpt hqt hd (hdeg a)
        ((mem_irredSuppK_iff h0).mp hq).2.2).elim
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmid⟩)
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le tails mid)
  have hq : 0 < (qK K : ℝ) := qK_cast_pos
  exact (div_le_div_of_nonneg_right (by exact_mod_cast hcard :
    (_ : ℝ) ≤ (tails.card : ℝ) + mid.card) (by positivity)).trans (by
      rw [add_div]
      exact add_le_add (density_primitive_row_tails P hD hQ hcop hdeg)
        (density_apModQ_prime_band_le_coprime hlo hhi hcop))

/-- For two primitive rows the shared large-gcd exception has saving five. -/
theorem density_primitive_cross_gcd {m : ℕ} (P : SemiprimeParamsK K 1 m)
    {Q₁ Q₂ C₁ C₂ : K[X]} (hcop : IsCoprime Q₁ C₁)
    (hdet : Q₂ * C₁ + Q₁ * C₂ ≠ 0) (hdeg : (Q₂ * C₁ + Q₁ * C₂).natDegree ≤ 2*m) :
    letI : Fintype (degreeLT K m) := fintypeDegreeLTK K m
    (((Finset.univ : Finset (degreeLT K m)).filter (fun a =>
        P.D_gcd < (monicGcdK (Q₁ * a.1 + C₁) (Q₂ * a.1 + C₂)).natDegree)).card : ℝ) /
        (qK K : ℝ) ^ m ≤ 3 / (m : ℝ) ^ 5 := by
  let _ : Fintype (degreeLT K m) := fintypeDegreeLTK K m
  have hfit := P.hfit
  have hD := P.hDgcd_def
  have hm : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hj : (1 : ℝ) ≤ P.j₁ := by exact_mod_cast P.hj1_1
  have hα : 1 / (2 * (P.j₁ : ℝ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h := density_apModQ_cross_gcd_le_coprime (m := m) (D_gcd := P.D_gcd) P.hj1_1
    (by omega) (by positivity) hα hcop hdet
  have h₁ : ((Q₂ * C₁ + Q₁ * C₂).natDegree : ℝ) * (qK K : ℝ) ^ (-(P.j₁ : ℤ)) ≤ 2 / (m : ℝ) ^ 5 := by
    calc _ ≤ (2 * (m : ℝ)) * (1 / (m : ℝ) ^ 6) :=
          mul_le_mul (by exact_mod_cast hdeg) P.hqj1 (by positivity) (by positivity)
         _ = _ := by field_simp [hm.ne']
  exact h.trans ((add_le_add h₁ P.hrk_gcd).trans_eq (by ring))

set_option maxHeartbeats 1600000 in
/-- Single good row of the actual bilinear Möbius kernel after residue-class
substitution. All quantitative inputs are precisely row hypotheses; no
off-diagonal correlation estimate is assumed. -/
theorem mu_good_row_on_residue_pow {m B m₀ order E_A : ℕ} (hm : 10000 ≤ m) (hB : 1 ≤ B)
    (hBm : 500 * B ≤ m) (hm₀ : m₀ = m ∨ m₀ = m + 1)
    (P : GeneralRowParams K m order E_A) (π t : K[X]) (h : Bool → K[X]) (v : K[X]) (hv : v.natDegree ≤ m)
    (b g S R h' d Q C : Bool → K[X])
    (hl : ∀ i, π * b i = g i * (S i * R i ^ 2))
    (hk : ∀ i, b i * t + h i = g i * h' i)
    (hsf : ∀ i, Squarefree (S i)) (hcop : ∀ i, IsCoprime (S i) (h' i))
    (hgm : ∀ i, (g i).Monic) (hcm : ∀ i, (S i * R i).Monic)
    (hsize : ∀ i, (g i * (S i * R i)).natDegree ≤ B)
    (hd : ∀ i, (d i).Monic) (hc : ∀ i, S i * R i = d i * Q i)
    (hD : ∀ i, split1K (S i * h' i) = d i * C i)
    (hEdeg : ∀ i, (split0K (S i * h' i)).natDegree ≤ m + (S i * R i).natDegree + 1)
    (hDdeg : ∀ i, (split1K (S i * h' i)).natDegree ≤ m + (S i * R i).natDegree)
    {X₀ : Type*} [Fintype X₀] (z : X₀ → K[X])
    (hpart : ∀ f : K[X] → ℤ,
      letI : Fintype (degreeLT K P.K_top) := fintypeDegreeLTK K P.K_top
      (∑ x : X₀, f (z x)) = ∑ top : degreeLT K P.K_top,
        ∑ y ∈ subBoxK ((m₀ - P.K_top + 1) / 2) ((m₀ - P.K_top) / 2) 0,
          f ((if m₀ = m then Polynomial.X ^ m₀ else 0) + top.1 * Polynomial.X ^ (m₀ - P.K_top) + frobNormMapK y))
    (hgood : ∀ i, ¬ isBadSingleCondK (m + (Q i).natDegree - P.κ₀) (m + (Q i).natDegree)
      P.j₀ P.hstar P.D₀ (m₀ - P.K_top - P.j₀) (m + (Q i).natDegree)
      ((m₀ - P.K_top - P.j₀) / 2) ((m₀ - P.K_top + 1) / 2) (Q i * v + C i))
    (hcross : (monicGcdK (Q false * v + C false) (Q true * v + C true)).natDegree ≤ P.D_gcd) :
    |∑ x : X₀, ((∏ i : Bool, muK (b i * (t + π * ((z x) ^ 2 + Polynomial.X * v ^ 2)) + h i) : ℤ) : ℝ)| /
      (qK K : ℝ) ^ m₀ ≤ vdcPowConst 8 1 4 / (m : ℝ) ^ order := by
  let ε := ∏ i : Bool, muK (g i) * muK (S i)
  let f (x : X₀) (i : Bool) :=
    (if IsCoprime (g i) (S i * R i ^ 2 * ((z x) ^ 2 + Polynomial.X * v ^ 2) + h' i)
        then (1 : ℤ) else 0) *
      muK ((S i * R i * z x + split0K (S i * h' i)) ^ 2 +
        Polynomial.X * (S i * R i * v + split1K (S i * h' i)) ^ 2)
  have hrow := good_row_step1_general_le_pow hm hB hBm hm₀ P g (fun i => S i * R i)
    (fun i => S i * R i ^ 2) h' (fun i => split0K (S i * h' i))
    (fun i => split1K (S i * h' i)) d Q C hgm hcm hsize hd hc hD hEdeg hDdeg
    z hpart v hv hgood hcross
  have hpt (x : X₀) : (∏ i : Bool, muK (b i * (t + π * ((z x) ^ 2 + Polynomial.X * v ^ 2)) + h i)) =
        ε * ∏ i : Bool, f x i := by
    dsimp only [ε]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    have hh := mu_on_axis_class (π := π) (b := b i) (h := h i) (t := t)
      (g := g i) (S := S i) (R := R i) (h' := h' i)
      (hl i) (hk i) (hsf i) (hcop i) ((z x) ^ 2 + Polynomial.X * v ^ 2)
    rw [split0K_frob (z x) v, split1K_frob (z x) v] at hh
    exact hh
  have hε : |(ε : ℝ)| ≤ 1 := by
    have hbound (a : K[X]) : |muK a| ≤ 1 := abs_muK_le_one a
    have hi : |ε| ≤ 1 := by
      dsimp only [ε]; rw [Fintype.prod_bool, abs_mul, abs_mul, abs_mul]
      have hb (i : Bool) : |muK (g i)| * |muK (S i)| ≤ 1 := by
        simpa using mul_le_mul (hbound (g i)) (hbound (S i)) (abs_nonneg _) zero_le_one
      simpa using mul_le_mul (hb true) (hb false)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
    exact_mod_cast hi
  simp_rw [hpt, Int.cast_mul, ← Finset.mul_sum, abs_mul]
  apply (div_le_div_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) hε) (by positivity)).trans
  simpa only [Int.cast_prod, f] using hrow

set_option maxHeartbeats 1600000 in
/-- Single good row of the actual bilinear Möbius kernel after residue-class
substitution. All quantitative inputs are precisely row hypotheses; no
off-diagonal correlation estimate is assumed. -/
theorem mu_good_row_on_residue {m B m₀ : ℕ} (hm : 10000 ≤ m) (hB : 1 ≤ B)
    (hBm : 500 * B ≤ m) (hm₀ : m₀ = m ∨ m₀ = m + 1)
    (P : SemiprimeParamsK K 1 m) (π t h v : K[X]) (hv : v.natDegree ≤ m)
    (b g S R h' d Q C : Bool → K[X])
    (hl : ∀ i, π * b i = g i * (S i * R i ^ 2))
    (hk : ∀ i, b i * t + h = g i * h' i)
    (hsf : ∀ i, Squarefree (S i)) (hcop : ∀ i, IsCoprime (S i) (h' i))
    (hgm : ∀ i, (g i).Monic) (hcm : ∀ i, (S i * R i).Monic)
    (hsize : ∀ i, (g i * (S i * R i)).natDegree ≤ B)
    (hd : ∀ i, (d i).Monic) (hc : ∀ i, S i * R i = d i * Q i)
    (hD : ∀ i, split1K (S i * h' i) = d i * C i)
    (hEdeg : ∀ i, (split0K (S i * h' i)).natDegree ≤ m + (S i * R i).natDegree + 1)
    (hDdeg : ∀ i, (split1K (S i * h' i)).natDegree ≤ m + (S i * R i).natDegree)
    {X₀ : Type*} [Fintype X₀] (z : X₀ → K[X])
    (hpart : ∀ f : K[X] → ℤ,
      letI : Fintype (degreeLT K P.K_top) := fintypeDegreeLTK K P.K_top
      (∑ x : X₀, f (z x)) = ∑ top : degreeLT K P.K_top,
        ∑ y ∈ subBoxK ((m₀ - P.K_top + 1) / 2) ((m₀ - P.K_top) / 2) 0,
          f ((if m₀ = m then Polynomial.X ^ m₀ else 0) + top.1 * Polynomial.X ^ (m₀ - P.K_top) + frobNormMapK y))
    (hgood : ∀ i, ¬ isBadSingleCondK (m + (Q i).natDegree - P.κ₀) (m + (Q i).natDegree)
      P.j₀ P.hstar P.D₀ (m₀ - P.K_top - P.j₀) (m + (Q i).natDegree)
      ((m₀ - P.K_top - P.j₀) / 2) ((m₀ - P.K_top + 1) / 2) (Q i * v + C i))
    (hcross : (monicGcdK (Q false * v + C false) (Q true * v + C true)).natDegree ≤ P.D_gcd) :
    |∑ x : X₀, ((∏ i : Bool, muK (b i * (t + π * ((z x) ^ 2 + Polynomial.X * v ^ 2)) + h) : ℤ) : ℝ)| /
      (qK K : ℝ) ^ m₀ ≤ vdcPowConst 8 1 4 / (m : ℝ) ^ 3 := by
  exact mu_good_row_on_residue_pow hm hB hBm hm₀ (GeneralRowParams.ofSemiprime P)
    π t (fun _ => h) v hv b g S R h' d Q C hl hk hsf hcop hgm hcm hsize hd hc hD hEdeg hDdeg
    z hpart hgood hcross

end SuperPolyChar2.Part39
