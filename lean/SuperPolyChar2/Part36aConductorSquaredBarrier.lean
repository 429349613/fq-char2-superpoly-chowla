import Char2Chowla.Part27a3ALocalPhaseAnd3StepFq
import SuperPolyChar2.FrobRankNullityObstruction
import Mathlib.Analysis.Real.Sqrt

/-!
# Frontier 5B v2 — Part 36a: Exact Frobenius-Freezing Identities, `K[T]/(P^2)` Conductor-Squared Barrier, and Patched `[1/3, 1/2]` Subset-Sum Lemma

Establishes three foundational zero-Weil-RH results over any characteristic-2 finite field `K`:

1. **Exact Characteristic-2 Frobenius-Freezing Identities (Proposition 1.1)**:
   - `liouville_frob_freeze_identity_Fq`: `lambdaK (b * a + h) = lambdaK b * lambdaK (b ^ 2 * a + b * h)`
     with exact Frobenius split `b ^ 2 * a + b * h = (b * split0K a + split0K (b * h)) ^ 2 + X * (b * split1K a + split1K (b * h)) ^ 2`.
   - `mobius_frob_freeze_identity_Fq`: for `b = S_b * R_b ^ 2` (`S_b` squarefree, `c_b = S_b * R_b`)
     and `IsCoprime S_b h`, `muK (b * a + h) = muK S_b * muK (c_b ^ 2 * a + S_b * h)` with exact
     Frobenius split into `(c_b * split0K a + E_b) ^ 2 + X * (c_b * split1K a + D_b) ^ 2`.
   - Exact coprimality of `S_b` with `D_b` and `E_b` (`isCoprime_sqfreeCore_split1_Fq`,
     `isCoprime_sqfreeCore_split0_of_not_X_dvd_Fq`, `X_dvd_split0_of_X_dvd_sqfreeCore_Fq`)
     and the exact degree conservation identity `exact_deg_core_identity_Fq`.

2. **Theorem 5B-3 (`K[T]/(P^2)` Conductor-Squared Barrier)**:
   - Exact ring-quotient bijection `polyModP2EquivKProd`: `degreeLT K (2 * P.natDegree) ≃ AdjoinRoot P × AdjoinRoot P`
     with kernel `P ^ 2 * K[X]` (`sq_dvd_iff_dvd_split_K`), establishing `|K[T]/(P^2)| = q^(2d)`.
   - `thm_localPhase_not_periodic_mod_P`: for any monic irreducible `P ∈ K[X]`, simple conductor
     `P ∥ M`, and `¬ (P ∣ b₁)`, the local Stickelberger–Berlekamp–Dalén phase `chiMultiPK` at `P`
     is strictly non-periodic modulo `P` (shifting `a₀ ↦ a₀ + P * r` preserves `η` while flipping
     the phase from `+1` to `-1`).
   - `thm_localPhaseModP2_parseval_rms` & `dft2D_localPhase_zero_freq`: exact 2D Fourier spectrum
     on `K_P × K_P`, exact Parseval `L^2` norm `(q^d)^3 * (q^d - 1)`, and exact RMS
     `√(1 - q^{-d}) * q^d`, forcing the `deg P < m` conductor-squared wall.

3. **Patched Lemma 5.1 (`subset_sum_third_half_partition`)**:
   - Clean 1-line-patched proof that any finite multiset of positive reals summing to `1` with
     `max ≤ 1/2` admits a nonempty subset with sum in `[1/3, 1/2]`.
-/

namespace SuperPolyChar2.Part36a

open Polynomial Finset
open Char2Chowla.Part1
open Char2Chowla.Part27a1
open Char2Chowla.Part27a3A
open SuperPolyChar2.FrobObstruction
open scoped Classical

/-! ## Section 1: Exact Characteristic-2 Frobenius-Freezing Identities -/

section FrobeniusFreezing

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- Exact Frobenius split of `c ^ 2 * a + H` in characteristic 2:
`c ^ 2 * a + H = (c * split0K a + split0K H) ^ 2 + X * (c * split1K a + split1K H) ^ 2`. -/
theorem frob_freeze_poly_eq (c a H : K[X]) :
    c ^ 2 * a + H =
      (c * split0K a + split0K H) ^ 2 + Polynomial.X * (c * split1K a + split1K H) ^ 2 := by
  rw [CharTwo.add_sq, CharTwo.add_sq]
  have ha := frobenius_split_exists_K a
  have hH := frobenius_split_exists_K H
  calc c ^ 2 * a + H
      = c ^ 2 * (split0K a ^ 2 + Polynomial.X * split1K a ^ 2) +
          (split0K H ^ 2 + Polynomial.X * split1K H ^ 2) := by
        conv_lhs => rw [ha, hH]
    _ = _ := by ring

/-- Exact Liouville Frobenius-freezing identity over any characteristic-2 finite field `K`:
for all `b ≠ 0` and all `a, h : K[X]`,
`lambdaK (b * a + h) = lambdaK b * lambdaK (b ^ 2 * a + b * h)`,
with `b ^ 2 * a + b * h = (b * split0K a + split0K (b * h)) ^ 2 + X * (b * split1K a + split1K (b * h)) ^ 2`. -/
theorem liouville_frob_freeze_identity_Fq {b : K[X]} (hb : b ≠ 0) (a h : K[X]) :
    lambdaK (b * a + h) = lambdaK b * lambdaK (b ^ 2 * a + b * h) ∧
    b ^ 2 * a + b * h =
      (b * split0K a + split0K (b * h)) ^ 2 + Polynomial.X * (b * split1K a + split1K (b * h)) ^ 2 := by
  have hlam_sq : lambdaK b * lambdaK b = 1 := by
    unfold lambdaK
    rw [ite_eq_right hb, ← sq, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow]
  refine ⟨?_, frob_freeze_poly_eq b a (b * h)⟩
  rw [show b ^ 2 * a + b * h = b * (b * a + h) by ring, lambdaK_mul, ← mul_assoc, hlam_sq, one_mul]

/-- Exact Möbius Frobenius-freezing identity over any characteristic-2 finite field `K`:
if `b = S_b * R_b ^ 2` with `Squarefree S_b`, `c_b = S_b * R_b`, and `IsCoprime S_b h`, then
`muK (b * a + h) = muK S_b * muK (c_b ^ 2 * a + S_b * h)` and
`c_b ^ 2 * a + S_b * h = (c_b * split0K a + split0K (S_b * h)) ^ 2 + X * (c_b * split1K a + split1K (S_b * h)) ^ 2`. -/
theorem mobius_frob_freeze_identity_Fq {b S_b R_b h : K[X]}
    (hfac : b = S_b * R_b ^ 2) (hSsf : Squarefree S_b) (hcop : IsCoprime S_b h) (a : K[X]) :
    let c_b := S_b * R_b
    muK (b * a + h) = muK S_b * muK (c_b ^ 2 * a + S_b * h) ∧
    c_b ^ 2 * a + S_b * h =
      (c_b * split0K a + split0K (S_b * h)) ^ 2 +
        Polynomial.X * (c_b * split1K a + split1K (S_b * h)) ^ 2 := by
  intro c_b
  have hmul_eq : c_b ^ 2 * a + S_b * h = S_b * (b * a + h) := by
    dsimp only [c_b]; rw [hfac]; ring
  have hcop_ba : IsCoprime S_b (b * a + h) := by
    obtain ⟨u, v, huv⟩ := hcop
    refine ⟨u - v * R_b ^ 2 * a, v, ?_⟩
    rw [hfac]; linear_combination huv
  have hmu_sq : muK S_b * muK S_b = 1 := by
    unfold muK
    rw [ite_eq_left hSsf, ← sq, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow]
  refine ⟨?_, frob_freeze_poly_eq c_b a (S_b * h)⟩
  rw [hmul_eq, muK_mul_coprime hcop_ba, ← mul_assoc, hmu_sq, one_mul]

/-- Coprimality of squarefree core `S_b` with `D_b = split1K (S_b * h)` whenever `IsCoprime S_b h`. -/
theorem isCoprime_sqfreeCore_split1_Fq {S_b h : K[X]} (hSsf : Squarefree S_b)
    (hcop : IsCoprime S_b h) : IsCoprime S_b (split1K (S_b * h)) := by
  by_contra hncop
  have hgcd_nu : ¬ IsUnit (EuclideanDomain.gcd S_b (split1K (S_b * h))) := fun hu => by
    obtain ⟨u, hu_eq⟩ := hu
    have hgab := EuclideanDomain.gcd_eq_gcd_ab S_b (split1K (S_b * h))
    rw [← hu_eq] at hgab
    exact hncop ⟨↑u⁻¹ * EuclideanDomain.gcdA S_b (split1K (S_b * h)),
      ↑u⁻¹ * EuclideanDomain.gcdB S_b (split1K (S_b * h)), by
      have h1 : (↑u⁻¹ : K[X]) * ↑u = 1 := Units.inv_mul u
      calc (↑u⁻¹ * EuclideanDomain.gcdA S_b (split1K (S_b * h))) * S_b +
            (↑u⁻¹ * EuclideanDomain.gcdB S_b (split1K (S_b * h))) * split1K (S_b * h)
          = ↑u⁻¹ * (S_b * EuclideanDomain.gcdA S_b (split1K (S_b * h)) +
              split1K (S_b * h) * EuclideanDomain.gcdB S_b (split1K (S_b * h))) := by ring
        _ = ↑u⁻¹ * ↑u := by rw [← hgab]
        _ = 1 := h1⟩
  have hgcd0 : EuclideanDomain.gcd S_b (split1K (S_b * h)) ≠ 0 := fun h0 =>
    hSsf.ne_zero ((EuclideanDomain.gcd_eq_zero_iff.mp h0).1)
  obtain ⟨P, hPirr, hPgcd⟩ := WfDvdMonoid.exists_irreducible_factor hgcd_nu hgcd0
  have hPpr : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hPirr
  have hPS : P ∣ S_b := dvd_trans hPgcd (EuclideanDomain.gcd_dvd_left _ _)
  have hPD : P ∣ split1K (S_b * h) := dvd_trans hPgcd (EuclideanDomain.gcd_dvd_right _ _)
  have hPSh : P ∣ S_b * h := dvd_mul_of_dvd_left hPS h
  have hsp := frobenius_split_exists_K (S_b * h)
  have hPE2 : P ∣ (split0K (S_b * h)) ^ 2 := by
    have h1 : (split0K (S_b * h)) ^ 2 = S_b * h - Polynomial.X * (split1K (S_b * h)) ^ 2 := by
      linear_combination -hsp
    rw [h1]
    exact dvd_sub hPSh (dvd_mul_of_dvd_right (dvd_trans hPD (dvd_pow_self _ (by decide))) _)
  have hPE : P ∣ split0K (S_b * h) := hPpr.dvd_of_dvd_pow hPE2
  have hP2Sh : P ^ 2 ∣ S_b * h := by
    rw [hsp]
    exact dvd_add (pow_dvd_pow_of_dvd hPE 2)
      (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hPD 2) Polynomial.X)
  have hPnh : ¬ (P ∣ h) := fun hPh => hPirr.not_isUnit (hcop.isUnit_of_dvd' hPS hPh)
  have hP2S : P ^ 2 ∣ S_b := (hPpr.irreducible.coprime_iff_not_dvd.mpr hPnh).pow_left.dvd_of_dvd_mul_right hP2Sh
  rw [sq] at hP2S
  exact hPirr.not_isUnit (hSsf P hP2S)

/-- Coprimality of squarefree core `S_b` with `E_b = split0K (S_b * h)` when `¬ (X ∣ S_b)`. -/
theorem isCoprime_sqfreeCore_split0_of_not_X_dvd_Fq {S_b h : K[X]} (hSsf : Squarefree S_b)
    (hcop : IsCoprime S_b h) (hXnd : ¬ (Polynomial.X ∣ S_b)) :
    IsCoprime S_b (split0K (S_b * h)) := by
  by_contra hncop
  have hgcd_nu : ¬ IsUnit (EuclideanDomain.gcd S_b (split0K (S_b * h))) := fun hu => by
    obtain ⟨u, hu_eq⟩ := hu
    have hgab := EuclideanDomain.gcd_eq_gcd_ab S_b (split0K (S_b * h))
    rw [← hu_eq] at hgab
    exact hncop ⟨↑u⁻¹ * EuclideanDomain.gcdA S_b (split0K (S_b * h)),
      ↑u⁻¹ * EuclideanDomain.gcdB S_b (split0K (S_b * h)), by
      have h1 : (↑u⁻¹ : K[X]) * ↑u = 1 := Units.inv_mul u
      calc (↑u⁻¹ * EuclideanDomain.gcdA S_b (split0K (S_b * h))) * S_b +
            (↑u⁻¹ * EuclideanDomain.gcdB S_b (split0K (S_b * h))) * split0K (S_b * h)
          = ↑u⁻¹ * (S_b * EuclideanDomain.gcdA S_b (split0K (S_b * h)) +
              split0K (S_b * h) * EuclideanDomain.gcdB S_b (split0K (S_b * h))) := by ring
        _ = ↑u⁻¹ * ↑u := by rw [← hgab]
        _ = 1 := h1⟩
  have hgcd0 : EuclideanDomain.gcd S_b (split0K (S_b * h)) ≠ 0 := fun h0 =>
    hSsf.ne_zero ((EuclideanDomain.gcd_eq_zero_iff.mp h0).1)
  obtain ⟨P, hPirr, hPgcd⟩ := WfDvdMonoid.exists_irreducible_factor hgcd_nu hgcd0
  have hPpr : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hPirr
  have hPS : P ∣ S_b := dvd_trans hPgcd (EuclideanDomain.gcd_dvd_left _ _)
  have hPE : P ∣ split0K (S_b * h) := dvd_trans hPgcd (EuclideanDomain.gcd_dvd_right _ _)
  have hPSh : P ∣ S_b * h := dvd_mul_of_dvd_left hPS h
  have hsp := frobenius_split_exists_K (S_b * h)
  have hPXD2 : P ∣ Polynomial.X * (split1K (S_b * h)) ^ 2 := by
    have h1 : Polynomial.X * (split1K (S_b * h)) ^ 2 = S_b * h - (split0K (S_b * h)) ^ 2 := by
      linear_combination -hsp
    rw [h1]
    exact dvd_sub hPSh (dvd_trans hPE (dvd_pow_self _ (by decide)))
  have hPndX : ¬ (P ∣ Polynomial.X) := fun hPX => by
    rcases Polynomial.irreducible_X.dvd_iff.mp hPX with hu | hass
    · exact hPirr.not_isUnit hu
    · exact hXnd (dvd_trans hass.dvd hPS)
  have hPD : P ∣ split1K (S_b * h) :=
    hPpr.dvd_of_dvd_pow ((hPpr.irreducible.coprime_iff_not_dvd.mpr hPndX).dvd_of_dvd_mul_left hPXD2)
  have hP2Sh : P ^ 2 ∣ S_b * h := by
    rw [hsp]
    exact dvd_add (pow_dvd_pow_of_dvd hPE 2)
      (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hPD 2) Polynomial.X)
  have hPnh : ¬ (P ∣ h) := fun hPh => hPirr.not_isUnit (hcop.isUnit_of_dvd' hPS hPh)
  have hP2S : P ^ 2 ∣ S_b := (hPpr.irreducible.coprime_iff_not_dvd.mpr hPnh).pow_left.dvd_of_dvd_mul_right hP2Sh
  rw [sq] at hP2S
  exact hPirr.not_isUnit (hSsf P hP2S)

/-- If `X ∣ S_b`, then `X ∣ split0K (S_b * h)` identically. -/
theorem X_dvd_split0_of_X_dvd_sqfreeCore_Fq {S_b h : K[X]} (hXd : Polynomial.X ∣ S_b) :
    Polynomial.X ∣ split0K (S_b * h) := by
  have hsp := frobenius_split_exists_K (S_b * h)
  have hXE2 : Polynomial.X ∣ (split0K (S_b * h)) ^ 2 := by
    have h1 : (split0K (S_b * h)) ^ 2 = S_b * h - Polynomial.X * (split1K (S_b * h)) ^ 2 := by
      linear_combination -hsp
    rw [h1]
    exact dvd_sub (dvd_mul_of_dvd_left hXd h) (dvd_mul_right Polynomial.X _)
  exact Polynomial.prime_X.dvd_of_dvd_pow hXE2

omit [Fintype K] [CharP K 2] in
/-- Exact degree conservation identity for `b = g * (S * R ^ 2)` with `c = S * R`:
`b.natDegree + S.natDegree = g.natDegree + 2 * c.natDegree` and `(g * c).natDegree ≤ b.natDegree`. -/
theorem exact_deg_core_identity_Fq {b g S R : K[X]} (hg : g.Monic) (hS : S.Monic) (hR : R.Monic)
    (hfac : b = g * (S * R ^ 2)) :
    let c := S * R
    b.natDegree + S.natDegree = g.natDegree + 2 * c.natDegree ∧
    (g * c).natDegree ≤ b.natDegree := by
  intro c
  have hcm : c.Monic := hS.mul hR
  have hbc : b.natDegree = g.natDegree + S.natDegree + 2 * R.natDegree := by
    rw [hfac, Polynomial.natDegree_mul hg.ne_zero (hS.mul (hR.pow 2)).ne_zero,
      Polynomial.natDegree_mul hS.ne_zero (hR.pow 2).ne_zero, hR.natDegree_pow 2]
    ring
  have hcd : c.natDegree = S.natDegree + R.natDegree :=
    Polynomial.natDegree_mul hS.ne_zero hR.ne_zero
  have hgcd : (g * c).natDegree = g.natDegree + c.natDegree :=
    Polynomial.natDegree_mul hg.ne_zero hcm.ne_zero
  omega

end FrobeniusFreezing

/-! ## Section 2: Theorem 5B-3 — The `K[T]/(P^2)` Conductor-Squared Barrier -/

section ConductorSquaredBarrier

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- In characteristic 2, `P ^ 2 ∣ F` if and only if `P ∣ split0K F` and `P ∣ split1K F`. -/
theorem sq_dvd_iff_dvd_split_K {P : K[X]} (hIrr : Irreducible P) (F : K[X]) :
    P ^ 2 ∣ F ↔ P ∣ split0K F ∧ P ∣ split1K F := by
  have hPr : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hIrr
  constructor
  · intro hP2
    obtain ⟨Q, hQ⟩ := hP2
    have hsp : F = (P * split0K Q) ^ 2 + Polynomial.X * (P * split1K Q) ^ 2 := by
      conv_lhs => rw [hQ, frobenius_split_exists_K Q]
      ring
    have huniq := frobNormMapK_injective (K := K) (a₁ := (split0K F, split1K F))
      (a₂ := (P * split0K Q, P * split1K Q)) (by
        unfold frobNormMapK; dsimp only; rw [← frobenius_split_exists_K F, hsp])
    have h0 : split0K F = P * split0K Q := congrArg Prod.fst huniq
    have h1 : split1K F = P * split1K Q := congrArg Prod.snd huniq
    exact ⟨⟨split0K Q, h0⟩, ⟨split1K Q, h1⟩⟩
  · rintro ⟨h0, h1⟩
    rw [frobenius_split_exists_K F]
    exact dvd_add (pow_dvd_pow_of_dvd h0 2) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h1 2) Polynomial.X)

/-- Explicit bijection `degreeLT K (2 * P.natDegree) ≃ AdjoinRoot P × AdjoinRoot P`
realizing `K[T]/(P^2) ≃ K_P × K_P` via `a₀ ↦ (mk P (split0K a₀), mk P (split1K a₀))`. -/
noncomputable def polyModP2EquivKProd (P : K[X]) (hPm : P.Monic) [Fact (Irreducible P)] :
    Polynomial.degreeLT K (2 * P.natDegree) ≃ AdjoinRoot P × AdjoinRoot P := by
  let _ : Fintype (Polynomial.degreeLT K (2 * P.natDegree)) := fintypeDegreeLTK K (2 * P.natDegree)
  let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
  have hIrr : Irreducible P := Fact.out
  let f : Polynomial.degreeLT K (2 * P.natDegree) → AdjoinRoot P × AdjoinRoot P :=
    fun a => (AdjoinRoot.mk P (split0K a.1), AdjoinRoot.mk P (split1K a.1))
  have hinj : Function.Injective f := fun a b hab => by
    have h0 : AdjoinRoot.mk P (split0K (a.1 - b.1)) = 0 := by
      have hsub : split0K (a.1 - b.1) = split0K a.1 - split0K b.1 := by
        have h1 := congrArg Prod.fst (splitPairK_add a.1 b.1)
        have hadd : a.1 - b.1 = a.1 + b.1 := CharTwo.sub_eq_add a.1 b.1
        have hadd' : split0K a.1 - split0K b.1 = split0K a.1 + split0K b.1 := CharTwo.sub_eq_add _ _
        rw [hadd, hadd']; exact h1
      rw [hsub, map_sub, sub_eq_zero]; exact congrArg Prod.fst hab
    have h1 : AdjoinRoot.mk P (split1K (a.1 - b.1)) = 0 := by
      have hsub : split1K (a.1 - b.1) = split1K a.1 - split1K b.1 := by
        have h1' := congrArg Prod.snd (splitPairK_add a.1 b.1)
        have hadd : a.1 - b.1 = a.1 + b.1 := CharTwo.sub_eq_add a.1 b.1
        have hadd' : split1K a.1 - split1K b.1 = split1K a.1 + split1K b.1 := CharTwo.sub_eq_add _ _
        rw [hadd, hadd']; exact h1'
      rw [hsub, map_sub, sub_eq_zero]; exact congrArg Prod.snd hab
    have hP2 : P ^ 2 ∣ a.1 - b.1 :=
      (sq_dvd_iff_dvd_split_K hIrr (a.1 - b.1)).mpr ⟨AdjoinRoot.mk_eq_zero.mp h0, AdjoinRoot.mk_eq_zero.mp h1⟩
    have hmem : a.1 - b.1 ∈ Polynomial.degreeLT K (2 * P.natDegree) := sub_mem a.2 b.2
    have hzero : a.1 - b.1 = 0 := by
      by_contra hne
      have hlt := natDegree_lt_of_mem_degreeLTK hmem hne
      have hle := Polynomial.natDegree_le_of_dvd hP2 hne
      rw [hPm.natDegree_pow 2] at hle
      omega
    exact Subtype.ext (sub_eq_zero.mp hzero)
  have hcard : Fintype.card (Polynomial.degreeLT K (2 * P.natDegree)) =
      Fintype.card (AdjoinRoot P × AdjoinRoot P) := by
    rw [card_degreeLTK, Fintype.card_prod, card_adjoinRootK P, ← pow_add, two_mul]
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩)

/-- Local Stickelberger–Berlekamp–Dalén phase on `K_P × K_P ≃ K[T]/(P^2)` in `(η, w₁)` coordinates:
`Φ_P(η, w₁) = 0` if `η = 0`, else `(-1)^{Tr_{K_P/𝔽₂}((w₁ + σ d_P)³ / (d_P² η))}`. -/
noncomputable def localPhaseModP2 (P : K[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] (dP : AdjoinRoot P)
    (η w₁ : AdjoinRoot P) : ℤ :=
  if η = 0 then 0
  else signZ2 (trEF2 P ((w₁ + sigmaRootK P * dP) ^ 3 / (dP ^ 2 * η)))

/-- Exact identification of `chiMultiPKaux P M {0} x` with `localPhaseModP2`. -/
theorem chiMultiPKaux_eq_localPhaseModP2 {P M : K[X]} [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] (x : K[X] × K[X]) :
    chiMultiPKaux P M {0} x =
      localPhaseModP2 P (dLocalK P M) (poleCoordK P x) (AdjoinRoot.mk P x.2) := by
  unfold chiMultiPKaux localPhaseModP2 poleSetK
  have hsp0 : split0K (0 : K[X]) = 0 := by ext n; rw [coeff_split0K]; simp
  have hsp1 : split1K (0 : K[X]) = 0 := by ext n; rw [coeff_split1K]; simp
  have h0 : etaLocalK P (0 : K[X]) = 0 := by
    unfold etaLocalK; simp [hsp0, hsp1]
  have hmem : (poleCoordK P x ∈ ({0} : Finset K[X]).image (fun u => etaLocalK P u)) ↔
      poleCoordK P x = 0 := by
    simp only [Finset.image_singleton, Finset.mem_singleton, h0]
  simp only [hmem]
  split_ifs with hη
  · rfl
  · congr 1
    rw [Finset.sum_singleton]
    unfold localPhiSimpleK poleCoordK
    simp only [hsp0, hsp1, add_zero]

/-- Universal witness of strict non-periodicity in `w₁` at fixed `η ≠ 0`:
for any monic irreducible `P` and `dP ≠ 0`, there exist `η ≠ 0` and `w₁, w₁' ∈ AdjoinRoot P`
such that `localPhaseModP2 P dP η w₁ = 1` and `localPhaseModP2 P dP η w₁' = -1`. -/
theorem exists_localPhaseModP2_flip {P : K[X]} (hPm : P.Monic) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] {dP : AdjoinRoot P} (hdP : dP ≠ 0) :
    ∃ η w₁ w₁' : AdjoinRoot P, η ≠ 0 ∧
      localPhaseModP2 P dP η w₁ = 1 ∧ localPhaseModP2 P dP η w₁' = -1 := by
  obtain ⟨z, hz⟩ := trEF2_ne_zero P hPm
  have hz0 : z ≠ 0 := fun h0 => hz (by rw [h0, map_zero])
  have hz1 : trEF2 P z = 1 := by
    generalize ht : trEF2 P z = t at hz ⊢
    fin_cases t
    · exact absurd rfl hz
    · rfl
  set η : AdjoinRoot P := (dP ^ 2 * z)⁻¹
  have hη : η ≠ 0 := inv_ne_zero (mul_ne_zero (pow_ne_zero 2 hdP) hz0)
  set w₁ : AdjoinRoot P := sigmaRootK P * dP
  set w₁' : AdjoinRoot P := sigmaRootK P * dP + 1
  refine ⟨η, w₁, w₁', hη, ?_, ?_⟩
  · unfold localPhaseModP2
    rw [ite_eq_right hη]
    have hadd0 : w₁ + sigmaRootK P * dP = 0 := CharTwo.add_self_eq_zero _
    rw [hadd0, zero_pow (by decide), zero_div, map_zero, signZ2_zero]
  · unfold localPhaseModP2
    rw [ite_eq_right hη]
    have hadd1 : w₁' + sigmaRootK P * dP = 1 := by
      dsimp only [w₁']
      rw [add_assoc, add_comm 1, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    have hdiv : (1 : AdjoinRoot P) ^ 3 / (dP ^ 2 * η) = z := by
      rw [one_pow]; dsimp only [η]
      field_simp [hdP, hz0]
    rw [hadd1, hdiv, hz1]
    decide

/-- **Theorem 5B-3, Part 1 (Strict Non-Periodicity Modulo `P` of the Local Phase)**:
for any monic irreducible `P ∈ K[X]`, simple conductor `P ∥ M`, and `b₁, E₁ ∈ K[X]` with `¬ (P ∣ b₁)`,
there exist `a₀, r ∈ K[X]` such that `b₁ * (a₀ + P * r) + E₁ ≡ b₁ * a₀ + E₁ (mod P)` yet
`chiMultiPK M {0} P (splitPairK (b₁ * a₀ + E₁)) ≠ chiMultiPK M {0} P (splitPairK (b₁ * (a₀ + P * r) + E₁))`!
Thus the local phase at `P` is genuinely periodic modulo `P^2`, NOT modulo `P`. -/
theorem thm_localPhase_not_periodic_mod_P {P M b₁ E₁ : K[X]} (hPm : P.Monic) (hIrr : Irreducible P)
    (hP1 : P ∣ M) (hP2 : ¬ P ^ 2 ∣ M) (hb1 : ¬ (P ∣ b₁)) :
    ∃ a₀ r : K[X],
      P ∣ (b₁ * (a₀ + P * r) + E₁) - (b₁ * a₀ + E₁) ∧
      chiMultiPK M {0} P (splitPairK (b₁ * a₀ + E₁)) ≠
        chiMultiPK M {0} P (splitPairK (b₁ * (a₀ + P * r) + E₁)) := by
  let _ : Fact (Irreducible P) := ⟨hIrr⟩
  let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
  let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
  have hdP : dLocalK P M ≠ 0 := dLocalK_ne_zero hP1 hP2
  obtain ⟨η, w₁, w₁', hη, hval1, hval2⟩ := exists_localPhaseModP2_flip hPm hdP
  -- First lift `(η, w₁)` and `(η, w₁')` to polynomials `U, U' ∈ K[X]` with `P ∣ U' - U`!
  set α : AdjoinRoot P := η + (sigmaRootK P) ^ 2 * w₁
  set α' : AdjoinRoot P := η + (sigmaRootK P) ^ 2 * w₁'
  obtain ⟨A, hA⟩ := AdjoinRoot.mk_surjective α
  obtain ⟨B, hB⟩ := AdjoinRoot.mk_surjective w₁
  obtain ⟨A', hA'⟩ := AdjoinRoot.mk_surjective α'
  obtain ⟨B', hB'⟩ := AdjoinRoot.mk_surjective w₁'
  set U : K[X] := A ^ 2 + Polynomial.X * B ^ 2
  set U' : K[X] := A' ^ 2 + Polynomial.X * B' ^ 2
  have hspU : splitPairK U = (A, B) := splitPairK_frobNormMapK (A, B)
  have hspU' : splitPairK U' = (A', B') := splitPairK_frobNormMapK (A', B')
  have hηU : poleCoordK P (splitPairK U) = η := by
    rw [hspU]; unfold poleCoordK; dsimp only [α] at hA
    rw [hA, hB, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have hηU' : poleCoordK P (splitPairK U') = η := by
    rw [hspU']; unfold poleCoordK; dsimp only [α'] at hA'
    rw [hA', hB', add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have hPU_diff : P ∣ U' - U := by
    rw [← AdjoinRoot.mk_eq_zero, map_sub, sub_eq_zero]
    have h1 : AdjoinRoot.mk P U = η ^ 2 := by
      rw [← etaLocalK_sq P U]; unfold etaLocalK
      have h0 : split0K U = A := congrArg Prod.fst hspU
      have h1' : split1K U = B := congrArg Prod.snd hspU
      rw [h0, h1']; exact congrArg (· ^ 2) (by rw [← hηU, hspU]; rfl)
    have h2 : AdjoinRoot.mk P U' = η ^ 2 := by
      rw [← etaLocalK_sq P U']; unfold etaLocalK
      have h0 : split0K U' = A' := congrArg Prod.fst hspU'
      have h1' : split1K U' = B' := congrArg Prod.snd hspU'
      rw [h0, h1']; exact congrArg (· ^ 2) (by rw [← hηU', hspU']; rfl)
    rw [h1, h2]
  -- Invert `b₁` modulo `P^2` (since `¬ P ∣ b₁` implies `IsCoprime b₁ (P ^ 2)`!)
  have hcop : IsCoprime b₁ (P ^ 2) := (hIrr.coprime_iff_not_dvd.mpr hb1).symm.pow_right
  obtain ⟨u, v, huv⟩ := hcop
  set a₀ : K[X] := u * (U - E₁)
  set a₀' : K[X] := u * (U' - E₁)
  have hPa : P ∣ a₀' - a₀ := by
    have : a₀' - a₀ = u * (U' - U) := by dsimp only [a₀, a₀']; ring
    rw [this]; exact dvd_mul_of_dvd_right hPU_diff u
  obtain ⟨r, hr⟩ := hPa
  have ha₀'_eq : a₀' = a₀ + P * r := by linear_combination hr
  have hcong1 : P ^ 2 ∣ (b₁ * a₀ + E₁) - U := by
    have h1 : (b₁ * a₀ + E₁) - U = (u * b₁ - 1) * (U - E₁) := by dsimp only [a₀]; ring
    rw [h1]
    exact dvd_mul_of_dvd_left ⟨-v, by linear_combination huv⟩ _
  have hcong2 : P ^ 2 ∣ (b₁ * (a₀ + P * r) + E₁) - U' := by
    rw [← ha₀'_eq]
    have h1 : (b₁ * a₀' + E₁) - U' = (u * b₁ - 1) * (U' - E₁) := by dsimp only [a₀']; ring
    rw [h1]
    exact dvd_mul_of_dvd_left ⟨-v, by linear_combination huv⟩ _
  have hchi_eq : ∀ F G : K[X], P ^ 2 ∣ F - G →
      chiMultiPK M {0} P (splitPairK F) = chiMultiPK M {0} P (splitPairK G) := fun F G hFG => by
    obtain ⟨h0, h1⟩ := (sq_dvd_iff_dvd_split_K hIrr (F - G)).mp hFG
    rw [chiMultiPK_modByMonic M {0} hPm (splitPairK F), chiMultiPK_modByMonic M {0} hPm (splitPairK G)]
    congr 1
    apply Prod.ext <;> dsimp only [splitPairK]
    · have hsub : split0K F - split0K G = split0K (F - G) := by
        rw [CharTwo.sub_eq_add F G, CharTwo.sub_eq_add]
        exact (congrArg Prod.fst (splitPairK_add F G)).symm
      rw [← sub_eq_zero, ← Polynomial.sub_modByMonic, hsub]
      exact (Polynomial.modByMonic_eq_zero_iff_dvd hPm).mpr h0
    · have hsub : split1K F - split1K G = split1K (F - G) := by
        rw [CharTwo.sub_eq_add F G, CharTwo.sub_eq_add]
        exact (congrArg Prod.snd (splitPairK_add F G)).symm
      rw [← sub_eq_zero, ← Polynomial.sub_modByMonic, hsub]
      exact (Polynomial.modByMonic_eq_zero_iff_dvd hPm).mpr h1
  refine ⟨a₀, r, ?_, ?_⟩
  · have : (b₁ * (a₀ + P * r) + E₁) - (b₁ * a₀ + E₁) = P * (b₁ * r) := by ring
    rw [this]; exact dvd_mul_right P _
  · rw [hchi_eq _ _ hcong1, hchi_eq _ _ hcong2]
    unfold chiMultiPK
    simp only [dite_eq_left hIrr]
    have haux1 : chiMultiPKaux P M {0} (splitPairK U) = 1 := by
      rw [chiMultiPKaux_eq_localPhaseModP2, hηU, hspU, hB]; exact hval1
    have haux2 : chiMultiPKaux P M {0} (splitPairK U') = -1 := by
      rw [chiMultiPKaux_eq_localPhaseModP2, hηU', hspU', hB']; exact hval2
    rw [haux1, haux2]
    decide

/-- Additive character sum orthogonality on `AdjoinRoot P`:
`∑ ξ : AdjoinRoot P, signZ2 (trEF2 P (ξ * z)) = if z = 0 then q^(deg P) else 0`. -/
theorem sum_signZ2_trEF2_eq {P : K[X]} (hPm : P.Monic) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] (z : AdjoinRoot P) :
    (∑ ξ : AdjoinRoot P, signZ2 (trEF2 P (ξ * z))) =
      if z = 0 then (qK K : ℤ) ^ P.natDegree else 0 := by
  by_cases hz : z = 0
  · subst hz
    simp only [mul_zero, map_zero, signZ2_zero, Finset.sum_const, Finset.card_univ,
      card_adjoinRootK P, nsmul_eq_mul, mul_one, ↓reduceIte, Nat.cast_pow]
  · rw [ite_eq_right hz]
    obtain ⟨w, hw⟩ := trEF2_ne_zero P hPm
    have hw1 : trEF2 P w = 1 := by
      generalize ht : trEF2 P w = t at hw ⊢
      fin_cases t
      · exact absurd rfl hw
      · rfl
    set δ : AdjoinRoot P := w * z⁻¹
    have htrδ : trEF2 P (δ * z) = 1 := by
      dsimp only [δ]; rw [mul_assoc, inv_mul_cancel₀ hz, mul_one, hw1]
    set S : ℤ := ∑ ξ : AdjoinRoot P, signZ2 (trEF2 P (ξ * z))
    have hshift : S = -S := by
      calc S = ∑ ξ : AdjoinRoot P, signZ2 (trEF2 P ((ξ + δ) * z)) :=
            (Equiv.sum_comp (Equiv.addRight δ) (fun ξ => signZ2 (trEF2 P (ξ * z)))).symm
        _ = ∑ ξ : AdjoinRoot P, (-signZ2 (trEF2 P (ξ * z))) :=
            Finset.sum_congr rfl (fun ξ _ => by
              rw [add_mul, map_add, htrδ, signZ2_add]; unfold signZ2; simp)
        _ = -S := Finset.sum_neg_distrib _
    omega

/-- 2D discrete Fourier transform of `localPhaseModP2` on `K_P × K_P ≃ K[T]/(P^2)`. -/
noncomputable def dft2D_localPhase (P : K[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] (dP : AdjoinRoot P)
    (ξ₀ ξ₁ : AdjoinRoot P) : ℤ :=
  ∑ η : AdjoinRoot P, ∑ w₁ : AdjoinRoot P,
    localPhaseModP2 P dP η w₁ * signZ2 (trEF2 P (ξ₀ * η + ξ₁ * w₁))

/-- **Exact `ξ₀ = 0` Slice of the 2D DFT on `K[T]/(P^2)`**:
for `dP ≠ 0`, `dft2D_localPhase P dP 0 ξ₁ = if ξ₁ = 0 then 0 else q^d * signZ2 (trEF2 P (ξ₁ * σ * dP))`.
In particular, `max |dft2D_localPhase| ≥ q^d` (NOT `q^{d/2}`)! -/
theorem dft2D_localPhase_zero_freq {P : K[X]} (hPm : P.Monic) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] {dP : AdjoinRoot P} (hdP : dP ≠ 0)
    (ξ₁ : AdjoinRoot P) :
    dft2D_localPhase P dP 0 ξ₁ =
      if ξ₁ = 0 then 0 else (qK K : ℤ) ^ P.natDegree * signZ2 (trEF2 P (ξ₁ * (sigmaRootK P * dP))) := by
  unfold dft2D_localPhase
  simp only [zero_mul, zero_add]
  rw [Finset.sum_comm]
  have hinner : ∀ w₁ : AdjoinRoot P,
      (∑ η : AdjoinRoot P, localPhaseModP2 P dP η w₁ * signZ2 (trEF2 P (ξ₁ * w₁))) =
        (if w₁ = sigmaRootK P * dP then (qK K : ℤ) ^ P.natDegree - 1 else -1) *
          signZ2 (trEF2 P (ξ₁ * w₁)) := fun w₁ => by
    rw [← Finset.sum_mul]; congr 1
    by_cases hw : w₁ = sigmaRootK P * dP
    · rw [ite_eq_left hw]
      have hterm : ∀ η : AdjoinRoot P, localPhaseModP2 P dP η w₁ = if η = 0 then 0 else 1 := fun η => by
        unfold localPhaseModP2
        split_ifs with hη
        · rfl
        · rw [hw, CharTwo.add_self_eq_zero, zero_pow (by decide), zero_div, map_zero, signZ2_zero]
      simp_rw [hterm]
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : (Finset.univ.filter (fun η : AdjoinRoot P => η ≠ 0)).card = qK K ^ P.natDegree - 1 := by
        rw [show Finset.univ.filter (fun η : AdjoinRoot P => η ≠ 0) = Finset.univ.erase (0 : AdjoinRoot P) by
          ext x; simp, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_adjoinRootK P]
      rw [hcard, Nat.cast_sub (Nat.one_le_pow _ _ (qK_pos (K := K))), Nat.cast_pow, Nat.cast_one]
    · rw [ite_eq_right hw]
      set c : AdjoinRoot P := (w₁ + sigmaRootK P * dP) ^ 3 / dP ^ 2
      have hc0 : c ≠ 0 := div_ne_zero (pow_ne_zero 3 (fun h0 => hw ((add_eq_zero_iff_eq_K.mp h0)))) (pow_ne_zero 2 hdP)
      -- As `η` ranges over `AdjoinRoot P \ {0}`, `c / η` ranges bijectively over `AdjoinRoot P \ {0}`!
      have hbij : (∑ η : AdjoinRoot P, localPhaseModP2 P dP η w₁) =
          (∑ u : AdjoinRoot P, signZ2 (trEF2 P u)) - 1 := by
        have hstep1 : (∑ η : AdjoinRoot P, localPhaseModP2 P dP η w₁) =
            ∑ η ∈ Finset.univ.erase (0 : AdjoinRoot P), signZ2 (trEF2 P (c * η⁻¹)) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : AdjoinRoot P))]
          have hz : localPhaseModP2 P dP 0 w₁ = 0 := by simp [localPhaseModP2]
          rw [hz, zero_add]
          refine Finset.sum_congr rfl (fun η hη => ?_)
          have hη0 : η ≠ 0 := (Finset.mem_erase.mp hη).1
          unfold localPhaseModP2; rw [ite_eq_right hη0]; congr 2; dsimp only [c]; ring
        have hstep2 : (∑ η ∈ Finset.univ.erase (0 : AdjoinRoot P), signZ2 (trEF2 P (c * η⁻¹))) =
            ∑ u ∈ Finset.univ.erase (0 : AdjoinRoot P), signZ2 (trEF2 P u) := by
          refine Finset.sum_nbij (fun η => c * η⁻¹) (fun η hη => ?_) (fun a ha b hb hab => ?_) (fun u hu => ?_) (fun _ _ => rfl)
          · exact Finset.mem_erase.mpr ⟨mul_ne_zero hc0 (inv_ne_zero (Finset.mem_erase.mp hη).1), Finset.mem_univ _⟩
          · exact inv_injective (mul_left_cancel₀ hc0 hab)
          · have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
            exact ⟨c * u⁻¹, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨mul_ne_zero hc0 (inv_ne_zero hu0), Finset.mem_univ _⟩), by
              field_simp [hc0, hu0]⟩
        rw [hstep1, hstep2]
        have h0 := Finset.add_sum_erase Finset.univ (fun u : AdjoinRoot P => signZ2 (trEF2 P u)) (Finset.mem_univ (0 : AdjoinRoot P))
        simp only [map_zero, signZ2_zero] at h0
        linarith
      rw [hbij]
      have horth := sum_signZ2_trEF2_eq hPm (1 : AdjoinRoot P)
      simp only [mul_one, one_ne_zero, ↓reduceIte] at horth
      linarith
  simp_rw [hinner]
  set s₀ : AdjoinRoot P := sigmaRootK P * dP
  have hsum_all : (∑ w₁ : AdjoinRoot P, signZ2 (trEF2 P (ξ₁ * w₁))) =
      if ξ₁ = 0 then (qK K : ℤ) ^ P.natDegree else 0 := by
    have := sum_signZ2_trEF2_eq hPm ξ₁
    simpa [mul_comm] using this
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s₀)]
  have hrest : (∑ w₁ ∈ Finset.univ.erase s₀,
      (if w₁ = s₀ then (qK K : ℤ) ^ P.natDegree - 1 else -1) * signZ2 (trEF2 P (ξ₁ * w₁))) =
      -(∑ w₁ ∈ Finset.univ.erase s₀, signZ2 (trEF2 P (ξ₁ * w₁))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun w₁ hw₁ => ?_)
    rw [ite_eq_right (Finset.mem_erase.mp hw₁).1]; ring
  have herase : (∑ w₁ ∈ Finset.univ.erase s₀, signZ2 (trEF2 P (ξ₁ * w₁))) =
      (∑ w₁ : AdjoinRoot P, signZ2 (trEF2 P (ξ₁ * w₁))) - signZ2 (trEF2 P (ξ₁ * s₀)) := by
    have := Finset.add_sum_erase Finset.univ (fun w₁ => signZ2 (trEF2 P (ξ₁ * w₁))) (Finset.mem_univ s₀)
    linarith
  rw [ite_eq_left rfl, hrest, herase, hsum_all]
  split_ifs with hξ
  · subst hξ; simp [signZ2_zero]
  · ring

/-- **Theorem 5B-3, Part 2 (Exact 2D Parseval Identity & Exact RMS on `K[T]/(P^2)`)**:
for every monic irreducible `P ∈ K[X]` of degree `d = P.natDegree` and any `dP : AdjoinRoot P`:
1. Exact Parseval `L^2` norm:
   `∑_{ξ₀, ξ₁ ∈ K_P} |dft2D_localPhase P dP ξ₀ ξ₁|^2 = q^{3d} * (q^d - 1)`.
2. Exact RMS over `K_P × K_P` (`|K[T]/(P^2)| = q^{2d}`):
   `RMS = √(1 - q^{-d}) * q^d` (scale `q^d`, NOT `q^{d/2}`). -/
theorem thm_localPhaseModP2_parseval_rms {P : K[X]} (hPm : P.Monic) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] (dP : AdjoinRoot P) :
    (∑ ξ₀ : AdjoinRoot P, ∑ ξ₁ : AdjoinRoot P, ((dft2D_localPhase P dP ξ₀ ξ₁ : ℝ) ^ 2)) =
      (qK K : ℝ) ^ (3 * P.natDegree) * ((qK K : ℝ) ^ P.natDegree - 1) ∧
    Real.sqrt ((∑ ξ₀ : AdjoinRoot P, ∑ ξ₁ : AdjoinRoot P, ((dft2D_localPhase P dP ξ₀ ξ₁ : ℝ) ^ 2)) /
      (qK K : ℝ) ^ (2 * P.natDegree)) =
      Real.sqrt (1 - (qK K : ℝ) ^ (-(P.natDegree : ℤ))) * (qK K : ℝ) ^ P.natDegree := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hparseval_Z :
      (∑ ξ₀ : AdjoinRoot P, ∑ ξ₁ : AdjoinRoot P, (dft2D_localPhase P dP ξ₀ ξ₁) ^ 2) =
        ((qK K : ℤ) ^ P.natDegree) ^ 3 * ((qK K : ℤ) ^ P.natDegree - 1) := by
    let Φ : AdjoinRoot P × AdjoinRoot P → ℤ := fun p => localPhaseModP2 P dP p.1 p.2
    have hsq_exp : ∀ ξ₀ ξ₁ : AdjoinRoot P, (dft2D_localPhase P dP ξ₀ ξ₁) ^ 2 =
        ∑ p : AdjoinRoot P × AdjoinRoot P, ∑ r : AdjoinRoot P × AdjoinRoot P,
          Φ p * Φ r * signZ2 (trEF2 P (ξ₀ * (p.1 + r.1))) * signZ2 (trEF2 P (ξ₁ * (p.2 + r.2))) := fun ξ₀ ξ₁ => by
      have hdft : dft2D_localPhase P dP ξ₀ ξ₁ =
          ∑ p : AdjoinRoot P × AdjoinRoot P, Φ p * signZ2 (trEF2 P (ξ₀ * p.1 + ξ₁ * p.2)) := by
        unfold dft2D_localPhase; rw [Fintype.sum_prod_type]
      rw [hdft, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      have hch : signZ2 (trEF2 P (ξ₀ * p.1 + ξ₁ * p.2)) * signZ2 (trEF2 P (ξ₀ * r.1 + ξ₁ * r.2)) =
          signZ2 (trEF2 P (ξ₀ * (p.1 + r.1))) * signZ2 (trEF2 P (ξ₁ * (p.2 + r.2))) := by
        rw [← signZ2_add, ← signZ2_add, ← map_add, ← map_add]
        congr 2; ring
      calc (Φ p * signZ2 (trEF2 P (ξ₀ * p.1 + ξ₁ * p.2))) * (Φ r * signZ2 (trEF2 P (ξ₀ * r.1 + ξ₁ * r.2)))
          = Φ p * Φ r * (signZ2 (trEF2 P (ξ₀ * p.1 + ξ₁ * p.2)) * signZ2 (trEF2 P (ξ₀ * r.1 + ξ₁ * r.2))) := by ring
        _ = _ := by rw [hch]; ring
    simp_rw [hsq_exp]
    rw [Finset.sum_comm]
    have hswap1 : ∀ p : AdjoinRoot P × AdjoinRoot P,
        (∑ ξ₀ : AdjoinRoot P, ∑ ξ₁ : AdjoinRoot P, ∑ r : AdjoinRoot P × AdjoinRoot P,
          Φ p * Φ r * signZ2 (trEF2 P (ξ₀ * (p.1 + r.1))) * signZ2 (trEF2 P (ξ₁ * (p.2 + r.2)))) =
        ∑ r : AdjoinRoot P × AdjoinRoot P, Φ p * Φ r *
          (∑ ξ₀ : AdjoinRoot P, signZ2 (trEF2 P (ξ₀ * (p.1 + r.1)))) *
          (∑ ξ₁ : AdjoinRoot P, signZ2 (trEF2 P (ξ₁ * (p.2 + r.2)))) := fun p => by
      have h1 : ∀ ξ₀ : AdjoinRoot P,
          (∑ ξ₁ : AdjoinRoot P, ∑ r : AdjoinRoot P × AdjoinRoot P,
            Φ p * Φ r * signZ2 (trEF2 P (ξ₀ * (p.1 + r.1))) * signZ2 (trEF2 P (ξ₁ * (p.2 + r.2)))) =
          ∑ r : AdjoinRoot P × AdjoinRoot P,
            Φ p * Φ r * signZ2 (trEF2 P (ξ₀ * (p.1 + r.1))) *
              (∑ ξ₁ : AdjoinRoot P, signZ2 (trEF2 P (ξ₁ * (p.2 + r.2)))) := fun ξ₀ => by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun r _ => by rw [← Finset.mul_sum])
      simp_rw [h1]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hpull : (∑ ξ₀ : AdjoinRoot P, ∑ p : AdjoinRoot P × AdjoinRoot P, ∑ ξ₁ : AdjoinRoot P, ∑ r : AdjoinRoot P × AdjoinRoot P,
          Φ p * Φ r * signZ2 (trEF2 P (ξ₀ * (p.1 + r.1))) * signZ2 (trEF2 P (ξ₁ * (p.2 + r.2)))) =
        ∑ p : AdjoinRoot P × AdjoinRoot P, ∑ ξ₀ : AdjoinRoot P, ∑ ξ₁ : AdjoinRoot P, ∑ r : AdjoinRoot P × AdjoinRoot P,
          Φ p * Φ r * signZ2 (trEF2 P (ξ₀ * (p.1 + r.1))) * signZ2 (trEF2 P (ξ₁ * (p.2 + r.2))) := by
      rw [Finset.sum_comm]
    have hinner_comm : (∑ ξ₁ : AdjoinRoot P, ∑ ξ₀ : AdjoinRoot P, ∑ p : AdjoinRoot P × AdjoinRoot P, ∑ r : AdjoinRoot P × AdjoinRoot P,
          Φ p * Φ r * signZ2 (trEF2 P (ξ₀ * (p.1 + r.1))) * signZ2 (trEF2 P (ξ₁ * (p.2 + r.2)))) =
        ∑ p : AdjoinRoot P × AdjoinRoot P, ∑ r : AdjoinRoot P × AdjoinRoot P,
          Φ p * Φ r * (∑ ξ₀ : AdjoinRoot P, signZ2 (trEF2 P (ξ₀ * (p.1 + r.1)))) *
            (∑ ξ₁ : AdjoinRoot P, signZ2 (trEF2 P (ξ₁ * (p.2 + r.2)))) := by
      rw [Finset.sum_comm]
      calc (∑ ξ₀ : AdjoinRoot P, ∑ ξ₁ : AdjoinRoot P, ∑ p : AdjoinRoot P × AdjoinRoot P, ∑ r : AdjoinRoot P × AdjoinRoot P,
              Φ p * Φ r * signZ2 (trEF2 P (ξ₀ * (p.1 + r.1))) * signZ2 (trEF2 P (ξ₁ * (p.2 + r.2))))
          = ∑ ξ₀ : AdjoinRoot P, ∑ p : AdjoinRoot P × AdjoinRoot P, ∑ ξ₁ : AdjoinRoot P, ∑ r : AdjoinRoot P × AdjoinRoot P,
              Φ p * Φ r * signZ2 (trEF2 P (ξ₀ * (p.1 + r.1))) * signZ2 (trEF2 P (ξ₁ * (p.2 + r.2))) :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = ∑ p : AdjoinRoot P × AdjoinRoot P, ∑ ξ₀ : AdjoinRoot P, ∑ ξ₁ : AdjoinRoot P, ∑ r : AdjoinRoot P × AdjoinRoot P,
              Φ p * Φ r * signZ2 (trEF2 P (ξ₀ * (p.1 + r.1))) * signZ2 (trEF2 P (ξ₁ * (p.2 + r.2))) := hpull
        _ = _ := Finset.sum_congr rfl (fun p _ => hswap1 p)
    rw [hinner_comm]
    have hdiag : ∀ p : AdjoinRoot P × AdjoinRoot P,
        (∑ r : AdjoinRoot P × AdjoinRoot P,
          Φ p * Φ r * (∑ ξ₀ : AdjoinRoot P, signZ2 (trEF2 P (ξ₀ * (p.1 + r.1)))) *
            (∑ ξ₁ : AdjoinRoot P, signZ2 (trEF2 P (ξ₁ * (p.2 + r.2))))) =
        Φ p ^ 2 * ((qK K : ℤ) ^ P.natDegree) ^ 2 := fun p => by
      rw [Finset.sum_eq_single p]
      · rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero,
          sum_signZ2_trEF2_eq hPm 0, ite_eq_left rfl]; ring
      · intro r _ hrp
        rw [sum_signZ2_trEF2_eq hPm, sum_signZ2_trEF2_eq hPm]
        have hne : p.1 + r.1 ≠ 0 ∨ p.2 + r.2 ≠ 0 := by
          by_contra h; push Not at h
          exact hrp (Prod.ext (add_eq_zero_iff_eq_K.mp h.1).symm (add_eq_zero_iff_eq_K.mp h.2).symm)
        rcases hne with h1 | h2
        · rw [ite_eq_right h1]; ring
        · rw [ite_eq_right h2]; ring
      · intro hnot; exact absurd (Finset.mem_univ p) hnot
    simp_rw [hdiag, ← Finset.sum_mul]
    have hL2 : (∑ p : AdjoinRoot P × AdjoinRoot P, Φ p ^ 2) =
        (qK K : ℤ) ^ P.natDegree * ((qK K : ℤ) ^ P.natDegree - 1) := by
      rw [Fintype.sum_prod_type]
      have hterm : ∀ η w₁ : AdjoinRoot P, Φ (η, w₁) ^ 2 = if η = 0 then 0 else 1 := fun η w₁ => by
        dsimp only [Φ]; unfold localPhaseModP2
        split_ifs
        · norm_num
        · rw [← sq_abs, abs_signZ2_K, one_pow]
      simp_rw [hterm]
      have hinner_w : ∀ η : AdjoinRoot P, (∑ _w₁ : AdjoinRoot P, (if η = 0 then (0 : ℤ) else 1)) =
          if η = 0 then 0 else (qK K : ℤ) ^ P.natDegree := fun η => by
        split_ifs
        · simp
        · simp [Finset.sum_const, Finset.card_univ, card_adjoinRootK P]
      simp_rw [hinner_w, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter (fun η : AdjoinRoot P => η ≠ 0)).card = qK K ^ P.natDegree - 1 := by
        rw [show Finset.univ.filter (fun η : AdjoinRoot P => η ≠ 0) = Finset.univ.erase (0 : AdjoinRoot P) by
          ext x; simp, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_adjoinRootK P]
      rw [hcard, Nat.cast_sub (Nat.one_le_pow _ _ (qK_pos (K := K))), Nat.cast_pow, Nat.cast_one]; ring
    rw [hL2]; ring
  have hparseval_R :
      (∑ ξ₀ : AdjoinRoot P, ∑ ξ₁ : AdjoinRoot P, ((dft2D_localPhase P dP ξ₀ ξ₁ : ℝ) ^ 2)) =
        (qK K : ℝ) ^ (3 * P.natDegree) * ((qK K : ℝ) ^ P.natDegree - 1) := by
    have hcast : ((∑ ξ₀ : AdjoinRoot P, ∑ ξ₁ : AdjoinRoot P, (dft2D_localPhase P dP ξ₀ ξ₁) ^ 2 : ℤ) : ℝ) =
        (((qK K : ℤ) ^ P.natDegree) ^ 3 * ((qK K : ℤ) ^ P.natDegree - 1) : ℤ) := by
      exact_mod_cast hparseval_Z
    push_cast at hcast
    rw [← pow_mul, mul_comm P.natDegree 3] at hcast
    exact hcast
  refine ⟨hparseval_R, ?_⟩
  rw [hparseval_R]
  have hdiv : ((qK K : ℝ) ^ (3 * P.natDegree) * ((qK K : ℝ) ^ P.natDegree - 1)) /
      (qK K : ℝ) ^ (2 * P.natDegree) =
      (1 - (qK K : ℝ) ^ (-(P.natDegree : ℤ))) * ((qK K : ℝ) ^ P.natDegree) ^ 2 := by
    rw [zpow_neg, zpow_natCast]
    have h1 : (qK K : ℝ) ^ (3 * P.natDegree) = (qK K : ℝ) ^ (2 * P.natDegree) * (qK K : ℝ) ^ P.natDegree := by
      rw [← pow_add]; congr 1; omega
    rw [h1]
    field_simp [hqpos.ne']
  rw [hdiv, Real.sqrt_mul (by
    rw [zpow_neg, zpow_natCast, sub_nonneg]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [qK_cast_ge_two (K := K)]))),
    Real.sqrt_sq (by positivity)]

end ConductorSquaredBarrier

/-! ## Section 3: Patched Lemma 5.1 (`[1/3, 1/2]` Combinatorial Subset-Sum Lemma) -/

section SubsetSumLemma

/-- **Patched Lemma 5.1 (`[1/3, 1/2]` Combinatorial Subset-Sum Lemma)**:
every finite multiset of positive real numbers summing to `1` with `max ≤ 1/2` admits a nonempty
subset `I ⊆ s` such that `1/3 ≤ ∑_{i ∈ I} x i ≤ 1/2`.
Uses the clean 1-line referee fix: when `x a₁ < 1/3`, `x a₂ < 1/3`, and `x a₁ + x a₂ > 1/2`,
the complement `I = s \ {a₁, a₂}` ALWAYS has sum `1 - x a₁ - x a₂ ∈ (1/3, 1/2)`! -/
theorem subset_sum_third_half_partition {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (_hpos : ∀ i ∈ s, 0 < x i)
    (hsum : ∑ i ∈ s, x i = 1)
    (hle : ∀ i ∈ s, x i ≤ 1 / 2) :
    ∃ I ⊆ s, I.Nonempty ∧ 1 / 3 ≤ ∑ i ∈ I, x i ∧ ∑ i ∈ I, x i ≤ 1 / 2 := by
  have hsne : s.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hsum
    norm_num at hsum
  obtain ⟨a₁, ha₁s, ha₁max⟩ := Finset.exists_max_image s x hsne
  by_cases h1 : 1 / 3 ≤ x a₁
  · exact ⟨{a₁}, Finset.singleton_subset_iff.mpr ha₁s, Finset.singleton_nonempty a₁,
      by simpa using h1, by simpa using hle a₁ ha₁s⟩
  · push Not at h1
    have hs1ne : (s.erase a₁).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have heq : s = {a₁} := by
        ext i; constructor
        · intro hi
          by_contra hne
          have hmem : i ∈ s.erase a₁ := Finset.mem_erase.mpr ⟨Finset.mem_singleton.not.mp hne, hi⟩
          rw [hemp] at hmem; exact Finset.notMem_empty i hmem
        · intro hi; rw [Finset.mem_singleton.mp hi]; exact ha₁s
      rw [heq, Finset.sum_singleton] at hsum; linarith
    obtain ⟨a₂, ha₂e, ha₂max⟩ := Finset.exists_max_image (s.erase a₁) x hs1ne
    have ha₂s : a₂ ∈ s := Finset.mem_of_mem_erase ha₂e
    have ha₂ne : a₂ ≠ a₁ := Finset.ne_of_mem_erase ha₂e
    have hx₂lt : x a₂ < 1 / 3 := lt_of_le_of_lt (ha₁max a₂ ha₂s) h1
    by_cases h12gt : 1 / 2 < x a₁ + x a₂
    · -- Patched 1-line fix: `I = s \ {a₁, a₂}` ALWAYS satisfies `1 - x a₁ - x a₂ ∈ (1/3, 1/2)`!
      set I : Finset ι := (s.erase a₁).erase a₂
      have hIsub : I ⊆ s := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have hIsum : ∑ i ∈ I, x i = 1 - x a₁ - x a₂ := by
        have h1' := Finset.add_sum_erase s x ha₁s
        have h2' := Finset.add_sum_erase (s.erase a₁) x ha₂e
        dsimp only [I]; linarith
      have hIne : I.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hIsum
        linarith
      exact ⟨I, hIsub, hIne, by linarith, by linarith⟩
    · push Not at h12gt
      by_cases h12ge : 1 / 3 ≤ x a₁ + x a₂
      · refine ⟨{a₁, a₂}, ?_, Finset.insert_nonempty _ _, ?_, ?_⟩
        · intro i hi; rcases Finset.mem_insert.mp hi with rfl | h2
          · exact ha₁s
          · rw [Finset.mem_singleton.mp h2]; exact ha₂s
        · rw [Finset.sum_pair ha₂ne.symm]; exact h12ge
        · rw [Finset.sum_pair ha₂ne.symm]; exact h12gt
      · push Not at h12ge
        -- Now `x a₁ + x a₂ < 1/3`, so EVERY remaining element `b ∈ (s.erase a₁).erase a₂` has `x b < 1/6`!
        have hrem_lt : ∀ b ∈ (s.erase a₁).erase a₂, x b < 1 / 6 := fun b hb => by
          have hb1 : b ∈ s.erase a₁ := Finset.mem_of_mem_erase hb
          have hba₂ : x b ≤ x a₂ := ha₂max b hb1
          have ha₂a₁ : x a₂ ≤ x a₁ := ha₁max a₂ ha₂s
          linarith
        -- Greedy induction on `R = (s.erase a₁).erase a₂` starting from `{a₁, a₂}`
        have hgreedy : ∀ (R : Finset ι), Disjoint R {a₁, a₂} →
            (∀ b ∈ R, x b < 1 / 6) →
            1 / 3 ≤ x a₁ + x a₂ + ∑ b ∈ R, x b →
            ∃ J ⊆ R, 1 / 3 ≤ x a₁ + x a₂ + ∑ b ∈ J, x b ∧ x a₁ + x a₂ + ∑ b ∈ J, x b ≤ 1 / 2 := by
          intro R
          induction R using Finset.induction_on with
          | empty => intro _ _ hge; simp at hge; linarith
          | insert b t hbt ih =>
            intro hdisj hlt hge
            have hdisj_t : Disjoint t {a₁, a₂} :=
              Finset.disjoint_of_subset_left (Finset.subset_insert b t) hdisj
            have hlt_t : ∀ c ∈ t, x c < 1 / 6 := fun c hc => hlt c (Finset.mem_insert_of_mem hc)
            by_cases ht : 1 / 3 ≤ x a₁ + x a₂ + ∑ c ∈ t, x c
            · obtain ⟨J, hJt, hlo, hhi⟩ := ih hdisj_t hlt_t ht
              exact ⟨J, hJt.trans (Finset.subset_insert b t), hlo, hhi⟩
            · push Not at ht
              rw [Finset.sum_insert hbt] at hge
              have hxb := hlt b (Finset.mem_insert_self b t)
              exact ⟨insert b t, Subset.rfl, by rw [Finset.sum_insert hbt]; linarith,
                by rw [Finset.sum_insert hbt]; linarith⟩
        set R : Finset ι := (s.erase a₁).erase a₂
        have hRdisj : Disjoint R {a₁, a₂} := by
          rw [Finset.disjoint_right]
          intro i hi; rcases Finset.mem_insert.mp hi with rfl | h2
          · exact fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl
          · rw [Finset.mem_singleton.mp h2]; exact fun h => (Finset.mem_erase.mp h).1 rfl
        have hRsum : x a₁ + x a₂ + ∑ b ∈ R, x b = 1 := by
          have h1' := Finset.add_sum_erase s x ha₁s
          have h2' := Finset.add_sum_erase (s.erase a₁) x ha₂e
          dsimp only [R]; linarith
        obtain ⟨J, hJR, hJlo, hJhi⟩ := hgreedy R hRdisj hrem_lt (by linarith)
        have hJdisj : Disjoint J {a₁, a₂} := Finset.disjoint_of_subset_left hJR hRdisj
        refine ⟨J ∪ {a₁, a₂}, ?_, ?_, ?_, ?_⟩
        · refine Finset.union_subset (hJR.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))) ?_
          intro i hi; rcases Finset.mem_insert.mp hi with rfl | h2
          · exact ha₁s
          · rw [Finset.mem_singleton.mp h2]; exact ha₂s
        · exact ⟨a₁, Finset.mem_union_right J (Finset.mem_insert_self a₁ _)⟩
        · rw [Finset.sum_union hJdisj, Finset.sum_pair ha₂ne.symm]; linarith
        · rw [Finset.sum_union hJdisj, Finset.sum_pair ha₂ne.symm]; linarith

end SubsetSumLemma

end SuperPolyChar2.Part36a
