import SuperPolyChar2.Part33aSelberg1DApModQ
import SuperPolyChar2.Part32b2GenLamVdCEngine
import Char2Chowla.Part29bTDualSubBoxAndCRTFq

/-!
# Frontier 4B — Part 33b: Non-Degeneracy, Probabilistic `E_gcd` Rankin Bound, Degree Drops & Sub-Box CRT Freezing

Over any characteristic-2 finite field `K` (including `K = ZMod 2`), establishes:
1. **Non-Degeneracy** (`isCoprime_split_of_irred_not_dvd`, `crossDet_ne_zero_of_ne_irred_not_dvd`,
   `sameQ_diff_ne_zero_of_ne_shift`): `Q_i ∤ N` and `Q₁ ≠ Q₂` of degree `≥ 2` force
   `Q_i ∤ D_i, E_i` and `G_D = Q₂ D₁ + Q₁ D₂ ≠ 0`, `G_E = Q₂ E₁ + Q₁ E₂ ≠ 0`.
2. **Probabilistic `E_gcd` Rankin Bound** (`density_apModQ_gcd_with_fixed_G_le`,
   `density_apModQ_cross_gcd_le` and `MonicDegK` counterparts): for any nonzero `G`,
   `ℙ(deg gcd(Q * a + C, G) > D_gcd) ≤ (deg G) * q^(-j₁) + q^(-α D_gcd) * exp(4 j₁ q^(α j₁))`,
   handling BOTH cross-conductors in Step 1 (`G = G_D`) and Gram pairs in Step 2 (`G = U_i(a₀)`).
3. **Leading-Term Degree-Drop Bound** (`density_degDrop_apModQ_le`, `density_monicDegK_degDrop_apModQ_le`):
   `ℙ(Q * z + C = 0 ∨ deg(Q * z + C) < m + B - ρ) ≤ q^(-ρ)` for both `degreeLT K m` and `MonicDegK K m`.
4. **Top-Coefficient Sub-Box Partition & General-Λ CRT Freezing**:
   - `subBoxPartition_degreeLT`, `subBoxPartition_monicDegK`,
   - `genLam_single_crt_split_K` (Step 1, both odd and even degree),
   - `genLam_tdual_single_crt_split_K` (Step 2 `T`-dual, both `X ∤ U` and `X ∣ U`).
-/

namespace SuperPolyChar2.Part33b

open Polynomial Finset
open Char2Chowla.Part27a1
open Char2Chowla.Part27a2A
open Char2Chowla.Part27a2B
open Char2Chowla.Part27a3A
open Char2Chowla.Part27b1A
open Char2Chowla.Part27b1
open Char2Chowla.Part27b2A
open Char2Chowla.Part27b2C
open Char2Chowla.Part29b
open Char2Chowla.Part29c1
open SuperPolyChar2.Part32b
open SuperPolyChar2.Part33a
open scoped Classical

section GeneralChar2Field

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-! ## Section 1: Non-Degeneracy of Frobenius Coordinates & Cross-Determinants -/

/-- If `Q` is a monic irreducible of degree `≥ 2` and `¬ (Q ∣ N)`, then `Q` divides neither
`split0K (Q * N)` nor `split1K (Q * N)`. -/
theorem isCoprime_split_of_irred_not_dvd {Q N : K[X]}
    (hQm : Q.Monic) (hQirr : Irreducible Q) (hQ2 : 2 ≤ Q.natDegree) (hnd : ¬ (Q ∣ N)) :
    ¬ (Q ∣ split0K (Q * N)) ∧ ¬ (Q ∣ split1K (Q * N)) := by
  have hQpr : Prime Q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hQirr
  have hsp := frobenius_split_exists_K (Q * N)
  have hQndX : ¬ (Q ∣ Polynomial.X) := fun hd => by
    have hle := Polynomial.natDegree_le_of_dvd hd Polynomial.X_ne_zero
    rw [Polynomial.natDegree_X] at hle; omega
  constructor
  · intro h0
    have hQ2_0 : Q ^ 2 ∣ (split0K (Q * N)) ^ 2 := pow_dvd_pow_of_dvd h0 2
    have hQ_X1 : Q ∣ Polynomial.X * (split1K (Q * N)) ^ 2 := by
      have heq : Polynomial.X * (split1K (Q * N)) ^ 2 = Q * N - (split0K (Q * N)) ^ 2 := by
        calc Polynomial.X * (split1K (Q * N)) ^ 2
            = (split0K (Q * N) ^ 2 + Polynomial.X * (split1K (Q * N)) ^ 2) - (split0K (Q * N)) ^ 2 := by ring
          _ = Q * N - (split0K (Q * N)) ^ 2 := by rw [← hsp]
      rw [heq]; exact dvd_sub (dvd_mul_right Q N) (dvd_trans ⟨Q, sq Q⟩ hQ2_0)
    have h1 : Q ∣ split1K (Q * N) := hQpr.dvd_of_dvd_pow ((hQpr.dvd_or_dvd hQ_X1).resolve_left hQndX)
    have hQ2_QN : Q ^ 2 ∣ Q * N := by
      rw [hsp]; exact dvd_add hQ2_0 (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h1 2) Polynomial.X)
    obtain ⟨t, ht⟩ := hQ2_QN
    exact hnd ⟨t, mul_left_cancel₀ hQm.ne_zero (by rw [ht]; ring)⟩
  · intro h1
    have hQ2_1 : Q ^ 2 ∣ (split1K (Q * N)) ^ 2 := pow_dvd_pow_of_dvd h1 2
    have hQ_0sq : Q ∣ (split0K (Q * N)) ^ 2 := by
      have heq : (split0K (Q * N)) ^ 2 = Q * N - Polynomial.X * (split1K (Q * N)) ^ 2 := by
        calc (split0K (Q * N)) ^ 2
            = (split0K (Q * N) ^ 2 + Polynomial.X * (split1K (Q * N)) ^ 2) - Polynomial.X * (split1K (Q * N)) ^ 2 := by ring
          _ = Q * N - Polynomial.X * (split1K (Q * N)) ^ 2 := by rw [← hsp]
      rw [heq]; exact dvd_sub (dvd_mul_right Q N) (dvd_mul_of_dvd_right (dvd_trans ⟨Q, sq Q⟩ hQ2_1) Polynomial.X)
    have h0 : Q ∣ split0K (Q * N) := hQpr.dvd_of_dvd_pow hQ_0sq
    have hQ2_QN : Q ^ 2 ∣ Q * N := by
      rw [hsp]; exact dvd_add (pow_dvd_pow_of_dvd h0 2) (dvd_mul_of_dvd_right hQ2_1 Polynomial.X)
    obtain ⟨t, ht⟩ := hQ2_QN
    exact hnd ⟨t, mul_left_cancel₀ hQm.ne_zero (by rw [ht]; ring)⟩

/-- For distinct monic irreducibles `Q₁ ≠ Q₂` of degree `≥ 2` with `Q₁ ∤ N₁` and `Q₂ ∤ N₂`,
both cross-determinants `G_D = Q₂ D₁ + Q₁ D₂` and `G_E = Q₂ E₁ + Q₁ E₂` are nonzero. -/
theorem crossDet_ne_zero_of_ne_irred_not_dvd {Q₁ Q₂ N₁ N₂ : K[X]}
    (hQ1m : Q₁.Monic) (hQ1irr : Irreducible Q₁) (hQ1_2 : 2 ≤ Q₁.natDegree)
    (hQ2m : Q₂.Monic) (hQ2irr : Irreducible Q₂) (hne : Q₁ ≠ Q₂)
    (hnd1 : ¬ (Q₁ ∣ N₁)) :
    Q₂ * split1K (Q₁ * N₁) + Q₁ * split1K (Q₂ * N₂) ≠ 0 ∧
    Q₂ * split0K (Q₁ * N₁) + Q₁ * split0K (Q₂ * N₂) ≠ 0 := by
  have hQ1pr : Prime Q₁ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hQ1irr
  have hQ2pr : Prime Q₂ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hQ2irr
  have hndQ2 : ¬ (Q₁ ∣ Q₂) := fun hd => hne (monic_prime_dvd_prime_eq hQ1m hQ2m hQ1pr hQ2pr hd)
  obtain ⟨hndE1, hndD1⟩ := isCoprime_split_of_irred_not_dvd hQ1m hQ1irr hQ1_2 hnd1
  constructor
  · intro h0
    have hd : Q₁ ∣ Q₂ * split1K (Q₁ * N₁) := by
      have heq : Q₂ * split1K (Q₁ * N₁) = (Q₂ * split1K (Q₁ * N₁) + Q₁ * split1K (Q₂ * N₂)) +
          Q₁ * split1K (Q₂ * N₂) := by
        rw [add_assoc, add_self_polyK, add_zero]
      rw [heq, h0, zero_add]; exact dvd_mul_right Q₁ _
    exact hndD1 ((hQ1pr.dvd_or_dvd hd).resolve_left hndQ2)
  · intro h0
    have hd : Q₁ ∣ Q₂ * split0K (Q₁ * N₁) := by
      have heq : Q₂ * split0K (Q₁ * N₁) = (Q₂ * split0K (Q₁ * N₁) + Q₁ * split0K (Q₂ * N₂)) +
          Q₁ * split0K (Q₂ * N₂) := by
        rw [add_assoc, add_self_polyK, add_zero]
      rw [heq, h0, zero_add]; exact dvd_mul_right Q₁ _
    exact hndE1 ((hQ1pr.dvd_or_dvd hd).resolve_left hndQ2)

/-- For fixed monic irreducible `Q` of degree `B ≥ 2` and distinct shifts `h₁ ≠ h₂` of degree `< B`,
both differences `D₁ + D₂` and `E₁ + E₂` are nonzero. -/
theorem sameQ_diff_ne_zero_of_ne_shift {Q h₁ h₂ : K[X]}
    (hQm : Q.Monic) (hQirr : Irreducible Q) (hQ2 : 2 ≤ Q.natDegree)
    (hne : h₁ ≠ h₂) (hd1 : h₁.natDegree < Q.natDegree) (hd2 : h₂.natDegree < Q.natDegree) :
    split1K (Q * h₁) + split1K (Q * h₂) ≠ 0 ∧ split0K (Q * h₁) + split0K (Q * h₂) ≠ 0 := by
  have hdiff0 : h₁ + h₂ ≠ 0 := fun h0 => hne (add_eq_zero_iff_eq_polyK.mp h0)
  have hdiff_lt : (h₁ + h₂).natDegree < Q.natDegree :=
    (Polynomial.natDegree_add_le h₁ h₂).trans_lt (max_lt hd1 hd2)
  have hnd : ¬ (Q ∣ h₁ + h₂) := fun hd =>
    not_lt_of_ge (Polynomial.natDegree_le_of_dvd hd hdiff0) hdiff_lt
  obtain ⟨hE, hD⟩ := isCoprime_split_of_irred_not_dvd hQm hQirr hQ2 hnd
  rw [mul_add, split0K_add] at hE
  rw [mul_add, split1K_add] at hD
  exact ⟨fun h0 => hD (h0 ▸ dvd_zero Q), fun h0 => hE (h0 ▸ dvd_zero Q)⟩

omit [Fintype K] in
/-- Any common divisor of `Q₁ * a + D₁` and `Q₂ * a + D₂` divides `Q₂ * D₁ + Q₁ * D₂`. -/
theorem dvd_crossDet_of_dvd_both {Q₁ Q₂ D₁ D₂ a d : K[X]}
    (h1 : d ∣ Q₁ * a + D₁) (h2 : d ∣ Q₂ * a + D₂) :
    d ∣ Q₂ * D₁ + Q₁ * D₂ := by
  have heq : Q₂ * D₁ + Q₁ * D₂ = Q₂ * (Q₁ * a + D₁) + Q₁ * (Q₂ * a + D₂) := by
    have h2z : (2 : K[X]) = 0 := two_eq_zero_polyK
    linear_combination -(Q₁ * Q₂ * a) * h2z
  rw [heq]; exact dvd_add (dvd_mul_of_dvd_right h1 Q₂) (dvd_mul_of_dvd_right h2 Q₁)

/-! ## Section 2: Probabilistic `E_gcd` Rankin Bound -/

omit [Fintype K] [CharP K 2] in
private theorem card_irredSuppK_le_natDegree_33b {G : K[X]} (hG : G ≠ 0) :
    (irredSuppK G).card ≤ G.natDegree := by
  set c := G.leadingCoeff
  have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hG
  set Gm := Polynomial.C c⁻¹ * G
  have hGm : Gm.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀ hc]
  have hprod : (∏ P ∈ irredSuppK Gm, P) ∣ Gm :=
    (prod_monic_primes_dvd_iff_K (fun _ hP => monic_of_mem_irredSuppK hP)
      (fun _ hP => prime_of_mem_irredSuppK hP) Gm).mpr
      (fun P hP => ((mem_irredSuppK_iff hGm.ne_zero).mp hP).2.2)
  have hdeg := Polynomial.natDegree_le_of_dvd hprod hGm.ne_zero
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK hP)] at hdeg
  have hsupp_eq : irredSuppK Gm = irredSuppK G :=
    Char2Chowla.Part29c1.irredSuppK_C_mul (inv_ne_zero hc) G
  have hGdeg : Gm.natDegree = G.natDegree := Polynomial.natDegree_C_mul (inv_ne_zero hc)
  rw [hsupp_eq, hGdeg] at hdeg
  calc (irredSuppK G).card = ∑ _P ∈ irredSuppK G, 1 := by simp
    _ ≤ ∑ P ∈ irredSuppK G, P.natDegree :=
        Finset.sum_le_sum (fun P hP => Irreducible.natDegree_pos (irreducible_of_mem_irredSuppK hP))
    _ ≤ G.natDegree := hdeg

omit [Fintype K] [CharP K 2] in
private theorem exists_mid_subset_weighted_K {S : Finset K[X]} (w : K[X] → ℕ) {D₀ j₁ : ℕ}
    (hgt : D₀ < ∑ P ∈ S, w P) (hle : ∀ P ∈ S, w P ≤ j₁) :
    ∃ T ⊆ S, D₀ < (∑ P ∈ T, w P) ∧ (∑ P ∈ T, w P) ≤ D₀ + j₁ := by
  induction S using Finset.induction_on with
  | empty => simp at hgt
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at hgt
    by_cases hs : D₀ < ∑ P ∈ s, w P
    · obtain ⟨T, hTs, h1, h2⟩ := ih hs (fun P hP => hle P (Finset.mem_insert_of_mem hP))
      exact ⟨T, hTs.trans (Finset.subset_insert a s), h1, h2⟩
    · refine ⟨insert a s, Subset.rfl, by rw [Finset.sum_insert ha]; exact hgt, ?_⟩
      rw [Finset.sum_insert ha]
      have := hle a (Finset.mem_insert_self a s); omega

set_option maxHeartbeats 1600000 in
/-- **Master Probabilistic `E_gcd` Rankin Bound** on `Polynomial.degreeLT K m`:
for any monic irreducible `Q`, `¬ Q ∣ C`, nonzero `G`, `1 ≤ j₁`, `D_gcd + j₁ ≤ m`, and
`0 < α ≤ 1/2`, the probability that `deg gcd(Q * a + C, G) > D_gcd` is bounded by
`(deg G) * q^(-j₁) + q^(-α * D_gcd) * exp(4 * j₁ * q^(α * j₁))`. -/
theorem density_apModQ_gcd_with_fixed_G_le {m j₁ D_gcd : ℕ} (_hj1 : 1 ≤ j₁) (hDm : D_gcd + j₁ ≤ m)
    {α : ℝ} (hα0 : 0 < α) (hαhalf : α ≤ 1 / 2)
    {Q C G : K[X]} (hQm : Q.Monic) (hQirr : Irreducible Q) (hnd : ¬ (Q ∣ C)) (hG0 : G ≠ 0) :
    letI : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
    (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
        (fun a => D_gcd < (monicGcdK (Q * a.1 + C) G).natDegree)).card : ℝ) /
      (qK K : ℝ) ^ m ≤
      (G.natDegree : ℝ) * (qK K : ℝ) ^ (-(j₁ : ℤ)) +
      (qK K : ℝ) ^ (-α * (D_gcd : ℝ)) * Real.exp (4 * (j₁ : ℝ) * (qK K : ℝ) ^ (α * (j₁ : ℝ))) := by
  let _ : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqge2 : (2 : ℝ) ≤ (qK K : ℝ) := qK_cast_ge_two (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by linarith
  set BadA := (Finset.univ : Finset (Polynomial.degreeLT K m)).filter
    (fun a => D_gcd < (monicGcdK (Q * a.1 + C) G).natDegree)
  set Bad1 := BadA.filter (fun a => ∃ P ∈ irredSuppK (monicGcdK (Q * a.1 + C) G),
    j₁ < multK (monicGcdK (Q * a.1 + C) G) P * P.natDegree)
  set Bad2 := BadA.filter (fun a => ∀ P ∈ irredSuppK (monicGcdK (Q * a.1 + C) G),
    multK (monicGcdK (Q * a.1 + C) G) P * P.natDegree ≤ j₁)
  have hBad_sub : BadA ⊆ Bad1 ∪ Bad2 := by
    intro a ha
    by_cases h1 : ∃ P ∈ irredSuppK (monicGcdK (Q * a.1 + C) G),
        j₁ < multK (monicGcdK (Q * a.1 + C) G) P * P.natDegree
    · exact Finset.mem_union_left Bad2 (by simp only [Bad1, Finset.mem_filter]; exact ⟨ha, h1⟩)
    · push Not at h1
      exact Finset.mem_union_right Bad1 (by simp only [Bad2, Finset.mem_filter]; exact ⟨ha, h1⟩)
  -- Case 1: Large prime-power divisor union bound
  have hCase1 : (Bad1.card : ℝ) / (qK K : ℝ) ^ m ≤ (G.natDegree : ℝ) * (qK K : ℝ) ^ (-(j₁ : ℤ)) := by
    set PG := (irredSuppK G).filter (fun P => P ≠ Q)
    have hcov1 : Bad1 ⊆ PG.biUnion (fun P =>
        (Finset.univ : Finset (Polynomial.degreeLT K m)).filter
          (fun a => P ^ (j₁ / P.natDegree + 1) ∣ Q * a.1 + C)) := by
      intro a ha
      simp only [Bad1, Finset.mem_filter] at ha
      obtain ⟨_, P, hPg, hgt⟩ := ha
      set g := monicGcdK (Q * a.1 + C) G
      have hgm : g.Monic := monicGcdK_monic _ _
      have hg_L : g ∣ Q * a.1 + C := monicGcdK_dvd_left (Or.inr hG0)
      have hg_R : g ∣ G := monicGcdK_dvd_right (Or.inr hG0)
      have hPm := monic_of_mem_irredSuppK hPg
      have hPpr := prime_of_mem_irredSuppK hPg
      have hPdvd_g : P ∣ g := ((mem_irredSuppK_iff hgm.ne_zero).mp hPg).2.2
      have hPneQ : P ≠ Q := by
        intro hPQ; rw [hPQ] at hPdvd_g; exact hnd ((dvd_add_right (dvd_mul_right Q a.1)).mp (dvd_trans hPdvd_g hg_L))
      have hPG : P ∈ PG := Finset.mem_filter.mpr
        ⟨(mem_irredSuppK_iff hG0).mpr ⟨hPm, hPpr.irreducible, dvd_trans hPdvd_g hg_R⟩, hPneQ⟩
      have hPdeg_pos : 0 < P.natDegree := Irreducible.natDegree_pos hPpr.irreducible
      have he_le : j₁ / P.natDegree + 1 ≤ multK g P := by
        have hlt := (Nat.div_lt_iff_lt_mul hPdeg_pos).mpr hgt
        omega
      have hpow_dvd : P ^ (j₁ / P.natDegree + 1) ∣ Q * a.1 + C :=
        dvd_trans ((pow_dvd_iff_multK_le hPm hPpr hgm.ne_zero _).mpr he_le) hg_L
      exact Finset.mem_biUnion.mpr ⟨P, hPG, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hpow_dvd⟩⟩
    have hperP : ∀ P ∈ PG,
        (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter (fun a => P ^ (j₁ / P.natDegree + 1) ∣ Q * a.1 + C)).card : ℝ) /
          (qK K : ℝ) ^ m ≤ (qK K : ℝ) ^ (-(j₁ : ℤ)) := fun P hP => by
      obtain ⟨hPG, hPneQ⟩ := Finset.mem_filter.mp hP
      have hPm := monic_of_mem_irredSuppK hPG; have hPpr := prime_of_mem_irredSuppK hPG
      set e₀ := j₁ / P.natDegree + 1
      have hDmon : (P ^ e₀).Monic := hPm.pow e₀
      have hj1_lt_D : j₁ < (P ^ e₀).natDegree := by
        rw [hPm.natDegree_pow e₀]; dsimp only [e₀]
        have := Nat.div_add_mod j₁ P.natDegree; have := Nat.mod_lt j₁ (Irreducible.natDegree_pos hPpr.irreducible); nlinarith
      have hcop : IsCoprime Q (P ^ e₀) := (hQirr.coprime_iff_not_dvd.mpr (fun hd =>
        hPneQ (monic_prime_dvd_prime_eq hQm hPm (UniqueFactorizationMonoid.irreducible_iff_prime.mp hQirr) hPpr hd).symm)).pow_right
      by_cases hDm_le : (P ^ e₀).natDegree ≤ m
      · rw [card_degreeLTK_ap_dvd hDmon hcop hDm_le]; push_cast
        rw [show (qK K : ℝ) ^ (m - (P ^ e₀).natDegree) / (qK K : ℝ) ^ m = ((qK K : ℝ) ^ (P ^ e₀).natDegree)⁻¹ by
            rw [show (qK K : ℝ) ^ m = (qK K : ℝ) ^ (m - (P ^ e₀).natDegree) * (qK K : ℝ) ^ (P ^ e₀).natDegree by rw [← pow_add, Nat.sub_add_cancel hDm_le]]; field_simp [hqpos.ne'],
          zpow_neg, zpow_natCast]
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (le_of_lt hj1_lt_D))
      · calc _ ≤ 1 / (qK K : ℝ) ^ m := div_le_div_of_nonneg_right (by exact_mod_cast card_degreeLTK_ap_dvd_le_one (N := m) hDmon hcop (by omega)) (by positivity)
          _ ≤ (qK K : ℝ) ^ (-(j₁ : ℤ)) := by rw [one_div, zpow_neg, zpow_natCast]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (by omega))
    calc (Bad1.card : ℝ) / (qK K : ℝ) ^ m
        ≤ (∑ P ∈ PG, (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter _).card : ℝ)) / (qK K : ℝ) ^ m :=
          div_le_div_of_nonneg_right (by exact_mod_cast (Finset.card_le_card hcov1).trans Finset.card_biUnion_le) (by positivity)
      _ ≤ (PG.card : ℝ) * (qK K : ℝ) ^ (-(j₁ : ℤ)) := by
          rw [Finset.sum_div]; exact (Finset.sum_le_sum hperP).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      _ ≤ (G.natDegree : ℝ) * (qK K : ℝ) ^ (-(j₁ : ℤ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans (card_irredSuppK_le_natDegree_33b hG0)) (by positivity)
  -- Case 2: Smooth power-divisor Rankin bound
  have hCase2 : (Bad2.card : ℝ) / (qK K : ℝ) ^ m ≤
      (qK K : ℝ) ^ (-α * (D_gcd : ℝ)) * Real.exp (4 * (j₁ : ℝ) * (qK K : ℝ) ^ (α * (j₁ : ℝ))) := by
    set U := (smoothPrimesK K j₁).filter (fun P => P ≠ Q)
    have hUmon : ∀ P ∈ U, P.Monic := fun _ hP => (mem_smoothPrimesK_iff.mp (Finset.mem_filter.mp hP).1).1
    have hUpr : ∀ P ∈ U, Prime P := fun _ hP =>
      UniqueFactorizationMonoid.irreducible_iff_prime.mp (mem_smoothPrimesK_iff.mp (Finset.mem_filter.mp hP).1).2.1
    let expType := ∀ P : U, Fin (j₁ / P.1.natDegree + 1)
    let mkPoly : expType → K[X] := fun e => ∏ P : U, P.1 ^ (e P).1
    have hmk_mon : ∀ e : expType, (mkPoly e).Monic := fun e =>
      Polynomial.monic_prod_of_monic _ _ (fun P _ => (hUmon P.1 P.2).pow _)
    have hmk_deg : ∀ e : expType, (mkPoly e).natDegree = ∑ P : U, (e P).1 * P.1.natDegree := fun e => by
      dsimp only [mkPoly]
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun P _ => (hUmon P.1 P.2).pow _)]
      exact Finset.sum_congr rfl (fun P _ => (hUmon P.1 P.2).natDegree_pow _)
    have hmk_cop : ∀ e : expType, IsCoprime Q (mkPoly e) := fun e =>
      IsCoprime.prod_right (fun P _ =>
        (hQirr.coprime_iff_not_dvd.mpr (fun hd =>
          (Finset.mem_filter.mp P.2).2
            (monic_prime_dvd_prime_eq hQm (hUmon P.1 P.2)
              (UniqueFactorizationMonoid.irreducible_iff_prime.mp hQirr) (hUpr P.1 P.2) hd).symm)).pow_right)
    set GoodE : Finset expType := Finset.univ.filter
      (fun e => D_gcd < (mkPoly e).natDegree ∧ (mkPoly e).natDegree ≤ m)
    have hcov2 : Bad2 ⊆ GoodE.biUnion (fun e =>
        (Finset.univ : Finset (Polynomial.degreeLT K m)).filter (fun a => mkPoly e ∣ Q * a.1 + C)) := by
      intro a ha
      simp only [Bad2, Finset.mem_filter] at ha
      obtain ⟨haBad, hall_le⟩ := ha
      have hgt := (Finset.mem_filter.mp haBad).2
      set g := monicGcdK (Q * a.1 + C) G
      have hgm : g.Monic := monicGcdK_monic _ _
      have hg_L : g ∣ Q * a.1 + C := monicGcdK_dvd_left (Or.inr hG0)
      have hg_deg : g.natDegree = ∑ P ∈ irredSuppK g, multK g P * P.natDegree := by
        conv_lhs => rw [monic_eq_prod_irredSuppK hgm]
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun P hP => (monic_of_mem_irredSuppK hP).pow _)]
        exact Finset.sum_congr rfl (fun P hP => (monic_of_mem_irredSuppK hP).natDegree_pow _)
      rw [hg_deg] at hgt
      obtain ⟨T, hTg, hTgt, hTle⟩ := exists_mid_subset_weighted_K (fun P => multK g P * P.natDegree) hgt hall_le
      have hTU : T ⊆ U := fun P hP => by
        have hPg := hTg hP
        have hPm := monic_of_mem_irredSuppK hPg
        have hPirr := irreducible_of_mem_irredSuppK hPg
        have hpos := multK_pos_of_mem_irredSuppK hPg
        have hleP := hall_le P hPg
        have hPdeg_le : P.natDegree ≤ j₁ := le_trans (Nat.le_mul_of_pos_left _ hpos) hleP
        have hPneQ : P ≠ Q := by
          intro hPQ; rw [hPQ] at hPg
          exact hnd ((dvd_add_right (dvd_mul_right Q a.1)).mp
            (dvd_trans ((mem_irredSuppK_iff hgm.ne_zero).mp hPg).2.2 hg_L))
        exact Finset.mem_filter.mpr ⟨mem_smoothPrimesK_iff.mpr ⟨hPm, hPirr, hPdeg_le⟩, hPneQ⟩
      let e : expType := fun P =>
        if hPT : P.1 ∈ T then ⟨multK g P.1, by
          have hleP := hall_le P.1 (hTg hPT)
          have hPpos : 0 < P.1.natDegree := Irreducible.natDegree_pos (hUpr P.1 P.2).irreducible
          have : multK g P.1 ≤ j₁ / P.1.natDegree := (Nat.le_div_iff_mul_le hPpos).mpr hleP
          omega⟩
        else ⟨0, Nat.succ_pos _⟩
      have hmk_eq : mkPoly e = ∏ P ∈ T, P ^ multK g P := by
        have hstep : mkPoly e = ∏ P : U, P.1 ^ (if P.1 ∈ T then multK g P.1 else 0) :=
          Finset.prod_congr rfl (fun P _ => by dsimp only [e]; split_ifs <;> rfl)
        rw [hstep, Finset.prod_coe_sort U (fun P => P ^ (if P ∈ T then multK g P else 0)),
          ← Finset.prod_filter_mul_prod_filter_not U (· ∈ T)]
        have h1 : (∏ P ∈ U.filter (· ∈ T), P ^ (if P ∈ T then multK g P else 0)) = ∏ P ∈ T, P ^ multK g P := by
          have hfeq : U.filter (· ∈ T) = T := by
            ext P; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hTU h, h⟩⟩
          rw [hfeq]; exact Finset.prod_congr rfl (fun P hP => by rw [ite_eq_left hP])
        have h2 : (∏ P ∈ U.filter (· ∉ T), P ^ (if P ∈ T then multK g P else 0)) = 1 :=
          Finset.prod_eq_one (fun P hP => by rw [ite_eq_right (Finset.mem_filter.mp hP).2, pow_zero])
        rw [h1, h2, mul_one]
      have hmk_deg_eq : (mkPoly e).natDegree = ∑ P ∈ T, multK g P * P.natDegree := by
        rw [hmk_eq, Polynomial.natDegree_prod_of_monic _ _ (fun P hP => (hUmon P (hTU hP)).pow _)]
        exact Finset.sum_congr rfl (fun P hP => (hUmon P (hTU hP)).natDegree_pow _)
      have hdvd : mkPoly e ∣ Q * a.1 + C := by
        rw [hmk_eq]
        refine dvd_trans ?_ hg_L
        conv_rhs => rw [monic_eq_prod_irredSuppK hgm]
        exact Finset.prod_dvd_prod_of_subset _ _ _ hTg
      exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hmk_deg_eq ▸ hTgt, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ a, hdvd⟩⟩
    have hcard2 : (Bad2.card : ℝ) / (qK K : ℝ) ^ m ≤
        ∑ e ∈ GoodE, (qK K : ℝ) ^ (-((mkPoly e).natDegree : ℝ)) := by
      have h1R : (Bad2.card : ℝ) ≤ ∑ e ∈ GoodE,
          (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter (fun a => mkPoly e ∣ Q * a.1 + C)).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hcov2).trans Finset.card_biUnion_le
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (qK K : ℝ) ^ m)]
      refine h1R.trans ?_; rw [Finset.sum_mul]; refine Finset.sum_le_sum (fun e he => ?_)
      have hle_m := (Finset.mem_filter.mp he).2.2
      rw [card_degreeLTK_ap_dvd (hmk_mon e) (hmk_cop e) hle_m]; push_cast
      rw [← Real.rpow_natCast (qK K : ℝ) m, ← Real.rpow_add hqpos, ← Real.rpow_natCast (qK K : ℝ)]
      refine le_of_eq (congrArg _ ?_); rw [Nat.cast_sub hle_m]; ring
    have hrankin2 : (∑ e ∈ GoodE, (qK K : ℝ) ^ (-((mkPoly e).natDegree : ℝ))) ≤
        (qK K : ℝ) ^ (-α * (D_gcd : ℝ)) *
          ∑ e : expType, ∏ P : U, ((qK K : ℝ) ^ ((α - 1) * (P.1.natDegree : ℝ))) ^ (e P).1 := by
      rw [Finset.mul_sum]
      calc _ ≤ ∑ e ∈ GoodE, (qK K : ℝ) ^ (-α * (D_gcd : ℝ)) *
              ∏ P : U, ((qK K : ℝ) ^ ((α - 1) * (P.1.natDegree : ℝ))) ^ (e P).1 := by
            refine Finset.sum_le_sum (fun e he => ?_)
            have hgt := (Finset.mem_filter.mp he).2.1
            have hprod : (∏ P : U, ((qK K : ℝ) ^ ((α - 1) * (P.1.natDegree : ℝ))) ^ (e P).1) =
                (qK K : ℝ) ^ ((α - 1) * ((mkPoly e).natDegree : ℝ)) := by
              have hpt : ∀ P : U, ((qK K : ℝ) ^ ((α - 1) * (P.1.natDegree : ℝ))) ^ (e P).1 =
                  Real.exp (Real.log (qK K : ℝ) * ((α - 1) * (P.1.natDegree : ℝ) * ((e P).1 : ℝ))) := fun P => by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hqpos.le, Real.rpow_def_of_pos hqpos]
              rw [Finset.prod_congr rfl (fun P _ => hpt P), ← Real.exp_sum, Real.rpow_def_of_pos hqpos]
              congr 1; rw [← Finset.mul_sum]; congr 1
              rw [hmk_deg e, Nat.cast_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl (fun P _ => by push_cast; ring)
            rw [hprod, ← Real.rpow_add hqpos]
            refine Real.rpow_le_rpow_of_exponent_le hqge1 ?_
            have hgtR : (D_gcd : ℝ) ≤ ((mkPoly e).natDegree : ℝ) := by exact_mod_cast le_of_lt hgt
            nlinarith
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
    have heuler2 : (∑ e : expType, ∏ P : U, ((qK K : ℝ) ^ ((α - 1) * (P.1.natDegree : ℝ))) ^ (e P).1) ≤
        Real.exp (4 * (j₁ : ℝ) * (qK K : ℝ) ^ (α * (j₁ : ℝ))) := by
      rw [← Fintype.prod_sum (fun (P : U) (k : Fin (j₁ / P.1.natDegree + 1)) =>
        ((qK K : ℝ) ^ ((α - 1) * (P.1.natDegree : ℝ))) ^ k.1)]
      have hfac_le : ∀ P : U,
          (∑ k : Fin (j₁ / P.1.natDegree + 1), ((qK K : ℝ) ^ ((α - 1) * (P.1.natDegree : ℝ))) ^ k.1) ≤
          Real.exp (4 * (qK K : ℝ) ^ ((α - 1) * (P.1.natDegree : ℝ))) := fun P => by
        set x : ℝ := (qK K : ℝ) ^ ((α - 1) * (P.1.natDegree : ℝ))
        have hxpos : 0 < x := Real.rpow_pos_of_pos hqpos _
        have hPpos : (1 : ℝ) ≤ (P.1.natDegree : ℝ) := by
          exact_mod_cast Irreducible.natDegree_pos (hUpr P.1 P.2).irreducible
        have hxsq : x ^ 2 ≤ 1 / 2 := by
          dsimp only [x]
          rw [← Real.rpow_natCast ((qK K : ℝ) ^ _) 2, ← Real.rpow_mul hqpos.le]
          have h1 : (qK K : ℝ) ^ ((α - 1) * (P.1.natDegree : ℝ) * 2) ≤ (qK K : ℝ) ^ (-(1 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hqge1 (by nlinarith)
          refine h1.trans ?_
          rw [Real.rpow_neg_one]; exact (inv_le_comm₀ hqpos (by norm_num)).mpr (by rw [show ((1 / 2 : ℝ)⁻¹) = 2 by norm_num]; exact hqge2)
        have hx34 : x ≤ 3 / 4 := by nlinarith
        rw [Fin.sum_univ_eq_sum_range (fun k => x ^ k), geom_sum_eq (by linarith : x ≠ 1)]
        have hrew : (x ^ (j₁ / P.1.natDegree + 1) - 1) / (x - 1) = (1 - x ^ (j₁ / P.1.natDegree + 1)) / (1 - x) := by
          have ha : x - 1 ≠ 0 := by linarith
          have hb : 1 - x ≠ 0 := by linarith
          rw [div_eq_div_iff ha hb]; ring
        have h1 : (1 - x ^ (j₁ / P.1.natDegree + 1)) / (1 - x) ≤ 1 + 4 * x := by
          rw [div_le_iff₀ (by linarith : 0 < 1 - x)]
          have hnn : 0 ≤ x ^ (j₁ / P.1.natDegree + 1) := pow_nonneg hxpos.le _
          nlinarith
        exact (hrew ▸ h1).trans (by linarith [Real.add_one_le_exp (4 * x)])
      calc _ ≤ ∏ P : U, Real.exp (4 * (qK K : ℝ) ^ ((α - 1) * (P.1.natDegree : ℝ))) :=
            Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity)) (fun P _ => hfac_le P)
        _ = Real.exp (∑ P : U, 4 * (qK K : ℝ) ^ ((α - 1) * (P.1.natDegree : ℝ))) := (Real.exp_sum _ _).symm
        _ = Real.exp (4 * ∑ P ∈ U, (qK K : ℝ) ^ ((α - 1) * (P.natDegree : ℝ))) := by
            congr 1; rw [Finset.mul_sum, Finset.sum_coe_sort U (fun P => 4 * (qK K : ℝ) ^ ((α - 1) * (P.natDegree : ℝ)))]
        _ ≤ Real.exp (4 * ∑ P ∈ smoothPrimesK K j₁, (qK K : ℝ) ^ ((α - 1) * (P.natDegree : ℝ))) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity))
              (by norm_num))
        _ ≤ Real.exp (4 * (j₁ : ℝ) * (qK K : ℝ) ^ (α * (j₁ : ℝ))) := by
            refine Real.exp_le_exp.mpr ?_; rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            have hpart : smoothPrimesK K j₁ = (Finset.Icc 1 j₁).biUnion (fun k => monicIrredFinsetK K k) := by
              ext P; simp only [mem_smoothPrimesK_iff, Finset.mem_biUnion, Finset.mem_Icc, mem_monicIrredFinsetK_iff]
              exact ⟨fun ⟨hm, hIrr, hle⟩ => ⟨P.natDegree, ⟨Irreducible.natDegree_pos hIrr, hle⟩, hm, hIrr, rfl⟩,
                fun ⟨_, ⟨_, hkj⟩, hm, hIrr, hdeg⟩ => ⟨hm, hIrr, hdeg ▸ hkj⟩⟩
            rw [hpart, Finset.sum_biUnion (fun _ _ _ _ hij => by
              rw [Function.onFun, Finset.disjoint_left]; intro P hi hj
              exact hij ((mem_monicIrredFinsetK_iff.mp hi).2.2.symm.trans (mem_monicIrredFinsetK_iff.mp hj).2.2))]
            calc ∑ k ∈ Finset.Icc 1 j₁, ∑ P ∈ monicIrredFinsetK K k, (qK K : ℝ) ^ ((α - 1) * (P.natDegree : ℝ))
                ≤ ∑ _k ∈ Finset.Icc 1 j₁, (qK K : ℝ) ^ (α * (j₁ : ℝ)) := Finset.sum_le_sum (fun k hk => by
                  have hk1 := (Finset.mem_Icc.mp hk).1; have hkj := (Finset.mem_Icc.mp hk).2
                  rw [Finset.sum_congr rfl (fun P hP => by rw [(mem_monicIrredFinsetK_iff.mp hP).2.2]), Finset.sum_const, nsmul_eq_mul]
                  have hIq : (Iq K k : ℝ) ≤ (qK K : ℝ) ^ (k : ℝ) := by
                    have hup : (k : ℝ) * (Iq K k : ℝ) ≤ (qK K : ℝ) ^ k := by exact_mod_cast Iq_upper_bound (K := K) hk1
                    have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
                    rw [Real.rpow_natCast]; nlinarith [show (0 : ℝ) ≤ (Iq K k : ℝ) by positivity]
                  calc (Iq K k : ℝ) * (qK K : ℝ) ^ ((α - 1) * (k : ℝ))
                      ≤ (qK K : ℝ) ^ (k : ℝ) * (qK K : ℝ) ^ ((α - 1) * (k : ℝ)) := mul_le_mul_of_nonneg_right hIq (by positivity)
                    _ = (qK K : ℝ) ^ (α * (k : ℝ)) := by rw [← Real.rpow_add hqpos]; congr 1; ring
                    _ ≤ (qK K : ℝ) ^ (α * (j₁ : ℝ)) := Real.rpow_le_rpow_of_exponent_le hqge1 (mul_le_mul_of_nonneg_left (by exact_mod_cast hkj) hα0.le))
              _ = (j₁ : ℝ) * (qK K : ℝ) ^ (α * (j₁ : ℝ)) := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
    exact hcard2.trans (hrankin2.trans (mul_le_mul_of_nonneg_left heuler2 (by positivity)))
  have hcard_tot : (BadA.card : ℝ) ≤ (Bad1.card : ℝ) + (Bad2.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hBad_sub).trans (Finset.card_union_le Bad1 Bad2)
  calc (BadA.card : ℝ) / (qK K : ℝ) ^ m
      ≤ ((Bad1.card : ℝ) + (Bad2.card : ℝ)) / (qK K : ℝ) ^ m := div_le_div_of_nonneg_right hcard_tot (by positivity)
    _ = (Bad1.card : ℝ) / (qK K : ℝ) ^ m + (Bad2.card : ℝ) / (qK K : ℝ) ^ m := add_div _ _ _
    _ ≤ _ := add_le_add hCase1 hCase2

/-- `MonicDegK K m` transfer of `density_apModQ_gcd_with_fixed_G_le`. -/
theorem density_monicDegK_apModQ_gcd_with_fixed_G_le {m j₁ D_gcd : ℕ} (hj1 : 1 ≤ j₁) (hDm : D_gcd + j₁ ≤ m)
    {α : ℝ} (hα0 : 0 < α) (hαhalf : α ≤ 1 / 2)
    {Q C G : K[X]} (hQm : Q.Monic) (hQirr : Irreducible Q) (hnd : ¬ (Q ∣ C)) (hG0 : G ≠ 0) :
    letI : Fintype (MonicDegK K m) := fintypeMonicDegK K m
    (((Finset.univ : Finset (MonicDegK K m)).filter
        (fun a => D_gcd < (monicGcdK (Q * a.1 + C) G).natDegree)).card : ℝ) /
      (qK K : ℝ) ^ m ≤
      (G.natDegree : ℝ) * (qK K : ℝ) ^ (-(j₁ : ℤ)) +
      (qK K : ℝ) ^ (-α * (D_gcd : ℝ)) * Real.exp (4 * (j₁ : ℝ) * (qK K : ℝ) ^ (α * (j₁ : ℝ))) := by
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  let _ : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  have hcard_eq : ((Finset.univ : Finset (MonicDegK K m)).filter
        (fun a => D_gcd < (monicGcdK (Q * a.1 + C) G).natDegree)).card =
      ((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
        (fun t => D_gcd < (monicGcdK (Q * t.1 + (Q * Polynomial.X ^ m + C)) G).natDegree)).card := by
    convert card_monicDegK_ap_pred_eq Q C (fun f => D_gcd < (monicGcdK f G).natDegree)
  rw [hcard_eq]
  exact density_apModQ_gcd_with_fixed_G_le hj1 hDm hα0 hαhalf hQm hQirr
    (fun h => hnd ((dvd_add_right (dvd_mul_right Q (Polynomial.X ^ m))).mp h)) hG0

/-- Cross-conductor `E_gcd` bound for `gcd(Q₁ * a + D₁, Q₂ * a + D₂)` on `degreeLT K m`. -/
theorem density_apModQ_cross_gcd_le {m j₁ D_gcd : ℕ} (hj1 : 1 ≤ j₁) (hDm : D_gcd + j₁ ≤ m)
    {α : ℝ} (hα0 : 0 < α) (hαhalf : α ≤ 1 / 2)
    {Q₁ Q₂ D₁ D₂ : K[X]} (hQ1m : Q₁.Monic) (hQ1irr : Irreducible Q₁) (hnd1 : ¬ (Q₁ ∣ D₁))
    (hGD0 : Q₂ * D₁ + Q₁ * D₂ ≠ 0) :
    letI : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
    (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
        (fun a => D_gcd < (monicGcdK (Q₁ * a.1 + D₁) (Q₂ * a.1 + D₂)).natDegree)).card : ℝ) /
      (qK K : ℝ) ^ m ≤
      ((Q₂ * D₁ + Q₁ * D₂).natDegree : ℝ) * (qK K : ℝ) ^ (-(j₁ : ℤ)) +
      (qK K : ℝ) ^ (-α * (D_gcd : ℝ)) * Real.exp (4 * (j₁ : ℝ) * (qK K : ℝ) ^ (α * (j₁ : ℝ))) := by
  let _ : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  have hsub : (Finset.univ : Finset (Polynomial.degreeLT K m)).filter
      (fun a => D_gcd < (monicGcdK (Q₁ * a.1 + D₁) (Q₂ * a.1 + D₂)).natDegree) ⊆
      (Finset.univ : Finset (Polynomial.degreeLT K m)).filter
        (fun a => D_gcd < (monicGcdK (Q₁ * a.1 + D₁) (Q₂ * D₁ + Q₁ * D₂)).natDegree) := fun a ha => by
    have h1ne : Q₁ * a.1 + D₁ ≠ 0 := fun h0 => hnd1 ((dvd_add_right (dvd_mul_right Q₁ a.1)).mp (h0 ▸ dvd_zero Q₁))
    have hdg := dvd_monicGcdK (Or.inr hGD0) (monicGcdK_dvd_left (Or.inl h1ne))
      (dvd_crossDet_of_dvd_both (monicGcdK_dvd_left (Or.inl h1ne)) (monicGcdK_dvd_right (Or.inl h1ne)))
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, lt_of_lt_of_le (Finset.mem_filter.mp ha).2
      (Polynomial.natDegree_le_of_dvd hdg (monicGcdK_monic _ _).ne_zero)⟩
  exact (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)).trans
    (density_apModQ_gcd_with_fixed_G_le hj1 hDm hα0 hαhalf hQ1m hQ1irr hnd1 hGD0)

/-- Cross-conductor `E_gcd` bound for `gcd(Q₁ * a + D₁, Q₂ * a + D₂)` on `MonicDegK K m`. -/
theorem density_monicDegK_apModQ_cross_gcd_le {m j₁ D_gcd : ℕ} (hj1 : 1 ≤ j₁) (hDm : D_gcd + j₁ ≤ m)
    {α : ℝ} (hα0 : 0 < α) (hαhalf : α ≤ 1 / 2)
    {Q₁ Q₂ D₁ D₂ : K[X]} (hQ1m : Q₁.Monic) (hQ1irr : Irreducible Q₁) (hnd1 : ¬ (Q₁ ∣ D₁))
    (hGD0 : Q₂ * D₁ + Q₁ * D₂ ≠ 0) :
    letI : Fintype (MonicDegK K m) := fintypeMonicDegK K m
    (((Finset.univ : Finset (MonicDegK K m)).filter
        (fun a => D_gcd < (monicGcdK (Q₁ * a.1 + D₁) (Q₂ * a.1 + D₂)).natDegree)).card : ℝ) /
      (qK K : ℝ) ^ m ≤
      ((Q₂ * D₁ + Q₁ * D₂).natDegree : ℝ) * (qK K : ℝ) ^ (-(j₁ : ℤ)) +
      (qK K : ℝ) ^ (-α * (D_gcd : ℝ)) * Real.exp (4 * (j₁ : ℝ) * (qK K : ℝ) ^ (α * (j₁ : ℝ))) := by
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  have hsub : (Finset.univ : Finset (MonicDegK K m)).filter
      (fun a => D_gcd < (monicGcdK (Q₁ * a.1 + D₁) (Q₂ * a.1 + D₂)).natDegree) ⊆
      (Finset.univ : Finset (MonicDegK K m)).filter
        (fun a => D_gcd < (monicGcdK (Q₁ * a.1 + D₁) (Q₂ * D₁ + Q₁ * D₂)).natDegree) := fun a ha => by
    have h1ne : Q₁ * a.1 + D₁ ≠ 0 := fun h0 => hnd1 ((dvd_add_right (dvd_mul_right Q₁ a.1)).mp (h0 ▸ dvd_zero Q₁))
    have hdg := dvd_monicGcdK (Or.inr hGD0) (monicGcdK_dvd_left (Or.inl h1ne))
      (dvd_crossDet_of_dvd_both (monicGcdK_dvd_left (Or.inl h1ne)) (monicGcdK_dvd_right (Or.inl h1ne)))
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, lt_of_lt_of_le (Finset.mem_filter.mp ha).2
      (Polynomial.natDegree_le_of_dvd hdg (monicGcdK_monic _ _).ne_zero)⟩
  exact (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)).trans
    (density_monicDegK_apModQ_gcd_with_fixed_G_le hj1 hDm hα0 hαhalf hQ1m hQ1irr hnd1 hGD0)

/-! ## Section 3: Leading-Term Degree-Drop Bound (`≤ q^(-ρ)`) -/

omit [CharP K 2] in
/-- For monic `Q` of degree `B`, arbitrary `C`, and `ρ ≤ m`, at most `q^(m - ρ)` polynomials
`z ∈ Polynomial.degreeLT K m` satisfy `Q * z + C = 0 ∨ (Q * z + C).natDegree < m + B - ρ`. -/
theorem card_degDrop_apModQ_le {m B ρ : ℕ} (hρ : ρ ≤ m)
    {Q C : K[X]} (hQm : Q.Monic) (hQB : Q.natDegree = B) :
    letI : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
    ((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
      (fun z => Q * z.1 + C = 0 ∨ (Q * z.1 + C).natDegree < m + B - ρ)).card ≤
      qK K ^ (m - ρ) := by
  let _ : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  let _ : Fintype (Polynomial.degreeLT K (m - ρ)) := fintypeDegreeLTK K (m - ρ)
  set S := (Finset.univ : Finset (Polynomial.degreeLT K m)).filter
    (fun z => Q * z.1 + C = 0 ∨ (Q * z.1 + C).natDegree < m + B - ρ)
  by_cases hemp : S = ∅
  · rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  · obtain ⟨z₀, hz₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    have hlt_deg : ∀ z ∈ S, (Q * z.1 + C).degree < (m + B - ρ : ℕ) := fun z hz => by
      rcases (Finset.mem_filter.mp hz).2 with h0 | hlt
      · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
      · exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hlt)
    have hsub_mem : ∀ z ∈ S, z.1 - z₀.1 ∈ Polynomial.degreeLT K (m - ρ) := fun z hz => by
      rw [Polynomial.mem_degreeLT]
      by_cases h0 : z.1 - z₀.1 = 0
      · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
      · have hdiff_lt : (Q * (z.1 - z₀.1)).degree < (m + B - ρ : ℕ) := by
          rw [show Q * (z.1 - z₀.1) = (Q * z.1 + C) - (Q * z₀.1 + C) by ring]
          exact lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt (hlt_deg z hz) (hlt_deg z₀ hz₀))
        rw [Polynomial.degree_eq_natDegree (mul_ne_zero hQm.ne_zero h0),
          Polynomial.natDegree_mul hQm.ne_zero h0, hQB] at hdiff_lt
        have hnat : B + (z.1 - z₀.1).natDegree < m + B - ρ := WithBot.coe_lt_coe.mp hdiff_lt
        rw [Polynomial.degree_eq_natDegree h0]
        exact_mod_cast (by omega : (z.1 - z₀.1).natDegree < m - ρ)
    have hcard_img : ((Finset.univ : Finset (Polynomial.degreeLT K (m - ρ))).image Subtype.val).card =
        qK K ^ (m - ρ) := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ, card_degreeLTK]
    rw [← hcard_img]
    refine Finset.card_le_card_of_injOn (fun z : Polynomial.degreeLT K m => z.1 - z₀.1) ?_ ?_
    · intro z hz
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨⟨z.1 - z₀.1, hsub_mem z hz⟩, Finset.mem_univ _, rfl⟩)
    · intro z₁ _ z₂ _ heq
      exact Subtype.ext (sub_left_inj.mp heq)

/-- Density form of `card_degDrop_apModQ_le` on `Polynomial.degreeLT K m`: `≤ q^(-ρ)`. -/
theorem density_degDrop_apModQ_le {m B ρ : ℕ} (hρ : ρ ≤ m)
    {Q C : K[X]} (hQm : Q.Monic) (hQB : Q.natDegree = B) :
    letI : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
    (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
      (fun z => Q * z.1 + C = 0 ∨ (Q * z.1 + C).natDegree < m + B - ρ)).card : ℝ) /
      (qK K : ℝ) ^ m ≤ (qK K : ℝ) ^ (-(ρ : ℤ)) := by
  let _ : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hle : (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
      (fun z => Q * z.1 + C = 0 ∨ (Q * z.1 + C).natDegree < m + B - ρ)).card : ℝ) ≤
      (qK K : ℝ) ^ (m - ρ) := by
    exact_mod_cast card_degDrop_apModQ_le hρ hQm hQB (C := C)
  calc _ ≤ (qK K : ℝ) ^ (m - ρ) / (qK K : ℝ) ^ m := div_le_div_of_nonneg_right hle (by positivity)
    _ = (qK K : ℝ) ^ (-(ρ : ℤ)) := by
        rw [zpow_neg, zpow_natCast]
        have hpow : (qK K : ℝ) ^ m = (qK K : ℝ) ^ (m - ρ) * (qK K : ℝ) ^ ρ := by
          rw [← pow_add, Nat.sub_add_cancel hρ]
        rw [hpow]; field_simp [hqpos.ne']

/-- Density form of degree-drop bound on `MonicDegK K m`: `≤ q^(-ρ)`. -/
theorem density_monicDegK_degDrop_apModQ_le {m B ρ : ℕ} (hρ : ρ ≤ m)
    {Q C : K[X]} (hQm : Q.Monic) (hQB : Q.natDegree = B) :
    letI : Fintype (MonicDegK K m) := fintypeMonicDegK K m
    (((Finset.univ : Finset (MonicDegK K m)).filter
      (fun z => Q * z.1 + C = 0 ∨ (Q * z.1 + C).natDegree < m + B - ρ)).card : ℝ) /
      (qK K : ℝ) ^ m ≤ (qK K : ℝ) ^ (-(ρ : ℤ)) := by
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  let _ : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  have hcard_eq : ((Finset.univ : Finset (MonicDegK K m)).filter
      (fun z => Q * z.1 + C = 0 ∨ (Q * z.1 + C).natDegree < m + B - ρ)).card =
      ((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
      (fun t => Q * t.1 + (Q * Polynomial.X ^ m + C) = 0 ∨
        (Q * t.1 + (Q * Polynomial.X ^ m + C)).natDegree < m + B - ρ)).card := by
    convert card_monicDegK_ap_pred_eq Q C (fun f => f = 0 ∨ f.natDegree < m + B - ρ)
  rw [hcard_eq]
  exact density_degDrop_apModQ_le hρ hQm hQB

/-! ## Section 4: Top-Coefficient Sub-Box Partition & General-Λ CRT Freezing -/

private theorem frobNormMapK_mem_degreeLTK_33b {α β m' : ℕ} (hαβ : α + β = m') (hbal : α = β ∨ α = β + 1)
    {x : K[X] × K[X]} (hx : x ∈ subBoxK α β 0) : frobNormMapK x ∈ Polynomial.degreeLT K m' := by
  have hx' := mem_subBoxK_iff.mp hx; simp only [Prod.fst_zero, Prod.snd_zero, add_zero] at hx'
  rw [Polynomial.mem_degreeLT]; refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
  · by_cases h1 : x.1 = 0
    · rw [h1, zero_pow (by decide), Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · have := natDegree_lt_of_mem_degreeLTK hx'.1 h1
      rw [Polynomial.degree_eq_natDegree (pow_ne_zero 2 h1), Polynomial.natDegree_pow]
      exact_mod_cast (by omega : 2 * x.1.natDegree < m')
  · by_cases h2 : x.2 = 0
    · rw [h2, zero_pow (by decide), mul_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · have := natDegree_lt_of_mem_degreeLTK hx'.2 h2
      rw [Polynomial.degree_eq_natDegree (mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero 2 h2)),
        Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 h2), Polynomial.natDegree_X, Polynomial.natDegree_pow]
      exact_mod_cast (by omega : 1 + 2 * x.2.natDegree < m')

set_option maxHeartbeats 1600000 in
/-- Exact partition of `Polynomial.degreeLT K m` into `q^K_top` translates of `subBoxK α β 0`
(with `α + β = m - K_top`, `α = β ∨ α = β + 1`) via `frobNormMapK`. -/
theorem subBoxPartition_degreeLT {m K_top : ℕ} (hK : K_top ≤ m) (f : K[X] → ℤ) :
    letI : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
    letI : Fintype (Polynomial.degreeLT K K_top) := fintypeDegreeLTK K K_top
    let m' := m - K_top
    let α := (m' + 1) / 2
    let β := m' / 2
    (∑ z : Polynomial.degreeLT K m, f z.1) =
      ∑ top : Polynomial.degreeLT K K_top,
        ∑ x ∈ subBoxK α β 0, f (top.1 * Polynomial.X ^ m' + frobNormMapK x) := by
  let _ : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  let _ : Fintype (Polynomial.degreeLT K K_top) := fintypeDegreeLTK K K_top
  intro m' α β
  have hαβ : α + β = m' := by dsimp only [α, β]; omega
  have hbal : α = β ∨ α = β + 1 := by dsimp only [α, β]; omega
  let _ : Fintype (Polynomial.degreeLT K m') := fintypeDegreeLTK K m'
  have hdeg_split : ∀ (top : Polynomial.degreeLT K K_top) (r : Polynomial.degreeLT K m'),
      top.1 * Polynomial.X ^ m' + r.1 ∈ Polynomial.degreeLT K m := fun top r => by
    refine add_mem ?_ (Polynomial.mem_degreeLT.mpr (lt_of_lt_of_le (Polynomial.mem_degreeLT.mp r.2)
      (by exact_mod_cast (by dsimp only [m']; omega : m' ≤ m))))
    rw [Polynomial.mem_degreeLT]
    by_cases ht0 : top.1 = 0
    · rw [ht0, zero_mul, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · have htlt := natDegree_lt_of_mem_degreeLTK top.2 ht0
      rw [Polynomial.degree_eq_natDegree (mul_ne_zero ht0 (pow_ne_zero m' Polynomial.X_ne_zero)),
        Polynomial.natDegree_mul ht0 (pow_ne_zero m' Polynomial.X_ne_zero), Polynomial.natDegree_X_pow]
      exact_mod_cast (by dsimp only [m']; omega : top.1.natDegree + m' < m)
  have hdiv_step : (∑ z : Polynomial.degreeLT K m, f z.1) =
      ∑ top : Polynomial.degreeLT K K_top, ∑ r : Polynomial.degreeLT K m', f (top.1 * Polynomial.X ^ m' + r.1) := by
    rw [← Finset.sum_product']
    refine Finset.sum_bij
      (fun z _ => (⟨z.1 /ₘ Polynomial.X ^ m', by
          have h1 := divByMonic_mem_degreeLTK_33a (Polynomial.monic_X_pow m') z.2
          rw [Polynomial.natDegree_X_pow, show m - m' = K_top by dsimp only [m']; omega] at h1; exact h1⟩,
        ⟨z.1 %ₘ Polynomial.X ^ m', by
          have h1 := modByMonic_mem_degreeLTK_33a (Polynomial.monic_X_pow m') z.1
          rwa [Polynomial.natDegree_X_pow] at h1⟩))
      (fun _ _ => Finset.mem_univ _)
      (fun z₁ _ z₂ _ heq => Subtype.ext (by
        have hq_eq : z₁.1 /ₘ Polynomial.X ^ m' = z₂.1 /ₘ Polynomial.X ^ m' := congrArg (fun p => p.1.1) heq
        have hr_eq : z₁.1 %ₘ Polynomial.X ^ m' = z₂.1 %ₘ Polynomial.X ^ m' := congrArg (fun p => p.2.1) heq
        rw [← Polynomial.modByMonic_add_div z₁.1 (Polynomial.X ^ m'),
          ← Polynomial.modByMonic_add_div z₂.1 (Polynomial.X ^ m'), hq_eq, hr_eq]))
      (fun p _ => ⟨⟨p.1.1 * Polynomial.X ^ m' + p.2.1, hdeg_split p.1 p.2⟩, Finset.mem_univ _, by
        have hXm : (Polynomial.X ^ m' : K[X]).Monic := Polynomial.monic_X_pow m'
        have hrlt : p.2.1.degree < (Polynomial.X ^ m' : K[X]).degree := by rw [Polynomial.degree_X_pow]; exact Polynomial.mem_degreeLT.mp p.2.2
        have hrem : (p.1.1 * Polynomial.X ^ m' + p.2.1) %ₘ Polynomial.X ^ m' = p.2.1 := by
          rw [Polynomial.add_modByMonic, (Polynomial.modByMonic_eq_zero_iff_dvd hXm).mpr (dvd_mul_left _ _),
            zero_add, (Polynomial.modByMonic_eq_self_iff hXm).mpr hrlt]
        have hdiv := Polynomial.modByMonic_add_div (p.1.1 * Polynomial.X ^ m' + p.2.1) (Polynomial.X ^ m')
        rw [hrem] at hdiv
        have hdiv' : p.2.1 + Polynomial.X ^ m' * ((p.1.1 * Polynomial.X ^ m' + p.2.1) /ₘ Polynomial.X ^ m') =
            p.2.1 + p.1.1 * Polynomial.X ^ m' := hdiv.trans (add_comm _ _)
        have hquot : (p.1.1 * Polynomial.X ^ m' + p.2.1) /ₘ Polynomial.X ^ m' = p.1.1 :=
          mul_left_cancel₀ hXm.ne_zero (by have h := add_left_cancel hdiv'; rwa [mul_comm _ p.1.1])
        exact Prod.ext (Subtype.ext hquot) (Subtype.ext hrem)⟩)
      (fun z _ => by dsimp only; congr 1; rw [mul_comm, add_comm]; exact (Polynomial.modByMonic_add_div z.1 (Polynomial.X ^ m')).symm)
  rw [hdiv_step]; refine Finset.sum_congr rfl (fun top _ => ?_)
  refine (Finset.sum_bij (fun x hx => (⟨frobNormMapK x, frobNormMapK_mem_degreeLTK_33b hαβ (by dsimp only [α, β]; omega) hx⟩ : Polynomial.degreeLT K m'))
    (fun _ _ => Finset.mem_univ _)
    (fun x₁ _ x₂ _ heq => by
      have hfn : frobNormMapK x₁ = frobNormMapK x₂ := congrArg Subtype.val heq
      have ⟨h1, h2⟩ := frobenius_split_unique_K hfn
      exact Prod.ext h1 h2)
    (fun r _ => ?_) (fun _ _ => rfl)).symm
  have hx0 : split0K r.1 ∈ Polynomial.degreeLT K α := by
    rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]; intro j hj
    rw [coeff_split0K, (Polynomial.degree_lt_iff_coeff_zero r.1 m').mp (Polynomial.mem_degreeLT.mp r.2) (2 * j) (by omega), map_zero]
  have hx1 : split1K r.1 ∈ Polynomial.degreeLT K β := by
    rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]; intro j hj
    rw [coeff_split1K, (Polynomial.degree_lt_iff_coeff_zero r.1 m').mp (Polynomial.mem_degreeLT.mp r.2) (2 * j + 1) (by omega), map_zero]
  exact ⟨(split0K r.1, split1K r.1), mem_subBoxK_iff.mpr ⟨by simpa using hx0, by simpa using hx1⟩,
    Subtype.ext (frobenius_split_exists_K r.1).symm⟩

/-- Exact sub-box partition of `MonicDegK K m` into `q^K_top` translates of `subBoxK α β 0`. -/
theorem subBoxPartition_monicDegK {m K_top : ℕ} (hK : K_top ≤ m) (f : K[X] → ℤ) :
    letI : Fintype (MonicDegK K m) := fintypeMonicDegK K m
    letI : Fintype (Polynomial.degreeLT K K_top) := fintypeDegreeLTK K K_top
    let m' := m - K_top
    let α := (m' + 1) / 2
    let β := m' / 2
    (∑ z : MonicDegK K m, f z.1) =
      ∑ top : Polynomial.degreeLT K K_top,
        ∑ x ∈ subBoxK α β 0, f (Polynomial.X ^ m + top.1 * Polynomial.X ^ m' + frobNormMapK x) := by
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  let _ : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  let _ : Fintype (Polynomial.degreeLT K K_top) := fintypeDegreeLTK K K_top
  intro m' α β
  have h1 : (∑ z : MonicDegK K m, f z.1) = ∑ z : Polynomial.degreeLT K m, f (Polynomial.X ^ m + z.1) :=
    (Fintype.sum_equiv (degreeLTEquivMonicDegK K m) _ _ (fun _ => rfl)).symm
  rw [h1, subBoxPartition_degreeLT hK (fun p => f (Polynomial.X ^ m + p))]
  refine Finset.sum_congr rfl (fun top _ => Finset.sum_congr rfl (fun x _ => ?_))
  rw [add_assoc]

/-- **Master General-Λ CRT Factorization (Step 1, Both Parities of Degree)**:
for fixed conductor `V ≠ 0` (`c := V.leadingCoeff`, `M := C c⁻¹ * V`, `d := V.natDegree ≥ 1`),
fixed base `z_base`, multiplier `Q` of degree `B`, shift `E`, and sub-box `subBoxK α β 0` with
`α + β = m'`, provided EITHER:
- `(Q * z_base + E).natDegree ≤ d` AND `B + m' ≤ d` (odd-degree case), OR
- `d < (Q * z_base + E).natDegree` AND `(Q * z_base + E).natDegree + B + m' ≤ 2 * d + 1` (even-degree case),
there exists a CONSTANT sign `ε : ℤ` (`|ε| = 1`), independent of `x ∈ subBoxK α β 0`, such that
`muK ((Q * (z_base + frobNormMapK x) + E)^2 + X * V^2) = ε * chiSingleHcanK M 0 (genLamAffineK Λ c_aff x) * ∏ P ∈ irredSuppK (sqfreePartK M), chiMultiPK_genLam Λ c_aff M {0} P x`
for all `x ∈ subBoxK α β 0`. -/
theorem genLam_single_crt_split_K {α β B m' : ℕ} (hαβ : α + β = m') (hbal : α = β ∨ α = β + 1)
    (hBm_pos : 1 ≤ B + m')
    {Q V z_base E : K[X]} (_hQm : Q.Monic) (hQB : Q.natDegree = B)
    (hV0 : V ≠ 0) (hV1 : 1 ≤ V.natDegree)
    (hdeg_ok :
      ((Q * z_base + E).natDegree ≤ V.natDegree ∧ B + m' ≤ V.natDegree + 1) ∨
      (V.natDegree < (Q * z_base + E).natDegree ∧
        (Q * z_base + E).natDegree + B + m' ≤ 2 * V.natDegree + 1)) :
    let c : K := V.leadingCoeff
    let M : K[X] := Polynomial.C c⁻¹ * V
    let Λ : K[X] := Polynomial.C c⁻¹ * Q
    let c_aff : K[X] × K[X] := splitPairK (Polynomial.C c⁻¹ * (Q * z_base + E))
    ∃ ε : ℤ, |ε| = 1 ∧ ∀ x ∈ subBoxK α β 0,
      muK ((Q * (z_base + frobNormMapK x) + E) ^ 2 + Polynomial.X * V ^ 2) =
        ε * chiSingleHcanK M 0 (genLamAffineK Λ c_aff x) *
          ∏ P ∈ irredSuppK (sqfreePartK M), chiMultiPK_genLam Λ c_aff M {0} P x := by
  intro c M Λ c_aff
  have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hV0
  have hcinv : c⁻¹ ≠ 0 := inv_ne_zero hc
  have hMm : M.Monic := by
    dsimp only [M]
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀ hc]
  have hMd : M.natDegree = V.natDegree := Polynomial.natDegree_C_mul hcinv
  have hscale : ∀ x : K[X] × K[X],
      muK ((Q * (z_base + frobNormMapK x) + E) ^ 2 + Polynomial.X * V ^ 2) =
        muK ((frobNormMapK (genLamAffineK Λ c_aff x) + 0) ^ 2 + Polynomial.X * M ^ 2) := fun x => by
    have hfn : frobNormMapK (genLamAffineK Λ c_aff x) =
        Polynomial.C c⁻¹ * (Q * (z_base + frobNormMapK x) + E) := by
      rw [frobNormMapK_genLamAffineK, frobNormMapK_splitPairK]
      dsimp only [Λ]; ring
    rw [add_zero, hfn]
    have halg : (Polynomial.C c⁻¹ * (Q * (z_base + frobNormMapK x) + E)) ^ 2 + Polynomial.X * M ^ 2 =
        Polynomial.C (c⁻¹ ^ 2) * ((Q * (z_base + frobNormMapK x) + E) ^ 2 + Polynomial.X * V ^ 2) := by
      dsimp only [M]; rw [map_pow]; ring
    rw [halg, muK_C_mul (pow_ne_zero 2 hcinv)]
  have hfn_deg : ∀ x : K[X] × K[X], x ∈ subBoxK α β 0 → (frobNormMapK x).natDegree < m' ∨ frobNormMapK x = 0 := fun x hx => by
    by_cases h0 : frobNormMapK x = 0
    · exact Or.inr h0
    · exact Or.inl (natDegree_lt_of_mem_degreeLTK (frobNormMapK_mem_degreeLTK_33b hαβ hbal hx) h0)
  rcases hdeg_ok with ⟨hbase_le, hBm_le⟩ | ⟨hbase_gt, hsum_le⟩
  · -- Odd-degree case: constant sign `oddInfSignK K V.natDegree`
    refine ⟨oddInfSignK K V.natDegree, abs_oddInfSignK V.natDegree, fun x hx => ?_⟩
    rw [hscale x]
    have hF0_le : (frobNormMapK (genLamAffineK Λ c_aff x) + 0).natDegree ≤ V.natDegree := by
      rw [add_zero, frobNormMapK_genLamAffineK, frobNormMapK_splitPairK]
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · rcases hfn_deg x hx with hlt | h0
        · refine Polynomial.natDegree_mul_le.trans ?_
          have hΛd : Λ.natDegree = B := by dsimp only [Λ]; rw [Polynomial.natDegree_C_mul hcinv, hQB]
          omega
        · rw [h0, mul_zero, Polynomial.natDegree_zero]; exact Nat.zero_le _
      · exact (Polynomial.natDegree_C_mul_le _ _).trans hbase_le
    exact single_crt_split_of_sign_K hMm (genLamAffineK Λ c_aff x) (oddInfSignK K V.natDegree) (fun W hcop hW =>
      muK_frob_single_odd hV1 hF0_le hMm hMd hcop hW)
  · -- Even-degree case: constant sign `evenInfSignK F₀_base (Polynomial.C c₀⁻¹ * M)` after monicizing base
    set basePoly := Polynomial.C c⁻¹ * (Q * z_base + E)
    have hbase0 : basePoly ≠ 0 := by
      have hne : Q * z_base + E ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hbase_gt; omega
      exact mul_ne_zero (Polynomial.C_ne_zero.mpr hcinv) hne
    have hbase_deg : basePoly.natDegree = (Q * z_base + E).natDegree := Polynomial.natDegree_C_mul hcinv
    set c₀ := basePoly.leadingCoeff
    have hc₀ : c₀ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hbase0
    set F₀_base := Polynomial.C c₀⁻¹ * basePoly
    have hF0m : F₀_base.Monic := by
      dsimp only [F₀_base]
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀ hc₀]
    have hF0d : F₀_base.natDegree = (Q * z_base + E).natDegree := by
      dsimp only [F₀_base]; rw [Polynomial.natDegree_C_mul (inv_ne_zero hc₀), hbase_deg]
    refine ⟨evenInfSignK F₀_base (Polynomial.C c₀⁻¹ * M), abs_evenInfSignK _ _, fun x hx => ?_⟩
    rw [hscale x]
    refine single_crt_split_of_sign_K hMm (genLamAffineK Λ c_aff x) (evenInfSignK F₀_base (Polynomial.C c₀⁻¹ * M))
      (fun W hcop hW => ?_)
    set δ := Polynomial.C c₀⁻¹ * (Λ * frobNormMapK x)
    have hδdeg : (Q * z_base + E).natDegree + δ.natDegree ≤ 2 * V.natDegree := by
      rcases hfn_deg x hx with hlt | h0
      · have hΛd : Λ.natDegree = B := by dsimp only [Λ]; rw [Polynomial.natDegree_C_mul hcinv, hQB]
        have h1 : δ.natDegree ≤ B + (frobNormMapK x).natDegree := by
          dsimp only [δ]
          exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_mul_le.trans (by omega))
        omega
      · have hδ0 : δ = 0 := by dsimp only [δ]; rw [h0, mul_zero, mul_zero]
        rw [hδ0, Polynomial.natDegree_zero, add_zero]; omega
    have hG_eq : Polynomial.C c₀⁻¹ * (frobNormMapK (genLamAffineK Λ c_aff x) + 0) = F₀_base + δ := by
      rw [add_zero, frobNormMapK_genLamAffineK, frobNormMapK_splitPairK]
      dsimp only [F₀_base, basePoly, δ]; ring
    have hcop' : IsCoprime (F₀_base + δ) M := by
      rw [← hG_eq]
      have hu : IsCoprime (Polynomial.C c₀⁻¹) M :=
        ⟨Polynomial.C c₀, 0, by rw [zero_mul, add_zero, ← map_mul, mul_inv_cancel₀ hc₀, map_one]⟩
      exact hu.mul_left hcop
    have hW' : M ^ 2 ∣ (Polynomial.C (c₀⁻¹)⁻¹ * (F₀_base + δ)) * W - 1 := by
      rw [inv_inv, ← hG_eq, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc₀, map_one, one_mul]; exact hW
    have hmu_sc : muK ((frobNormMapK (genLamAffineK Λ c_aff x) + 0) ^ 2 + Polynomial.X * M ^ 2) =
        muK ((F₀_base + δ) ^ 2 + Polynomial.X * (Polynomial.C c₀⁻¹ * M) ^ 2) := by
      have halg : (F₀_base + δ) ^ 2 + Polynomial.X * (Polynomial.C c₀⁻¹ * M) ^ 2 =
          Polynomial.C (c₀⁻¹ ^ 2) * ((frobNormMapK (genLamAffineK Λ c_aff x) + 0) ^ 2 + Polynomial.X * M ^ 2) := by
        rw [← hG_eq, map_pow]; ring
      rw [halg, muK_C_mul (pow_ne_zero 2 (inv_ne_zero hc₀))]
    rw [hmu_sc, muK_frob_single_even hF0m hF0d (inv_ne_zero hc₀) hMm hMd rfl hbase_gt hδdeg hcop' hW']
    have hcancel : Polynomial.C c₀ * (Polynomial.C c₀⁻¹ * (frobNormMapK (genLamAffineK Λ c_aff x) + 0)) =
        frobNormMapK (genLamAffineK Λ c_aff x) + 0 := by
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc₀, map_one, one_mul]
    rw [inv_inv, ← hG_eq, hcancel]

/-- **Master `T`-Dual General-Λ CRT Factorization (Step 2, Both `X ∤ U` and `X ∣ U`)**:
swaps `muK (U^2 + X * (Q * (z_base + frobNormMapK x) + D)^2)` so `tdualModK (U.leadingCoeff) U`
is the fixed conductor and `Q * (z_base + frobNormMapK x) + D` sits in the `frobNormMapK` slot
with multiplier `Λ = C c⁻¹ * Q` (if `X ∣ U`) or `Λ = C c⁻¹ * X * Q` (if `¬ X ∣ U`),
and an `X`-periodic indicator `if X ∣ U ∧ X ∣ V(x) then 0 else 1`! -/
theorem genLam_tdual_single_crt_split_K {α β B m' : ℕ} (hαβ : α + β = m') (hbal : α = β ∨ α = β + 1)
    (hBm_pos : 1 ≤ B + m')
    {Q U z_base D : K[X]} (hQm : Q.Monic) (hQB : Q.natDegree = B)
    (hU0 : U ≠ 0) (hU2 : 2 ≤ U.natDegree)
    (hdeg_ok :
      ((Q * z_base + D).natDegree + 1 ≤ U.natDegree - 1 ∧ B + m' + 1 ≤ U.natDegree) ∨
      (U.natDegree < (Q * z_base + D).natDegree + 1 ∧
        (Q * z_base + D).natDegree + 1 + B + m' + 1 ≤ 2 * (U.natDegree - 1) + 1) ∨
      ((Q * z_base + D).natDegree + 1 = U.natDegree ∧
        U.natDegree + B + m' + 1 ≤ 2 * (U.natDegree - 1) + 1)) :
    let c : K := U.leadingCoeff
    let M : K[X] := tdualModK c U
    let Λ : K[X] := if Polynomial.X ∣ U then Polynomial.C c⁻¹ * Q else Polynomial.C c⁻¹ * Polynomial.X * Q
    let c_aff : K[X] × K[X] :=
      if Polynomial.X ∣ U then splitPairK (Polynomial.C c⁻¹ * (Q * z_base + D))
      else splitPairK (Polynomial.C c⁻¹ * Polynomial.X * (Q * z_base + D))
    ∃ ε : ℤ, |ε| = 1 ∧ ∀ x ∈ subBoxK α β 0,
      muK (U ^ 2 + Polynomial.X * (Q * (z_base + frobNormMapK x) + D) ^ 2) =
        ε * (if Polynomial.X ∣ U ∧ Polynomial.X ∣ Q * (z_base + frobNormMapK x) + D then (0 : ℤ) else 1) *
          chiSingleHcanK M 0 (genLamAffineK Λ c_aff x) *
          ∏ P ∈ irredSuppK (sqfreePartK M), chiMultiPK_genLam Λ c_aff M {0} P x := by
  intro c M Λ c_aff
  have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hU0
  have hcinv : c⁻¹ ≠ 0 := inv_ne_zero hc
  have hMm : M.Monic := tdualModK_monic hc rfl
  have hMd : M.natDegree = if Polynomial.X ∣ U then U.natDegree - 1 else U.natDegree := tdualModK_natDegree hc rfl
  have hM1 : 1 ≤ M.natDegree := by rw [hMd]; split_ifs <;> omega
  by_cases hXU : Polynomial.X ∣ U
  · -- Case `X ∣ U`: `M = C c⁻¹ * (U /ₘ X)` of degree `U.natDegree - 1`
    have hMd' : M.natDegree = U.natDegree - 1 := by rw [hMd, ite_eq_left hXU]
    have hdeg_step1 :
        ((Q * z_base + D).natDegree ≤ M.natDegree ∧ B + m' ≤ M.natDegree + 1) ∨
        (M.natDegree < (Q * z_base + D).natDegree ∧
          (Q * z_base + D).natDegree + B + m' ≤ 2 * M.natDegree + 1) := by
      rw [hMd']
      by_cases hle : (Q * z_base + D).natDegree ≤ U.natDegree - 1
      · left; exact ⟨hle, by rcases hdeg_ok with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega⟩
      · right; exact ⟨by omega, by rcases hdeg_ok with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, h2⟩ <;> omega⟩
    obtain ⟨ε₀, hε₀, hcrt⟩ := genLam_single_crt_split_K (α := α) (β := β) (B := B) (m' := m')
      hαβ hbal hBm_pos hQm hQB (V := Polynomial.C c * M) (mul_ne_zero (Polynomial.C_ne_zero.mpr hc) hMm.ne_zero)
      (by rw [Polynomial.natDegree_C_mul hc]; exact hM1)
      (by rw [Polynomial.natDegree_C_mul hc]; exact hdeg_step1) (z_base := z_base) (E := D)
    have hlc_cM : (Polynomial.C c * M).leadingCoeff = c := by
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hMm.leadingCoeff, mul_one]
    have hM_eq : Polynomial.C (Polynomial.C c * M).leadingCoeff⁻¹ * (Polynomial.C c * M) = M := by
      rw [hlc_cM, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
    have hΛ_eq : Polynomial.C (Polynomial.C c * M).leadingCoeff⁻¹ * Q = Λ := by
      rw [hlc_cM]; dsimp only [Λ]; rw [ite_eq_left hXU]
    have hcaff_eq : splitPairK (Polynomial.C (Polynomial.C c * M).leadingCoeff⁻¹ * (Q * z_base + D)) = c_aff := by
      rw [hlc_cM]; dsimp only [c_aff]; rw [ite_eq_left hXU]
    refine ⟨-ε₀, by rw [abs_neg, hε₀], fun x hx => ?_⟩
    have hstar := muK_tdual_star_dvd_K hXU hcinv (G := U) (F₁ := Q * (z_base + frobNormMapK x)) (w := D)
    by_cases hXV : Polynomial.X ∣ Q * (z_base + frobNormMapK x) + D
    · rw [hstar, ite_eq_left hXV, ite_eq_left ⟨hXU, hXV⟩, mul_zero, zero_mul, zero_mul]
    · rw [hstar, ite_eq_right hXV, ite_eq_right (fun h => hXV h.2), mul_one]
      have hUdiv : Polynomial.C c⁻¹ * (U /ₘ Polynomial.X) = M := by
        dsimp only [M, tdualModK]; rw [ite_eq_left hXU]
      have halg : (Polynomial.C c⁻¹ * (Q * (z_base + frobNormMapK x)) + Polynomial.C c⁻¹ * D) ^ 2 +
          Polynomial.X * (Polynomial.C c⁻¹ * (U /ₘ Polynomial.X)) ^ 2 =
          Polynomial.C (c⁻¹ ^ 2) *
            ((Q * (z_base + frobNormMapK x) + D) ^ 2 + Polynomial.X * (Polynomial.C c * M) ^ 2) := by
        rw [hUdiv, map_pow, mul_pow, ← Polynomial.C_pow]
        have hcc : Polynomial.C (c⁻¹ ^ 2) * Polynomial.C (c ^ 2) = 1 := by
          rw [← map_mul, ← mul_pow, inv_mul_cancel₀ hc, one_pow, map_one]
        calc _ = Polynomial.C (c⁻¹ ^ 2) * (Q * (z_base + frobNormMapK x) + D) ^ 2 +
              Polynomial.X * M ^ 2 := by rw [map_pow]; ring
          _ = Polynomial.C (c⁻¹ ^ 2) * (Q * (z_base + frobNormMapK x) + D) ^ 2 +
              (Polynomial.C (c⁻¹ ^ 2) * Polynomial.C (c ^ 2)) * (Polynomial.X * M ^ 2) := by rw [hcc, one_mul]
          _ = _ := by simp only [Polynomial.C_pow]; ring
      rw [halg, muK_C_mul (pow_ne_zero 2 hcinv), hcrt x hx, hM_eq, hΛ_eq, hcaff_eq]
      ring
  · -- Case `¬ X ∣ U`: `M = C c⁻¹ * U` of degree `U.natDegree`, multiplier `X * Q` of degree `B + 1`
    have hMd' : M.natDegree = U.natDegree := by rw [hMd, ite_eq_right hXU]
    have hXQm : (Polynomial.X * Q).Monic := Polynomial.monic_X.mul hQm
    have hXQd : (Polynomial.X * Q).natDegree = B + 1 := by
      rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hQm.ne_zero, Polynomial.natDegree_X, hQB]; ring
    have hdeg_XD : (Polynomial.X * Q * z_base + Polynomial.X * D).natDegree ≤ (Q * z_base + D).natDegree + 1 := by
      rw [show Polynomial.X * Q * z_base + Polynomial.X * D = Polynomial.X * (Q * z_base + D) by ring]
      exact Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_X]; omega)
    have hdeg_step2 :
        ((Polynomial.X * Q * z_base + Polynomial.X * D).natDegree ≤ U.natDegree ∧ (B + 1) + m' ≤ U.natDegree + 1) ∨
        (U.natDegree < (Polynomial.X * Q * z_base + Polynomial.X * D).natDegree ∧
          (Polynomial.X * Q * z_base + Polynomial.X * D).natDegree + (B + 1) + m' ≤ 2 * U.natDegree + 1) := by
      by_cases hle : (Polynomial.X * Q * z_base + Polynomial.X * D).natDegree ≤ U.natDegree
      · left; exact ⟨hle, by rcases hdeg_ok with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega⟩
      · right; exact ⟨by omega, by rcases hdeg_ok with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, h2⟩ <;> omega⟩
    obtain ⟨ε₀, hε₀, hcrt⟩ := genLam_single_crt_split_K (α := α) (β := β) (B := B + 1) (m' := m')
      hαβ hbal (by omega) hXQm hXQd (V := U) hU0 (by omega) hdeg_step2 (z_base := z_base) (E := Polynomial.X * D)
    have hM_eq : Polynomial.C c⁻¹ * U = M := by dsimp only [M, tdualModK]; rw [ite_eq_right hXU]
    have hΛ_eq : Polynomial.C c⁻¹ * (Polynomial.X * Q) = Λ := by
      dsimp only [Λ]; rw [ite_eq_right hXU]; ring
    have hcaff_eq : splitPairK (Polynomial.C c⁻¹ * (Polynomial.X * Q * z_base + Polynomial.X * D)) = c_aff := by
      dsimp only [c_aff]; rw [ite_eq_right hXU]; congr 1; ring
    refine ⟨-ε₀, by rw [abs_neg, hε₀], fun x hx => ?_⟩
    rw [ite_eq_right (fun h => hXU h.1), mul_one]
    have hsharp := muK_tdual_sharp_K hXU hcinv (G := U) (F₁ := Q * (z_base + frobNormMapK x)) (w := D)
    rw [hsharp]
    have halg : (Polynomial.C c⁻¹ * Polynomial.X * (Q * (z_base + frobNormMapK x)) +
        Polynomial.C c⁻¹ * Polynomial.X * D) ^ 2 + Polynomial.X * (Polynomial.C c⁻¹ * U) ^ 2 =
        Polynomial.C (c⁻¹ ^ 2) *
          ((Polynomial.X * Q * (z_base + frobNormMapK x) + Polynomial.X * D) ^ 2 + Polynomial.X * U ^ 2) := by
      rw [map_pow]; ring
    rw [halg, muK_C_mul (pow_ne_zero 2 hcinv), hcrt x hx, hM_eq, hΛ_eq, hcaff_eq]
    ring

/-! ## Section 5: Unified Multi-Conductor General-Λ Sub-Box VdC Bound & Bad-Modulus Builders -/

private theorem chiProdK_genLam_mul (compLam : K[X] → K[X]) (compCaff : K[X] → K[X] × K[X])
    (compM : K[X] → K[X]) (compU : K[X] → Finset K[X]) {A B : K[X]}
    (hA : A ≠ 0) (hB : B ≠ 0) (hcop : IsCoprime A B) (x : K[X] × K[X]) :
    chiProdK_genLam compLam compCaff compM compU (A * B) x =
      chiProdK_genLam compLam compCaff compM compU A x *
        chiProdK_genLam compLam compCaff compM compU B x := by
  unfold chiProdK_genLam
  have hdisj : Disjoint (irredSuppK A) (irredSuppK B) := by
    rw [Finset.disjoint_left]; intro P hPA hPB
    exact (prime_of_mem_irredSuppK hPA).not_isUnit (hcop.isUnit_of_dvd'
      ((dvd_iff_multK_pos (monic_of_mem_irredSuppK hPA) (prime_of_mem_irredSuppK hPA) hA).mpr (multK_pos_of_mem_irredSuppK hPA))
      ((dvd_iff_multK_pos (monic_of_mem_irredSuppK hPA) (prime_of_mem_irredSuppK hPA) hB).mpr (multK_pos_of_mem_irredSuppK hPB)))
  have hunion : irredSuppK (A * B) = irredSuppK A ∪ irredSuppK B := by
    ext P; rw [mem_irredSuppK_iff (mul_ne_zero hA hB), Finset.mem_union, mem_irredSuppK_iff hA, mem_irredSuppK_iff hB]
    exact ⟨fun ⟨hPm, hIrr, hAB⟩ => ((UniqueFactorizationMonoid.irreducible_iff_prime.mp hIrr).dvd_or_dvd hAB).elim
      (fun h1 => Or.inl ⟨hPm, hIrr, h1⟩) (fun h2 => Or.inr ⟨hPm, hIrr, h2⟩),
      fun h => h.elim (fun ⟨hPm, hIrr, h1⟩ => ⟨hPm, hIrr, dvd_mul_of_dvd_left h1 B⟩)
        (fun ⟨hPm, hIrr, h2⟩ => ⟨hPm, hIrr, dvd_mul_of_dvd_right h2 A⟩)⟩
  rw [hunion, Finset.prod_union hdisj]

omit [Fintype K] [CharP K 2] in
private theorem list_prod_monic_33b {Bs : List K[X]} (h : ∀ B ∈ Bs, B.Monic) : Bs.prod.Monic := by
  induction Bs with
  | nil => exact Polynomial.monic_one
  | cons B rest ih => exact (h B List.mem_cons_self).mul (ih (fun C hC => h C (List.mem_cons_of_mem B hC)))

omit [Fintype K] [CharP K 2] in
private theorem list_prod_isCoprime_33b {Bs : List K[X]} {M : K[X]}
    (h : ∀ B ∈ Bs, IsCoprime B M) : IsCoprime Bs.prod M := by
  induction Bs with
  | nil => exact isCoprime_one_left
  | cons B rest ih => exact (h B List.mem_cons_self).mul_left (ih (fun C hC => h C (List.mem_cons_of_mem B hC)))

private theorem chiProdK_genLam_list_prod (compLam : K[X] → K[X]) (compCaff : K[X] → K[X] × K[X])
    (compM : K[X] → K[X]) (compU : K[X] → Finset K[X]) (Bs : List K[X]) (x : K[X] × K[X])
    (hmon : ∀ B ∈ Bs, B.Monic) (hpw : Bs.Pairwise IsCoprime) :
    chiProdK_genLam compLam compCaff compM compU Bs.prod x =
      (Bs.map (fun B => chiProdK_genLam compLam compCaff compM compU B x)).prod := by
  induction Bs with
  | nil => simp [chiProdK_genLam, irredSuppK]
  | cons B rest ih =>
    rcases List.pairwise_cons.mp hpw with ⟨hBrest, hpw_rest⟩
    have hrm : ∀ C ∈ rest, C.Monic := fun C hC => hmon C (List.mem_cons_of_mem B hC)
    have hcop_rest : IsCoprime B rest.prod := (list_prod_isCoprime_33b (fun C hC => (hBrest C hC).symm)).symm
    rw [List.prod_cons, List.map_cons, List.prod_cons,
      chiProdK_genLam_mul _ _ _ _ (hmon B List.mem_cons_self).ne_zero (list_prod_monic_33b hrm).ne_zero hcop_rest,
      ih hrm hpw_rest]

omit [Fintype K] [CharP K 2] in
private theorem squarefree_of_monic_prod_primes_33b (T : Finset K[X])
    (hmon : ∀ P ∈ T, P.Monic) (hpr : ∀ P ∈ T, Prime P) : Squarefree (∏ P ∈ T, P) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hcop : IsCoprime a (∏ P ∈ s, P) := IsCoprime.prod_right (fun P hP =>
      (hpr a (Finset.mem_insert_self a s)).irreducible.coprime_iff_not_dvd.mpr (fun hd =>
        ha ((monic_prime_dvd_prime_eq (hmon a (Finset.mem_insert_self a s)) (hmon P (Finset.mem_insert_of_mem hP))
          (hpr a (Finset.mem_insert_self a s)) (hpr P (Finset.mem_insert_of_mem hP)) hd) ▸ hP)))
    exact squarefree_mul_of_isCoprime hcop (hpr a (Finset.mem_insert_self a s)).irreducible.squarefree
      (ih (fun P hP => hmon P (Finset.mem_insert_of_mem hP)) (fun P hP => hpr P (Finset.mem_insert_of_mem hP)))

set_option maxHeartbeats 1600000 in
/-- **Unified Multi-Conductor General-Λ Sub-Box VdC Bound** (packages large primes into
`GenLamFibreSplitDataK` with singleton `compU P = {0}`, `L = 1`, and invokes
`Part32b2.genLam_vdc_avg_le_of_params_pow`). -/
theorem subBox_genLam_prod_avg_le_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M_cnt A E_A m mBox j₀ d_max : ℕ}
    (hM1 : 1 ≤ M_cnt) (hcard_ι : Fintype.card ι = M_cnt) (hm1 : 1 ≤ m)
    (hmBox48 : 48 ≤ mBox) (hj0_1 : 1 ≤ j₀) (hj0_mBox : j₀ ≤ mBox) (hdmax_le : d_max ≤ 2 * m)
    (hE : vdcExpThreshold (4 * M_cnt) A ≤ E_A)
    (hpack_fit : (4 * M_cnt + 1) * (m - mBox + j₀) ≤ m)
    (hW16 : ((2 : ℝ) ^ (3 * (4 * M_cnt) + 2) * (1 : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₀)
    (hqj0 : (qK K : ℝ) ^ (-(j₀ : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    (hqmb16 : (qK K : ℝ) ^ (-((mBox / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    {R : K[X]} (hRm : R.Monic) (hR_16 : mBox / 16 ≤ mBox - 2 * R.natDegree)
    (hR_half : 2 * R.natDegree ≤ mBox)
    (Mof : ι → K[X]) (Λof : ι → K[X]) (caffOf : ι → K[X] × K[X])
    (indOf : ι → (K[X] × K[X]) → ℤ)
    (hMm : ∀ i, (Mof i).Monic) (hMd : ∀ i, (Mof i).natDegree ≤ d_max)
    (hind_abs : ∀ i x, |indOf i x| ≤ 1)
    (hind_inv : ∀ i x t₁ t₂, indOf i (x.1 + R * t₁, x.2 + R * t₂) = indOf i x)
    (hsqfR : ∀ i, sqfullPartK (Mof i) ∣ R)
    (hgcdR : ∀ i j, i ≠ j → monicGcdK (Mof i) (Mof j) ∣ R)
    (hlam_nd : ∀ i, ∀ P ∈ irredSuppK (sqfreePartK (Mof i)), ¬ (P ∣ R) → ¬ (P ∣ Λof i))
    (hsmR : ∀ i, ∀ P ∈ irredSuppK (sqfreePartK (Mof i)), P.natDegree ≤ j₀ → P ∣ R)
    (hsum_ge : (mBox + 1) / 2 ≤
      ∑ P ∈ (Finset.univ : Finset ι).biUnion (fun i =>
        (irredSuppK (sqfreePartK (Mof i))).filter (fun P => ¬ (P ∣ R))), P.natDegree)
    (hno_top : ∀ i, ∀ P ∈ irredSuppK (sqfreePartK (Mof i)), ¬ (P ∣ R) →
      ¬ (mBox - j₀ ≤ P.natDegree ∧ P.natDegree ≤ d_max))
    (hno_mid : ∀ i, ∀ P ∈ irredSuppK (sqfreePartK (Mof i)), ¬ (P ∣ R) →
      ¬ ((mBox - j₀) / 2 ≤ P.natDegree ∧ P.natDegree ≤ (mBox + 1) / 2)) :
    let α := (mBox + 1) / 2
    let β := mBox / 2
    |(∑ x ∈ subBoxK α β 0,
        (∏ i : ι,
          (indOf i x * chiSingleHcanK (Mof i) 0 (genLamAffineK (Λof i) (caffOf i) x) *
            ∏ P ∈ irredSuppK (sqfreePartK (Mof i)),
              chiMultiPK_genLam (Λof i) (caffOf i) (Mof i) {0} P x) : ℝ))| /
      (qK K : ℝ) ^ mBox ≤
      vdcPowConst (4 * M_cnt) 1 (2 * M_cnt) / (m : ℝ) ^ A := by
  intro α β
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K))
  have hαβ : α + β = mBox := by dsimp only [α, β]; omega
  have hbal : α = β ∨ α = β + 1 := by dsimp only [α, β]; omega
  set S_lp : Finset K[X] := (Finset.univ : Finset ι).biUnion (fun i =>
    (irredSuppK (sqfreePartK (Mof i))).filter (fun P => ¬ (P ∣ R)))
  have hS_mon : ∀ P ∈ S_lp, P.Monic := fun _ hP => by obtain ⟨_, _, h⟩ := Finset.mem_biUnion.mp hP; exact monic_of_mem_irredSuppK (Finset.mem_filter.mp h).1
  have hS_pr : ∀ P ∈ S_lp, Prime P := fun _ hP => by obtain ⟨_, _, h⟩ := Finset.mem_biUnion.mp hP; exact prime_of_mem_irredSuppK (Finset.mem_filter.mp h).1
  have hS_nr : ∀ P ∈ S_lp, ¬ (P ∣ R) := fun _ hP => by obtain ⟨_, _, h⟩ := Finset.mem_biUnion.mp hP; exact (Finset.mem_filter.mp h).2
  have hS_gt : ∀ P ∈ S_lp, j₀ < P.natDegree := fun P hP => by
    obtain ⟨i, _, h⟩ := Finset.mem_biUnion.mp hP; obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h
    by_contra hle; push Not at hle; exact h2 (hsmR i P h1 hle)
  have hS_deg_le : ∀ P ∈ S_lp, P.natDegree ≤ d_max := fun P hP => by
    obtain ⟨i, _, h⟩ := Finset.mem_biUnion.mp hP
    exact (Polynomial.natDegree_le_of_dvd ((mem_irredSuppK_iff (hMm i).ne_zero).mp (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp h).1).1).2.2 (hMm i).ne_zero).trans (hMd i)
  have hS_no_top : ∀ P ∈ S_lp, ¬ (mBox - j₀ ≤ P.natDegree ∧ P.natDegree ≤ d_max) := fun P hP => by
    obtain ⟨i, _, h⟩ := Finset.mem_biUnion.mp hP; exact hno_top i P (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp h).2
  have hS_no_mid : ∀ P ∈ S_lp, ¬ ((mBox - j₀) / 2 ≤ P.natDegree ∧ P.natDegree ≤ (mBox + 1) / 2) := fun P hP => by
    obtain ⟨i, _, h⟩ := Finset.mem_biUnion.mp hP; exact hno_mid i P (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp h).2
  obtain ⟨T, hTsub, hTge, hTlt, hT1, hTcase⟩ :=
    exists_three_case_target_K (mBox := mBox) (K_gap := j₀) (m := d_max) (by omega) hj0_1 hsum_ge hS_deg_le hS_no_top hS_no_mid
  have hrest_cap : ∀ P ∈ S_lp \ T, P.natDegree + j₀ ≤ mBox := rest_cap_of_no_top_K le_rfl hj0_mBox hS_deg_le hS_no_top
  set Ps := (S_lp \ T).toList; set Bs := greedyBinPackK (mBox - j₀) Ps; set Qstar := ∏ P ∈ T, P
  have hPsmem : ∀ P ∈ Ps, P ∈ S_lp \ T := fun _ hP => Finset.mem_toList.mp hP
  have hPs_mon : ∀ P ∈ Ps, P.Monic := fun P hP => hS_mon P (Finset.mem_sdiff.mp (hPsmem P hP)).1
  have hPs_pr : ∀ P ∈ Ps, Prime P := fun P hP => hS_pr P (Finset.mem_sdiff.mp (hPsmem P hP)).1
  have hBs_mon : ∀ B ∈ Bs, B.Monic := greedyBinPackK_monic hPs_mon
  have hBs_pw : Bs.Pairwise IsCoprime := greedyBinPackK_pairwise_coprime hPs_mon hPs_pr (Finset.nodup_toList _)
  have hBpm : Bs.prod.Monic := list_prod_monic_33b hBs_mon
  have hQmon : Qstar.Monic := Polynomial.monic_prod_of_monic T _ (fun P hP => hS_mon P (hTsub hP))
  have hQdeg : Qstar.natDegree = ∑ P ∈ T, P.natDegree := Polynomial.natDegree_prod_of_monic T _ (fun P hP => hS_mon P (hTsub hP))
  have hQirred : irredSuppK Qstar = T := irredSuppK_prod_monic_primes T (fun P hP => ⟨hS_mon P (hTsub hP), hS_pr P (hTsub hP)⟩)
  have hBs_irred_sub : ∀ B ∈ Bs, ∀ P ∈ irredSuppK B, P ∈ S_lp \ T := fun B hB P hP =>
    hPsmem P (greedyBinPackK_irredSuppK_subset hPs_mon hPs_pr B hB P hP)
  have hBsQ : ∀ B ∈ Bs, IsCoprime B Qstar := greedyBinPackK_isCoprime_of_all (fun P hP => IsCoprime.prod_right (fun Q hQ =>
    (hPs_pr P hP).irreducible.coprime_iff_not_dvd.mpr (fun hd =>
      (Finset.mem_sdiff.mp (hPsmem P hP)).2 ((monic_prime_dvd_prime_eq (hPs_mon P hP) (hS_mon Q (hTsub hQ))
        (hPs_pr P hP) (hS_pr Q (hTsub hQ)) hd) ▸ hQ))))
  have hBs_prod_irred : irredSuppK (Bs.prod * Qstar) = S_lp := by
    have hBs_eq : Bs.prod = ∏ Q ∈ S_lp \ T, Q := by rw [greedyBinPackK_prod, ← Finset.prod_toList (S_lp \ T)]
    rw [hBs_eq, show (∏ Q ∈ S_lp \ T, Q) * Qstar = ∏ Q ∈ S_lp, Q by dsimp only [Qstar]; rw [Finset.prod_sdiff hTsub],
      irredSuppK_prod_monic_primes S_lp (fun Q hQ => ⟨hS_mon Q hQ, hS_pr Q hQ⟩)]
  have hdisj_i : ∀ i₁ ∈ (Finset.univ : Finset ι), ∀ i₂ ∈ (Finset.univ : Finset ι), i₁ ≠ i₂ →
      Disjoint ((irredSuppK (sqfreePartK (Mof i₁))).filter (fun P => ¬ (P ∣ R)))
               ((irredSuppK (sqfreePartK (Mof i₂))).filter (fun P => ¬ (P ∣ R))) := by
    intro i₁ _ i₂ _ hne; rw [Finset.disjoint_left]; intro P h1 h2
    exact (Finset.mem_filter.mp h1).2 (dvd_trans (dvd_monicGcdK (Or.inl (hMm i₁).ne_zero)
      ((mem_irredSuppK_iff (hMm i₁).ne_zero).mp (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp h1).1).1).2.2
      ((mem_irredSuppK_iff (hMm i₂).ne_zero).mp (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp h2).1).1).2.2) (hgcdR i₁ i₂ hne))
  obtain ⟨i0⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
  let idxOf : K[X] → ι := fun P =>
    if hex : ∃ i : ι, P ∈ irredSuppK (sqfreePartK (Mof i)) ∧ ¬ (P ∣ R) then Classical.choose hex else i0
  have hidx_eq : ∀ i : ι, ∀ P ∈ (irredSuppK (sqfreePartK (Mof i))).filter (fun P => ¬ (P ∣ R)), idxOf P = i := fun i P hP => by
    have hex : ∃ j : ι, P ∈ irredSuppK (sqfreePartK (Mof j)) ∧ ¬ (P ∣ R) := ⟨i, (Finset.mem_filter.mp hP).1, (Finset.mem_filter.mp hP).2⟩
    have hch : idxOf P = Classical.choose hex := by dsimp only [idxOf]; rw [dite_eq_left hex]
    rw [hch]; by_contra hne
    exact Finset.disjoint_left.mp (hdisj_i _ (Finset.mem_univ _) i (Finset.mem_univ _) hne)
      (Finset.mem_filter.mpr (Classical.choose_spec hex)) hP
  let compLam : K[X] → K[X] := fun P => Λof (idxOf P)
  let compCaff : K[X] → K[X] × K[X] := fun P => caffOf (idxOf P)
  let compM : K[X] → K[X] := fun P => Mof (idxOf P)
  let compU : K[X] → Finset K[X] := fun _ => {0}
  let fR : (K[X] × K[X]) → ℤ := fun x =>
    ∏ i : ι, (indOf i x * chiSingleHcanK (Mof i) 0 (genLamAffineK (Λof i) (caffOf i) x) *
      ∏ P ∈ (irredSuppK (sqfreePartK (Mof i))).filter (fun P => P ∣ R),
        chiMultiPK_genLam (Λof i) (caffOf i) (Mof i) {0} P x)
  have hfR_abs : ∀ x, |fR x| ≤ 1 := fun x => by
    dsimp only [fR]; rw [Finset.abs_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => ?_)).trans_eq Finset.prod_const_one
    rw [abs_mul, abs_mul, Finset.abs_prod]
    have h1 := hind_abs i x; have h2 := abs_chiSingleHcanK_le_one (Mof i) 0 (genLamAffineK (Λof i) (caffOf i) x)
    have h3 : (∏ P ∈ (irredSuppK (sqfreePartK (Mof i))).filter (fun P => P ∣ R),
        |chiMultiPK_genLam (Λof i) (caffOf i) (Mof i) {0} P x|) ≤ 1 :=
      (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun _ _ => abs_chiMultiPK_genLam_le_one _ _ _ _ _ _)).trans_eq Finset.prod_const_one
    have h12 : |indOf i x| * |chiSingleHcanK (Mof i) 0 (genLamAffineK (Λof i) (caffOf i) x)| ≤ 1 := by
      nlinarith [abs_nonneg (indOf i x), abs_nonneg (chiSingleHcanK (Mof i) 0 (genLamAffineK (Λof i) (caffOf i) x))]
    nlinarith [mul_nonneg (abs_nonneg (indOf i x)) (abs_nonneg (chiSingleHcanK (Mof i) 0 (genLamAffineK (Λof i) (caffOf i) x))),
      Finset.prod_nonneg (s := (irredSuppK (sqfreePartK (Mof i))).filter (fun P => P ∣ R))
        (fun P _ => abs_nonneg (chiMultiPK_genLam (Λof i) (caffOf i) (Mof i) {0} P x))]
  have hfR_inv : ∀ x t₁ t₂, fR (x.1 + R * t₁, x.2 + R * t₂) = fR x := fun x t₁ t₂ => by
    dsimp only [fR]; refine Finset.prod_congr rfl (fun i _ => ?_)
    have hshift : genLamAffineK (Λof i) (caffOf i) (x.1 + R * t₁, x.2 + R * t₂) =
        genLamAffineK (Λof i) (caffOf i) x + (R * (genLamLinearK (Λof i) (t₁, t₂)).1, R * (genLamLinearK (Λof i) (t₁, t₂)).2) := by
      have hx : (x.1 + R * t₁, x.2 + R * t₂) = x + (R * t₁, R * t₂) := by ext <;> rfl
      rw [hx, genLamAffineK_add, genLamLinearK_smul (δ := (t₁, t₂))]
    rw [hind_inv i x t₁ t₂, hshift, chiSingleHcanK_periodic (hsqfR i) _ _ (dvd_mul_right R _) (dvd_mul_right R _)]
    congr 1; refine Finset.prod_congr rfl (fun P hP => ?_)
    have hPR := (Finset.mem_filter.mp hP).2; have hPm := monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1
    rw [chiMultiPK_genLam_modByMonic _ _ _ _ hPm, chiMultiPK_genLam_modByMonic _ _ _ _ hPm x]
    congr 1; apply Prod.ext
    · dsimp only; rw [Polynomial.add_modByMonic, (Polynomial.modByMonic_eq_zero_iff_dvd hPm).mpr (dvd_mul_of_dvd_left hPR t₁), add_zero]
    · dsimp only; rw [Polynomial.add_modByMonic, (Polynomial.modByMonic_eq_zero_iff_dvd hPm).mpr (dvd_mul_of_dvd_left hPR t₂), add_zero]
  let data : GenLamFibreSplitDataK K := {
    α := α, β := β, hbal := hbal, x₀ := 0, L := 1, t := Bs.length, j₀ := j₀,
    R := R, B := fun r => Bs[r.1], Qstar := Qstar, fR := fR,
    compLam := compLam, compCaff := compCaff, compM := compM, compU := compU,
    hRm := hRm, hRdegA := by omega, hRdegB := by omega, hfR_abs := hfR_abs, hfR_inv := hfR_inv,
    hBm := fun r => hBs_mon _ (List.getElem_mem r.2),
    hBdeg := fun r => by
      rw [hαβ]; have := greedyBinPackK_cap hPs_mon (fun P hP => by have := hrest_cap P (hPsmem P hP); omega) _ (List.getElem_mem r.2); omega,
    hQmon := hQmon, hQsqf := squarefree_of_monic_prod_primes_33b T (fun P hP => hS_mon P (hTsub hP)) (fun P hP => hS_pr P (hTsub hP)),
    hQdegA := by rw [hQdeg]; exact hTge, hQdegB := by rw [hQdeg]; omega,
    hQdeg_lt := by rw [hαβ, hQdeg]; exact hTlt, hQdeg1 := by rw [hQdeg]; exact hT1,
    hcopRQ := IsCoprime.prod_right (fun P hP => ((hS_pr P (hTsub hP)).irreducible.coprime_iff_not_dvd.mpr (hS_nr P (hTsub hP))).symm),
    hcopBQ := fun r => hBsQ _ (List.getElem_mem r.2),
    hQ_lam := fun P hP => by
      rw [hQirred] at hP; obtain ⟨i, _, hPm⟩ := Finset.mem_biUnion.mp (hTsub hP)
      dsimp only [compLam]; rw [hidx_eq i P hPm]; exact hlam_nd i P (Finset.mem_filter.mp hPm).1 (Finset.mem_filter.mp hPm).2,
    hB_lam := fun r P hP => by
      obtain ⟨i, _, hPm⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp (hBs_irred_sub _ (List.getElem_mem r.2) P hP)).1
      dsimp only [compLam]; rw [hidx_eq i P hPm]; exact hlam_nd i P (Finset.mem_filter.mp hPm).1 (Finset.mem_filter.mp hPm).2,
    hQ_good := fun P hP => by
      rw [hQirred] at hP; have hPS := hTsub hP; obtain ⟨i, _, hPm⟩ := Finset.mem_biUnion.mp hPS
      dsimp only [compM, compU]; rw [hidx_eq i P hPm]
      have hPsf := mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hPm).1
      have hPmon := monic_of_mem_irredSuppK hPsf.1; have hPpr := prime_of_mem_irredSuppK hPsf.1
      exact ⟨(dvd_iff_multK_pos hPmon hPpr (hMm i).ne_zero).mpr (multK_pos_of_mem_irredSuppK hPsf.1),
        fun h2 => by have := (pow_dvd_iff_multK_le hPmon hPpr (hMm i).ne_zero 2).mp h2; omega,
        hS_gt P hPS, Finset.singleton_nonempty 0, by simp,
        fun u₁ hu₁ u₂ hu₂ hne => absurd (by rw [Finset.mem_singleton.mp hu₁, Finset.mem_singleton.mp hu₂]) hne⟩,
    hB_U := fun _ _ _ => by simp [compU] }
  have hsum_eq : (∑ x ∈ subBoxK α β 0,
      (∏ i : ι, (indOf i x * chiSingleHcanK (Mof i) 0 (genLamAffineK (Λof i) (caffOf i) x) *
        ∏ P ∈ irredSuppK (sqfreePartK (Mof i)), chiMultiPK_genLam (Λof i) (caffOf i) (Mof i) {0} P x) : ℝ)) =
      (subBoxSumK_genLam data : ℝ) := by
    unfold subBoxSumK_genLam; rw [Int.cast_sum]; refine Finset.sum_congr rfl (fun x _ => ?_)
    have hpt : (∏ i : ι, (indOf i x * chiSingleHcanK (Mof i) 0 (genLamAffineK (Λof i) (caffOf i) x) *
        ∏ P ∈ irredSuppK (sqfreePartK (Mof i)), chiMultiPK_genLam (Λof i) (caffOf i) (Mof i) {0} P x)) =
        fR x * (∏ r : Fin Bs.length, chiProdK_genLam compLam compCaff compM compU (Bs[r.1]) x) *
          chiProdK_genLam compLam compCaff compM compU Qstar x := by
      have hsplit_i : ∀ i : ι, indOf i x * chiSingleHcanK (Mof i) 0 (genLamAffineK (Λof i) (caffOf i) x) *
          (∏ P ∈ irredSuppK (sqfreePartK (Mof i)), chiMultiPK_genLam (Λof i) (caffOf i) (Mof i) {0} P x) =
          (indOf i x * chiSingleHcanK (Mof i) 0 (genLamAffineK (Λof i) (caffOf i) x) *
            ∏ P ∈ (irredSuppK (sqfreePartK (Mof i))).filter (fun P => P ∣ R), chiMultiPK_genLam (Λof i) (caffOf i) (Mof i) {0} P x) *
          (∏ P ∈ (irredSuppK (sqfreePartK (Mof i))).filter (fun P => ¬ (P ∣ R)), chiMultiPK_genLam (Λof i) (caffOf i) (Mof i) {0} P x) :=
        fun i => by rw [← Finset.prod_filter_mul_prod_filter_not (irredSuppK (sqfreePartK (Mof i))) (fun P => P ∣ R)]; ring
      rw [Finset.prod_congr rfl (fun i _ => hsplit_i i), Finset.prod_mul_distrib]
      have h1 : (∏ i : ι, ∏ P ∈ (irredSuppK (sqfreePartK (Mof i))).filter (fun P => ¬ (P ∣ R)),
            chiMultiPK_genLam (Λof i) (caffOf i) (Mof i) {0} P x) =
          chiProdK_genLam compLam compCaff compM compU (Bs.prod * Qstar) x := by
        unfold chiProdK_genLam; rw [hBs_prod_irred, Finset.prod_biUnion hdisj_i]
        exact Finset.prod_congr rfl (fun i _ => Finset.prod_congr rfl (fun P hP => by dsimp only [compLam, compCaff, compM, compU]; rw [hidx_eq i P hP]))
      rw [h1, chiProdK_genLam_mul _ _ _ _ hBpm.ne_zero hQmon.ne_zero (list_prod_isCoprime_33b hBsQ),
        chiProdK_genLam_list_prod _ _ _ _ _ x hBs_mon hBs_pw]
      have hlist : (Bs.map (fun B => chiProdK_genLam compLam compCaff compM compU B x)).prod =
          ∏ r : Fin Bs.length, chiProdK_genLam compLam compCaff compM compU (Bs[r.1]) x := by
        rw [← List.prod_ofFn]; congr 1; exact List.ext_getElem (by simp) (fun _ _ _ => by simp)
      rw [hlist]; dsimp only [fR]; ring
    exact_mod_cast hpt
  rw [hsum_eq]
  have hS_sum_le : (∑ P ∈ S_lp, P.natDegree) ≤ (2 * M_cnt) * m := by
    have hbi_le : ∀ (s : Finset ι) (t : ι → Finset K[X]), (∑ P ∈ s.biUnion t, P.natDegree) ≤ ∑ i ∈ s, ∑ P ∈ t i, P.natDegree := by
      intro s t; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := Polynomial.natDegree); omega
    calc ∑ P ∈ S_lp, P.natDegree ≤ ∑ i : ι, ∑ P ∈ (irredSuppK (sqfreePartK (Mof i))).filter (fun P => ¬ (P ∣ R)), P.natDegree := hbi_le _ _
      _ ≤ ∑ i : ι, d_max := Finset.sum_le_sum (fun i _ => (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans (by
            have hprod_dvd : (∏ P ∈ irredSuppK (sqfreePartK (Mof i)), P) ∣ Mof i :=
              dvd_trans ((prod_monic_primes_dvd_iff_K (fun _ hP => monic_of_mem_irredSuppK hP)
                (fun _ hP => prime_of_mem_irredSuppK hP) _).mpr
                (fun P hP => ((mem_irredSuppK_iff (sqfreePartK_monic _).ne_zero).mp hP).2.2))
                ⟨sqfullPartK (Mof i), monic_eq_sqfreePartK_mul_sqfullPartK (hMm i)⟩
            rw [← Polynomial.natDegree_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK hP)]
            exact (Polynomial.natDegree_le_of_dvd hprod_dvd (hMm i).ne_zero).trans (hMd i)))
      _ = M_cnt * d_max := by rw [Finset.sum_const, Finset.card_univ, hcard_ι, smul_eq_mul]
      _ ≤ (2 * M_cnt) * m := by nlinarith
  have ht_le : data.t ≤ 4 * M_cnt := by
    have hlen := card_greedyBinPackK_le_two_mul_M (M_cnt := 2 * M_cnt) (by omega) hTsub hj0_mBox hS_mon hS_sum_le hTge
      (by simpa [show 2 * (2 * M_cnt) + 1 = 4 * M_cnt + 1 by ring] using hpack_fit)
    change Bs.length ≤ 4 * M_cnt; dsimp only [Bs, Ps]; omega
  have hωm : data.omegaStar ≤ (2 * M_cnt) * m := by
    unfold GenLamFibreSplitDataK.omegaStar; rw [hQirred]
    calc T.card = ∑ _P ∈ T, 1 := by simp
      _ ≤ ∑ P ∈ T, P.natDegree := Finset.sum_le_sum (fun P hP => Irreducible.natDegree_pos (hS_pr P (hTsub hP)).irreducible)
      _ ≤ ∑ P ∈ S_lp, P.natDegree := Finset.sum_le_sum_of_subset hTsub
      _ ≤ (2 * M_cnt) * m := hS_sum_le
  have hRterm : (qK K : ℝ) ^ (-((data.mBox - 2 * data.R.natDegree : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)) := by
    refine le_trans ?_ hqmb16
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (by change mBox / 16 ≤ α + β - 2 * R.natDegree; omega))
  have hbranch :
      (data.omegaStar ≤ 2 ∧ j₀ ≤ data.mBox - data.Qstar.natDegree ∧ (qK K : ℝ) ^ (-(j₀ : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ))) ∨
      (data.omegaStar * data.j₀ ≤ data.mBox ∧ 48 ≤ data.mBox ∧ data.mBox / 6 - 1 ≤ data.mBox - data.Qstar.natDegree ∧
        ((2 : ℝ) ^ (3 * (4 * M_cnt) + 2) * (data.L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ data.j₀ ∧
        (qK K : ℝ) ^ (-((data.mBox / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ))) := by
    rcases hTcase with ⟨hTc, hTgap⟩ | hT56
    · exact Or.inl ⟨by unfold GenLamFibreSplitDataK.omegaStar; rw [hQirred]; exact hTc,
        by change j₀ ≤ α + β - Qstar.natDegree; rw [hQdeg]; omega, hqj0⟩
    · right
      have hωj : data.omegaStar * data.j₀ ≤ data.mBox := by
        unfold GenLamFibreSplitDataK.omegaStar; rw [hQirred]; change T.card * j₀ ≤ α + β
        have : T.card * j₀ ≤ ∑ P ∈ T, P.natDegree := by
          rw [← smul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum (fun P hP => le_of_lt (hS_gt P (hTsub hP)))
        omega
      exact ⟨hωj, by change 48 ≤ α + β; omega, by change (α + β) / 6 - 1 ≤ α + β - Qstar.natDegree; rw [hQdeg]; omega,
        by simpa [data] using hW16, by simpa [data, GenLamFibreSplitDataK.mBox, hαβ] using hqmb16⟩
  have hvdc := genLam_vdc_avg_le_of_params_pow (t_max := 4 * M_cnt) (M_cnt := 2 * M_cnt) (A := A) (E_A := E_A)
    (m := m) (K_gap := j₀) data le_rfl (by omega) hm1 ht_le hE
    ((sum_irredSuppK_greedyBinPackK_le hS_mon).trans hS_sum_le)
    (fun r P hP => hS_gt P (Finset.mem_sdiff.mp (hBs_irred_sub _ (List.getElem_mem r.2) P hP)).1)
    hωm (by change 2 * R.natDegree ≤ α + β; omega) hqj0 hRterm hbranch
  simpa [data, GenLamFibreSplitDataK.mBox, hαβ] using hvdc

/-- Bad-modulus builder absorbing `X`, `Q₁`, `Q₂`, pairwise gcds, squarefull parts, and `j₀`-smooth parts. -/
noncomputable def buildBadModK {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q₁ Q₂ : K[X]) (j₀ : ℕ) (Mof : ι → K[X]) : K[X] :=
  Polynomial.X * Q₁ * Q₂ *
    (∏ p ∈ ((Finset.univ : Finset ι) ×ˢ (Finset.univ : Finset ι)).filter (fun p => p.1 ≠ p.2),
      monicGcdK (Mof p.1) (Mof p.2)) *
    (∏ i : ι, sqfullPartK (Mof i)) *
    (∏ i : ι, j0SmoothSqfK j₀ (Mof i))

omit [Fintype K] [CharP K 2] in
theorem buildBadModK_monic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q₁ Q₂ : K[X]} (hQ1m : Q₁.Monic) (hQ2m : Q₂.Monic) (j₀ : ℕ) (Mof : ι → K[X]) :
    (buildBadModK Q₁ Q₂ j₀ Mof).Monic :=
  (((((Polynomial.monic_X.mul hQ1m).mul hQ2m).mul
    (Polynomial.monic_prod_of_monic _ _ (fun _ _ => monicGcdK_monic _ _))).mul
    (Polynomial.monic_prod_of_monic _ _ (fun _ _ => sqfullPartK_monic _))).mul
    (Polynomial.monic_prod_of_monic _ _ (fun _ _ =>
      Polynomial.monic_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1))))

omit [Fintype K] [CharP K 2] in
theorem buildBadModK_natDegree_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M_cnt B j₀ hstar D₀ D_gcd : ℕ} (hcard : Fintype.card ι = M_cnt)
    {Q₁ Q₂ : K[X]} (hQ1m : Q₁.Monic) (hQ2m : Q₂.Monic) (hQ1B : Q₁.natDegree = B) (hQ2B : Q₂.natDegree = B)
    (Mof : ι → K[X])
    (hgcd : ∀ i j, i ≠ j → (monicGcdK (Mof i) (Mof j)).natDegree ≤ D_gcd)
    (hsqf : ∀ i, (sqfullPartK (Mof i)).natDegree ≤ hstar)
    (hsm : ∀ i, (j0SmoothSqfK j₀ (Mof i)).natDegree ≤ D₀) :
    (buildBadModK Q₁ Q₂ j₀ Mof).natDegree ≤ 1 + 2 * B + M_cnt ^ 2 * D_gcd + M_cnt * hstar + M_cnt * D₀ := by
  unfold buildBadModK
  have h1 : (Polynomial.X * Q₁ * Q₂).natDegree = 1 + 2 * B := by
    rw [Polynomial.natDegree_mul (Polynomial.monic_X.mul hQ1m).ne_zero hQ2m.ne_zero,
      Polynomial.natDegree_mul Polynomial.X_ne_zero hQ1m.ne_zero, Polynomial.natDegree_X, hQ1B, hQ2B]; ring
  have h2 : (∏ p ∈ ((Finset.univ : Finset ι) ×ˢ (Finset.univ : Finset ι)).filter (fun p => p.1 ≠ p.2),
      monicGcdK (Mof p.1) (Mof p.2)).natDegree ≤ M_cnt ^ 2 * D_gcd := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => monicGcdK_monic _ _)]
    calc _ ≤ (((Finset.univ : Finset ι) ×ˢ (Finset.univ : Finset ι)).filter (fun p => p.1 ≠ p.2)).card * D_gcd :=
          (Finset.sum_le_sum (fun p hp => hgcd p.1 p.2 (Finset.mem_filter.mp hp).2)).trans_eq (by rw [Finset.sum_const, smul_eq_mul])
      _ ≤ M_cnt ^ 2 * D_gcd := Nat.mul_le_mul_right D_gcd ((Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
          (by rw [Finset.card_product, Finset.card_univ, hcard, sq]))
  have h3 : (∏ i : ι, sqfullPartK (Mof i)).natDegree ≤ M_cnt * hstar := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => sqfullPartK_monic _)]
    exact (Finset.sum_le_sum (fun i _ => hsqf i)).trans_eq (by rw [Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul])
  have h4 : (∏ i : ι, j0SmoothSqfK j₀ (Mof i)).natDegree ≤ M_cnt * D₀ := by
    have hjm : ∀ i : ι, (j0SmoothSqfK j₀ (Mof i)).Monic := fun i =>
      Polynomial.monic_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => hjm i)]
    exact (Finset.sum_le_sum (fun i _ => hsm i)).trans_eq (by rw [Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul])
  have ha := Polynomial.natDegree_mul_le (p := Polynomial.X * Q₁ * Q₂ *
    (∏ p ∈ ((Finset.univ : Finset ι) ×ˢ (Finset.univ : Finset ι)).filter (fun p => p.1 ≠ p.2), monicGcdK (Mof p.1) (Mof p.2)) *
    (∏ i : ι, sqfullPartK (Mof i))) (q := ∏ i : ι, j0SmoothSqfK j₀ (Mof i))
  have hb := Polynomial.natDegree_mul_le (p := Polynomial.X * Q₁ * Q₂ *
    (∏ p ∈ ((Finset.univ : Finset ι) ×ˢ (Finset.univ : Finset ι)).filter (fun p => p.1 ≠ p.2), monicGcdK (Mof p.1) (Mof p.2)))
    (q := ∏ i : ι, sqfullPartK (Mof i))
  have hc := Polynomial.natDegree_mul_le (p := Polynomial.X * Q₁ * Q₂)
    (q := ∏ p ∈ ((Finset.univ : Finset ι) ×ˢ (Finset.univ : Finset ι)).filter (fun p => p.1 ≠ p.2), monicGcdK (Mof p.1) (Mof p.2))
  omega

omit [Fintype K] [CharP K 2] in
/-- Lower bound on the total degree of large primes not dividing `R` from a single conductor `M₀`. -/
theorem large_primes_deg_ge_of_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : K[X]} (hRm : R.Monic) (Mof : ι → K[X]) (i₀ : ι) (hM0m : (Mof i₀).Monic) :
    (Mof i₀).natDegree - (sqfullPartK (Mof i₀)).natDegree - R.natDegree ≤
      ∑ P ∈ (Finset.univ : Finset ι).biUnion (fun i =>
        (irredSuppK (sqfreePartK (Mof i))).filter (fun P => ¬ (P ∣ R))), P.natDegree := by
  set S₀ := irredSuppK (sqfreePartK (Mof i₀))
  have hsub : S₀.filter (fun P => ¬ (P ∣ R)) ⊆
      (Finset.univ : Finset ι).biUnion (fun i => (irredSuppK (sqfreePartK (Mof i))).filter (fun P => ¬ (P ∣ R))) :=
    fun _ hP => Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ i₀, hP⟩
  have hR_part : (∑ P ∈ S₀.filter (fun P => P ∣ R), P.natDegree) ≤ R.natDegree := by
    have hmon : ∀ P ∈ S₀.filter (fun P => P ∣ R), P.Monic := fun _ hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1
    have hpr : ∀ P ∈ S₀.filter (fun P => P ∣ R), Prime P := fun _ hP => prime_of_mem_irredSuppK (Finset.mem_filter.mp hP).1
    rw [← Polynomial.natDegree_prod_of_monic _ _ hmon]
    exact Polynomial.natDegree_le_of_dvd ((prod_monic_primes_dvd_iff_K hmon hpr R).mpr (fun _ hP => (Finset.mem_filter.mp hP).2)) hRm.ne_zero
  have hsqf_deg : (sqfreePartK (Mof i₀)).natDegree = ∑ P ∈ S₀, P.natDegree := by
    have h1 : sqfreePartK (Mof i₀) = ∏ P ∈ S₀, P := by unfold sqfreePartK; congr 1; ext P; rw [mem_irredSuppK_sqfreePartK, Finset.mem_filter]
    rw [h1]; exact Polynomial.natDegree_prod_of_monic S₀ _ (fun _ hP => monic_of_mem_irredSuppK hP)
  have htot_M : (Mof i₀).natDegree = (sqfreePartK (Mof i₀)).natDegree + (sqfullPartK (Mof i₀)).natDegree := by
    conv_lhs => rw [monic_eq_sqfreePartK_mul_sqfullPartK hM0m]
    exact Polynomial.natDegree_mul (sqfreePartK_monic _).ne_zero (sqfullPartK_monic _).ne_zero
  have hsplit := Finset.sum_filter_add_sum_filter_not S₀ (fun P => P ∣ R) Polynomial.natDegree
  have hmono := Finset.sum_le_sum_of_subset (f := Polynomial.natDegree) hsub
  omega

end GeneralChar2Field

end SuperPolyChar2.Part33b

