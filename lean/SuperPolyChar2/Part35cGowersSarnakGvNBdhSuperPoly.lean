/-
Released under the MIT license.
Depends on upstream `Char2Chowla` (MIT license).
-/
import SuperPolyChar2.Part35c1GowersAndANFSarnakSuperPoly

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 35c: Super-Polynomial Level-1 BDH Variance & Exact Single-`μ` Asymptotic over Every `𝔽_{2^r}[X]`

Completes the Frontier 5A-2 suite (re-exporting `Part35c1`'s all-order Gowers `U^s`, all-degree
ANF Sarnak, and finite-complexity Generalized von Neumann theorems in `SuperPolyChar2.Part35`) by
formalizing the Level-1 Barban–Davenport–Halberstam (BDH) variance over **every** finite
characteristic-2 field `K = 𝔽_{2^r}` (`q = 2^r ≥ 2`, zero Weil RH):

1. **General-`K` BDH Variance & Exact Identity (`§1`)**:
   - `meanSqProdMuK`, `monicDivisorCountK`, `shiftCorrK`, `bdhVarianceK`,
   - `bdh_variance_exact_identity_K`:
     `V_BDH(n, D) = q^{D - n} E[f_h²] + q^{-n} ∑_{H ∈ V_n \ {0}} τ_D(H) C_f(H)`.
2. **Exact Squarefree Density over `𝔽_{2^r}[X]` (`§2`)**:
   - Unique monic `F = S² · G` factorization (`sqRootPartK`, `sqfKernelK`),
   - `card_squarefree_monicDegK`: `#{F ∈ M_n : Squarefree F} = q^n - q^{n-1}` (`n ≥ 2`),
   - `meanSqProdMuK_single_eq`: `meanSqProdMuK K (fun _ : Fin 1 => 0) n = 1 - 1 / q` (`n ≥ 2`).
3. **Super-Polynomial & Arbitrary-Polynomial Level-1 BDH Theorems (`§3`)**:
   - `thm_arbitrary_poly_bdh_variance_Fq`, `thm_superpoly_bdh_variance_Fq`,
     `thm_superpoly_bdh_variance_F2`:
     `bdhVarianceK K h n D ≤ (1 + L²) q^{D - n} + C exp(-c (log n)(log log n))` for all `c < 1 / log 2`.
   - `thm_arbitrary_poly_bdh_asymptotic_single_Fq`, `thm_superpoly_bdh_asymptotic_single_Fq`,
     `thm_superpoly_bdh_asymptotic_single_F2`, and `cor_superpoly_bdh_ratio_single_Fq`:
     exact asymptotic `(1 + o(1))(1 - q⁻¹) q^{D - n}` throughout the super-polynomial range
     `n - D ≤ (c₀ / log q) (log n) (log log n)` for every `c₀ < 1 / log 2`.

Every declaration depends strictly on `[propext, Classical.choice, Quot.sound]`.
-/

namespace SuperPolyChar2.Part35

open Polynomial Finset
open Char2Chowla.Part1
open Char2Chowla.Part27a1
open Char2Chowla.Part30a
open Char2Chowla.Part30c
open scoped Classical

attribute [local instance] fintypeDegreeLTK fintypeMonicDegK

section GeneralChar2Field

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-! ## §1. General-`K` BDH Variance & Exact Identity -/

/-- Mean square `E_{F ∈ M_n}[f_h(F)²]` over `K[X]`. -/
noncomputable def meanSqProdMuK (K : Type*) [Field K] [Fintype K] [CharP K 2]
    {L : ℕ} (h : Fin L → K[X]) (n : ℕ) : ℝ :=
  (1 / (qK K : ℝ) ^ n) * ∑ F : MonicDegK K n, (prodMuK K h F.1) ^ 2

/-- Number of monic divisors of degree `D` dividing `H` in `K[X]`:
`τ_{K,D}(H) = #{Q ∈ M_D(K) : Q ∣ H}`. -/
noncomputable def monicDivisorCountK (K : Type*) [Field K] [Fintype K] [CharP K 2]
    (D : ℕ) (H : K[X]) : ℕ :=
  ((Finset.univ : Finset (MonicDegK K D)).filter (fun Q => Q.1 ∣ H)).card

/-- Shift autocorrelation `C_{K,f}(H) = q^{-n} ∑_{F ∈ M_n(K)} f_h(F) f_h(F + H)`. -/
noncomputable def shiftCorrK (K : Type*) [Field K] [Fintype K] [CharP K 2]
    {L : ℕ} (h : Fin L → K[X]) (n : ℕ) (H : K[X]) : ℝ :=
  (1 / (qK K : ℝ) ^ n) * ∑ F : MonicDegK K n, prodMuK K h F.1 * prodMuK K h (F.1 + H)

/-- Barban–Davenport–Halberstam variance at level `D` over `K[X]`:
`V_{BDH,K}(n, D) = q^{-2n} ∑_{Q ∈ M_D(K)} ∑_{a ∈ V_D(K)} (∑_{F ∈ M_n(K), Q ∣ F - a} f_h(F))²`. -/
noncomputable def bdhVarianceK (K : Type*) [Field K] [Fintype K] [CharP K 2]
    {L : ℕ} (h : Fin L → K[X]) (n D : ℕ) : ℝ :=
  (1 / (qK K : ℝ) ^ (2 * n)) * ∑ Q : MonicDegK K D, ∑ a : Polynomial.degreeLT K D,
    (∑ F ∈ (Finset.univ : Finset (MonicDegK K n)).filter (fun F => Q.1 ∣ (F.1 - a.1)),
      prodMuK K h F.1) ^ 2

/-- **Exact BDH Variance Expansion over Any Characteristic-2 Finite Field `K`**:
`bdhVarianceK K h n D = q^{D - n} * meanSqProdMuK K h n + q^{-n} * ∑_{H ∈ V_n \ {0}} τ_D(H) C_f(H)`. -/
theorem bdh_variance_exact_identity_K {L : ℕ} (h : Fin L → K[X]) (n D : ℕ) (hD : D ≤ n) :
    bdhVarianceK K h n D =
      (qK K : ℝ) ^ ((D : ℤ) - n) * meanSqProdMuK K h n +
      (qK K : ℝ) ^ (-(n : ℤ)) *
        ∑ H ∈ ((Finset.univ : Finset (Polynomial.degreeLT K n)).image Subtype.val).erase 0,
          (monicDivisorCountK K D H : ℝ) * shiftCorrK K h n H := by
  have _ := hD
  have hq_pos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hQ_inner : ∀ Q : MonicDegK K D,
      (∑ a : Polynomial.degreeLT K D,
        (∑ F ∈ (Finset.univ : Finset (MonicDegK K n)).filter (fun F => Q.1 ∣ (F.1 - a.1)),
          prodMuK K h F.1) ^ 2) =
      ∑ F₁ : MonicDegK K n, ∑ F₂ : MonicDegK K n,
        if Q.1 ∣ (F₁.1 + F₂.1) then prodMuK K h F₁.1 * prodMuK K h F₂.1 else 0 := fun Q => by
    have hsq : ∀ a : Polynomial.degreeLT K D,
        (∑ F ∈ (Finset.univ : Finset (MonicDegK K n)).filter (fun F => Q.1 ∣ (F.1 - a.1)),
          prodMuK K h F.1) ^ 2 =
        ∑ F₁ : MonicDegK K n, ∑ F₂ : MonicDegK K n,
          if Q.1 ∣ (F₁.1 - a.1) ∧ Q.1 ∣ (F₂.1 - a.1) then prodMuK K h F₁.1 * prodMuK K h F₂.1 else 0 := fun a => by
      rw [sq, Finset.sum_mul]
      calc _ = ∑ F₁ ∈ (Finset.univ : Finset (MonicDegK K n)).filter (fun F => Q.1 ∣ (F.1 - a.1)),
              ∑ F₂ ∈ (Finset.univ : Finset (MonicDegK K n)).filter (fun F => Q.1 ∣ (F.1 - a.1)),
                prodMuK K h F₁.1 * prodMuK K h F₂.1 :=
            Finset.sum_congr rfl (fun _ _ => Finset.mul_sum _ _ _)
        _ = ∑ F₁ : MonicDegK K n, ∑ F₂ : MonicDegK K n,
              if Q.1 ∣ (F₁.1 - a.1) ∧ Q.1 ∣ (F₂.1 - a.1) then prodMuK K h F₁.1 * prodMuK K h F₂.1 else 0 := by
            rw [Finset.sum_filter]; refine Finset.sum_congr rfl (fun F₁ _ => ?_)
            by_cases h1 : Q.1 ∣ (F₁.1 - a.1)
            · rw [ite_eq_left h1, Finset.sum_filter]; refine Finset.sum_congr rfl (fun F₂ _ => by simp [h1])
            · rw [ite_eq_right h1]; symm; exact Finset.sum_eq_zero (fun F₂ _ => by simp [h1])
    simp_rw [hsq]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun F₁ _ => ?_)
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun F₂ _ => ?_)
    let a₁ : Polynomial.degreeLT K D := ⟨F₁.1 %ₘ Q.1, by
      rw [Polynomial.mem_degreeLT]; have := Polynomial.degree_modByMonic_lt F₁.1 Q.2.1
      rwa [Polynomial.degree_eq_natDegree Q.2.1.ne_zero, Q.2.2] at this⟩
    have ha₁_iff : ∀ a : Polynomial.degreeLT K D, Q.1 ∣ (F₁.1 - a.1) ↔ a = a₁ := fun a => by
      constructor
      · intro hd; apply Subtype.ext; dsimp only [a₁]
        have h1 : (F₁.1 - a.1) %ₘ Q.1 = 0 := (Polynomial.modByMonic_eq_zero_iff_dvd Q.2.1).mpr hd
        have ha_mod : a.1 %ₘ Q.1 = a.1 := (Polynomial.modByMonic_eq_self_iff Q.2.1).mpr (by
          rw [Polynomial.degree_eq_natDegree Q.2.1.ne_zero, Q.2.2]; exact Polynomial.mem_degreeLT.mp a.2)
        rw [Polynomial.sub_modByMonic, ha_mod, sub_eq_zero] at h1; exact h1.symm
      · rintro rfl; dsimp only [a₁]
        rw [← Polynomial.modByMonic_eq_zero_iff_dvd Q.2.1, Polynomial.sub_modByMonic,
          (Polynomial.modByMonic_eq_self_iff Q.2.1).mpr (Polynomial.degree_modByMonic_lt F₁.1 Q.2.1),
          sub_self]
    by_cases h12 : Q.1 ∣ (F₁.1 + F₂.1)
    · rw [ite_eq_left h12, Finset.sum_eq_single a₁]
      · have h1 : Q.1 ∣ (F₁.1 - a₁.1) := (ha₁_iff a₁).mpr rfl
        have h2 : Q.1 ∣ (F₂.1 - a₁.1) := by
          have : F₂.1 - a₁.1 = (F₁.1 - a₁.1) + (F₁.1 + F₂.1) := by
            rw [CharTwo.sub_eq_add, CharTwo.sub_eq_add]
            calc F₂.1 + a₁.1 = (F₁.1 + F₁.1) + (F₂.1 + a₁.1) := by rw [CharTwo.add_self_eq_zero, zero_add]
              _ = (F₁.1 + a₁.1) + (F₁.1 + F₂.1) := by ring
          rw [this]; exact dvd_add h1 h12
        rw [ite_eq_left ⟨h1, h2⟩]
      · intro a _ hne; rw [ite_eq_right (fun hm => hne ((ha₁_iff a).mp hm.1))]
      · intro h; exact absurd (Finset.mem_univ a₁) h
    · rw [ite_eq_right h12]; refine Finset.sum_eq_zero (fun a _ => ite_eq_right (fun hm => h12 ?_))
      have : F₁.1 + F₂.1 = (F₁.1 - a.1) + (F₂.1 - a.1) := by
        rw [CharTwo.sub_eq_add, CharTwo.sub_eq_add]
        calc F₁.1 + F₂.1 = (F₁.1 + F₂.1) + (a.1 + a.1) := by rw [CharTwo.add_self_eq_zero, add_zero]
          _ = (F₁.1 + a.1) + (F₂.1 + a.1) := by ring
      rw [this]; exact dvd_add hm.1 hm.2
  have hdiag_off : ∀ F₁ : MonicDegK K n,
      (∑ F₂ : MonicDegK K n, (monicDivisorCountK K D (F₁.1 + F₂.1) : ℝ) * (prodMuK K h F₁.1 * prodMuK K h F₂.1)) =
      (qK K : ℝ) ^ D * (prodMuK K h F₁.1) ^ 2 +
      ∑ H ∈ ((Finset.univ : Finset (Polynomial.degreeLT K n)).image Subtype.val).erase 0,
        (monicDivisorCountK K D H : ℝ) * (prodMuK K h F₁.1 * prodMuK K h (F₁.1 + H)) := fun F₁ => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ F₁)]
    congr 1
    · rw [CharTwo.add_self_eq_zero, sq]
      have h0 : monicDivisorCountK K D 0 = qK K ^ D := by
        unfold monicDivisorCountK; simp [card_monicDegK (K := K)]
      rw [h0]; push_cast; rfl
    · refine Finset.sum_bij (fun F₂ _ => F₁.1 + F₂.1) ?_ ?_ ?_ ?_
      · intro F₂ hF₂; have hne : F₂ ≠ F₁ := (Finset.mem_erase.mp hF₂).1
        have h0 : F₁.1 + F₂.1 ≠ 0 := fun hz => hne (Subtype.ext (by
          calc F₂.1 = (F₁.1 + F₁.1) + F₂.1 := by rw [CharTwo.add_self_eq_zero, zero_add]
            _ = F₁.1 + (F₁.1 + F₂.1) := by ring
            _ = F₁.1 := by rw [hz, add_zero]))
        have hlt : (F₁.1 + F₂.1).natDegree < n := by
          rw [Polynomial.natDegree_lt_iff_degree_lt h0, Polynomial.degree_lt_iff_coeff_zero]; intro k hk
          rw [Polynomial.coeff_add]
          by_cases hke : k = n
          · subst k
            have c1 : F₁.1.coeff n = 1 := by simpa [F₁.2.2] using F₁.2.1.coeff_natDegree
            have c2 : F₂.1.coeff n = 1 := by simpa [F₂.2.2] using F₂.2.1.coeff_natDegree
            rw [c1, c2]; exact CharTwo.add_self_eq_zero (1 : K)
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [F₁.2.2]; omega),
              Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [F₂.2.2]; omega), add_zero]
        refine Finset.mem_erase.mpr ⟨h0, Finset.mem_image.mpr ⟨⟨F₁.1 + F₂.1, by
          rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree h0]; exact_mod_cast hlt⟩, Finset.mem_univ _, rfl⟩⟩
      · intro a _ b _ heq; exact Subtype.ext (add_left_cancel heq)
      · intro H hH; have hm := Finset.mem_erase.mp hH; obtain ⟨H', _, rfl⟩ := Finset.mem_image.mp hm.2
        have hF2m : (F₁.1 + H'.1).Monic := F₁.2.1.add_of_left (by
          rw [Polynomial.degree_eq_natDegree F₁.2.1.ne_zero, F₁.2.2]; exact Polynomial.mem_degreeLT.mp H'.2)
        have hF2d : (F₁.1 + H'.1).natDegree = n := by
          rw [Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_add_eq_left_of_degree_lt (by
            rw [Polynomial.degree_eq_natDegree F₁.2.1.ne_zero, F₁.2.2]; exact Polynomial.mem_degreeLT.mp H'.2)), F₁.2.2]
        refine ⟨⟨F₁.1 + H'.1, hF2m, hF2d⟩, Finset.mem_erase.mpr ⟨fun heq => hm.1 (by
          have := congrArg Subtype.val heq; dsimp only at this
          exact add_left_cancel (this.trans (add_zero F₁.1).symm)), Finset.mem_univ _⟩,
          by dsimp only; rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]⟩
      · intro F₂ _; congr 2; rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  unfold bdhVarianceK meanSqProdMuK shiftCorrK
  simp_rw [hQ_inner]
  have hswap : (∑ Q : MonicDegK K D, ∑ F₁ : MonicDegK K n, ∑ F₂ : MonicDegK K n,
      if Q.1 ∣ (F₁.1 + F₂.1) then prodMuK K h F₁.1 * prodMuK K h F₂.1 else 0) =
      ∑ F₁ : MonicDegK K n, ∑ F₂ : MonicDegK K n,
        (monicDivisorCountK K D (F₁.1 + F₂.1) : ℝ) * (prodMuK K h F₁.1 * prodMuK K h F₂.1) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun F₁ _ => ?_)
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun F₂ _ => ?_)
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]; rfl
  rw [hswap]; simp_rw [hdiag_off]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
  have hfactor : (∑ H ∈ ((Finset.univ : Finset (Polynomial.degreeLT K n)).image Subtype.val).erase 0,
      ∑ F₁ : MonicDegK K n, (monicDivisorCountK K D H : ℝ) * (prodMuK K h F₁.1 * prodMuK K h (F₁.1 + H))) =
      ∑ H ∈ ((Finset.univ : Finset (Polynomial.degreeLT K n)).image Subtype.val).erase 0,
        (monicDivisorCountK K D H : ℝ) * ∑ F₁ : MonicDegK K n, prodMuK K h F₁.1 * prodMuK K h (F₁.1 + H) :=
    Finset.sum_congr rfl (fun _ _ => (Finset.mul_sum _ _ _).symm)
  rw [hfactor, mul_add]
  congr 1
  · have hpow : (1 / (qK K : ℝ) ^ (2 * n)) * (qK K : ℝ) ^ D =
        (qK K : ℝ) ^ ((D : ℤ) - n) * (1 / (qK K : ℝ) ^ n) := by
      rw [one_div, one_div, ← zpow_natCast (qK K : ℝ) (2 * n), ← _root_.zpow_neg,
        ← zpow_natCast (qK K : ℝ) D, ← zpow_natCast (qK K : ℝ) n, ← _root_.zpow_neg,
        ← zpow_add₀ hq_pos.ne', ← zpow_add₀ hq_pos.ne']
      congr 1; push_cast; ring
    rw [← mul_assoc, hpow, mul_assoc]
  · rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl (fun H _ => ?_)
    rw [_root_.zpow_neg, zpow_natCast, one_div,
      show (qK K : ℝ) ^ (2 * n) = (qK K : ℝ) ^ n * (qK K : ℝ) ^ n by rw [← pow_add]; congr 1; omega]
    ring

theorem sum_monicDivisorCountK_le {n D : ℕ} (hD : D ≤ n) :
    (∑ H ∈ ((Finset.univ : Finset (Polynomial.degreeLT K n)).image Subtype.val).erase 0,
      monicDivisorCountK K D H) ≤ qK K ^ n := by
  set Vn0 := ((Finset.univ : Finset (Polynomial.degreeLT K n)).image Subtype.val).erase 0
  have hswap : (∑ H ∈ Vn0, monicDivisorCountK K D H) =
      ∑ Q : MonicDegK K D, (Vn0.filter (fun H => Q.1 ∣ H)).card := by
    unfold monicDivisorCountK; simp_rw [Finset.card_filter]; exact Finset.sum_comm
  rw [hswap]
  have hper : ∀ Q : MonicDegK K D, (Vn0.filter (fun H => Q.1 ∣ H)).card ≤ qK K ^ (n - D) := fun Q => by
    let f : K[X] → Polynomial.degreeLT K (n - D) := fun H =>
      ⟨if h : H ∈ Vn0 ∧ Q.1 ∣ H then H /ₘ Q.1 else 0, by
        split_ifs with hm
        · rw [Polynomial.mem_degreeLT]
          by_cases hq0 : H /ₘ Q.1 = 0
          · rw [hq0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
          · have hH0 : H ≠ 0 := (Finset.mem_erase.mp hm.1).1
            obtain ⟨H', _, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hm.1).2
            have hHlt : H'.1.natDegree < n := by
              have := Polynomial.mem_degreeLT.mp H'.2
              rw [Polynomial.degree_eq_natDegree hH0] at this
              exact WithBot.coe_lt_coe.mp this
            have hdiv := Polynomial.natDegree_divByMonic H'.1 Q.2.1
            have hDle := Q.2.1.natDegree_le_of_dvd hH0 hm.2
            rw [Q.2.2] at hDle hdiv
            rw [Polynomial.degree_eq_natDegree hq0]
            exact_mod_cast (show (H'.1 /ₘ Q.1).natDegree < n - D by rw [hdiv]; omega)
        · exact Polynomial.mem_degreeLT.mpr (by rw [Polynomial.degree_zero]; exact WithBot.bot_lt_coe _)⟩
    refine (Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
      (fun H₁ h1 H₂ h2 heq => by
        have m1 := Finset.mem_filter.mp h1; have m2 := Finset.mem_filter.mp h2
        have hq := congrArg Subtype.val heq; dsimp only [f] at hq
        rw [dite_eq_left m1, dite_eq_left m2] at hq
        have d1 := Polynomial.modByMonic_add_div H₁ Q.1
        rw [(Polynomial.modByMonic_eq_zero_iff_dvd Q.2.1).mpr m1.2, zero_add] at d1
        have d2 := Polynomial.modByMonic_add_div H₂ Q.1
        rw [(Polynomial.modByMonic_eq_zero_iff_dvd Q.2.1).mpr m2.2, zero_add] at d2
        rw [← d1, ← d2, hq])).trans_eq (card_degreeLTK (K := K) _)
  calc (∑ Q : MonicDegK K D, (Vn0.filter (fun H => Q.1 ∣ H)).card)
      ≤ ∑ _Q : MonicDegK K D, qK K ^ (n - D) := Finset.sum_le_sum (fun Q _ => hper Q)
    _ = qK K ^ D * qK K ^ (n - D) := by simp [card_monicDegK (K := K)]
    _ = qK K ^ n := by rw [← pow_add, Nat.add_sub_of_le hD]

theorem meanSqProdMuK_le_one {L : ℕ} (h : Fin L → K[X]) (n : ℕ) :
    meanSqProdMuK K h n ≤ 1 := by
  have hq_pos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  unfold meanSqProdMuK
  calc (1 / (qK K : ℝ) ^ n) * ∑ F : MonicDegK K n, (prodMuK K h F.1) ^ 2
      ≤ (1 / (qK K : ℝ) ^ n) * ∑ _F : MonicDegK K n, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun F _ => by
          rw [← sq_abs]
          exact pow_le_one₀ (abs_nonneg _) (abs_prodMuK_le_one h F.1))) (by positivity)
    _ = 1 := by
        simp only [Finset.sum_const, Finset.card_univ, card_monicDegK, nsmul_eq_mul, mul_one]
        push_cast; field_simp [hq_pos.ne']

theorem abs_shiftCorrK_le_one {L : ℕ} (h : Fin L → K[X]) (n : ℕ) (H : K[X]) :
    |shiftCorrK K h n H| ≤ 1 := by
  have hq_pos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  unfold shiftCorrK
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (qK K : ℝ) ^ n)]
  calc _ ≤ (1 / (qK K : ℝ) ^ n) * ∑ _F : MonicDegK K n, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun F _ => by
          rw [abs_mul]
          exact (mul_le_mul (abs_prodMuK_le_one h F.1) (abs_prodMuK_le_one h (F.1 + H))
            (abs_nonneg _) zero_le_one).trans_eq (mul_one _)))) (by positivity)
    _ = 1 := by
        simp only [Finset.sum_const, Finset.card_univ, card_monicDegK, nsmul_eq_mul, mul_one]
        push_cast; field_simp [hq_pos.ne']

theorem shiftCorrK_eq_fullSpaceWalshCorrK_zero {L : ℕ} (h : Fin L → K[X]) (n : ℕ) (H : K[X]) :
    shiftCorrK K h n H =
      fullSpaceWalshCorrK K (fun i : Fin (L * 2) =>
        if hi : i.1 < L then h ⟨i.1, hi⟩ else h ⟨i.1 - L, by omega⟩ + H) n 0 := by
  unfold shiftCorrK fullSpaceWalshCorrK fullSpacePhaseCorrK prodMuK
  congr 1
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl (fun F _ => ?_)
  simp only [AddMonoidHom.zero_apply, signZ2, ↓reduceIte, mul_one]
  rw [← Int.cast_mul]; congr 1
  let e : Fin L ⊕ Fin L ≃ Fin (L * 2) :=
    { toFun := fun x => match x with | Sum.inl j => ⟨j.1, by omega⟩ | Sum.inr j => ⟨L + j.1, by omega⟩
      invFun := fun i => if hi : i.1 < L then Sum.inl ⟨i.1, hi⟩ else Sum.inr ⟨i.1 - L, by omega⟩
      left_inv := fun x => by rcases x with j | j <;> simp [j.2]
      right_inv := fun i => by
        dsimp only; split_ifs with hi
        · ext; rfl
        · ext; dsimp only; omega }
  symm
  rw [← Equiv.prod_comp e (fun i : Fin (L * 2) =>
      muK (F.1 + if hi : i.1 < L then h ⟨i.1, hi⟩ else h ⟨i.1 - L, by omega⟩ + H)),
    Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl (fun j _ => by
      change muK (F.1 + if hi : j.1 < L then h ⟨j.1, hi⟩ else h ⟨j.1 - L, by omega⟩ + H) = muK (F.1 + h j)
      rw [dite_eq_left j.2])
  · refine Finset.prod_congr rfl (fun j _ => by
      change muK (F.1 + if hi : L + j.1 < L then h ⟨L + j.1, hi⟩ else h ⟨L + j.1 - L, by omega⟩ + H) =
        muK (F.1 + H + h j)
      rw [dite_eq_right (show ¬ (L + j.1 < L) by omega)]
      have hj : (⟨L + j.1 - L, by omega⟩ : Fin L) = j := Fin.ext (by simp)
      rw [hj]; congr 1; ring)

/-! ## §2. Exact Squarefree Density `meanSqProdMuK K (![0]) n = 1 - 1 / qK K` (`n ≥ 2`) -/

/-- Square-root part `∏_{P ∣ F} P^{⌊v_P(F)/2⌋}` of `F ∈ K[X]`. -/
private noncomputable def sqRootPartK (F : K[X]) : K[X] :=
  ∏ P ∈ irredSuppK F, P ^ (multK F P / 2)

/-- Squarefree kernel `∏_{v_P(F) odd} P` of `F ∈ K[X]`. -/
private noncomputable def sqfKernelK (F : K[X]) : K[X] :=
  ∏ P ∈ (irredSuppK F).filter (fun P => multK F P % 2 = 1), P

omit [Fintype K] [CharP K 2] in
private theorem sqRootPartK_monic (F : K[X]) : (sqRootPartK F).Monic :=
  Polynomial.monic_prod_of_monic _ _ (fun _ hP => (monic_of_mem_irredSuppK hP).pow _)

omit [Fintype K] [CharP K 2] in
private theorem sqfKernelK_monic (F : K[X]) : (sqfKernelK F).Monic :=
  Polynomial.monic_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)

omit [Fintype K] [CharP K 2] in
private theorem sqfKernelK_squarefree (F : K[X]) : Squarefree (sqfKernelK F) := by
  unfold sqfKernelK
  have hgen : ∀ S : Finset K[X], (∀ P ∈ S, P.Monic ∧ Prime P) → Squarefree (∏ P ∈ S, P) := by
    intro S; induction S using Finset.induction_on with
    | empty => intro _; rw [Finset.prod_empty]; exact squarefree_one
    | insert a s ha ih =>
      intro hS
      rw [Finset.prod_insert ha]
      have haP := hS a (Finset.mem_insert_self a s)
      have hsP : ∀ P ∈ s, P.Monic ∧ Prime P := fun P hP => hS P (Finset.mem_insert_of_mem hP)
      have hcop : IsCoprime a (∏ P ∈ s, P) := by
        refine IsCoprime.prod_right (fun P hP => ?_)
        refine haP.2.irreducible.coprime_iff_not_dvd.mpr (fun hdvd => ?_)
        have heq := monic_prime_dvd_prime_eq haP.1 (hsP P hP).1 haP.2 (hsP P hP).2 hdvd
        exact ha (heq ▸ hP)
      exact squarefree_mul_of_isCoprime hcop haP.2.irreducible.squarefree (ih hsP)
  exact hgen _ (fun P hP => ⟨monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1,
    prime_of_mem_irredSuppK (Finset.mem_filter.mp hP).1⟩)

omit [Fintype K] [CharP K 2] in
private theorem monic_eq_sqRootPartK_sq_mul_sqfKernelK {F : K[X]} (hF : F.Monic) :
    F = (sqRootPartK F) ^ 2 * sqfKernelK F := by
  conv_lhs => rw [monic_eq_prod_irredSuppK hF]
  have hsplit : (∏ P ∈ irredSuppK F, P ^ multK F P) =
      (∏ P ∈ irredSuppK F, (P ^ (multK F P / 2)) ^ 2) *
      (∏ P ∈ irredSuppK F, P ^ (multK F P % 2)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun P _ => ?_)
    rw [← pow_mul, ← pow_add, show multK F P / 2 * 2 + multK F P % 2 = multK F P by omega]
  rw [hsplit]
  have hsq_eq : (∏ P ∈ irredSuppK F, (P ^ (multK F P / 2)) ^ 2) = (sqRootPartK F) ^ 2 :=
    Finset.prod_pow (irredSuppK F) 2 (fun P => P ^ (multK F P / 2))
  rw [hsq_eq]
  congr 1
  unfold sqfKernelK
  rw [← Finset.prod_filter_mul_prod_filter_not (irredSuppK F) (fun P => multK F P % 2 = 1)]
  have h1 : (∏ P ∈ (irredSuppK F).filter (fun P => multK F P % 2 = 1), P ^ (multK F P % 2)) =
      ∏ P ∈ (irredSuppK F).filter (fun P => multK F P % 2 = 1), P :=
    Finset.prod_congr rfl (fun P hP => by rw [(Finset.mem_filter.mp hP).2, pow_one])
  have h0 : (∏ P ∈ (irredSuppK F).filter (fun P => ¬ (multK F P % 2 = 1)), P ^ (multK F P % 2)) = 1 :=
    Finset.prod_eq_one (fun P hP => by
      have hne : multK F P % 2 ≠ 1 := (Finset.mem_filter.mp hP).2
      have hz : multK F P % 2 = 0 := by omega
      rw [hz, pow_zero])
  rw [h1, h0, mul_one]

omit [Fintype K] [CharP K 2] in
private theorem multK_le_one_of_squarefree {G : K[X]} (hG : Squarefree G) (P : K[X]) :
    multK G P ≤ 1 := by
  by_cases hP : P ∈ irredSuppK G
  · by_contra hgt; push Not at hgt
    have hPm := monic_of_mem_irredSuppK hP
    have hPpr := prime_of_mem_irredSuppK hP
    have hdvd : P ^ 2 ∣ G := (pow_dvd_iff_multK_le hPm hPpr hG.ne_zero 2).mpr hgt
    rw [sq] at hdvd
    exact hPpr.not_isUnit (hG P hdvd)
  · have hz : multK G P = 0 :=
      Multiset.count_eq_zero.mpr (fun hm => hP (Multiset.mem_toFinset.mpr hm))
    omega

omit [Fintype K] [CharP K 2] in
private theorem sq_mul_sqf_unique {S₁ S₂ G₁ G₂ : K[X]}
    (hS₁ : S₁.Monic) (hS₂ : S₂.Monic) (hG₁ : G₁.Monic) (hG₂ : G₂.Monic)
    (hsf₁ : Squarefree G₁) (hsf₂ : Squarefree G₂)
    (heq : S₁ ^ 2 * G₁ = S₂ ^ 2 * G₂) : S₁ = S₂ ∧ G₁ = G₂ := by
  have hnf_eq : UniqueFactorizationMonoid.normalizedFactors (S₁ ^ 2 * G₁) =
      UniqueFactorizationMonoid.normalizedFactors (S₂ ^ 2 * G₂) := by rw [heq]
  rw [UniqueFactorizationMonoid.normalizedFactors_mul (pow_ne_zero 2 hS₁.ne_zero) hG₁.ne_zero,
    UniqueFactorizationMonoid.normalizedFactors_mul (pow_ne_zero 2 hS₂.ne_zero) hG₂.ne_zero,
    UniqueFactorizationMonoid.normalizedFactors_pow,
    UniqueFactorizationMonoid.normalizedFactors_pow] at hnf_eq
  have hcnt : ∀ P : K[X],
      Multiset.count P (UniqueFactorizationMonoid.normalizedFactors S₁) =
        Multiset.count P (UniqueFactorizationMonoid.normalizedFactors S₂) ∧
      Multiset.count P (UniqueFactorizationMonoid.normalizedFactors G₁) =
        Multiset.count P (UniqueFactorizationMonoid.normalizedFactors G₂) := fun P => by
    have hP := congrArg (Multiset.count P) hnf_eq
    simp only [Multiset.count_add, Multiset.count_nsmul] at hP
    have hg1 : Multiset.count P (UniqueFactorizationMonoid.normalizedFactors G₁) ≤ 1 :=
      multK_le_one_of_squarefree hsf₁ P
    have hg2 : Multiset.count P (UniqueFactorizationMonoid.normalizedFactors G₂) ≤ 1 :=
      multK_le_one_of_squarefree hsf₂ P
    omega
  have hS_nf : UniqueFactorizationMonoid.normalizedFactors S₁ =
      UniqueFactorizationMonoid.normalizedFactors S₂ :=
    Multiset.ext.mpr (fun P => (hcnt P).1)
  have hG_nf : UniqueFactorizationMonoid.normalizedFactors G₁ =
      UniqueFactorizationMonoid.normalizedFactors G₂ :=
    Multiset.ext.mpr (fun P => (hcnt P).2)
  exact ⟨by rw [← prod_normalizedFactors_monic hS₁, ← prod_normalizedFactors_monic hS₂, hS_nf],
    by rw [← prod_normalizedFactors_monic hG₁, ← prod_normalizedFactors_monic hG₂, hG_nf]⟩

/-- Number of monic squarefree polynomials of degree `m` over `K`. -/
noncomputable def sqfCountK (K : Type*) [Field K] [Fintype K] [CharP K 2] (m : ℕ) : ℕ :=
  ((Finset.univ : Finset (MonicDegK K m)).filter (fun F => Squarefree F.1)).card

private theorem qK_pow_eq_sum_sqfCountK (m : ℕ) :
    qK K ^ m = ∑ k ∈ Finset.range (m / 2 + 1), qK K ^ k * sqfCountK K (m - 2 * k) := by
  let T : Finset ((k : ℕ) × (MonicDegK K k × MonicDegK K (m - 2 * k))) :=
    (Finset.range (m / 2 + 1)).sigma (fun k =>
      (Finset.univ : Finset (MonicDegK K k)) ×ˢ
      ((Finset.univ : Finset (MonicDegK K (m - 2 * k))).filter (fun G => Squarefree G.1)))
  have hTcard : T.card = ∑ k ∈ Finset.range (m / 2 + 1), qK K ^ k * sqfCountK K (m - 2 * k) := by
    dsimp only [T]
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.card_product, Finset.card_univ, card_monicDegK (K := K)]; rfl
  rw [← hTcard, ← card_monicDegK (K := K) m, ← Finset.card_univ]
  refine Finset.card_bij
    (fun (F : MonicDegK K m) _ =>
      have hfac := monic_eq_sqRootPartK_sq_mul_sqfKernelK F.2.1
      have hS_mon := sqRootPartK_monic F.1
      have hG_mon := sqfKernelK_monic F.1
      have hdeg_eq : 2 * (sqRootPartK F.1).natDegree + (sqfKernelK F.1).natDegree = m := by
        have hd := congrArg Polynomial.natDegree hfac
        rw [F.2.2, Polynomial.natDegree_mul (pow_ne_zero 2 hS_mon.ne_zero) hG_mon.ne_zero,
          Polynomial.natDegree_pow] at hd
        exact hd.symm
      (⟨(sqRootPartK F.1).natDegree,
        (⟨sqRootPartK F.1, hS_mon, rfl⟩,
         ⟨sqfKernelK F.1, hG_mon, by omega⟩)⟩ :
        (k : ℕ) × (MonicDegK K k × MonicDegK K (m - 2 * k))))
    ?_ ?_ ?_
  · intro F _
    have hfac := monic_eq_sqRootPartK_sq_mul_sqfKernelK F.2.1
    have hS_mon := sqRootPartK_monic F.1
    have hG_mon := sqfKernelK_monic F.1
    have hdeg_eq : 2 * (sqRootPartK F.1).natDegree + (sqfKernelK F.1).natDegree = m := by
      have hd := congrArg Polynomial.natDegree hfac
      rw [F.2.2, Polynomial.natDegree_mul (pow_ne_zero 2 hS_mon.ne_zero) hG_mon.ne_zero,
        Polynomial.natDegree_pow] at hd
      exact hd.symm
    refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
      Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, sqfKernelK_squarefree F.1⟩⟩⟩
  · intro F₁ _ F₂ _ heq
    have hk : (sqRootPartK F₁.1).natDegree = (sqRootPartK F₂.1).natDegree :=
      congrArg Sigma.fst heq
    have hS : sqRootPartK F₁.1 = sqRootPartK F₂.1 := by
      have := congrArg (fun p : (k : ℕ) × (MonicDegK K k × MonicDegK K (m - 2 * k)) => p.2.1.1) heq
      exact this
    have hG : sqfKernelK F₁.1 = sqfKernelK F₂.1 := by
      have := congrArg (fun p : (k : ℕ) × (MonicDegK K k × MonicDegK K (m - 2 * k)) => p.2.2.1) heq
      exact this
    have _ := hk
    apply Subtype.ext
    rw [monic_eq_sqRootPartK_sq_mul_sqfKernelK F₁.2.1, monic_eq_sqRootPartK_sq_mul_sqfKernelK F₂.2.1,
      hS, hG]
  · intro p hp
    rcases p with ⟨k, ⟨S, G⟩⟩
    have hm := Finset.mem_sigma.mp hp
    have hk_lt : k < m / 2 + 1 := Finset.mem_range.mp hm.1
    have hG_sf : Squarefree G.1 := (Finset.mem_filter.mp (Finset.mem_product.mp hm.2).2).2
    have hF_mon : (S.1 ^ 2 * G.1).Monic := (S.2.1.pow 2).mul G.2.1
    have hF_deg : (S.1 ^ 2 * G.1).natDegree = m := by
      rw [Polynomial.natDegree_mul (pow_ne_zero 2 S.2.1.ne_zero) G.2.1.ne_zero,
        Polynomial.natDegree_pow, S.2.2, G.2.2]
      omega
    refine ⟨⟨S.1 ^ 2 * G.1, hF_mon, hF_deg⟩, Finset.mem_univ _, ?_⟩
    have huniq := sq_mul_sqf_unique (sqRootPartK_monic (S.1 ^ 2 * G.1)) S.2.1
      (sqfKernelK_monic (S.1 ^ 2 * G.1)) G.2.1
      (sqfKernelK_squarefree (S.1 ^ 2 * G.1)) hG_sf
      (monic_eq_sqRootPartK_sq_mul_sqfKernelK hF_mon).symm
    have hdegS : (sqRootPartK (S.1 ^ 2 * G.1)).natDegree = k := by rw [huniq.1, S.2.2]
    have hsigma_eq : ∀ (k₁ k₂ : ℕ) (S₁ : MonicDegK K k₁) (S₂ : MonicDegK K k₂)
        (G₁ : MonicDegK K (m - 2 * k₁)) (G₂ : MonicDegK K (m - 2 * k₂)),
        k₁ = k₂ → S₁.1 = S₂.1 → G₁.1 = G₂.1 →
        (⟨k₁, (S₁, G₁)⟩ : (k : ℕ) × (MonicDegK K k × MonicDegK K (m - 2 * k))) = ⟨k₂, (S₂, G₂)⟩ := by
      rintro k₁ _ ⟨S₁, hS1m, hS1d⟩ ⟨S₂, hS2m, hS2d⟩ ⟨G₁, hG1m, hG1d⟩ ⟨G₂, hG2m, hG2d⟩ rfl hS hG
      dsimp only at hS hG; subst hS; subst hG; rfl
    exact hsigma_eq _ _ _ _ _ _ hdegS huniq.1 huniq.2

/-- Exact squarefree count over `K[X]`: for every `n ≥ 2`, `sqfCountK K n = q^n - q^{n-1}`. -/
theorem card_squarefree_monicDegK {n : ℕ} (hn2 : 2 ≤ n) :
    sqfCountK K n + qK K ^ (n - 1) = qK K ^ n := by
  have h_n := qK_pow_eq_sum_sqfCountK (K := K) n
  have h_n2 := qK_pow_eq_sum_sqfCountK (K := K) (n - 2)
  have hsplit : (∑ k ∈ Finset.range (n / 2 + 1), qK K ^ k * sqfCountK K (n - 2 * k)) =
      sqfCountK K n + qK K * ∑ j ∈ Finset.range ((n - 2) / 2 + 1), qK K ^ j * sqfCountK K ((n - 2) - 2 * j) := by
    rw [Finset.sum_range_succ']
    simp only [pow_zero, one_mul, mul_zero, Nat.sub_zero]
    rw [add_comm, Finset.mul_sum]
    congr 1
    have hrange : n / 2 = (n - 2) / 2 + 1 := by omega
    rw [hrange]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [pow_succ', mul_assoc]
    congr 1
    exact congrArg (fun t => qK K ^ j * sqfCountK K t) (by omega)
  rw [hsplit, ← h_n2] at h_n
  have hpow : qK K * qK K ^ (n - 2) = qK K ^ (n - 1) := by
    rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]
  rw [hpow] at h_n
  exact h_n.symm

/-- **Exact Squarefree Density for Single-`μ` Mean Square (`n ≥ 2`)**:
`meanSqProdMuK K (fun _ : Fin 1 => 0) n = 1 - 1 / qK K`. -/
theorem meanSqProdMuK_single_eq {n : ℕ} (hn2 : 2 ≤ n) :
    meanSqProdMuK K (fun _ : Fin 1 => (0 : K[X])) n = 1 - 1 / (qK K : ℝ) := by
  have hq_pos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  unfold meanSqProdMuK prodMuK
  have hsum_eq : (∑ F : MonicDegK K n,
      (((∏ _i : Fin 1, muK (F.1 + 0) : ℤ) : ℝ)) ^ 2) = (sqfCountK K n : ℝ) := by
    have hterm : ∀ F : MonicDegK K n,
        (((∏ _i : Fin 1, muK (F.1 + 0) : ℤ) : ℝ)) ^ 2 = if Squarefree F.1 then (1 : ℝ) else 0 := fun F => by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one, add_zero]
      unfold muK
      split_ifs with hsf
      · push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
      · simp
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    rfl
  rw [hsum_eq]
  have hcnt : (sqfCountK K n : ℝ) = (qK K : ℝ) ^ n - (qK K : ℝ) ^ (n - 1) := by
    have hnat : (sqfCountK K n : ℝ) + (qK K : ℝ) ^ (n - 1) = (qK K : ℝ) ^ n := by
      exact_mod_cast card_squarefree_monicDegK (K := K) hn2
    linarith only [hnat]
  rw [hcnt, show (qK K : ℝ) ^ n = (qK K : ℝ) * (qK K : ℝ) ^ (n - 1) by
    rw [← pow_succ', show n - 1 + 1 = n by omega]]
  field_simp [hq_pos.ne']

/-! ## §3. Super-Polynomial & Arbitrary-Polynomial Level-1 BDH Variance & Exact Asymptotics -/

private theorem bdh_variance_le_of_walsh_bound_K {L n D : ℕ} (hL : 1 ≤ L) (hD1 : 1 ≤ D) (hDn : D < n)
    {h : Fin L → K[X]} (hinj : Function.Injective h) (hdeg : ∀ i, (h i).natDegree < n)
    {B : ℝ} (hB_nn : 0 ≤ B)
    (hB : ∀ shifts : Fin (L * 2) → K[X], Function.Injective shifts →
      (∀ i, (shifts i).natDegree < n) → |fullSpaceWalshCorrK K shifts n 0| ≤ B) :
    bdhVarianceK K h n D ≤
      (1 + (L : ℝ) ^ 2) * (qK K : ℝ) ^ ((D : ℤ) - n) + B := by
  have _ := hL; have _ := hD1
  have hq_pos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  rw [bdh_variance_exact_identity_K h n D hDn.le]
  set Vn0 := ((Finset.univ : Finset (Polynomial.degreeLT K n)).image Subtype.val).erase 0
  have hdiag : (qK K : ℝ) ^ ((D : ℤ) - n) * meanSqProdMuK K h n ≤ (qK K : ℝ) ^ ((D : ℤ) - n) :=
    (mul_le_mul_of_nonneg_left (meanSqProdMuK_le_one h n) (by positivity)).trans_eq (mul_one _)
  let mkShifts : K[X] → Fin (L * 2) → K[X] := fun H i =>
    if hi : i.1 < L then h ⟨i.1, hi⟩ else h ⟨i.1 - L, by omega⟩ + H
  set BadH := Vn0.filter (fun H => ¬ Function.Injective (mkShifts H))
  set GoodH := Vn0.filter (fun H => Function.Injective (mkShifts H))
  have hsplitH : (∑ H ∈ Vn0, (monicDivisorCountK K D H : ℝ) * shiftCorrK K h n H) =
      (∑ H ∈ BadH, (monicDivisorCountK K D H : ℝ) * shiftCorrK K h n H) +
      ∑ H ∈ GoodH, (monicDivisorCountK K D H : ℝ) * shiftCorrK K h n H := by
    rw [add_comm]; exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hBad_card : BadH.card ≤ L ^ 2 := by
    have hsub : BadH ⊆ (Finset.univ ×ˢ Finset.univ : Finset (Fin L × Fin L)).image (fun p => h p.1 + h p.2) := by
      intro H hH; have hni := (Finset.mem_filter.mp hH).2
      unfold Function.Injective at hni; push Not at hni; obtain ⟨i, j, hij, hne⟩ := hni
      dsimp only [mkShifts] at hij
      by_cases hi : i.1 < L <;> by_cases hj : j.1 < L
      · rw [dite_eq_left hi, dite_eq_left hj] at hij
        exfalso; exact hne (Fin.ext (congrArg (fun a : Fin L => a.val) (hinj hij)))
      · rw [dite_eq_left hi, dite_eq_right hj] at hij
        refine Finset.mem_image.mpr ⟨(⟨i.1, hi⟩, ⟨j.1 - L, by omega⟩), Finset.mem_univ _, ?_⟩
        change h ⟨i.1, hi⟩ + h ⟨j.1 - L, by omega⟩ = H
        calc h ⟨i.1, hi⟩ + h ⟨j.1 - L, by omega⟩
            = (h ⟨j.1 - L, by omega⟩ + H) + h ⟨j.1 - L, by omega⟩ := by rw [hij]
          _ = H + (h ⟨j.1 - L, by omega⟩ + h ⟨j.1 - L, by omega⟩) := by ring
          _ = H := by rw [CharTwo.add_self_eq_zero, add_zero]
      · rw [dite_eq_right hi, dite_eq_left hj] at hij
        refine Finset.mem_image.mpr ⟨(⟨i.1 - L, by omega⟩, ⟨j.1, hj⟩), Finset.mem_univ _, ?_⟩
        change h ⟨i.1 - L, by omega⟩ + h ⟨j.1, hj⟩ = H
        calc h ⟨i.1 - L, by omega⟩ + h ⟨j.1, hj⟩
            = h ⟨i.1 - L, by omega⟩ + (h ⟨i.1 - L, by omega⟩ + H) := by rw [← hij]
          _ = (h ⟨i.1 - L, by omega⟩ + h ⟨i.1 - L, by omega⟩) + H := by ring
          _ = H := by rw [CharTwo.add_self_eq_zero, zero_add]
      · rw [dite_eq_right hi, dite_eq_right hj] at hij
        exfalso
        have hv := congrArg (fun a : Fin L => a.val) (hinj (add_right_cancel hij))
        change i.val - L = j.val - L at hv
        exact hne (Fin.ext (by omega))
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp [sq]))
  have hBad_le : (qK K : ℝ) ^ (-(n : ℤ)) * ∑ H ∈ BadH, (monicDivisorCountK K D H : ℝ) * shiftCorrK K h n H ≤
      (L : ℝ) ^ 2 * (qK K : ℝ) ^ ((D : ℤ) - n) := by
    have hdiv_le : ∀ H, (monicDivisorCountK K D H : ℝ) ≤ (qK K : ℝ) ^ D := fun H => by
      unfold monicDivisorCountK
      have h1 := (Finset.card_le_univ ((Finset.univ : Finset (MonicDegK K D)).filter (fun Q => Q.1 ∣ H))).trans_eq
        (card_monicDegK (K := K) D)
      exact_mod_cast h1
    calc _ ≤ (qK K : ℝ) ^ (-(n : ℤ)) * ∑ _H ∈ BadH, (qK K : ℝ) ^ D :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun H _ =>
            ((mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_shiftCorrK_le_one h n H))
              (Nat.cast_nonneg _)).trans_eq (mul_one _)).trans (hdiv_le H))) (by positivity)
      _ = (BadH.card : ℝ) * ((qK K : ℝ) ^ (-(n : ℤ)) * (qK K : ℝ) ^ D) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (L : ℝ) ^ 2 * (qK K : ℝ) ^ ((D : ℤ) - n) := by
          have hpow : (qK K : ℝ) ^ (-(n : ℤ)) * (qK K : ℝ) ^ D = (qK K : ℝ) ^ ((D : ℤ) - n) := by
            rw [← zpow_natCast (qK K : ℝ) D, ← zpow_add₀ hq_pos.ne']; congr 1; ring
          rw [hpow]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hBad_card) (by positivity)
  have hGood_le : (qK K : ℝ) ^ (-(n : ℤ)) * ∑ H ∈ GoodH, (monicDivisorCountK K D H : ℝ) * shiftCorrK K h n H ≤ B := by
    have hper : ∀ H ∈ GoodH, |shiftCorrK K h n H| ≤ B := fun H hH => by
      have hm := Finset.mem_filter.mp hH
      obtain ⟨H', _, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hm.1).2
      have hHlt : H'.1.natDegree < n := by
        by_cases h0 : H'.1 = 0
        · rw [h0, Polynomial.natDegree_zero]; omega
        · have := Polynomial.mem_degreeLT.mp H'.2; rw [Polynomial.degree_eq_natDegree h0] at this
          exact WithBot.coe_lt_coe.mp this
      have hdeg_sh : ∀ i : Fin (L * 2), (mkShifts H'.1 i).natDegree < n := fun i => by
        dsimp only [mkShifts]; split_ifs with hi
        · exact hdeg ⟨i.1, hi⟩
        · exact (Polynomial.natDegree_add_le _ _).trans_lt (max_lt (hdeg ⟨i.1 - L, by omega⟩) hHlt)
      rw [shiftCorrK_eq_fullSpaceWalshCorrK_zero]
      exact hB (mkShifts H'.1) hm.2 hdeg_sh
    calc _ ≤ (qK K : ℝ) ^ (-(n : ℤ)) * ∑ H ∈ GoodH, (monicDivisorCountK K D H : ℝ) * B :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun H hH =>
            mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hper H hH)) (Nat.cast_nonneg _))) (by positivity)
      _ = ((qK K : ℝ) ^ (-(n : ℤ)) * ∑ H ∈ GoodH, (monicDivisorCountK K D H : ℝ)) * B := by
          rw [← Finset.sum_mul]; ring
      _ ≤ ((qK K : ℝ) ^ (-(n : ℤ)) * ∑ H ∈ Vn0, (monicDivisorCountK K D H : ℝ)) * B :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _))
            (by positivity)) hB_nn
      _ ≤ ((qK K : ℝ) ^ (-(n : ℤ)) * (qK K : ℝ) ^ n) * B :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (by exact_mod_cast sum_monicDivisorCountK_le (K := K) hDn.le) (by positivity)) hB_nn
      _ = B := by rw [_root_.zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity), one_mul]
  rw [hsplitH, mul_add]
  linarith only [hdiag, hBad_le, hGood_le]

private theorem bdh_variance_single_abs_sub_le_of_walsh_bound_K {n D : ℕ} (hn2 : 2 ≤ n)
    (hD1 : 1 ≤ D) (hDn : D < n) {B : ℝ} (hB_nn : 0 ≤ B)
    (hB : ∀ shifts : Fin 2 → K[X], Function.Injective shifts →
      (∀ i, (shifts i).natDegree < n) → |fullSpaceWalshCorrK K shifts n 0| ≤ B) :
    |bdhVarianceK K (fun _ : Fin 1 => (0 : K[X])) n D -
        (1 - 1 / (qK K : ℝ)) * (qK K : ℝ) ^ ((D : ℤ) - n)| ≤ B := by
  have _ := hD1
  have hq_pos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  rw [bdh_variance_exact_identity_K _ n D hDn.le, meanSqProdMuK_single_eq hn2]
  have hsub : (qK K : ℝ) ^ ((D : ℤ) - n) * (1 - 1 / (qK K : ℝ)) +
      (qK K : ℝ) ^ (-(n : ℤ)) *
        ∑ H ∈ ((Finset.univ : Finset (Polynomial.degreeLT K n)).image Subtype.val).erase 0,
          (monicDivisorCountK K D H : ℝ) * shiftCorrK K (fun _ : Fin 1 => (0 : K[X])) n H -
      (1 - 1 / (qK K : ℝ)) * (qK K : ℝ) ^ ((D : ℤ) - n) =
      (qK K : ℝ) ^ (-(n : ℤ)) *
        ∑ H ∈ ((Finset.univ : Finset (Polynomial.degreeLT K n)).image Subtype.val).erase 0,
          (monicDivisorCountK K D H : ℝ) * shiftCorrK K (fun _ : Fin 1 => (0 : K[X])) n H := by ring
  rw [hsub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (qK K : ℝ) ^ (-(n : ℤ)))]
  set Vn0 := ((Finset.univ : Finset (Polynomial.degreeLT K n)).image Subtype.val).erase 0
  have hper : ∀ H ∈ Vn0, |shiftCorrK K (fun _ : Fin 1 => (0 : K[X])) n H| ≤ B := fun H hH => by
    have hH0 : H ≠ 0 := (Finset.mem_erase.mp hH).1
    obtain ⟨H', _, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hH).2
    have hHlt : H'.1.natDegree < n := by
      have := Polynomial.mem_degreeLT.mp H'.2
      rw [Polynomial.degree_eq_natDegree hH0] at this
      exact WithBot.coe_lt_coe.mp this
    rw [shiftCorrK_eq_fullSpaceWalshCorrK_zero]
    let sh : Fin (1 * 2) → K[X] := fun i =>
      if hi : i.1 < 1 then (0 : K[X]) else (0 : K[X]) + H'.1
    have hsh_inj : Function.Injective sh := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · simp only [sh, Fin.zero_eta, Fin.val_zero, zero_lt_one, ↓reduceDIte, Fin.mk_one, Fin.val_one,
          lt_self_iff_false, zero_add] at hij
        exact absurd hij.symm hH0
      · simp only [sh, Fin.mk_one, Fin.val_one, lt_self_iff_false, ↓reduceDIte, zero_add,
          Fin.zero_eta, Fin.val_zero, zero_lt_one] at hij
        exact absurd hij hH0
      · rfl
    have hsh_deg : ∀ i : Fin (1 * 2), (sh i).natDegree < n := fun i => by
      fin_cases i
      · simp only [sh, Fin.zero_eta, Fin.val_zero, zero_lt_one, ↓reduceDIte, Polynomial.natDegree_zero]
        omega
      · simp only [sh, Fin.mk_one, Fin.val_one, lt_self_iff_false, ↓reduceDIte, zero_add]
        exact hHlt
    exact hB sh hsh_inj hsh_deg
  calc (qK K : ℝ) ^ (-(n : ℤ)) * |∑ H ∈ Vn0, (monicDivisorCountK K D H : ℝ) * shiftCorrK K (fun _ : Fin 1 => (0 : K[X])) n H|
      ≤ (qK K : ℝ) ^ (-(n : ℤ)) * ∑ H ∈ Vn0, (monicDivisorCountK K D H : ℝ) * B :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun H hH => by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          exact mul_le_mul_of_nonneg_left (hper H hH) (Nat.cast_nonneg _)))) (by positivity)
    _ = ((qK K : ℝ) ^ (-(n : ℤ)) * ∑ H ∈ Vn0, (monicDivisorCountK K D H : ℝ)) * B := by
        rw [← Finset.sum_mul]; ring
    _ ≤ ((qK K : ℝ) ^ (-(n : ℤ)) * (qK K : ℝ) ^ n) * B :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (by exact_mod_cast sum_monicDivisorCountK_le (K := K) hDn.le) (by positivity)) hB_nn
    _ = B := by rw [_root_.zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity), one_mul]

/-- **Arbitrary-Polynomial Level-1 BDH Variance over Every `𝔽_{2^r}[X]`**:
for all `L ≥ 1`, injective `h : Fin L → K[X]`, and `A ≥ 1`,
`bdhVarianceK K h n D ≤ (1 + L²) q^{D - n} + C / n^A` for all `2 ≤ n` and `1 ≤ D < n`. -/
theorem thm_arbitrary_poly_bdh_variance_Fq {K : Type*} [Field K] [Fintype K] [CharP K 2]
    (L : ℕ) (hL : 1 ≤ L) (h : Fin L → K[X]) (hinj : Function.Injective h)
    (A : ℕ) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ n D : ℕ, 2 ≤ n → 1 ≤ D → D < n →
      bdhVarianceK K h n D ≤
        (1 + (L : ℝ) ^ 2) * (qK K : ℝ) ^ ((D : ℤ) - n) + C / (n : ℝ) ^ A := by
  have hk_pos : 1 ≤ L * 2 := by omega
  obtain ⟨C₁, hC₁pos, hC₁⟩ :=
    thm_uniform_moving_shift_walsh_poly_power_Fq (K := K) (k := L * 2) hk_pos A hA
  set Hmax : ℕ := Finset.univ.sup (fun i : Fin L => (h i).natDegree)
  set C : ℝ := C₁ + ((max Hmax 2 : ℕ) : ℝ) ^ A
  refine ⟨C, by dsimp only [C]; positivity, fun n D hn2 hD1 hDn => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hq_pos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  by_cases hsmall : n ≤ Hmax
  · rw [bdh_variance_exact_identity_K h n D hDn.le]
    set Vn0 := ((Finset.univ : Finset (Polynomial.degreeLT K n)).image Subtype.val).erase 0
    have hdiag : (qK K : ℝ) ^ ((D : ℤ) - n) * meanSqProdMuK K h n ≤
        (1 + (L : ℝ) ^ 2) * (qK K : ℝ) ^ ((D : ℤ) - n) := by
      have h1 : meanSqProdMuK K h n ≤ 1 + (L : ℝ) ^ 2 :=
        (meanSqProdMuK_le_one h n).trans (by nlinarith)
      calc (qK K : ℝ) ^ ((D : ℤ) - n) * meanSqProdMuK K h n
          ≤ (qK K : ℝ) ^ ((D : ℤ) - n) * (1 + (L : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (1 + (L : ℝ) ^ 2) * (qK K : ℝ) ^ ((D : ℤ) - n) := by ring
    have hoff : (qK K : ℝ) ^ (-(n : ℤ)) * ∑ H ∈ Vn0, (monicDivisorCountK K D H : ℝ) * shiftCorrK K h n H ≤ 1 := by
      calc _ ≤ (qK K : ℝ) ^ (-(n : ℤ)) * ∑ H ∈ Vn0, (monicDivisorCountK K D H : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun H _ =>
              (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_shiftCorrK_le_one h n H))
                (Nat.cast_nonneg _)).trans_eq (mul_one _))) (by positivity)
        _ ≤ (qK K : ℝ) ^ (-(n : ℤ)) * (qK K : ℝ) ^ n :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast sum_monicDivisorCountK_le (K := K) hDn.le) (by positivity)
        _ = 1 := by rw [_root_.zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
    have h1_le : (1 : ℝ) ≤ C / (n : ℝ) ^ A := by
      rw [one_le_div (pow_pos hn_pos A)]
      have hle : (n : ℝ) ≤ ((max Hmax 2 : ℕ) : ℝ) := by exact_mod_cast hsmall.trans (le_max_left Hmax 2)
      calc (n : ℝ) ^ A ≤ ((max Hmax 2 : ℕ) : ℝ) ^ A := pow_le_pow_left₀ hn_pos.le hle A
        _ ≤ C := by dsimp only [C]; linarith only [hC₁pos]
    exact add_le_add hdiag (hoff.trans h1_le)
  · push Not at hsmall
    have hdeg : ∀ i : Fin L, (h i).natDegree < n := fun i =>
      lt_of_le_of_lt (Finset.le_sup (f := fun j : Fin L => (h j).natDegree) (Finset.mem_univ i)) hsmall
    have hbd := bdh_variance_le_of_walsh_bound_K hL hD1 hDn hinj hdeg (B := C₁ / (n : ℝ) ^ A)
      (by positivity) (fun shifts hsinj hsdeg => hC₁ n hn2 shifts hsinj hsdeg 0)
    have hC1_le : C₁ / (n : ℝ) ^ A ≤ C / (n : ℝ) ^ A :=
      div_le_div_of_nonneg_right (by dsimp only [C]; linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) (max Hmax 2)) A])
        (by positivity)
    linarith only [hbd, hC1_le]

/-- **Super-Polynomial Level-1 BDH Variance over Every `𝔽_{2^r}[X]`**:
for all `L ≥ 1`, injective `h : Fin L → K[X]`, and every `c < 1 / log 2`,
`bdhVarianceK K h n D ≤ (1 + L²) q^{D - n} + C exp(-c (log n) (log log n))`
for all `3 ≤ n` and `1 ≤ D < n`. -/
theorem thm_superpoly_bdh_variance_Fq {K : Type*} [Field K] [Fintype K] [CharP K 2]
    (L : ℕ) (hL : 1 ≤ L) (h : Fin L → K[X]) (hinj : Function.Injective h)
    {c : ℝ} (hc : c < 1 / Real.log 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ n D : ℕ, 3 ≤ n → 1 ≤ D → D < n →
      bdhVarianceK K h n D ≤
        (1 + (L : ℝ) ^ 2) * (qK K : ℝ) ^ ((D : ℤ) - n) +
        C * Real.exp (-c * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  have hk_pos : 1 ≤ L * 2 := by omega
  obtain ⟨C₁, hC₁pos, hC₁⟩ :=
    thm_uniform_moving_shift_walsh_superpoly_Fq (K := K) (k := L * 2) hk_pos hc
  set Hmax : ℕ := Finset.univ.sup (fun i : Fin L => (h i).natDegree)
  set M₀ : ℕ := max Hmax 3
  set a : ℝ := max c 0
  set C : ℝ := C₁ + Real.exp (a * Real.log (M₀ : ℝ) * Real.log (Real.log (M₀ : ℝ)))
  refine ⟨C, by dsimp only [C]; positivity, fun n D hn3 hD1 hDn => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hq_pos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hlogn_gt1 : 1 < Real.log (n : ℝ) := log_n_gt_one_of_ge_three_35 hn3
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn_gt1]
  have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hlogn_gt1
  by_cases hsmall : n ≤ Hmax
  · rw [bdh_variance_exact_identity_K h n D hDn.le]
    set Vn0 := ((Finset.univ : Finset (Polynomial.degreeLT K n)).image Subtype.val).erase 0
    have hdiag : (qK K : ℝ) ^ ((D : ℤ) - n) * meanSqProdMuK K h n ≤
        (1 + (L : ℝ) ^ 2) * (qK K : ℝ) ^ ((D : ℤ) - n) := by
      have h1 : meanSqProdMuK K h n ≤ 1 + (L : ℝ) ^ 2 :=
        (meanSqProdMuK_le_one h n).trans (by nlinarith)
      calc (qK K : ℝ) ^ ((D : ℤ) - n) * meanSqProdMuK K h n
          ≤ (qK K : ℝ) ^ ((D : ℤ) - n) * (1 + (L : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (1 + (L : ℝ) ^ 2) * (qK K : ℝ) ^ ((D : ℤ) - n) := by ring
    have hoff : (qK K : ℝ) ^ (-(n : ℤ)) * ∑ H ∈ Vn0, (monicDivisorCountK K D H : ℝ) * shiftCorrK K h n H ≤ 1 := by
      calc _ ≤ (qK K : ℝ) ^ (-(n : ℤ)) * ∑ H ∈ Vn0, (monicDivisorCountK K D H : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun H _ =>
              (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_shiftCorrK_le_one h n H))
                (Nat.cast_nonneg _)).trans_eq (mul_one _))) (by positivity)
        _ ≤ (qK K : ℝ) ^ (-(n : ℤ)) * (qK K : ℝ) ^ n :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast sum_monicDivisorCountK_le (K := K) hDn.le) (by positivity)
        _ = 1 := by rw [_root_.zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
    have hn_le_M0 : (n : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hsmall.trans (le_max_left Hmax 3)
    have hlog_le : Real.log (n : ℝ) ≤ Real.log (M₀ : ℝ) := Real.log_le_log hn_pos hn_le_M0
    have hll_le : Real.log (Real.log (n : ℝ)) ≤ Real.log (Real.log (M₀ : ℝ)) :=
      Real.log_le_log hlogn_pos hlog_le
    have ha_nn : 0 ≤ a := le_max_right c 0
    have hca : c ≤ a := le_max_left c 0
    have hprod : c * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤
        a * Real.log (M₀ : ℝ) * Real.log (Real.log (M₀ : ℝ)) := by
      have hMlog_pos : 0 < Real.log (M₀ : ℝ) := lt_of_lt_of_le hlogn_pos hlog_le
      calc c * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))
          ≤ a * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hca hlogn_pos.le) hll_pos.le
        _ ≤ a * Real.log (M₀ : ℝ) * Real.log (Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le ha_nn) hll_pos.le
        _ ≤ a * Real.log (M₀ : ℝ) * Real.log (Real.log (M₀ : ℝ)) :=
            mul_le_mul_of_nonneg_left hll_le (mul_nonneg ha_nn hMlog_pos.le)
    have h1_le : (1 : ℝ) ≤ C * Real.exp (-c * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
      have hsub : (1 : ℝ) ≤ Real.exp (a * Real.log (M₀ : ℝ) * Real.log (Real.log (M₀ : ℝ))) *
          Real.exp (-c * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by linarith only [hprod])
      exact hsub.trans (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith only [hC₁pos]) (Real.exp_pos _).le)
    exact add_le_add hdiag (hoff.trans h1_le)
  · push Not at hsmall
    have hdeg : ∀ i : Fin L, (h i).natDegree < n := fun i =>
      lt_of_le_of_lt (Finset.le_sup (f := fun j : Fin L => (h j).natDegree) (Finset.mem_univ i)) hsmall
    have hbd := bdh_variance_le_of_walsh_bound_K hL hD1 hDn hinj hdeg
      (B := C₁ * Real.exp (-c * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))))
      (by positivity) (fun shifts hsinj hsdeg => hC₁ n hn3 shifts hsinj hsdeg 0)
    have hC1_le : C₁ * Real.exp (-c * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) ≤
        C * Real.exp (-c * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) :=
      mul_le_mul_of_nonneg_right
        (by dsimp only [C]; linarith [Real.exp_pos (a * Real.log (M₀ : ℝ) * Real.log (Real.log (M₀ : ℝ)))])
        (Real.exp_pos _).le
    linarith only [hbd, hC1_le]

/-- **Arbitrary-Polynomial Exact Single-`μ` Level-1 BDH Asymptotic over Every `𝔽_{2^r}[X]`**:
for all `A ≥ 1`, `|bdhVarianceK K ![0] n D - (1 - 1/q) q^{D-n}| ≤ C / n^A` (`2 ≤ n`, `1 ≤ D < n`). -/
theorem thm_arbitrary_poly_bdh_asymptotic_single_Fq {K : Type*} [Field K] [Fintype K] [CharP K 2]
    (A : ℕ) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ n D : ℕ, 2 ≤ n → 1 ≤ D → D < n →
      |bdhVarianceK K (fun _ : Fin 1 => (0 : K[X])) n D -
          (1 - 1 / (qK K : ℝ)) * (qK K : ℝ) ^ ((D : ℤ) - n)| ≤
        C / (n : ℝ) ^ A := by
  obtain ⟨C₁, hC₁pos, hC₁⟩ :=
    thm_uniform_moving_shift_walsh_poly_power_Fq (K := K) (k := 2) (by decide) A hA
  refine ⟨C₁, hC₁pos, fun n D hn2 hD1 hDn => ?_⟩
  exact bdh_variance_single_abs_sub_le_of_walsh_bound_K hn2 hD1 hDn (B := C₁ / (n : ℝ) ^ A)
    (by positivity) (fun shifts hsinj hsdeg => hC₁ n hn2 shifts hsinj hsdeg 0)

/-- **Super-Polynomial Exact Single-`μ` Level-1 BDH Asymptotic over Every `𝔽_{2^r}[X]`**:
for every `c < 1 / log 2`, there exists `C > 0` such that for all `3 ≤ n` and `1 ≤ D < n`:
`|bdhVarianceK K (fun _ : Fin 1 => 0) n D - (1 - 1 / q) q^{D - n}| ≤ C exp(-c (log n) (log log n))`. -/
theorem thm_superpoly_bdh_asymptotic_single_Fq {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {c : ℝ} (hc : c < 1 / Real.log 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ n D : ℕ, 3 ≤ n → 1 ≤ D → D < n →
      |bdhVarianceK K (fun _ : Fin 1 => (0 : K[X])) n D -
          (1 - 1 / (qK K : ℝ)) * (qK K : ℝ) ^ ((D : ℤ) - n)| ≤
        C * Real.exp (-c * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  obtain ⟨C₁, hC₁pos, hC₁⟩ :=
    thm_uniform_moving_shift_walsh_superpoly_Fq (K := K) (k := 2) (by decide) hc
  refine ⟨C₁, hC₁pos, fun n D hn3 hD1 hDn => ?_⟩
  exact bdh_variance_single_abs_sub_le_of_walsh_bound_K (by omega) hD1 hDn
    (B := C₁ * Real.exp (-c * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))))
    (by positivity) (fun shifts hsinj hsdeg => hC₁ n hn3 shifts hsinj hsdeg 0)

/-- **Super-Polynomial Relative BDH Asymptotic Corollary over Every `𝔽_{2^r}[X]`**:
for any `c₀ < c < 1 / log 2`, throughout the entire super-polynomial range
`n - D ≤ (c₀ / log q) * (log n) * (log log n)`, the relative error satisfies
`|V_BDH(n, D) / ((1 - 1/q) q^{D - n}) - 1| ≤ C * exp(-(c - c₀) (log n) (log log n))`. -/
theorem cor_superpoly_bdh_ratio_single_Fq {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {c₀ c : ℝ} (hc0c : c₀ < c) (hc : c < 1 / Real.log 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ n D : ℕ, 3 ≤ n → 1 ≤ D → D < n →
      ((n - D : ℕ) : ℝ) ≤ (c₀ / Real.log (qK K : ℝ)) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) →
      |bdhVarianceK K (fun _ : Fin 1 => (0 : K[X])) n D /
          ((1 - 1 / (qK K : ℝ)) * (qK K : ℝ) ^ ((D : ℤ) - n)) - 1| ≤
        C * Real.exp (-(c - c₀) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  have _ := hc0c
  obtain ⟨C₁, hC₁pos, hC₁⟩ := thm_superpoly_bdh_asymptotic_single_Fq (K := K) hc
  have hq2 : (2 : ℝ) ≤ (qK K : ℝ) := qK_cast_ge_two (K := K)
  have hq_pos : (0 : ℝ) < (qK K : ℝ) := by linarith only [hq2]
  have hlogq_pos : 0 < Real.log (qK K : ℝ) := Real.log_pos (by linarith only [hq2])
  have hfac_pos : (0 : ℝ) < 1 - 1 / (qK K : ℝ) := by
    have : 1 / (qK K : ℝ) ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hq2
    linarith only [this]
  set C : ℝ := C₁ / (1 - 1 / (qK K : ℝ))
  refine ⟨C, by dsimp only [C]; positivity, fun n D hn3 hD1 hDn hrange => ?_⟩
  set M : ℝ := (1 - 1 / (qK K : ℝ)) * (qK K : ℝ) ^ ((D : ℤ) - n)
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have hrew : bdhVarianceK K (fun _ : Fin 1 => (0 : K[X])) n D / M - 1 =
      (bdhVarianceK K (fun _ : Fin 1 => (0 : K[X])) n D - M) / M := by
    field_simp [hM_pos.ne']
  rw [hrew, abs_div, abs_of_pos hM_pos]
  have hnum := hC₁ n D hn3 hD1 hDn
  have hq_inv : ((qK K : ℝ) ^ ((D : ℤ) - n))⁻¹ = Real.exp (((n - D : ℕ) : ℝ) * Real.log (qK K : ℝ)) := by
    rw [← zpow_neg, show -((D : ℤ) - (n : ℤ)) = ((n - D : ℕ) : ℤ) by omega, zpow_natCast,
      mul_comm, Real.exp_mul, Real.exp_log hq_pos, Real.rpow_natCast]
  have hq_exp_le : Real.exp (((n - D : ℕ) : ℝ) * Real.log (qK K : ℝ)) ≤
      Real.exp (c₀ * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
    apply Real.exp_le_exp.mpr
    have h1 := mul_le_mul_of_nonneg_right hrange hlogq_pos.le
    refine h1.trans_eq ?_
    field_simp [hlogq_pos.ne']
  calc |bdhVarianceK K (fun _ : Fin 1 => (0 : K[X])) n D - M| / M
      ≤ (C₁ * Real.exp (-c * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)))) / M :=
        div_le_div_of_nonneg_right hnum hM_pos.le
    _ = C * Real.exp (-c * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) *
          ((qK K : ℝ) ^ ((D : ℤ) - n))⁻¹ := by
        dsimp only [C, M]; field_simp [hfac_pos.ne']
    _ = C * (Real.exp (-c * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) *
          Real.exp (((n - D : ℕ) : ℝ) * Real.log (qK K : ℝ))) := by rw [hq_inv]; ring
    _ ≤ C * (Real.exp (-c * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) *
          Real.exp (c₀ * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq_exp_le (Real.exp_pos _).le)
          (by dsimp only [C]; positivity)
    _ = C * Real.exp (-(c - c₀) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
        rw [← Real.exp_add]; congr 2; ring

/-! ## §4. Exact `𝔽₂[X]` Specialization Bridged to `Char2Chowla.Part25c3.bdhVariance` -/

theorem bdhVarianceK_ZMod2_eq_bdhVariance {L : ℕ} (h : Fin L → (ZMod 2)[X]) (n D : ℕ) :
    bdhVarianceK (ZMod 2) h n D = Char2Chowla.Part25c3.bdhVariance h n D := by
  unfold bdhVarianceK Char2Chowla.Part25c3.bdhVariance
  have hq : (qK (ZMod 2) : ℝ) = (2 : ℝ) := by simp [qK, ZMod.card]
  rw [hq]
  refine congrArg (fun s => (1 / (2 : ℝ) ^ (2 * n)) * s) ?_
  refine Finset.sum_congr (by ext x; simp) (fun Q _ => ?_)
  refine Finset.sum_congr (by ext x; simp) (fun a _ => ?_)
  refine congrArg (fun s => s ^ 2) ?_
  refine Finset.sum_congr (by ext x; simp) (fun F _ => ?_)
  unfold prodMuK Char2Chowla.Part25c3.prodMu
  congr 1
  exact Finset.prod_congr rfl (fun i _ => Char2Chowla.Part30c.muK_eq_muZMod2 _)

/-- **Super-Polynomial Level-1 BDH Variance over `𝔽₂[X]`** (bridged to `Part25c3.bdhVariance`). -/
theorem thm_superpoly_bdh_variance_F2 (L : ℕ) (hL : 1 ≤ L) (h : Fin L → (ZMod 2)[X])
    (hinj : Function.Injective h) {c : ℝ} (hc : c < 1 / Real.log 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ n D : ℕ, 3 ≤ n → 1 ≤ D → D < n →
      Char2Chowla.Part25c3.bdhVariance h n D ≤
        (1 + (L : ℝ) ^ 2) * (2 : ℝ) ^ ((D : ℤ) - n) +
        C * Real.exp (-c * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  obtain ⟨C, hCpos, hC⟩ := thm_superpoly_bdh_variance_Fq (K := ZMod 2) L hL h hinj hc
  refine ⟨C, hCpos, fun n D hn3 hD1 hDn => ?_⟩
  rw [← bdhVarianceK_ZMod2_eq_bdhVariance]
  have hq : (qK (ZMod 2) : ℝ) = (2 : ℝ) := by simp [qK, ZMod.card]
  simpa only [hq] using hC n D hn3 hD1 hDn

/-- **Super-Polynomial Exact Single-`μ` Level-1 BDH Asymptotic over `𝔽₂[X]`** (bridged to `Part25c3.bdhVariance`). -/
theorem thm_superpoly_bdh_asymptotic_single_F2 {c : ℝ} (hc : c < 1 / Real.log 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ n D : ℕ, 3 ≤ n → 1 ≤ D → D < n →
      |Char2Chowla.Part25c3.bdhVariance (fun _ : Fin 1 => (0 : (ZMod 2)[X])) n D -
          (1 / 2 : ℝ) * (2 : ℝ) ^ ((D : ℤ) - n)| ≤
        C * Real.exp (-c * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  obtain ⟨C, hCpos, hC⟩ := thm_superpoly_bdh_asymptotic_single_Fq (K := ZMod 2) hc
  refine ⟨C, hCpos, fun n D hn3 hD1 hDn => ?_⟩
  rw [← bdhVarianceK_ZMod2_eq_bdhVariance]
  have hq : (qK (ZMod 2) : ℝ) = (2 : ℝ) := by simp [qK, ZMod.card]
  have hbd := hC n D hn3 hD1 hDn
  rw [hq] at hbd
  simpa only [show (1 : ℝ) - 1 / (2 : ℝ) = 1 / 2 by norm_num] using hbd

end GeneralChar2Field

end SuperPolyChar2.Part35
