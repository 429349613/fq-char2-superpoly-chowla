/-
Copyright (c) 2026 Changlong Du. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Depends on upstream `Char2Chowla` (`CappuChira/fq-char2-full-chowla-collapse`, MIT license).
-/
import SuperPolyChar2.Part34c1LiouvilleChowlaClosure
import SuperPolyChar2.Part34b2SingleWalshEngine

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Frontier 5A-1 — Part 34c: Final Closure of Super-Polynomial Liouville `λ`-Chowla, Single-Liouville Walsh `L^∞` & Gowers `U²`

Re-exports all Liouville `λ`-Chowla theorems from `Part34c1LiouvilleChowlaClosure` and proves the
single-Liouville (`L = 1`) Walsh `L^∞` and Gowers `U²` theorems over every characteristic-2 finite
field `K` (`q = 2^r ≥ 2`, down to fixed `𝔽₂[T]`):

1. **Arbitrary-Polynomial Liouville `λ`-Chowla** (in `Part34c1`):
   - `thm_arbitrary_poly_liouville_chowla_Fq` & `thm_arbitrary_poly_liouville_chowla_F2`
2. **Super-Polynomial Liouville `λ`-Chowla (`c < 1 / ln 2`)** (in `Part34c1`):
   - `thm_superpoly_liouville_chowla_Fq` & `thm_superpoly_liouville_chowla_F2`
3. **Arbitrary-Polynomial Single-Liouville Walsh `L^∞` (`O((ln n)^d / n^d)`, MF-5)**:
   - `thm_arbitrary_poly_single_liouville_walsh_Fq` & `thm_arbitrary_poly_single_liouville_walsh_F2`
4. **Super-Polynomial Single-Liouville Walsh `L^∞` (`c < 1 / ln 2`)**:
   - `thm_superpoly_single_liouville_walsh_Fq` & `thm_superpoly_single_liouville_walsh_F2`
5. **Super-Polynomial Single-Liouville Gowers `U²` (`c < 1 / (2 ln 2)`)**:
   - `thm_superpoly_single_liouville_U2_Fq` & `thm_superpoly_single_liouville_U2_F2`
-/

namespace SuperPolyChar2.Part34

open Polynomial Finset
open Char2Chowla.Part25d1
open Char2Chowla.Part27a1
open Char2Chowla.Part27b2D
open Char2Chowla.Part29c1
open SuperPolyChar2.Part32a
open SuperPolyChar2.Part32b
open SuperPolyChar2.Part32c
open SuperPolyChar2.Part32d
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable local instance instFintypeDegreeLTK_34c (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Fintype (degreeLT F n) := fintypeDegreeLTK F n

noncomputable local instance instFintypeMonicDegK_34c (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Fintype (MonicDegK F n) := fintypeMonicDegK F n

/-! ## Section 1: Single-Liouville Walsh Correlation & Exact Square-Divisor Decomposition -/

/-- Single-Liouville Walsh-twisted correlation on `MonicDegK K n`:
`𝔼_{F monic deg n} (-1)^{γ(F)} λ(F)`. -/
noncomputable def liouvilleWalshCorrK (K : Type*) [Field K] [Fintype K] [CharP K 2]
    (n : ℕ) (γ : K[X] →+ ZMod 2) : ℝ :=
  (1 / (qK K : ℝ) ^ n) * ∑ F : MonicDegK K n, walshSign (γ F.1) * (lamK F.1 : ℝ)

/-- Single-Liouville function viewed on the additive group `degreeLT K n`: `x ↦ λ(X^n + x)`. -/
noncomputable def liouvilleOnVnK (K : Type*) [Field K] [Fintype K] [CharP K 2] (n : ℕ) :
    degreeLT K n → ℝ :=
  fun x => (lamK (monicOfDegLT (K := K) n x).1 : ℝ)

/-- Gowers `U²` fourth power `‖λ_n‖_{U²}^4` on `degreeLT K n`. -/
noncomputable def liouvilleU2Pow4K (K : Type*) [Field K] [Fintype K] [CharP K 2] (n : ℕ) : ℝ :=
  gowersNormPow 2 (liouvilleOnVnK K n)

theorem abs_liouvilleWalshCorrK_le_one (n : ℕ) (γ : K[X] →+ ZMod 2) :
    |liouvilleWalshCorrK K n γ| ≤ 1 := by
  unfold liouvilleWalshCorrK
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  rw [abs_mul, abs_of_pos (one_div_pos.mpr (pow_pos hqpos n)), one_div, inv_mul_eq_div, div_le_one (pow_pos hqpos n)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ F : MonicDegK K n, |walshSign (γ F.1) * (lamK F.1 : ℝ)|
      ≤ ∑ _F : MonicDegK K n, (1 : ℝ) := Finset.sum_le_sum (fun F _ => by
        rw [abs_mul, abs_walshSign_eq_one, one_mul]
        have hlam : |lamK F.1| ≤ 1 := by unfold lamK; split_ifs <;> simp [abs_pow]
        exact_mod_cast hlam)
    _ = (qK K : ℝ) ^ n := by rw [Finset.sum_const, Finset.card_univ, card_monicDegK, nsmul_eq_mul, mul_one, Nat.cast_pow]

/-- Dilated additive character `G ↦ γ(d² * G)`. -/
noncomputable def mulSqAddHom (d : K[X]) (γ : K[X] →+ ZMod 2) : K[X] →+ ZMod 2 where
  toFun G := γ (d ^ 2 * G)
  map_zero' := by simp
  map_add' G₁ G₂ := by rw [mul_add, map_add]

/-- Degree-`< n` truncation `AddMonoidHom K[X] (degreeLT K n)` (self-contained, zero extra imports). -/
noncomputable def truncDegLTHom34 (K : Type*) [Field K] (n : ℕ) : K[X] →+ degreeLT K n where
  toFun f := ⟨∑ i ∈ Finset.range n, Polynomial.monomial i (f.coeff i), by
    rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    change (Polynomial.lcoeff K m) (∑ i ∈ Finset.range n, Polynomial.monomial i (f.coeff i)) = 0
    rw [map_sum]
    refine Finset.sum_eq_zero (fun i hi => ?_)
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_eq_of_ne (by have := Finset.mem_range.mp hi; omega)]⟩
  map_zero' := Subtype.ext (by simp)
  map_add' f g := Subtype.ext (by
    change (∑ i ∈ Finset.range n, Polynomial.monomial i ((f + g).coeff i)) =
      (∑ i ∈ Finset.range n, Polynomial.monomial i (f.coeff i)) +
      (∑ i ∈ Finset.range n, Polynomial.monomial i (g.coeff i))
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by rw [Polynomial.coeff_add, map_add]))

omit [Fintype K] [CharP K 2] in
theorem truncDegLTHom34_monicOfDegLT (n : ℕ) (x : degreeLT K n) :
    truncDegLTHom34 K n (Polynomial.X ^ n + x.1) = x := by
  apply Subtype.ext
  change (∑ i ∈ Finset.range n, Polynomial.monomial i ((Polynomial.X ^ n + x.1).coeff i)) = x.1
  ext m
  change (Polynomial.lcoeff K m) (∑ i ∈ Finset.range n, Polynomial.monomial i ((Polynomial.X ^ n + x.1).coeff i)) = x.1.coeff m
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply]
  by_cases hm : m < n
  · rw [Finset.sum_eq_single m]
    · rw [Polynomial.coeff_monomial_same, Polynomial.coeff_add, Polynomial.coeff_X_pow,
        ite_eq_right (by omega), zero_add]
    · intro i _ hne; rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne hne.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr hm) hnot
  · have hsum0 : (∑ i ∈ Finset.range n, (Polynomial.monomial i ((Polynomial.X ^ n + x.1).coeff i)).coeff m) = 0 :=
      Finset.sum_eq_zero (fun i hi => by
        rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne (by have := Finset.mem_range.mp hi; omega)])
    rw [hsum0]
    exact (Polynomial.degree_lt_iff_coeff_zero _ _).mp (Polynomial.mem_degreeLT.mp x.2) m (by omega) |>.symm

/-- Exact identity connecting `walshHat (liouvilleOnVnK K n) γ` to `liouvilleWalshCorrK`. -/
theorem walshHat_liouvilleOnVnK_eq (n : ℕ) (γ : degreeLT K n →+ ZMod 2) :
    walshHat (liouvilleOnVnK K n) γ = liouvilleWalshCorrK K n (γ.comp (truncDegLTHom34 K n)) := by
  unfold walshHat liouvilleOnVnK liouvilleWalshCorrK
  rw [card_degreeLTK, Nat.cast_pow]
  congr 1
  rw [← Equiv.sum_comp (monicOfDegLT (K := K) n)]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  congr 2
  change γ x = γ (truncDegLTHom34 K n (Polynomial.X ^ n + x.1))
  rw [truncDegLTHom34_monicOfDegLT]

/-- Keep the individual degree weights of the square-divisor expansion. -/
theorem abs_liouvilleWalshCorrK_le_degree_profile (n : ℕ) (M : ℕ → ℝ)
    (hM : ∀ d ≤ n/2, ∀ η : K[X] →+ ZMod 2, |singleMuWalshCorrK K (n-2*d) η| ≤ M d)
    (γ : K[X] →+ ZMod 2) :
    |liouvilleWalshCorrK K n γ| ≤ ∑ d ∈ Finset.range (n/2+1), (1/(qK K:ℝ))^d*M d := by
  have hqpos := qK_cast_pos (K:=K)
  have hexp_F : ∀ F : MonicDegK K n, walshSign (γ F.1) * (lamK F.1 : ℝ) =
      ∑ d ∈ monicDegLEFinset K (n / 2),
        if d ^ 2 ∣ F.1 then walshSign (γ F.1) * (muK (F.1 /ₘ d ^ 2) : ℝ) else 0 := fun F => by
    rw [lamK_eq_sum_sqDiv_K (N := n / 2) F.2.1 (by rw [F.2.2]), Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    split_ifs <;> simp
  have hsum_d : liouvilleWalshCorrK K n γ =
      ∑ d ∈ monicDegLEFinset K (n / 2),
        (1 / (qK K : ℝ) ^ (2 * d.natDegree)) * singleMuWalshCorrK K (n - 2 * d.natDegree) (mulSqAddHom d γ) := by
    unfold liouvilleWalshCorrK
    simp_rw [hexp_F]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    obtain ⟨hdm, hdle⟩ := mem_monicDegLEFinset.mp hd
    set δ := d.natDegree
    have h2δ : 2 * δ ≤ n := by omega
    have hd2m : (d ^ 2).Monic := hdm.pow 2
    have hd2d : (d ^ 2).natDegree = 2 * δ := hdm.natDegree_pow 2
    have hpow : (1 / (qK K : ℝ) ^ n) = (1 / (qK K : ℝ) ^ (2 * δ)) * (1 / (qK K : ℝ) ^ (n - 2 * δ)) := by
      rw [one_div_mul_one_div, ← pow_add, Nat.add_sub_of_le h2δ]
    unfold singleMuWalshCorrK
    rw [hpow, mul_assoc]; congr 1; congr 1
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    symm
    refine Finset.sum_bij (fun G _ => ⟨d ^ 2 * G.1, hd2m.mul G.2.1, by
      rw [Polynomial.natDegree_mul hd2m.ne_zero G.2.1.ne_zero, hd2d, G.2.2]; omega⟩) ?_ ?_ ?_ ?_
    · intro G _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, dvd_mul_right _ _⟩
    · intro G₁ _ G₂ _ heq; exact Subtype.ext (mul_left_cancel₀ hd2m.ne_zero (congrArg Subtype.val heq))
    · intro F hF
      set G := F.1 /ₘ d ^ 2
      have hDG : d ^ 2 * G = F.1 := by
        have h1 := Polynomial.modByMonic_add_div F.1 (d ^ 2)
        rwa [(Polynomial.modByMonic_eq_zero_iff_dvd hd2m).mpr (Finset.mem_filter.mp hF).2, zero_add] at h1
      have hG0 : G ≠ 0 := fun h0 => F.2.1.ne_zero (by rw [← hDG, h0, mul_zero])
      have hGm : G.Monic := by
        have hl := congrArg Polynomial.leadingCoeff hDG
        rw [Polynomial.leadingCoeff_mul, hd2m.leadingCoeff, one_mul, F.2.1.leadingCoeff] at hl; exact hl
      have hGd : G.natDegree = n - 2 * δ := by
        have hd' := congrArg Polynomial.natDegree hDG
        rw [Polynomial.natDegree_mul hd2m.ne_zero hG0, hd2d, F.2.2] at hd'; omega
      exact ⟨⟨G, hGm, hGd⟩, Finset.mem_univ _, Subtype.ext hDG⟩
    · intro G _
      rw [Polynomial.mul_divByMonic_cancel_left _ hd2m]; rfl
  rw [hsum_d]
  have htri : |∑ d ∈ monicDegLEFinset K (n / 2),
      (1 / (qK K : ℝ) ^ (2 * d.natDegree)) * singleMuWalshCorrK K (n - 2 * d.natDegree) (mulSqAddHom d γ)| ≤
      ∑ δ ∈ Finset.range (n / 2 + 1), (1 / (qK K : ℝ)) ^ δ * (M δ) := by
    have hsplit_deg : monicDegLEFinset K (n / 2) =
        (Finset.range (n / 2 + 1)).biUnion (fun δ => (univ : Finset (MonicDegK K δ)).image Subtype.val) := by
      ext f; simp only [mem_monicDegLEFinset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hm, hd⟩; exact ⟨f.natDegree, by omega, ⟨f, hm, rfl⟩, rfl⟩
      · rintro ⟨δ, hδ, ⟨g, hg⟩⟩; subst hg; exact ⟨g.2.1, by rw [g.2.2]; omega⟩
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [hsplit_deg, Finset.sum_biUnion]
    · refine Finset.sum_le_sum (fun δ hδ => ?_)
      have hpt : ∀ d ∈ (univ : Finset (MonicDegK K δ)).image Subtype.val,
          |(1 / (qK K : ℝ) ^ (2 * d.natDegree)) * singleMuWalshCorrK K (n - 2 * d.natDegree) (mulSqAddHom d γ)| ≤
            (1 / (qK K : ℝ) ^ (2 * δ)) * (M δ) := fun d hd => by
        obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hd
        rw [g.2.2, abs_mul, abs_of_pos (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact hM δ (by have := Finset.mem_range.mp hδ; omega) (mulSqAddHom g.1 γ)
      have hcard_img : ((univ : Finset (MonicDegK K δ)).image Subtype.val).card = qK K ^ δ := by
        rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ, card_monicDegK]
      calc _ ≤ ∑ _d ∈ (univ : Finset (MonicDegK K δ)).image Subtype.val,
              ((1 / (qK K : ℝ) ^ (2 * δ)) * (M δ)) := Finset.sum_le_sum hpt
        _ = (qK K : ℝ) ^ δ * ((1 / (qK K : ℝ) ^ (2 * δ)) * (M δ)) := by
            rw [Finset.sum_const, hcard_img, nsmul_eq_mul, Nat.cast_pow]
        _ = (1 / (qK K : ℝ)) ^ δ * (M δ) := by
            rw [one_div_pow, show (qK K : ℝ) ^ (2 * δ) = (qK K : ℝ) ^ δ * (qK K : ℝ) ^ δ by rw [← pow_add, two_mul]]
            field_simp [hqpos.ne']
    · intro δ₁ _ δ₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro d h1 h2
      obtain ⟨g₁, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨g₂, _, heq⟩ := Finset.mem_image.mp h2
      exact hne (g₁.2.2.symm.trans ((congrArg Polynomial.natDegree heq.symm).trans g₂.2.2))
  exact htri

/-- **Exact Single-Liouville Square-Divisor Walsh Decomposition**:
`|liouvilleWalshCorrK K n γ| ≤ 2 * M_A + 2 * (1 / 2) ^ Kcut` whenever `Kcut ≤ n / 2` and
`|singleMuWalshCorrK K (n - 2 * δ) γ'| ≤ M_A` uniformly for all `δ < Kcut` and all `γ'`. -/
theorem abs_liouvilleWalshCorrK_le_two_region {n Kcut : ℕ} (hKcut : Kcut ≤ n / 2)
    {M_A : ℝ} (hMA_nn : 0 ≤ M_A)
    (hRegA : ∀ δ : ℕ, δ < Kcut → ∀ γ' : K[X] →+ ZMod 2, |singleMuWalshCorrK K (n - 2 * δ) γ'| ≤ M_A)
    (γ : K[X] →+ ZMod 2) :
    |liouvilleWalshCorrK K n γ| ≤ 2 * M_A + 2 * (1 / 2 : ℝ) ^ Kcut := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hinv_le : (1 / (qK K : ℝ)) ≤ (1 / 2 : ℝ) := one_div_le_one_div_of_le (by norm_num) (qK_cast_ge_two (K := K))
  apply (abs_liouvilleWalshCorrK_le_degree_profile n (fun d => if d<Kcut then M_A else 1) (fun d _ η => by
    split_ifs with hd
    · exact hRegA d hd η
    · exact abs_singleMuWalshCorrK_le_one η (n-2*d)) γ).trans
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n / 2 + 1)) (fun δ => δ < Kcut)]
  have hfltA : (Finset.range (n / 2 + 1)).filter (fun δ => δ < Kcut) = Finset.range Kcut := by
    ext δ; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hfltA]
  have hpartA : (∑ δ ∈ Finset.range Kcut, (1 / (qK K : ℝ)) ^ δ * (if δ < Kcut then M_A else 1)) ≤ 2 * M_A := by
    have hrew : (∑ δ ∈ Finset.range Kcut, (1 / (qK K : ℝ)) ^ δ * (if δ < Kcut then M_A else 1)) =
        M_A * ∑ δ ∈ Finset.range Kcut, (1 / (qK K : ℝ)) ^ δ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun δ hδ => by rw [ite_eq_left (Finset.mem_range.mp hδ), mul_comm])
    rw [hrew]
    have hgeom : ∑ δ ∈ Finset.range Kcut, (1 / (qK K : ℝ)) ^ δ ≤ 2 := by
      calc _ ≤ ∑ δ ∈ Finset.range Kcut, (1 / 2 : ℝ) ^ δ :=
            Finset.sum_le_sum (fun δ _ => pow_le_pow_left₀ (by positivity) hinv_le δ)
        _ = ((1 / 2 : ℝ) ^ Kcut - 1) / (1 / 2 - 1) := geom_sum_eq (by norm_num) Kcut
        _ ≤ 2 := by
            have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ Kcut := by positivity
            linarith [show ((1 / 2 : ℝ) ^ Kcut - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ Kcut by ring]
    linarith [mul_le_mul_of_nonneg_left hgeom hMA_nn]
  have hpartB : (∑ δ ∈ (Finset.range (n / 2 + 1)).filter (fun δ => ¬ δ < Kcut),
      (1 / (qK K : ℝ)) ^ δ * (if δ < Kcut then M_A else 1)) ≤ 2 * (1 / 2 : ℝ) ^ Kcut := by
    have hsum_eq : (∑ δ ∈ (Finset.range (n / 2 + 1)).filter (fun δ => ¬ δ < Kcut),
        (1 / (qK K : ℝ)) ^ δ * (if δ < Kcut then M_A else 1)) ≤
        ∑ δ ∈ (Finset.range (n / 2 + 1)).filter (fun δ => Kcut ≤ δ), (1 / 2 : ℝ) ^ Kcut * (1 / 2 : ℝ) ^ (δ - Kcut) := by
      have hf : (Finset.range (n / 2 + 1)).filter (fun δ => ¬ δ < Kcut) =
          (Finset.range (n / 2 + 1)).filter (fun δ => Kcut ≤ δ) := by ext δ; simp only [Finset.mem_filter, not_lt]
      rw [hf]; refine Finset.sum_le_sum (fun δ hδ => ?_)
      have hge : Kcut ≤ δ := (Finset.mem_filter.mp hδ).2
      rw [ite_eq_right (not_lt.mpr hge), mul_one, ← pow_add, Nat.add_sub_of_le hge]
      exact pow_le_pow_left₀ (by positivity) hinv_le δ
    refine hsum_eq.trans ?_
    rw [← Finset.mul_sum]
    have hre : ∑ δ ∈ (Finset.range (n / 2 + 1)).filter (fun δ => Kcut ≤ δ), (1 / 2 : ℝ) ^ (δ - Kcut) =
        ∑ t ∈ Finset.range (n / 2 + 1 - Kcut), (1 / 2 : ℝ) ^ t := by
      refine Finset.sum_bij (fun δ _ => δ - Kcut)
        (fun δ hδ => Finset.mem_range.mpr (by have := Finset.mem_range.mp (Finset.mem_filter.mp hδ).1; omega))
        (fun δ₁ h₁ δ₂ h₂ heq => by have := (Finset.mem_filter.mp h₁).2; have := (Finset.mem_filter.mp h₂).2; omega)
        (fun t ht => ⟨t + Kcut, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega), by omega⟩, by omega⟩)
        (fun _ _ => rfl)
    rw [hre, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have h2 : ((1 / 2 : ℝ) ^ (n / 2 + 1 - Kcut) - 1) / (1 / 2 - 1) ≤ 2 := by
      have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n / 2 + 1 - Kcut) := by positivity
      linarith [show ((1 / 2 : ℝ) ^ (n / 2 + 1 - Kcut) - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ (n / 2 + 1 - Kcut) by ring]
    linarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ Kcut)]
  exact add_le_add hpartA hpartB

/-! ## Section 2: Arbitrary-Polynomial Single-Liouville Walsh `L^∞` (`O((ln n)^d / n^d)`, MF-5) -/

set_option maxHeartbeats 800000 in
/-- **Theorem 5A-1c(poly) (Arbitrary-Polynomial Single-Liouville Walsh `L^∞`, MF-5)**:
For every char-2 finite field `K` and every `d ≥ 1`, there exists `C > 0` such that for all `n ≥ 2`
and EVERY additive character `γ : K[X] →+ ZMod 2`,
`|liouvilleWalshCorrK K n γ| ≤ C * (Real.log n)^d / n^d` (uniformly in `γ`!). -/
theorem thm_arbitrary_poly_single_liouville_walsh_Fq (d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ γ : K[X] →+ ZMod 2,
      |liouvilleWalshCorrK K n γ| ≤ C * (Real.log (n : ℝ)) ^ d / (n : ℝ) ^ d := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  set K_top := 2 ^ (d - 1)
  set A := 4 * d * 2 ^ (d - 1)
  set E_A := vdcExpThreshold (4 * K_top) A
  set r0_max := 4 * (Nat.log 2 (d * 1 + 1) + 1) + 0 + 11
  set jMin := Nat.log 2 (2 * d) + 1
  set B_max := d ^ 3 * (5 * r0_max + 1)
  set T_max := max jMin (Nat.log 2 (B_max + 1) + 1)
  set C_j := 16 * (3 * (4 * K_top) + 3) + 2 * r0_max + 10
  set M_lin : ℝ := (2 * (E_A : ℝ) / Real.log 2 + (2 * E_A + C_j + r0_max + 1 : ℕ)) * 2
  set M_cut : ℝ := (d : ℝ) / Real.log 2 + (d + 2 : ℕ)
  set C_big : ℝ := max (max (64 * (d : ℝ) * M_lin) (64 * (K_top : ℝ) * (4 * M_lin + 4 * (qK K : ℝ) * M_lin ^ 2)))
    (max (2048 * (E_A : ℝ) * (1 / Real.log 2 + 2)) (32 * M_cut))
  have hCbig_pos : 0 < C_big := lt_of_lt_of_le (by positivity) (le_trans (le_max_left _ _) (le_max_left _ _))
  obtain ⟨N1, _, hN1_bd⟩ := log_pow_le_rpow_of_ge_34 (C := C_big) (α := (1 : ℝ)) (M := 2) hCbig_pos one_pos
  set N₀ : ℕ := max (max N1 8192) (max (32 * d) (32 * r0_max))
  set C_t1 : ℝ := ((d : ℝ) * (2 : ℝ) ^ 36 + 13 * (d : ℝ)) * (8 : ℝ) ^ (2 * d) / (Real.log 2) ^ d
  set C_t2 : ℝ := 2 * (32 * Real.exp 9 * (d : ℝ) * (T_max : ℝ) * M_lin) ^ d
  set C_mu : ℝ := C_t1 + C_t2
  set C_large : ℝ := 2 * C_mu + 2 / (Real.log 2) ^ d
  set C_small : ℝ := (N₀ : ℝ) ^ d / (Real.log 2) ^ d
  set C : ℝ := max 1 (max C_large C_small)
  refine ⟨C, lt_of_lt_of_le one_pos (le_max_left _ _), fun n hn2 γ => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
  have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hlog2_pos hlogn_ge
  by_cases hbig : N₀ ≤ n
  · have h8192 : 8192 ≤ n := le_trans (le_trans (le_max_right _ 8192) (le_max_left _ _)) hbig
    have hlogn_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
      have h8 : (8192 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h8192
      have hexp : Real.exp 1 ≤ 8192 := by linarith [Real.exp_one_lt_d9]
      rw [Real.le_log_iff_exp_le hn_pos]; linarith
    have hlog_le_sq : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlogn_ge1]
    have hbig_n : C_big * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) := by
      have h1 := hN1_bd n (le_trans (le_trans (le_max_left N1 8192) (le_max_left _ _)) hbig)
      rwa [Real.rpow_one] at h1
    have hnatlog : ((Nat.log 2 n : ℕ) : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := nat_log2_le_real_log_34 (by omega)
    set Kcut := d * (Nat.log 2 n + 1) + 1
    have h32Kcut : 32 * Kcut ≤ n := by
      have hK_R : (Kcut : ℝ) ≤ M_cut * Real.log (n : ℝ) := by
        have h1 : (Kcut : ℝ) = (d : ℝ) * ((Nat.log 2 n : ℕ) : ℝ) + ((d + 1 : ℕ) : ℝ) := by dsimp only [Kcut]; push_cast; ring
        rw [h1]
        have h2 : (d : ℝ) * ((Nat.log 2 n : ℕ) : ℝ) ≤ ((d : ℝ) / Real.log 2) * Real.log (n : ℝ) := by
          rw [div_mul_eq_mul_div, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hnatlog (by positivity)
        have h3 : ((d + 1 : ℕ) : ℝ) ≤ ((d + 2 : ℕ) : ℝ) * Real.log (n : ℝ) :=
          le_trans (by exact_mod_cast (by omega : d + 1 ≤ d + 2)) (le_mul_of_one_le_right (by positivity) hlogn_ge1)
        dsimp only [M_cut]; linarith only [h2, h3]
      have hR : 32 * (Kcut : ℝ) ≤ (n : ℝ) := calc
        _ ≤ (32 * M_cut) * Real.log (n : ℝ) := by have := mul_le_mul_of_nonneg_left hK_R (by norm_num : (0 : ℝ) ≤ 32); linarith only [this]
        _ ≤ C_big * (Real.log (n : ℝ)) ^ 2 := mul_le_mul (le_trans (le_max_right _ _) (le_max_right _ _)) hlog_le_sq hlogn_pos.le (by positivity)
        _ ≤ (n : ℝ) := hbig_n
      exact_mod_cast hR
    set M_A : ℝ := C_mu * (Real.log (n : ℝ)) ^ d / (n : ℝ) ^ d
    have hRegA : ∀ δ : ℕ, δ < Kcut → ∀ γ' : K[X] →+ ZMod 2, |singleMuWalshCorrK K (n - 2 * δ) γ'| ≤ M_A := by
      intro δ hδlt γ'
      set n' := n - 2 * δ
      have hn'ge : n / 2 ≤ n' := by dsimp only [n']; omega
      have h2n'_ge : n ≤ 2 * n' := by omega
      have hn'le : n' ≤ n := Nat.sub_le n (2 * δ)
      have hn'_pos : (0 : ℝ) < (n' : ℝ) := by exact_mod_cast (by omega : 0 < n')
      set r₀ := r0Target d 1 0 (decide (Even n'))
      have hr0_le : r₀ ≤ r0_max := r0Target_le_base_add_one d 1 0 (decide (Even n'))
      set j₀ := 2 * E_A * (Nat.log 2 n + 1) + C_j
      have hj0_le_R : ((r₀ + j₀ + 1 : ℕ) : ℝ) ≤ M_lin * Real.log (n : ℝ) := by
        have h1 : r₀ + j₀ + 1 ≤ 2 * E_A * Nat.log 2 n + (2 * E_A + C_j + r0_max + 1) := by dsimp only [j₀]; rw [mul_add, mul_one]; omega
        have h1R : ((r₀ + j₀ + 1 : ℕ) : ℝ) ≤ 2 * (E_A : ℝ) * ((Nat.log 2 n : ℕ) : ℝ) + ((2 * E_A + C_j + r0_max + 1 : ℕ) : ℝ) := by exact_mod_cast h1
        have h2 : 2 * (E_A : ℝ) * ((Nat.log 2 n : ℕ) : ℝ) ≤ (2 * (E_A : ℝ) / Real.log 2) * Real.log (n : ℝ) := by
          rw [div_mul_eq_mul_div, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hnatlog (by positivity)
        have h3 : ((2 * E_A + C_j + r0_max + 1 : ℕ) : ℝ) ≤ ((2 * E_A + C_j + r0_max + 1 : ℕ) : ℝ) * Real.log (n : ℝ) :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) hlogn_ge1
        dsimp only [M_lin]; nlinarith only [h1R, h2, h3, hlogn_ge1, hlog2_pos]
      have hj0_R : (j₀ : ℝ) ≤ M_lin * Real.log (n : ℝ) := le_trans (by exact_mod_cast (by omega : j₀ ≤ r₀ + j₀ + 1)) hj0_le_R
      have h32dj0 : 32 * d * j₀ ≤ n' := by
        have hR : 64 * (d : ℝ) * (j₀ : ℝ) ≤ (n : ℝ) := calc
          _ ≤ (64 * (d : ℝ) * M_lin) * Real.log (n : ℝ) := by have := mul_le_mul_of_nonneg_left hj0_R (by positivity : (0 : ℝ) ≤ 64 * (d : ℝ)); linarith only [this]
          _ ≤ C_big * (Real.log (n : ℝ)) ^ 2 := mul_le_mul (le_trans (le_max_left _ _) (le_max_left _ _)) hlog_le_sq hlogn_pos.le (by positivity)
          _ ≤ (n : ℝ) := hbig_n
        have hnat : 64 * d * j₀ ≤ n := by exact_mod_cast hR
        rw [show 64 * d * j₀ = 2 * (32 * d * j₀) by ring] at hnat
        omega
      have h32R : 32 * K_top * (4 * j₀ + 4 * qK K * j₀ ^ 2) ≤ n' := by
        have hR : 64 * (K_top : ℝ) * (4 * (j₀ : ℝ) + 4 * (qK K : ℝ) * (j₀ : ℝ) ^ 2) ≤ (n : ℝ) := calc
          _ ≤ 64 * (K_top : ℝ) * (4 * (M_lin * Real.log (n : ℝ)) + 4 * (qK K : ℝ) * (M_lin * Real.log (n : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hj0_R (by norm_num))
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hj0_R 2) (by positivity))) (by positivity)
          _ ≤ (64 * (K_top : ℝ) * (4 * M_lin + 4 * (qK K : ℝ) * M_lin ^ 2)) * (Real.log (n : ℝ)) ^ 2 := by
              have h0 : (0 : ℝ) ≤ 64 * (K_top : ℝ) * (4 * M_lin) := by positivity
              nlinarith only [hlog_le_sq, h0]
          _ ≤ C_big * (Real.log (n : ℝ)) ^ 2 := mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_left _ _)) (sq_nonneg _)
          _ ≤ (n : ℝ) := hbig_n
        have hnat : 64 * K_top * (4 * j₀ + 4 * qK K * j₀ ^ 2) ≤ n := by exact_mod_cast hR
        rw [show 64 * K_top * (4 * j₀ + 4 * qK K * j₀ ^ 2) = 2 * (32 * K_top * (4 * j₀ + 4 * qK K * j₀ ^ 2)) by ring] at hnat
        omega
      have h1024E : 1024 * E_A * (Nat.log 2 n' + 1) ≤ n' := by
        have hlog_le : Nat.log 2 n' ≤ Nat.log 2 n := Nat.log_mono_right hn'le
        have hR : 2048 * (E_A : ℝ) * (((Nat.log 2 n : ℕ) : ℝ) + 1) ≤ (n : ℝ) := calc
          _ ≤ 2048 * (E_A : ℝ) * (Real.log (n : ℝ) / Real.log 2 + Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (add_le_add hnatlog hlogn_ge1) (by positivity)
          _ ≤ (2048 * (E_A : ℝ) * (1 / Real.log 2 + 2)) * (Real.log (n : ℝ)) ^ 2 := by
            have : Real.log (n : ℝ) / Real.log 2 + Real.log (n : ℝ) ≤ (1 / Real.log 2 + 2) * (Real.log (n : ℝ)) ^ 2 := by
              rw [show Real.log (n : ℝ) / Real.log 2 + Real.log (n : ℝ) = (1 / Real.log 2 + 1) * Real.log (n : ℝ) by ring]
              have hinv0 : (0 : ℝ) ≤ 1 / Real.log 2 := by positivity
              nlinarith only [hlog_le_sq, hlogn_pos, hinv0]
            have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2048 * (E_A : ℝ)); linarith only [this]
          _ ≤ C_big * (Real.log (n : ℝ)) ^ 2 := mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) (sq_nonneg _)
          _ ≤ (n : ℝ) := hbig_n
        have hnat : 2048 * E_A * (Nat.log 2 n + 1) ≤ n := by exact_mod_cast hR
        have hnat' : 2048 * E_A * (Nat.log 2 n' + 1) ≤ 2048 * E_A * (Nat.log 2 n + 1) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_right hlog_le 1)
        have hnat2 : 2048 * E_A * (Nat.log 2 n' + 1) ≤ n := hnat'.trans hnat
        rw [show 2048 * E_A * (Nat.log 2 n' + 1) = 2 * (1024 * E_A * (Nat.log 2 n' + 1)) by ring] at hnat2
        omega
      have hclean := abs_singleMuWalshCorrK_le_clean (K := K) (j₀ := j₀) hd (by omega)
        (by have := le_trans (le_max_left (32 * d) _) (le_trans (le_max_right _ _) hbig); omega)
        (by have := le_trans (le_max_right (32 * d) _) (le_trans (le_max_right _ _) hbig); omega)
        (by
          have hlog_le : Nat.log 2 n' ≤ Nat.log 2 n := Nat.log_mono_right hn'le
          have h1 : 2 * E_A * (Nat.log 2 n' + 1) ≤ 2 * E_A * (Nat.log 2 n + 1) :=
            Nat.mul_le_mul_left _ (Nat.add_le_add_right hlog_le 1)
          change 2 * E_A * (Nat.log 2 n' + 1) + 16 * (3 * (4 * K_top) + 3) + 2 * r₀ + 10 ≤ j₀
          dsimp only [j₀, C_j]; omega)
        h32dj0 h32R h1024E γ'
      have hinv_n'_le : (1 : ℝ) / (n' : ℝ) ≤ 2 / (n : ℝ) := by rw [div_le_div_iff₀ hn'_pos hn_pos, one_mul]; exact_mod_cast h2n'_ge
      have hlog_rat : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ d / (Real.log 2) ^ d := by
        rw [one_le_div (pow_pos hlog2_pos d)]; exact pow_le_pow_left₀ hlog2_pos.le hlogn_ge d
      have hTdet_le : max jMin (Nat.log 2 (d ^ 3 * (5 * r₀ + 1) + 1) + 1) ≤ T_max :=
        max_le (le_max_left _ _) (le_trans (Nat.add_le_add_right (Nat.log_mono_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 1)) 1) (le_max_right _ _))
      have hbd1 : ((d : ℝ) * (2 : ℝ) ^ 36 + 13 * (d : ℝ)) * (4 / (n' : ℝ)) ^ (2 * d) ≤ C_t1 * (Real.log (n : ℝ)) ^ d / (n : ℝ) ^ d := by
        have h4n' : 4 / (n' : ℝ) ≤ 8 / (n : ℝ) := by
          rw [show (4 : ℝ) / (n' : ℝ) = 4 * (1 / (n' : ℝ)) by ring, show (8 : ℝ) / (n : ℝ) = 4 * (2 / (n : ℝ)) by ring]
          exact mul_le_mul_of_nonneg_left hinv_n'_le (by norm_num)
        have hpow_le : (4 / (n' : ℝ)) ^ (2 * d) ≤ (8 : ℝ) ^ (2 * d) / (n : ℝ) ^ d := by
          calc _ ≤ (8 / (n : ℝ)) ^ (2 * d) := pow_le_pow_left₀ (by positivity) h4n' (2 * d)
            _ = (8 : ℝ) ^ (2 * d) / (n : ℝ) ^ (2 * d) := div_pow _ _ _
            _ ≤ (8 : ℝ) ^ (2 * d) / (n : ℝ) ^ d := div_le_div_of_nonneg_left (by positivity) (pow_pos hn_pos d)
                (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ n)) (by omega))
        calc _ ≤ ((d : ℝ) * (2 : ℝ) ^ 36 + 13 * (d : ℝ)) * ((8 : ℝ) ^ (2 * d) / (n : ℝ) ^ d) := mul_le_mul_of_nonneg_left hpow_le (by positivity)
          _ ≤ (((d : ℝ) * (2 : ℝ) ^ 36 + 13 * (d : ℝ)) * ((8 : ℝ) ^ (2 * d) / (n : ℝ) ^ d)) * ((Real.log (n : ℝ)) ^ d / (Real.log 2) ^ d) :=
              le_mul_of_one_le_right (by positivity) hlog_rat
          _ = C_t1 * (Real.log (n : ℝ)) ^ d / (n : ℝ) ^ d := by dsimp only [C_t1]; ring
      have hbd2 : 2 * (16 * Real.exp 9 * (d : ℝ) *
            ((max jMin (Nat.log 2 (d ^ 3 * (5 * r₀ + 1) + 1) + 1) : ℕ) : ℝ) *
            ((r₀ + j₀ + 1 : ℕ) : ℝ) / (n' : ℝ)) ^ d ≤ C_t2 * (Real.log (n : ℝ)) ^ d / (n : ℝ) ^ d := by
        have hbase : 16 * Real.exp 9 * (d : ℝ) *
            ((max jMin (Nat.log 2 (d ^ 3 * (5 * r₀ + 1) + 1) + 1) : ℕ) : ℝ) * ((r₀ + j₀ + 1 : ℕ) : ℝ) / (n' : ℝ) ≤
            (32 * Real.exp 9 * (d : ℝ) * (T_max : ℝ) * M_lin) * (Real.log (n : ℝ) / (n : ℝ)) := by
          have h1 := mul_le_mul (show ((max jMin (Nat.log 2 (d ^ 3 * (5 * r₀ + 1) + 1) + 1) : ℕ) : ℝ) ≤ (T_max : ℝ) by exact_mod_cast hTdet_le)
            hj0_le_R (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 16 * Real.exp 9 * (d : ℝ))
          calc _ = (16 * Real.exp 9 * (d : ℝ) *
                  (((max jMin (Nat.log 2 (d ^ 3 * (5 * r₀ + 1) + 1) + 1) : ℕ) : ℝ) * ((r₀ + j₀ + 1 : ℕ) : ℝ))) * (1 / (n' : ℝ)) := by ring
            _ ≤ (16 * Real.exp 9 * (d : ℝ) * ((T_max : ℝ) * (M_lin * Real.log (n : ℝ)))) * (2 / (n : ℝ)) :=
                mul_le_mul h2 hinv_n'_le (by positivity) (by positivity)
            _ = _ := by ring
        calc _ ≤ 2 * ((32 * Real.exp 9 * (d : ℝ) * (T_max : ℝ) * M_lin) * (Real.log (n : ℝ) / (n : ℝ))) ^ d :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase d) (by norm_num)
          _ = C_t2 * (Real.log (n : ℝ)) ^ d / (n : ℝ) ^ d := by dsimp only [C_t2]; rw [mul_pow, div_pow]; ring
      calc _ ≤ C_t1 * (Real.log (n : ℝ)) ^ d / (n : ℝ) ^ d + C_t2 * (Real.log (n : ℝ)) ^ d / (n : ℝ) ^ d :=
            hclean.trans (add_le_add hbd1 hbd2)
        _ = M_A := by dsimp only [M_A, C_mu]; ring
    have h2reg := abs_liouvilleWalshCorrK_le_two_region (n := n) (Kcut := Kcut) (by omega)
      (by dsimp only [M_A]; positivity) hRegA γ
    have hhalf_Kcut : (1 / 2 : ℝ) ^ Kcut ≤ 1 / (n : ℝ) ^ d := by
      have hn_lt : n ≤ 2 ^ (Nat.log 2 n + 1) := le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n)
      have hpow : n ^ d ≤ 2 ^ Kcut := by
        calc n ^ d ≤ (2 ^ (Nat.log 2 n + 1)) ^ d := Nat.pow_le_pow_left hn_lt d
          _ = 2 ^ (d * (Nat.log 2 n + 1)) := by rw [← pow_mul, mul_comm]
          _ ≤ 2 ^ Kcut := Nat.pow_le_pow_right (by decide) (by dsimp only [Kcut]; omega)
      rw [one_div_pow, one_div_le_one_div (by positivity) (pow_pos hn_pos d)]
      exact_mod_cast hpow
    have hlog_rat : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ d / (Real.log 2) ^ d := by
      rw [one_le_div (pow_pos hlog2_pos d)]; exact pow_le_pow_left₀ hlog2_pos.le hlogn_ge d
    have htail : 2 * (1 / 2 : ℝ) ^ Kcut ≤ (2 / (Real.log 2) ^ d) * (Real.log (n : ℝ)) ^ d / (n : ℝ) ^ d := by
      calc 2 * (1 / 2 : ℝ) ^ Kcut ≤ 2 * (1 / (n : ℝ) ^ d) := mul_le_mul_of_nonneg_left hhalf_Kcut (by norm_num)
        _ ≤ (2 * (1 / (n : ℝ) ^ d)) * ((Real.log (n : ℝ)) ^ d / (Real.log 2) ^ d) := le_mul_of_one_le_right (by positivity) hlog_rat
        _ = _ := by ring
    have hCl_le : C_large ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
    calc |liouvilleWalshCorrK K n γ| ≤ 2 * M_A + (2 / (Real.log 2) ^ d) * (Real.log (n : ℝ)) ^ d / (n : ℝ) ^ d :=
          h2reg.trans (add_le_add le_rfl htail)
      _ = C_large * (Real.log (n : ℝ)) ^ d / (n : ℝ) ^ d := by dsimp only [C_large, M_A]; ring
      _ ≤ C * (Real.log (n : ℝ)) ^ d / (n : ℝ) ^ d :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCl_le (pow_nonneg hlogn_pos.le d)) (pow_nonneg hn_pos.le d)
  · push Not at hbig
    have hCs_le : C_small ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
    have h1le : (1 : ℝ) ≤ C_small * (Real.log (n : ℝ)) ^ d / (n : ℝ) ^ d := by
      dsimp only [C_small]; rw [div_mul_eq_mul_div, div_div, one_le_div (by positivity), mul_comm ((Real.log 2) ^ d)]
      exact mul_le_mul (pow_le_pow_left₀ hn_pos.le (by exact_mod_cast le_of_lt hbig) d)
        (pow_le_pow_left₀ hlog2_pos.le hlogn_ge d) (by positivity) (by positivity)
    calc |liouvilleWalshCorrK K n γ| ≤ 1 := abs_liouvilleWalshCorrK_le_one n γ
      _ ≤ C_small * (Real.log (n : ℝ)) ^ d / (n : ℝ) ^ d := h1le
      _ ≤ C * (Real.log (n : ℝ)) ^ d / (n : ℝ) ^ d :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCs_le (pow_nonneg hlogn_pos.le d)) (pow_nonneg hn_pos.le d)

theorem thm_arbitrary_poly_single_liouville_walsh_F2 (d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ γ : (ZMod 2)[X] →+ ZMod 2,
      |liouvilleWalshCorrK (ZMod 2) n γ| ≤ C * (Real.log (n : ℝ)) ^ d / (n : ℝ) ^ d :=
  thm_arbitrary_poly_single_liouville_walsh_Fq (K := ZMod 2) d hd

/-! ## Section 3: Super-Polynomial Single-Liouville Walsh `L^∞` (`c < 1 / ln 2`) & Gowers `U²` (`c < 1 / (2 ln 2)`) -/

omit [Field K] [Fintype K] [CharP K 2] in
private theorem vdcExpThreshold_single_le_two_pow {d : ℕ} (hd : 1 ≤ d) :
    vdcExpThreshold (4 * 2 ^ (d - 1)) (4 * d * 2 ^ (d - 1)) ≤ 2 ^ (7 * 2 ^ d + 5) := by
  unfold vdcExpThreshold
  have h1 := vdcExpThreshold_le_two_pow_34 (k := 1) (d := d) le_rfl hd
  unfold vdcExpThreshold at h1
  simp only [one_mul] at h1
  have h1' : 2 * (2 * d * 2 ^ (d - 1)) * 2 ^ (3 * (4 * 2 ^ (d - 1)) + 1) + 8 ≤ 2 ^ (7 * 2 ^ d + 4) := by
    simpa only [mul_one] using h1
  have hmul : 2 * (4 * d * 2 ^ (d - 1)) * 2 ^ (3 * (4 * 2 ^ (d - 1)) + 1) =
      2 * (2 * (2 * d * 2 ^ (d - 1)) * 2 ^ (3 * (4 * 2 ^ (d - 1)) + 1)) := by ring
  rw [hmul, show 2 ^ (7 * 2 ^ d + 5) = 2 * 2 ^ (7 * 2 ^ d + 4) by rw [pow_succ']]
  omega

set_option maxHeartbeats 800000 in
/-- **Theorem 5A-1c (Super-Polynomial Single-Liouville Walsh `L^∞`, `c < 1 / ln 2`)**:
For every char-2 finite field `K` and every `c < 1 / Real.log 2`,
there exists `C > 0` such that for all `n ≥ 3` and EVERY additive character `γ : K[X] →+ ZMod 2`,
`|liouvilleWalshCorrK K n γ| ≤ C * Real.exp (-c * Real.log n * Real.log (Real.log n))`. -/
theorem thm_superpoly_single_liouville_walsh_Fq {c : ℝ} (hc : c < 1 / Real.log 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n → ∀ γ : K[X] →+ ZMod 2,
      |liouvilleWalshCorrK K n γ| ≤
        C * Real.exp (-c * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_gt1 : (1 : ℝ) < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]; linarith [Real.exp_one_lt_d9]
  by_cases hc0 : c ≤ 0
  · refine ⟨1, one_pos, fun n hn3 γ => ?_⟩
    rw [one_mul]
    have hlogn_gt1 : 1 < Real.log (n : ℝ) := lt_of_lt_of_le hlog3_gt1 (Real.log_le_log (by norm_num) (by exact_mod_cast hn3))
    have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hlogn_gt1
    exact (abs_liouvilleWalshCorrK_le_one n γ).trans
      (Real.one_le_exp (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hll_pos.le))
  push Not at hc0
  set δ_gap : ℝ := 1 - c * Real.log 2
  have hδpos : 0 < δ_gap := by have := (lt_div_iff₀ hlog2_pos).mp hc; linarith
  set ε : ℝ := min (1 / 10 : ℝ) (δ_gap / 4)
  have hεpos : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε10 : ε ≤ 1 / 10 := min_le_left _ _
  have hε_gap : 0 < (1 - ε) / Real.log 2 - c := by
    have hεd : ε ≤ δ_gap / 4 := min_le_right _ _
    have h1 : c * Real.log 2 < 1 - ε := by linarith
    have h2 := (lt_div_iff₀ hlog2_pos).mpr h1; linarith
  set C_d : ℝ := Real.log (16 * Real.log 2 / ε) / Real.log 2 + 1
  set C_K : ℝ := 4 / Real.log 2 + 4
  set C_A : ℝ := 64 * (1 / Real.log 2 + 2) + 600
  obtain ⟨N_A, _, hN_A⟩ := log_pow_le_rpow_of_ge_34 (C := C_A) (α := ε / 16) (M := 2) (by positivity) (by positivity)
  set C_B : ℝ := 128 * (4 + 4 * (qK K : ℝ)) + 80000 * (1 / Real.log 2 + 2) + 64 * C_K + 200
  obtain ⟨N_B, _, hN_B⟩ := log_pow_le_rpow_of_ge_34 (C := C_B) (α := (1 / 2 : ℝ)) (M := 2) (by positivity) (by norm_num)
  set C_C : ℝ := 128 * Real.exp 9 * 12 * (1 / Real.log 2 + 2) ^ 2 + 1000
  obtain ⟨N_C, _, hN_C⟩ := log_pow_le_rpow_of_ge_34 (C := C_C) (α := ε / 2) (M := 3) (by positivity) (by positivity)
  set C_D : ℝ := (2 : ℝ) ^ 37 + 200
  obtain ⟨N_D, _, hN_D⟩ := log_pow_le_rpow_of_ge_34 (C := C_D) (α := (1 / 2 : ℝ)) (M := 2) (by positivity) (by norm_num)
  set L_need : ℝ := max (32 * Real.log 2 / ε)
    (max (Real.exp ((1 - ε) * max 0 C_d / ((1 - ε) / Real.log 2 - c))) (max (Real.log 8 / ε) 1000))
  set N_E : ℕ := max 8192 (Nat.ceil (Real.exp L_need) + 1)
  set N₀ : ℕ := max (max N_A N_B) (max (max N_C N_D) N_E)
  set C_small : ℝ := Real.exp (c * Real.log (N₀ : ℝ) * Real.log (Real.log (N₀ : ℝ)))
  set C : ℝ := max 8 C_small
  refine ⟨C, lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun n hn3 γ => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_gt1 : 1 < Real.log (n : ℝ) := lt_of_lt_of_le hlog3_gt1 (Real.log_le_log (by norm_num) (by exact_mod_cast hn3))
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hlogn_gt1
  by_cases hbig : N₀ ≤ n
  · have hNE : N_E ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hbig
    have h8192 : 8192 ≤ n := le_trans (le_max_left _ _) hNE
    have hlogn_ge_L : L_need ≤ Real.log (n : ℝ) := by
      have h1 : Nat.ceil (Real.exp L_need) ≤ n := by have := le_trans (le_max_right 8192 _) hNE; omega
      rw [Real.le_log_iff_exp_le hn_pos]; exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hll_le_logn : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := by linarith [Real.log_le_sub_one_of_pos hlogn_pos]
    have hlog_sq_le : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlogn_gt1]
    have hNA_n : C_A * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (ε / 16) :=
      hN_A n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hbig)
    have hNB_n : C_B * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
      hN_B n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hbig)
    have hNC_n : C_C * (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) ^ (ε / 2) :=
      hN_C n (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hbig)
    have hND_n : C_D * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
      hN_D n (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hbig)
    have hnrpow_ge1 : ∀ α : ℝ, 0 ≤ α → (1 : ℝ) ≤ (n : ℝ) ^ α := fun α hα =>
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) hα
    have hnrpow_half : (n : ℝ) ^ ((1 / 2 : ℝ) * ε) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith only [hε10])
    have hnrpow_eps : (n : ℝ) ^ ε ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith only [hε10])
    have hsqrt_sq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
    have hsqrt_le_n : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) := by
      conv_rhs => rw [← Real.rpow_one (n : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
    set Kcut : ℕ := Nat.ceil (4 / Real.log 2 * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) + 1
    have hKcut_ge : 4 / Real.log 2 * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤ (Kcut : ℝ) := by
      have h1 : 4 / Real.log 2 * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤
          (Nat.ceil (4 / Real.log 2 * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) : ℝ) := Nat.le_ceil _
      dsimp only [Kcut]; push_cast; linarith
    have hKcut_le_sq : (Kcut : ℝ) ≤ C_K * (Real.log (n : ℝ)) ^ 2 := by
      have h1 := Nat.ceil_lt_add_one (a := 4 / Real.log 2 * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) (by positivity)
      have h2 : 4 / Real.log 2 * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤ (4 / Real.log 2) * (Real.log (n : ℝ)) ^ 2 := by
        rw [sq, mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hll_le_logn hlogn_pos.le) (by positivity)
      have h1sq : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlogn_gt1]
      dsimp only [Kcut, C_K]; push_cast; linarith only [h1, h2, h1sq]
    have h32Kcut : 32 * Kcut ≤ n := by
      have hR : 32 * (Kcut : ℝ) ≤ (n : ℝ) := by
        have hCB : 32 * C_K ≤ C_B := by dsimp only [C_B]; linarith only [show (0 : ℝ) ≤ 128 * (4 + 4 * (qK K : ℝ)) + 80000 * (1 / Real.log 2 + 2) + 32 * C_K + 200 by positivity]
        calc 32 * (Kcut : ℝ) ≤ (32 * C_K) * (Real.log (n : ℝ)) ^ 2 := by have := mul_le_mul_of_nonneg_left hKcut_le_sq (by norm_num : (0 : ℝ) ≤ 32); linarith only [this]
          _ ≤ C_B * (Real.log (n : ℝ)) ^ 2 := mul_le_mul_of_nonneg_right hCB (sq_nonneg _)
          _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) := hNB_n
          _ ≤ (n : ℝ) := hsqrt_le_n
      exact_mod_cast hR
    set X : ℝ := ε * Real.log (n : ℝ) / (16 * Real.log 2)
    have hX_ge2 : 2 ≤ X := by
      have hL1 : 32 * Real.log 2 / ε ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlogn_ge_L
      dsimp only [X]; rw [le_div_iff₀ (by positivity)]; linarith only [(div_le_iff₀ hεpos).mp hL1]
    have hX_pos : 0 < X := by linarith
    set d : ℕ := Nat.floor (Real.log X / Real.log 2)
    have hd1 : 1 ≤ d := Nat.le_floor ((one_le_div hlog2_pos).mpr (Real.log_le_log (by norm_num) hX_ge2))
    have hd_le_logX : (d : ℝ) ≤ Real.log X / Real.log 2 := Nat.floor_le (div_nonneg (Real.log_nonneg (by linarith)) hlog2_pos.le)
    have h2d_le_X : ((2 ^ d : ℕ) : ℝ) ≤ X := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
      have h1 : (2 : ℝ) ^ d = Real.exp ((d : ℝ) * Real.log 2) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
      rw [h1]; exact (Real.exp_le_exp.mpr ((le_div_iff₀ hlog2_pos).mp hd_le_logX)).trans_eq (Real.exp_log hX_pos)
    have hd_le_logn : (d : ℝ) ≤ Real.log (n : ℝ) := by
      have h1 : (d : ℝ) ≤ ((2 ^ d : ℕ) : ℝ) := by exact_mod_cast le_of_lt Nat.lt_two_pow_self
      have h2 : X ≤ Real.log (n : ℝ) := by
        dsimp only [X]; rw [div_le_iff₀ (by positivity)]
        have hl2 : (69 / 100 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        nlinarith only [hε10, hl2, hlogn_pos]
      linarith
    have hd_ge_ll : Real.log (Real.log (n : ℝ)) / Real.log 2 - C_d ≤ (d : ℝ) := by
      have hfl : Real.log X / Real.log 2 - 1 < (d : ℝ) := by linarith [Nat.lt_floor_add_one (Real.log X / Real.log 2)]
      have hlogX : Real.log X = Real.log (Real.log (n : ℝ)) - Real.log (16 * Real.log 2 / ε) := by
        have hXeq : X = Real.log (n : ℝ) / (16 * Real.log 2 / ε) := by dsimp only [X]; field_simp [hεpos.ne', hlog2_pos.ne']
        rw [hXeq, Real.log_div hlogn_pos.ne' (by positivity)]
      rw [hlogX, sub_div] at hfl; dsimp only [C_d]; linarith
    set K_top := 2 ^ (d - 1)
    set A := 4 * d * 2 ^ (d - 1)
    set E_A := vdcExpThreshold (4 * K_top) A
    have hEA_le_rpow : (E_A : ℝ) ≤ 32 * (n : ℝ) ^ ((7 / 16 : ℝ) * ε) := by
      have h1 : (E_A : ℝ) ≤ (2 : ℝ) ^ (7 * 2 ^ d + 5) := by exact_mod_cast vdcExpThreshold_single_le_two_pow hd1
      have h2 : (2 : ℝ) ^ (7 * 2 ^ d + 5) = 32 * Real.exp ((7 * ((2 ^ d : ℕ) : ℝ)) * Real.log 2) := by
        rw [pow_add, show (2 : ℝ) ^ 5 = 32 by norm_num, mul_comm _ (32 : ℝ)]; congr 1
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]; congr 1; push_cast; ring
      have h3 : 7 * ((2 ^ d : ℕ) : ℝ) * Real.log 2 ≤ (7 / 16 : ℝ) * ε * Real.log (n : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left h2d_le_X (by positivity : (0 : ℝ) ≤ 7 * Real.log 2)
        have hsimp : 7 * Real.log 2 * X = (7 / 16 : ℝ) * ε * Real.log (n : ℝ) := by dsimp only [X]; field_simp [hlog2_pos.ne']
        linarith only [hmul, hsimp]
      rw [h2] at h1
      calc (E_A : ℝ) ≤ 32 * Real.exp ((7 / 16 : ℝ) * ε * Real.log (n : ℝ)) :=
            h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h3) (by norm_num))
        _ = 32 * (n : ℝ) ^ ((7 / 16 : ℝ) * ε) := by rw [Real.rpow_def_of_pos hn_pos, mul_comm (Real.log (n : ℝ))]
    have hKtop_le_log : (K_top : ℝ) ≤ Real.log (n : ℝ) := by
      have h1 : (K_top : ℝ) ≤ ((2 ^ d : ℕ) : ℝ) := by exact_mod_cast Nat.pow_le_pow_right (by decide) (by omega : d - 1 ≤ d)
      have h2 : X ≤ Real.log (n : ℝ) := by
        dsimp only [X]; rw [div_le_iff₀ (by positivity)]
        have hl2 : (69 / 100 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        nlinarith only [hε10, hl2, hlogn_pos]
      exact h1.trans (h2d_le_X.trans h2)
    have h8_le_neps : (8 : ℝ) ≤ (n : ℝ) ^ ε := by
      have hL3 : Real.log 8 / ε ≤ Real.log (n : ℝ) :=
        le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hlogn_ge_L
      have h1 : Real.log 8 ≤ ε * Real.log (n : ℝ) := by linarith only [(div_le_iff₀ hεpos).mp hL3]
      rw [Real.rpow_def_of_pos hn_pos, mul_comm (Real.log (n : ℝ))]
      calc (8 : ℝ) = Real.exp (Real.log 8) := (Real.exp_log (by norm_num)).symm
        _ ≤ Real.exp (ε * Real.log (n : ℝ)) := Real.exp_le_exp.mpr h1
    set M_A : ℝ := 3 * (n : ℝ) ^ (-(1 - ε) * (d : ℝ))
    have hRegA : ∀ δ : ℕ, δ < Kcut → ∀ γ' : K[X] →+ ZMod 2, |singleMuWalshCorrK K (n - 2 * δ) γ'| ≤ M_A := by
      intro δ hδlt γ'
      set n' := n - 2 * δ
      have hn'ge : n / 2 ≤ n' := by dsimp only [n']; omega
      have h2n'_ge : n ≤ 2 * n' := by omega
      have hn'le : n' ≤ n := Nat.sub_le n (2 * δ)
      have hn'_pos : (0 : ℝ) < (n' : ℝ) := by exact_mod_cast (by omega : 0 < n')
      set r₀ := r0Target d 1 0 (decide (Even n'))
      set j₀ := 2 * E_A * (Nat.log 2 n' + 1) + 16 * (3 * (4 * K_top) + 3) + 2 * r₀ + 10
      have hr0_le_log : (r₀ : ℝ) ≤ 4 * (Real.log (n : ℝ) / Real.log 2 + 2) + 12 := by
        have h1 := r0Target_le_base_add_one d 1 0 (decide (Even n'))
        have hd1_le : d * 1 + 1 ≤ n := by
          have : (d : ℝ) + 1 ≤ (n : ℝ) := by linarith [hd_le_logn, Real.log_le_sub_one_of_pos hn_pos]
          exact_mod_cast (by simpa using this : ((d * 1 + 1 : ℕ) : ℝ) ≤ (n : ℝ))
        have hlog_d : Nat.log 2 (d * 1 + 1) ≤ Nat.log 2 n := Nat.log_mono_right hd1_le
        have h1R : (r₀ : ℝ) ≤ 4 * (((Nat.log 2 n : ℕ) : ℝ) + 1) + 11 := by
          exact_mod_cast (show r₀ ≤ 4 * (Nat.log 2 n + 1) + 11 by omega)
        linarith [nat_log2_le_real_log_34 (n := n) (by omega)]
      have hj0_le_rpow : ((r₀ + j₀ + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ ((1 / 2 : ℝ) * ε) := by
        have hnl : ((Nat.log 2 n' : ℕ) : ℝ) + 1 ≤ (1 / Real.log 2 + 2) * Real.log (n : ℝ) := by
          have h1 : ((Nat.log 2 n' : ℕ) : ℝ) ≤ ((Nat.log 2 n : ℕ) : ℝ) := by exact_mod_cast Nat.log_mono_right hn'le
          have hnat := nat_log2_le_real_log_34 (n := n) (by omega)
          rw [show Real.log (n : ℝ) / Real.log 2 = (1 / Real.log 2) * Real.log (n : ℝ) by ring] at hnat
          linarith only [h1, hnat, hlogn_gt1]
        have hpart1 : 2 * (E_A : ℝ) * (((Nat.log 2 n' : ℕ) : ℝ) + 1) ≤
            (64 * (1 / Real.log 2 + 2) * (Real.log (n : ℝ)) ^ 2) * (n : ℝ) ^ ((7 / 16 : ℝ) * ε) := by
          have hmul := mul_le_mul hEA_le_rpow hnl (by positivity) (by positivity)
          have h2 := mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 2)
          have hcoef : (0 : ℝ) ≤ 64 * (1 / Real.log 2 + 2) * (n : ℝ) ^ ((7 / 16 : ℝ) * ε) := by positivity
          nlinarith only [h2, hlog_sq_le, hcoef]
        have hpart2 : (16 * (3 * (4 * (K_top : ℝ)) + 3) + 3 * (r₀ : ℝ) + 11) ≤ 600 * (Real.log (n : ℝ)) ^ 2 := by
          have hl2 : (69 / 100 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
          have hr0' : (r₀ : ℝ) ≤ 12 * Real.log (n : ℝ) + 20 := by
            have h1 : Real.log (n : ℝ) / Real.log 2 ≤ 2 * Real.log (n : ℝ) := by rw [div_le_iff₀ hlog2_pos]; nlinarith only [hl2, hlogn_pos]
            linarith only [hr0_le_log, h1, hlogn_pos]
          have h1sq : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlogn_gt1]
          nlinarith only [hKtop_le_log, hr0', hlog_sq_le, h1sq]
        have hpart2' : (16 * (3 * (4 * (K_top : ℝ)) + 3) + 3 * (r₀ : ℝ) + 11) ≤
            (600 * (Real.log (n : ℝ)) ^ 2) * (n : ℝ) ^ ((7 / 16 : ℝ) * ε) :=
          le_trans hpart2 (le_mul_of_one_le_right (by positivity) (hnrpow_ge1 _ (by positivity)))
        have hsum_nat : ((r₀ + j₀ + 1 : ℕ) : ℝ) =
            2 * (E_A : ℝ) * (((Nat.log 2 n' : ℕ) : ℝ) + 1) + (16 * (3 * (4 * (K_top : ℝ)) + 3) + 3 * (r₀ : ℝ) + 11) := by
          dsimp only [j₀]; push_cast; ring
        rw [hsum_nat]
        calc _ ≤ (C_A * (Real.log (n : ℝ)) ^ 2) * (n : ℝ) ^ ((7 / 16 : ℝ) * ε) := by dsimp only [C_A]; linarith only [hpart1, hpart2']
          _ ≤ (n : ℝ) ^ (ε / 16) * (n : ℝ) ^ ((7 / 16 : ℝ) * ε) := mul_le_mul_of_nonneg_right hNA_n (Real.rpow_nonneg hn_pos.le _)
          _ = (n : ℝ) ^ ((1 / 2 : ℝ) * ε) := by rw [← Real.rpow_add hn_pos]; congr 1; ring
      have hj0_rpow : (j₀ : ℝ) ≤ (n : ℝ) ^ ((1 / 2 : ℝ) * ε) :=
        le_trans (by exact_mod_cast (by omega : j₀ ≤ r₀ + j₀ + 1)) hj0_le_rpow
      have h16d : 16 * d ≤ n' := by
        have hR : 32 * (d : ℝ) ≤ (n : ℝ) := by
          have hCB : (32 : ℝ) ≤ C_B := by dsimp only [C_B]; linarith only [show (0 : ℝ) ≤ 128 * (4 + 4 * (qK K : ℝ)) + 80000 * (1 / Real.log 2 + 2) + 64 * C_K + 168 by positivity]
          have h1 : 32 * Real.log (n : ℝ) ≤ C_B * (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hCB, hlogn_gt1]
          linarith only [hd_le_logn, h1, hNB_n, hsqrt_le_n]
        have hnat : 32 * d ≤ n := by exact_mod_cast hR
        omega
      have h16r0 : 16 * r₀ ≤ n' := by
        have hL4 : (1000 : ℝ) ≤ Real.log (n : ℝ) := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hlogn_ge_L
        have hR : 32 * (r₀ : ℝ) ≤ (n : ℝ) := by
          have hl2 : (69 / 100 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
          have hr0' : (r₀ : ℝ) ≤ 12 * Real.log (n : ℝ) + 20 := by
            have h1 : Real.log (n : ℝ) / Real.log 2 ≤ 2 * Real.log (n : ℝ) := by rw [div_le_iff₀ hlog2_pos]; nlinarith only [hl2, hlogn_pos]
            linarith only [hr0_le_log, h1, hlogn_pos]
          have h1 : 32 * (r₀ : ℝ) ≤ 200 * (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hr0', hL4, hlogn_gt1]
          have h2 : (200 : ℝ) ≤ C_B := by dsimp only [C_B]; linarith only [show (0 : ℝ) ≤ 128 * (4 + 4 * (qK K : ℝ)) + 80000 * (1 / Real.log 2 + 2) + 64 * C_K by positivity]
          have hsq0 : (0 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := sq_nonneg _
          nlinarith only [h1, h2, hNB_n, hsqrt_le_n, hsq0]
        have hnat : 32 * r₀ ≤ n := by exact_mod_cast hR
        omega
      have h32dj0 : 32 * d * j₀ ≤ n' := by
        have hR : 64 * (d : ℝ) * (j₀ : ℝ) ≤ (n : ℝ) := calc
          _ ≤ (64 * Real.log (n : ℝ)) * (n : ℝ) ^ ((1 / 2 : ℝ) * ε) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hd_le_logn (by norm_num)) hj0_rpow (Nat.cast_nonneg _) (by positivity)
          _ ≤ (C_B * (Real.log (n : ℝ)) ^ 2) * (n : ℝ) ^ (1 / 2 : ℝ) :=
            mul_le_mul (by
              have hCB : (64 : ℝ) ≤ C_B := by dsimp only [C_B]; linarith only [show (0 : ℝ) ≤ 128 * (4 + 4 * (qK K : ℝ)) + 80000 * (1 / Real.log 2 + 2) + 64 * C_K + 136 by positivity]
              exact mul_le_mul hCB hlog_sq_le hlogn_pos.le (by positivity)) hnrpow_half (Real.rpow_nonneg hn_pos.le _) (by positivity)
          _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right hNB_n (Real.rpow_nonneg hn_pos.le _)
          _ = (n : ℝ) := hsqrt_sq
        have hnat : 64 * d * j₀ ≤ n := by exact_mod_cast hR
        rw [show 64 * d * j₀ = 2 * (32 * d * j₀) by ring] at hnat
        omega
      have h32R : 32 * K_top * (4 * j₀ + 4 * qK K * j₀ ^ 2) ≤ n' := by
        have hj0sq : (j₀ : ℝ) ^ 2 ≤ (n : ℝ) ^ ε := by
          calc (j₀ : ℝ) ^ 2 ≤ ((n : ℝ) ^ ((1 / 2 : ℝ) * ε)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hj0_rpow 2
            _ = (n : ℝ) ^ ε := by rw [← Real.rpow_natCast ((n : ℝ) ^ _) 2, ← Real.rpow_mul hn_pos.le]; congr 1; push_cast; ring
        have hR : 64 * (K_top : ℝ) * (4 * (j₀ : ℝ) + 4 * (qK K : ℝ) * (j₀ : ℝ) ^ 2) ≤ (n : ℝ) := calc
          _ ≤ 64 * Real.log (n : ℝ) * ((4 + 4 * (qK K : ℝ)) * (n : ℝ) ^ ε) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hKtop_le_log (by norm_num)) ?_ (by positivity) (by positivity)
            have hj01 : (j₀ : ℝ) ≤ (n : ℝ) ^ ε :=
              hj0_rpow.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith only [hεpos]))
            have hq0 : (0 : ℝ) ≤ (qK K : ℝ) := by positivity
            nlinarith only [hj01, hj0sq, hq0]
          _ = (64 * (4 + 4 * (qK K : ℝ)) * Real.log (n : ℝ)) * (n : ℝ) ^ ε := by ring
          _ ≤ (C_B * (Real.log (n : ℝ)) ^ 2) * (n : ℝ) ^ (1 / 2 : ℝ) :=
            mul_le_mul (by
              have hCB : 64 * (4 + 4 * (qK K : ℝ)) ≤ C_B := by
                dsimp only [C_B]; linarith only [show (0 : ℝ) ≤ 64 * (4 + 4 * (qK K : ℝ)) + 80000 * (1 / Real.log 2 + 2) + 64 * C_K + 200 by positivity]
              exact mul_le_mul hCB hlog_sq_le hlogn_pos.le (by positivity)) hnrpow_eps (Real.rpow_nonneg hn_pos.le _) (by positivity)
          _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right hNB_n (Real.rpow_nonneg hn_pos.le _)
          _ = (n : ℝ) := hsqrt_sq
        have hnat : 64 * K_top * (4 * j₀ + 4 * qK K * j₀ ^ 2) ≤ n := by exact_mod_cast hR
        rw [show 64 * K_top * (4 * j₀ + 4 * qK K * j₀ ^ 2) = 2 * (32 * K_top * (4 * j₀ + 4 * qK K * j₀ ^ 2)) by ring] at hnat
        omega
      have h1024E : 1024 * E_A * (Nat.log 2 n' + 1) ≤ n' := by
        have hnl : ((Nat.log 2 n' : ℕ) : ℝ) + 1 ≤ (1 / Real.log 2 + 2) * Real.log (n : ℝ) := by
          have h1 : ((Nat.log 2 n' : ℕ) : ℝ) ≤ ((Nat.log 2 n : ℕ) : ℝ) := by exact_mod_cast Nat.log_mono_right hn'le
          have hnat := nat_log2_le_real_log_34 (n := n) (by omega)
          rw [show Real.log (n : ℝ) / Real.log 2 = (1 / Real.log 2) * Real.log (n : ℝ) by ring] at hnat
          linarith only [h1, hnat, hlogn_gt1]
        have hR : 2048 * (E_A : ℝ) * (((Nat.log 2 n' : ℕ) : ℝ) + 1) ≤ (n : ℝ) := calc
          _ ≤ 2048 * (32 * (n : ℝ) ^ ((7 / 16 : ℝ) * ε)) * ((1 / Real.log 2 + 2) * Real.log (n : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hEA_le_rpow (by norm_num)) hnl (by positivity) (by positivity)
          _ = (65536 * (1 / Real.log 2 + 2) * Real.log (n : ℝ)) * (n : ℝ) ^ ((7 / 16 : ℝ) * ε) := by ring
          _ ≤ (C_B * (Real.log (n : ℝ)) ^ 2) * (n : ℝ) ^ (1 / 2 : ℝ) :=
            mul_le_mul (by
              have hCB : 65536 * (1 / Real.log 2 + 2) ≤ C_B := by
                dsimp only [C_B]; linarith only [show (0 : ℝ) ≤ 128 * (4 + 4 * (qK K : ℝ)) + 14464 * (1 / Real.log 2 + 2) + 64 * C_K + 200 by positivity]
              exact mul_le_mul hCB hlog_sq_le hlogn_pos.le (by positivity))
              (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith only [hε10]))
              (Real.rpow_nonneg hn_pos.le _) (by positivity)
          _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right hNB_n (Real.rpow_nonneg hn_pos.le _)
          _ = (n : ℝ) := hsqrt_sq
        have hnat : 2048 * E_A * (Nat.log 2 n' + 1) ≤ n := by exact_mod_cast hR
        rw [show 2048 * E_A * (Nat.log 2 n' + 1) = 2 * (1024 * E_A * (Nat.log 2 n' + 1)) by ring] at hnat
        omega
      have hclean := abs_singleMuWalshCorrK_le_clean (K := K) (j₀ := j₀) hd1 (by omega) h16d h16r0
        (by exact le_rfl)
        h32dj0 h32R h1024E γ'
      have hinv_n'_le : (1 : ℝ) / (n' : ℝ) ≤ 2 / (n : ℝ) := by rw [div_le_div_iff₀ hn'_pos hn_pos, one_mul]; exact_mod_cast h2n'_ge
      have hbd1 : ((d : ℝ) * (2 : ℝ) ^ 36 + 13 * (d : ℝ)) * (4 / (n' : ℝ)) ^ (2 * d) ≤ (n : ℝ) ^ (-(1 - ε) * (d : ℝ)) := by
        have hpref : (d : ℝ) * (2 : ℝ) ^ 36 + 13 * (d : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
          have hCD : (2 : ℝ) ^ 36 + 13 ≤ C_D := by dsimp only [C_D]; norm_num
          calc _ = ((2 : ℝ) ^ 36 + 13) * (d : ℝ) := by ring
            _ ≤ C_D * (Real.log (n : ℝ)) ^ 2 := mul_le_mul hCD (hd_le_logn.trans hlog_sq_le) (Nat.cast_nonneg d) (by positivity)
            _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) := hND_n
        have h4n' : 4 / (n' : ℝ) ≤ 8 / (n : ℝ) := by
          rw [show (4 : ℝ) / (n' : ℝ) = 4 * (1 / (n' : ℝ)) by ring, show (8 : ℝ) / (n : ℝ) = 4 * (2 / (n : ℝ)) by ring]
          exact mul_le_mul_of_nonneg_left hinv_n'_le (by norm_num)
        have h2d_eq : (4 / (n' : ℝ)) ^ (2 * d) ≤ (n : ℝ) ^ (-2 * (1 - ε) * (d : ℝ)) := by
          calc _ ≤ (8 / (n : ℝ)) ^ (2 * d) := pow_le_pow_left₀ (by positivity) h4n' (2 * d)
            _ = (8 : ℝ) ^ (2 * d) / (n : ℝ) ^ (2 * d) := div_pow _ _ _
            _ ≤ ((n : ℝ) ^ ε) ^ (2 * d) / (n : ℝ) ^ (2 * d) :=
                div_le_div_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h8_le_neps (2 * d)) (pow_nonneg hn_pos.le _)
            _ = (n : ℝ) ^ (-2 * (1 - ε) * (d : ℝ)) := by
                rw [← Real.rpow_natCast ((n : ℝ) ^ ε), ← Real.rpow_mul hn_pos.le,
                  ← Real.rpow_natCast (n : ℝ) (2 * d), ← Real.rpow_sub hn_pos]; congr 1; push_cast; ring
        have hexp_le : (1 / 2 : ℝ) + (-2 * (1 - ε) * (d : ℝ)) ≤ -(1 - ε) * (d : ℝ) := by
          have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
          nlinarith only [hε10, hd1R]
        calc _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-2 * (1 - ε) * (d : ℝ)) := mul_le_mul hpref h2d_eq (by positivity) (Real.rpow_nonneg hn_pos.le _)
          _ = (n : ℝ) ^ ((1 / 2 : ℝ) + (-2 * (1 - ε) * (d : ℝ))) := (Real.rpow_add hn_pos _ _).symm
          _ ≤ (n : ℝ) ^ (-(1 - ε) * (d : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) hexp_le
      set jMin := Nat.log 2 (2 * d) + 1
      set B_det := d ^ 3 * (5 * r₀ + 1)
      set T_det := max jMin (Nat.log 2 (B_det + 1) + 1)
      have hTdet_le : (T_det : ℝ) ≤ 12 * (1 / Real.log 2 + 2) * Real.log (n : ℝ) := by
        have hjM : (jMin : ℝ) ≤ (1 / Real.log 2 + 2) * Real.log (n : ℝ) := by
          have h2 : Nat.log 2 (2 * d) ≤ Nat.log 2 n := Nat.log_mono_right (by omega)
          have hnat := nat_log2_le_real_log_34 (n := n) (by omega)
          rw [show Real.log (n : ℝ) / Real.log 2 = (1 / Real.log 2) * Real.log (n : ℝ) by ring] at hnat
          dsimp only [jMin]
          have hcast : ((Nat.log 2 (2 * d) + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : Nat.log 2 (2 * d) + 1 ≤ Nat.log 2 n + 1)
          push_cast at hcast ⊢; linarith only [hcast, hnat, hlogn_gt1]
        have hlogB : ((Nat.log 2 (B_det + 1) + 1 : ℕ) : ℝ) ≤ 12 * (1 / Real.log 2 + 2) * Real.log (n : ℝ) := by
          have hB_le : B_det + 1 ≤ n ^ 4 := by
            have ha : d ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left (by omega) 3
            have hc : 5 * r₀ + 1 < n := by omega
            have hmul : d ^ 3 * (5 * r₀ + 1) < n ^ 3 * n := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ ha) (Nat.mul_lt_mul_of_pos_left hc (by positivity))
            have : n ^ 3 * n = n ^ 4 := by ring
            omega
          have hlog1 : ((Nat.log 2 (B_det + 1) : ℕ) : ℝ) ≤ 4 * (Real.log (n : ℝ) / Real.log 2) := by
            have h1 := nat_log2_le_real_log_34 (n := B_det + 1) (by omega)
            have h2 := Real.log_le_log (by positivity) (by exact_mod_cast hB_le : ((B_det + 1 : ℕ) : ℝ) ≤ ((n ^ 4 : ℕ) : ℝ))
            rw [Nat.cast_pow, Real.log_pow] at h2
            have h3 : Real.log ((B_det + 1 : ℕ) : ℝ) / Real.log 2 ≤ 4 * (Real.log (n : ℝ) / Real.log 2) := by
              rw [← mul_div_assoc]
              refine div_le_div_of_nonneg_right ?_ hlog2_pos.le
              simpa only [Nat.cast_ofNat] using h2
            linarith only [h1, h3]
          push_cast; rw [show Real.log (n : ℝ) / Real.log 2 = (1 / Real.log 2) * Real.log (n : ℝ) by ring] at hlog1
          have hinv0 : (0 : ℝ) ≤ 1 / Real.log 2 := by positivity
          nlinarith only [hlog1, hlogn_gt1, hinv0]
        dsimp only [T_det]; push_cast at hlogB ⊢
        have ht0 : (0 : ℝ) ≤ (1 / Real.log 2 + 2) * Real.log (n : ℝ) := by positivity
        exact max_le (by linarith only [hjM, ht0]) hlogB
      have hbd2 : 2 * (16 * Real.exp 9 * (d : ℝ) * (T_det : ℝ) * ((r₀ + j₀ + 1 : ℕ) : ℝ) / (n' : ℝ)) ^ d ≤
          2 * (n : ℝ) ^ (-(1 - ε) * (d : ℝ)) := by
        have hnum : 32 * Real.exp 9 * (d : ℝ) * (T_det : ℝ) * ((r₀ + j₀ + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ ε := by
          have hpref : 32 * Real.exp 9 * (d : ℝ) * (T_det : ℝ) ≤ C_C * (Real.log (n : ℝ)) ^ 3 := by
            have h1 : (d : ℝ) * (T_det : ℝ) ≤ 12 * (1 / Real.log 2 + 2) * (Real.log (n : ℝ)) ^ 2 := by
              have := mul_le_mul hd_le_logn hTdet_le (Nat.cast_nonneg _) hlogn_pos.le; linarith only [this]
            have hsq3 : (Real.log (n : ℝ)) ^ 2 ≤ (Real.log (n : ℝ)) ^ 3 := by nlinarith only [hlogn_gt1]
            have h1le : (1 : ℝ) ≤ 1 / Real.log 2 + 2 := by linarith only [show (0 : ℝ) ≤ 1 / Real.log 2 by positivity]
            have hCC : 32 * Real.exp 9 * 12 * (1 / Real.log 2 + 2) ≤ C_C := by
              dsimp only [C_C]; have hsq : (1 / Real.log 2 + 2) ≤ (1 / Real.log 2 + 2) ^ 2 := by nlinarith only [h1le]
              have hm := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 32 * Real.exp 9 * 12)
              have hp : (0 : ℝ) ≤ 96 * Real.exp 9 * 12 * (1 / Real.log 2 + 2) ^ 2 := by positivity
              linarith only [hm, hp]
            calc 32 * Real.exp 9 * (d : ℝ) * (T_det : ℝ) = 32 * Real.exp 9 * ((d : ℝ) * (T_det : ℝ)) := by ring
              _ ≤ (32 * Real.exp 9 * 12 * (1 / Real.log 2 + 2)) * (Real.log (n : ℝ)) ^ 2 := by
                  have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 32 * Real.exp 9); linarith only [this]
              _ ≤ C_C * (Real.log (n : ℝ)) ^ 3 := mul_le_mul hCC hsq3 (sq_nonneg _) (by positivity)
          calc _ ≤ (C_C * (Real.log (n : ℝ)) ^ 3) * (n : ℝ) ^ ((1 / 2 : ℝ) * ε) := mul_le_mul hpref hj0_le_rpow (Nat.cast_nonneg _) (by positivity)
            _ ≤ (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ ((1 / 2 : ℝ) * ε) := mul_le_mul_of_nonneg_right hNC_n (Real.rpow_nonneg hn_pos.le _)
            _ = (n : ℝ) ^ ε := by rw [← Real.rpow_add hn_pos]; congr 1; ring
        have hbase : 16 * Real.exp 9 * (d : ℝ) * (T_det : ℝ) * ((r₀ + j₀ + 1 : ℕ) : ℝ) / (n' : ℝ) ≤ (n : ℝ) ^ (-(1 - ε)) := by
          calc _ = (16 * Real.exp 9 * (d : ℝ) * (T_det : ℝ) * ((r₀ + j₀ + 1 : ℕ) : ℝ)) * (1 / (n' : ℝ)) := by ring
            _ ≤ (16 * Real.exp 9 * (d : ℝ) * (T_det : ℝ) * ((r₀ + j₀ + 1 : ℕ) : ℝ)) * (2 / (n : ℝ)) := mul_le_mul_of_nonneg_left hinv_n'_le (by positivity)
            _ = (32 * Real.exp 9 * (d : ℝ) * (T_det : ℝ) * ((r₀ + j₀ + 1 : ℕ) : ℝ)) / (n : ℝ) := by ring
            _ ≤ (n : ℝ) ^ ε / (n : ℝ) := div_le_div_of_nonneg_right hnum hn_pos.le
            _ = (n : ℝ) ^ (-(1 - ε)) := by
                rw [show (n : ℝ) ^ ε / (n : ℝ) = (n : ℝ) ^ ε / (n : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one], ← Real.rpow_sub hn_pos]; congr 1; ring
        calc _ ≤ 2 * ((n : ℝ) ^ (-(1 - ε))) ^ d := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase d) (by norm_num)
          _ = 2 * (n : ℝ) ^ (-(1 - ε) * (d : ℝ)) := by rw [← Real.rpow_natCast ((n : ℝ) ^ _) d, ← Real.rpow_mul hn_pos.le]
      calc _ ≤ (n : ℝ) ^ (-(1 - ε) * (d : ℝ)) + 2 * (n : ℝ) ^ (-(1 - ε) * (d : ℝ)) := hclean.trans (add_le_add hbd1 hbd2)
        _ = M_A := by dsimp only [M_A]; ring
    have h2reg := abs_liouvilleWalshCorrK_le_two_region (n := n) (Kcut := Kcut) (by omega)
      (by dsimp only [M_A]; positivity) hRegA γ
    have hexp_final : (n : ℝ) ^ (-(1 - ε) * (d : ℝ)) ≤ Real.exp (-c * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
      rw [Real.rpow_def_of_pos hn_pos]; refine Real.exp_le_exp.mpr ?_
      have hL2 : Real.exp ((1 - ε) * max 0 C_d / ((1 - ε) / Real.log 2 - c)) ≤ Real.log (n : ℝ) :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlogn_ge_L
      have hll_ge : (1 - ε) * max 0 C_d / ((1 - ε) / Real.log 2 - c) ≤ Real.log (Real.log (n : ℝ)) := by
        rwa [Real.le_log_iff_exp_le hlogn_pos]
      have hmul := (div_le_iff₀ hε_gap).mp hll_ge
      have hd_comb : c * Real.log (Real.log (n : ℝ)) ≤ (1 - ε) * (d : ℝ) := by
        have h1me : (0 : ℝ) ≤ 1 - ε := by linarith only [hε10]
        have h1 := mul_le_mul_of_nonneg_left hd_ge_ll h1me
        have h2 := mul_le_mul_of_nonneg_left (le_max_right 0 C_d) h1me
        have hdiv_eq : (1 - ε) * (Real.log (Real.log (n : ℝ)) / Real.log 2) = ((1 - ε) / Real.log 2) * Real.log (Real.log (n : ℝ)) := by ring
        linarith only [h1, h2, hmul, hdiv_eq]
      nlinarith only [hd_comb, hlogn_pos]
    have hhalf_Kcut : (1 / 2 : ℝ) ^ Kcut ≤ Real.exp (-c * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
      have h1 : (1 / 2 : ℝ) ^ Kcut = Real.exp (-(Kcut : ℝ) * Real.log 2) := by
        rw [one_div_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), one_div, ← Real.exp_neg]; congr 1; ring
      rw [h1]; refine Real.exp_le_exp.mpr ?_
      have hm := mul_le_mul_of_nonneg_right hKcut_ge hlog2_pos.le
      have hsimp : 4 / Real.log 2 * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) * Real.log 2 =
          4 * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) := by field_simp [hlog2_pos.ne']
      have hc_lt4 : c < 4 := by
        have hl2 : (69 / 100 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        have : 1 / Real.log 2 < 2 := by rw [div_lt_iff₀ hlog2_pos]; linarith
        linarith
      have hprod_pos : 0 < Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) := mul_pos hlogn_pos hll_pos
      nlinarith only [hm, hsimp, hc_lt4, hprod_pos]
    have h8_le : (8 : ℝ) ≤ C := le_max_left _ _
    calc |liouvilleWalshCorrK K n γ|
        ≤ 2 * (3 * Real.exp (-c * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)))) +
          2 * Real.exp (-c * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) :=
          h2reg.trans (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_final (by norm_num)) (by norm_num))
            (mul_le_mul_of_nonneg_left hhalf_Kcut (by norm_num)))
      _ = 8 * Real.exp (-c * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by ring
      _ ≤ C * Real.exp (-c * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) :=
          mul_le_mul_of_nonneg_right h8_le (Real.exp_pos _).le
  · push Not at hbig
    have hCs_le : C_small ≤ C := le_max_right _ _
    have hmon : c * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤
        c * Real.log (N₀ : ℝ) * Real.log (Real.log (N₀ : ℝ)) := by
      have hle : (n : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast le_of_lt hbig
      have hl1 := Real.log_le_log hn_pos hle
      have hl2 := Real.log_le_log hlogn_pos hl1
      exact mul_le_mul (mul_le_mul_of_nonneg_left hl1 hc0.le) hl2 hll_pos.le (by positivity)
    have h1le : (1 : ℝ) ≤ C_small * Real.exp (-c * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
      dsimp only [C_small]; rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    calc |liouvilleWalshCorrK K n γ| ≤ 1 := abs_liouvilleWalshCorrK_le_one n γ
      _ ≤ C_small * Real.exp (-c * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := h1le
      _ ≤ C * Real.exp (-c * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) :=
          mul_le_mul_of_nonneg_right hCs_le (Real.exp_pos _).le

theorem thm_superpoly_single_liouville_walsh_F2 {c : ℝ} (hc : c < 1 / Real.log 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n → ∀ γ : (ZMod 2)[X] →+ ZMod 2,
      |liouvilleWalshCorrK (ZMod 2) n γ| ≤
        C * Real.exp (-c * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) :=
  thm_superpoly_single_liouville_walsh_Fq (K := ZMod 2) hc

/-! ## Section 4: Super-Polynomial Single-Liouville Gowers `U²` (`c < 1 / (2 ln 2)`) -/

theorem liouvilleU2Pow4K_nonneg (n : ℕ) : 0 ≤ liouvilleU2Pow4K K n := by
  unfold liouvilleU2Pow4K
  have h2 : ∀ x : degreeLT K n, x + x = 0 := fun x => Subtype.ext (add_self_polyK x.1)
  rw [gowers_u2_eq_sum_walshHat_pow_four h2]
  exact Finset.sum_nonneg (fun _ _ => by positivity)

/-- **Theorem 5A-1d (Super-Polynomial Single-Liouville Gowers `U²`, `c < 1 / (2 ln 2)`)**:
For every char-2 finite field `K` and every `c < 1 / (2 * Real.log 2)`,
there exists `C > 0` such that for all `n ≥ 3`,
`(liouvilleU2Pow4K K n) ^ (1 / 4 : ℝ) ≤ C * Real.exp (-c * Real.log n * Real.log (Real.log n))`. -/
theorem thm_superpoly_single_liouville_U2_Fq {c : ℝ} (hc : c < 1 / (2 * Real.log 2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
      (liouvilleU2Pow4K K n) ^ (1 / 4 : ℝ) ≤
        C * Real.exp (-c * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h2c : 2 * c < 1 / Real.log 2 := by
    have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log 2)).mp hc
    exact (lt_div_iff₀ hlog2_pos).mpr (by linarith)
  obtain ⟨Cw, hCw_pos, hCw⟩ := thm_superpoly_single_liouville_walsh_Fq (K := K) h2c
  refine ⟨Cw ^ (1 / 2 : ℝ), Real.rpow_pos_of_pos hCw_pos _, fun n hn3 => ?_⟩
  have h2 : ∀ x : degreeLT K n, x + x = 0 := fun x => Subtype.ext (add_self_polyK x.1)
  have hu2 := u2_parseval_linfty_bound h2 (liouvilleOnVnK K n)
  have hl2_le1 : (1 / (Fintype.card (degreeLT K n) : ℝ)) * ∑ x : degreeLT K n, (liouvilleOnVnK K n x) ^ 2 ≤ 1 := by
    have hGpos : (0 : ℝ) < (Fintype.card (degreeLT K n) : ℝ) := by
      rw [card_degreeLTK, Nat.cast_pow]; exact pow_pos (qK_cast_pos (K := K)) n
    calc _ ≤ (1 / (Fintype.card (degreeLT K n) : ℝ)) * ∑ _x : degreeLT K n, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => by
            unfold liouvilleOnVnK
            have hlam : |lamK (monicOfDegLT (K := K) n x).1| ≤ 1 := by unfold lamK; split_ifs <;> simp [abs_pow]
            have hR : |(lamK (monicOfDegLT (K := K) n x).1 : ℝ)| ≤ 1 := by exact_mod_cast hlam
            rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hR 2).trans_eq (one_pow 2))) (by positivity)
      _ = 1 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]; exact one_div_mul_cancel hGpos.ne'
  set Bw : ℝ := Cw * Real.exp (-(2 * c) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)))
  have hBw_pos : 0 < Bw := by dsimp only [Bw]; positivity
  have hlinf_le : walshLinfty (liouvilleOnVnK K n) ≤ Bw := by
    unfold walshLinfty
    refine Finset.sup'_le _ _ (fun γ _ => ?_)
    rw [walshHat_liouvilleOnVnK_eq]
    exact hCw n hn3 (γ.comp (truncDegLTHom34 K n))
  have hlinf_nn : 0 ≤ walshLinfty (liouvilleOnVnK K n) :=
    le_trans (abs_nonneg _) (abs_walshHat_le_walshLinfty (liouvilleOnVnK K n) 0)
  have hpow4_le : liouvilleU2Pow4K K n ≤ Bw ^ 2 := by
    calc liouvilleU2Pow4K K n
        ≤ (walshLinfty (liouvilleOnVnK K n)) ^ 2 *
            ((1 / (Fintype.card (degreeLT K n) : ℝ)) * ∑ x : degreeLT K n, (liouvilleOnVnK K n x) ^ 2) := hu2
      _ ≤ (walshLinfty (liouvilleOnVnK K n)) ^ 2 * 1 := mul_le_mul_of_nonneg_left hl2_le1 (sq_nonneg _)
      _ = (walshLinfty (liouvilleOnVnK K n)) ^ 2 := mul_one _
      _ ≤ Bw ^ 2 := pow_le_pow_left₀ hlinf_nn hlinf_le 2
  have hr := Real.rpow_le_rpow (liouvilleU2Pow4K_nonneg n) hpow4_le (by norm_num : (0 : ℝ) ≤ 1 / 4)
  refine hr.trans_eq ?_
  rw [← Real.rpow_natCast Bw 2, ← Real.rpow_mul hBw_pos.le,
    show ((2 : ℕ) : ℝ) * (1 / 4 : ℝ) = (1 / 2 : ℝ) by norm_num]
  dsimp only [Bw]
  rw [Real.mul_rpow hCw_pos.le (Real.exp_pos _).le, ← Real.exp_mul]
  congr 2; ring

theorem thm_superpoly_single_liouville_U2_F2 {c : ℝ} (hc : c < 1 / (2 * Real.log 2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
      (liouvilleU2Pow4K (ZMod 2) n) ^ (1 / 4 : ℝ) ≤
        C * Real.exp (-c * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) :=
  thm_superpoly_single_liouville_U2_Fq (K := ZMod 2) hc

end SuperPolyChar2.Part34
