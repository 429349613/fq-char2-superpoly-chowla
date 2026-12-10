import SuperPolyChar2.Part36aConductorSquaredBarrier
import SuperPolyChar2.Part36b1bRarePairsAndDivisors
import SuperPolyChar2.Part33c1OffDiagParamsAndSteps

/-!
# Frontier 5B v2 — Part 36b2a: Unified Off-Diagonal Möbius Correlation Bound for Arbitrary Sublinear Conductors

Establishes the Referee-Patched (Patches 2 & 3) unified off-diagonal bilinear correlation bound
`abs_offdiag_general_mu_corr_le` over any characteristic-2 finite field `K`:
for arbitrary monic polynomials `b₁, b₂` of degree `≤ B_max` (`1000 * B_max ≤ A`) and arbitrary
shifts `h₁, h₂` of degree `≤ A + deg b_r + 1` satisfying the non-degeneracy conditions
`∀ U, b₁ * b₂ * (b₁ * h₂ + b₂ * h₁) ≠ U ^ 2` and `∀ V, X * (b₁ * b₂ * (b₁ * h₂ + b₂ * h₁)) ≠ V ^ 2`,
```
|(1 / q^A) * ∑ a : MonicDegK K A, muK (b₁ * a.1 + h₁) * muK (b₂ * a.1 + h₂)|
  ≤ C_off * (fBadModK b₁ + fBadModK b₂) ^ 2 * ((B_max + log A) / A) ^ 2.
```

Key architectural ingredients:
1. **Exact Squarefree-Core Decomposition & Determinant Identity**:
   `b_r = g_r * S_r' * (R_r')^2`, `h_r = g_r * h_r'`, `c_r = S_r' * R_r'`, with
   `(g₁ g₂ R₁' R₂' G_E)^2 + X * (g₁ g₂ R₁' R₂' G_D)^2 = b₁ b₂ (b₁ h₂ + b₂ h₁)`.
2. **Deterministic `g_r * c_r` Absorption**:
   Absorbing `Q_r_bad := g_r * c_r` (degree `≤ b_r.natDegree ≤ B_max`) into `buildBadModK` makes
   the coprimality indicator `1_{IsCoprime g_r (b_r' * a + h_r')}` strictly `R`-coset periodic
   (eliminating the `L_0` truncation and `g_r^{> j_0}` error altogether) and covers all primes of
   `d_r = gcd(c_r, D_r)` and `e_r = gcd(c_r, E_r)`.
3. **Non-Squarefree `b_r'` Handling (Patch 2)**:
   Writing `V_r(a₁) = d_r * W_r(a₁)` with `IsCoprime cD_r D̃_r` and using deterministic bounds
   `(sqfullPartK (d * W)).natDegree ≤ 2 * d.natDegree + (sqfullPartK W).natDegree`,
   `(j0SmoothSqfK j₀ (d * W)).natDegree ≤ d.natDegree + (j0SmoothSqfK j₀ W).natDegree`, and
   `(monicGcdK (d₁ * W₁) (d₂ * W₂)).natDegree ≤ d₁.natDegree + d₂.natDegree + (monicGcdK W₁ W₂).natDegree`.
-/

namespace SuperPolyChar2.Part36b2a

open Polynomial Finset
open Char2Chowla.Part27a1
open Char2Chowla.Part27a3A
open Char2Chowla.Part27b1A
open Char2Chowla.Part27b1
open Char2Chowla.Part27b2A
open Char2Chowla.Part27b2C
open Char2Chowla.Part29b
open Char2Chowla.Part29c1
open SuperPolyChar2.Part32b
open SuperPolyChar2.Part33a
open SuperPolyChar2.Part33b
open SuperPolyChar2.Part33c1
open SuperPolyChar2.Part36a
open SuperPolyChar2.Part36b1a
open SuperPolyChar2.Part36b1b
open scoped Classical

section GeneralChar2Field

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-! ## Section 1: Structural Decomposition & Multiplicative Degree Lemmas -/

omit [Fintype K] [CharP K 2] in
/-- Every monic polynomial factors as `S * R ^ 2` with `S, R` monic and `S` squarefree. -/
theorem exists_monic_sqfree_core_mul_sq {f : K[X]} (hf : f.Monic) :
    ∃ S R : K[X], S.Monic ∧ Squarefree S ∧ R.Monic ∧ f = S * R ^ 2 := by
  set S_odd := (irredSuppK f).filter (fun P => Odd (multK f P))
  set S := ∏ P ∈ S_odd, P
  set R := ∏ P ∈ irredSuppK f, P ^ (multK f P / 2)
  have hSm : S.Monic := Polynomial.monic_prod_of_monic S_odd _ (fun _ hP =>
    monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)
  have hRm : R.Monic := Polynomial.monic_prod_of_monic (irredSuppK f) _ (fun _ hP =>
    (monic_of_mem_irredSuppK hP).pow _)
  have hSsf : Squarefree S := by
    intro x hx
    by_contra hnu
    have hx0 : x ≠ 0 := fun h0 => hSm.ne_zero (zero_dvd_iff.mp (by simpa [h0] using hx))
    obtain ⟨q, hq, hqx⟩ := WfDvdMonoid.exists_irreducible_factor hnu hx0
    have hq2 : q * q ∣ S := dvd_trans (mul_dvd_mul hqx hqx) hx
    have hq_dvd_S : q ∣ S := dvd_trans (dvd_mul_right q q) hq2
    obtain ⟨P, hP_mem, hqP⟩ := (UniqueFactorizationMonoid.irreducible_iff_prime.mp hq).exists_mem_finset_dvd hq_dvd_S
    have hPm := monic_of_mem_irredSuppK (Finset.mem_filter.mp hP_mem).1
    have hPpr := prime_of_mem_irredSuppK (Finset.mem_filter.mp hP_mem).1
    have hass : Associated q P := by
      rcases hPpr.irreducible.dvd_iff.mp hqP with hu | hass
      · exact absurd hu hq.not_isUnit
      · exact hass.symm
    have hP2_S : P ^ 2 ∣ S := by
      rw [sq]
      exact dvd_trans (mul_dvd_mul hass.symm.dvd hass.symm.dvd) hq2
    have hS_split : S = P * ∏ Q ∈ S_odd.erase P, Q := (Finset.mul_prod_erase S_odd id hP_mem).symm
    rw [hS_split, sq] at hP2_S
    have hP_rest : P ∣ ∏ Q ∈ S_odd.erase P, Q := (mul_dvd_mul_iff_left hPm.ne_zero).mp hP2_S
    obtain ⟨Q, hQ_mem, hPQ⟩ := hPpr.exists_mem_finset_dvd hP_rest
    have hQne : Q ≠ P := (Finset.mem_erase.mp hQ_mem).1
    have hQm := monic_of_mem_irredSuppK (Finset.mem_filter.mp (Finset.mem_erase.mp hQ_mem).2).1
    have hQpr := prime_of_mem_irredSuppK (Finset.mem_filter.mp (Finset.mem_erase.mp hQ_mem).2).1
    exact hQne (monic_prime_dvd_prime_eq hPm hQm hPpr hQpr hPQ).symm
  have hfac : f = S * R ^ 2 := by
    have hS_eq : S = ∏ P ∈ irredSuppK f, P ^ (if Odd (multK f P) then 1 else 0) := by
      rw [← Finset.prod_filter_mul_prod_filter_not (irredSuppK f) (fun P => Odd (multK f P))]
      have h1 : (∏ P ∈ S_odd, P ^ (if Odd (multK f P) then 1 else 0)) = S :=
        Finset.prod_congr rfl (fun P hP => by rw [ite_eq_left (Finset.mem_filter.mp hP).2, pow_one])
      have h2 : (∏ P ∈ (irredSuppK f).filter (fun P => ¬ Odd (multK f P)),
          P ^ (if Odd (multK f P) then 1 else 0)) = 1 :=
        Finset.prod_eq_one (fun P hP => by rw [ite_eq_right (Finset.mem_filter.mp hP).2, pow_zero])
      rw [h1, h2, mul_one]
    conv_lhs => rw [monic_eq_prod_irredSuppK hf]
    rw [hS_eq]; dsimp only [R]; rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun P _ => ?_)
    rw [← pow_mul, ← pow_add]; congr 1
    by_cases hodd : Odd (multK f P)
    · rw [ite_eq_left hodd]; rcases hodd with ⟨k, hk⟩; omega
    · rw [ite_eq_right hodd]; rcases Nat.not_odd_iff_even.mp hodd with ⟨k, hk⟩; omega
  exact ⟨S, R, hSm, hSsf, hRm, hfac⟩

omit [Fintype K] [CharP K 2] in
private theorem multK_mul_eq {A B P : K[X]} (hA : A ≠ 0) (hB : B ≠ 0) (hPm : P.Monic) (hPpr : Prime P) :
    multK (A * B) P = multK A P + multK B P := by
  have hAB : A * B ≠ 0 := mul_ne_zero hA hB
  set ea := multK A P with hea
  set eb := multK B P with heb
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    have hd : P ^ (ea + eb + 1) ∣ A * B := (pow_dvd_iff_multK_le hPm hPpr hAB _).mpr hgt
    obtain ⟨qA, hqA⟩ := (pow_dvd_iff_multK_le hPm hPpr hA ea).mpr (le_of_eq hea)
    obtain ⟨qB, hqB⟩ := (pow_dvd_iff_multK_le hPm hPpr hB eb).mpr (le_of_eq heb)
    have hPndA : ¬ (P ∣ qA) := fun hP => by
      have h1 : P ^ (ea + 1) ∣ A := by rw [hqA, pow_succ]; exact mul_dvd_mul_left _ hP
      have := (pow_dvd_iff_multK_le hPm hPpr hA (ea + 1)).mp h1; omega
    have hPndB : ¬ (P ∣ qB) := fun hP => by
      have h1 : P ^ (eb + 1) ∣ B := by rw [hqB, pow_succ]; exact mul_dvd_mul_left _ hP
      have := (pow_dvd_iff_multK_le hPm hPpr hB (eb + 1)).mp h1; omega
    have hP_qAqB : P ∣ qA * qB := by
      have heq1 : A * B = P ^ (ea + eb) * (qA * qB) := by
        rw [hqA, hqB, pow_add]; ring
      rw [heq1, pow_succ] at hd
      exact (mul_dvd_mul_iff_left (pow_ne_zero _ hPm.ne_zero)).mp hd
    exact (hPpr.dvd_or_dvd hP_qAqB).elim hPndA hPndB
  · refine (pow_dvd_iff_multK_le hPm hPpr hAB _).mp ?_
    rw [pow_add]
    exact mul_dvd_mul ((pow_dvd_iff_multK_le hPm hPpr hA ea).mpr (le_of_eq hea))
      ((pow_dvd_iff_multK_le hPm hPpr hB eb).mpr (le_of_eq heb))

omit [Fintype K] [CharP K 2] in
private theorem multK_C_mul_eq {c : K} (hc : c ≠ 0) {F P : K[X]} (hF : F ≠ 0)
    (hPm : P.Monic) (hPpr : Prime P) :
    multK (Polynomial.C c * F) P = multK F P := by
  have hu : IsUnit (Polynomial.C c) := Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
  have hcF : Polynomial.C c * F ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr hc) hF
  apply le_antisymm
  · exact (pow_dvd_iff_multK_le hPm hPpr hF _).mp
      (hu.dvd_mul_left.mp ((pow_dvd_iff_multK_le hPm hPpr hcF _).mpr le_rfl))
  · exact (pow_dvd_iff_multK_le hPm hPpr hcF _).mp
      (dvd_mul_of_dvd_right ((pow_dvd_iff_multK_le hPm hPpr hF _).mpr le_rfl) _)

omit [Fintype K] [CharP K 2] in
private theorem natDegree_sqfullPartK_eq_sum {F : K[X]} :
    (sqfullPartK F).natDegree =
      ∑ P ∈ (irredSuppK F).filter (fun P => 2 ≤ multK F P), multK F P * P.natDegree := by
  unfold sqfullPartK
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ hP => (monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1).pow _)]
  exact Finset.sum_congr rfl (fun _ hP => (monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1).natDegree_pow _)

omit [Fintype K] [CharP K 2] in
/-- **Patch 2 Deterministic Squarefull Multiplication Bound**:
for any monic `d` and nonzero `W`, `(sqfullPartK (d * W)).natDegree ≤ 2 * d.natDegree + (sqfullPartK W).natDegree`. -/
theorem natDegree_sqfullPartK_mul_le {d W : K[X]} (hd : d.Monic) (hW : W ≠ 0) :
    (sqfullPartK (d * W)).natDegree ≤ 2 * d.natDegree + (sqfullPartK W).natDegree := by
  set c := W.leadingCoeff
  have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hW
  set Wm := Polynomial.C c⁻¹ * W
  have hWm : Wm.Monic := by
    dsimp only [Wm]; rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀ hc]
  have hsq_eq1 : sqfullPartK (d * W) = sqfullPartK (d * Wm) := by
    have heq : d * Wm = Polynomial.C c⁻¹ * (d * W) := by dsimp only [Wm]; ring
    rw [heq, sqfullPartK_C_mul (inv_ne_zero hc)]
  have hsq_eq2 : sqfullPartK W = sqfullPartK Wm := (sqfullPartK_C_mul (inv_ne_zero hc) W).symm
  rw [hsq_eq1, hsq_eq2, natDegree_sqfullPartK_eq_sum, natDegree_sqfullPartK_eq_sum]
  set S := irredSuppK (d * Wm)
  have hd_deg : d.natDegree = ∑ P ∈ irredSuppK d, multK d P * P.natDegree := by
    conv_lhs => rw [monic_eq_prod_irredSuppK hd]
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ hP => (monic_of_mem_irredSuppK hP).pow _)]
    exact Finset.sum_congr rfl (fun _ hP => (monic_of_mem_irredSuppK hP).natDegree_pow _)
  have hsub_d : irredSuppK d ⊆ S := fun P hP => by
    obtain ⟨hPm, hIrr, hPd⟩ := (mem_irredSuppK_iff hd.ne_zero).mp hP
    exact (mem_irredSuppK_iff (mul_ne_zero hd.ne_zero hWm.ne_zero)).mpr ⟨hPm, hIrr, dvd_mul_of_dvd_left hPd Wm⟩
  have hsub_W : (irredSuppK Wm).filter (fun P => 2 ≤ multK Wm P) ⊆ S := fun P hP => by
    obtain ⟨hPm, hIrr, hPW⟩ := (mem_irredSuppK_iff hWm.ne_zero).mp (Finset.mem_filter.mp hP).1
    exact (mem_irredSuppK_iff (mul_ne_zero hd.ne_zero hWm.ne_zero)).mpr ⟨hPm, hIrr, dvd_mul_of_dvd_right hPW d⟩
  have hsum_d : d.natDegree = ∑ P ∈ S, multK d P * P.natDegree := by
    rw [hd_deg]
    refine Finset.sum_subset hsub_d (fun P hPS hPnd => ?_)
    have hPm := monic_of_mem_irredSuppK hPS; have hPpr := prime_of_mem_irredSuppK hPS
    have h0 : multK d P = 0 := by
      by_contra hne
      have hPd := (dvd_iff_multK_pos hPm hPpr hd.ne_zero).mpr (Nat.pos_of_ne_zero hne)
      exact hPnd ((mem_irredSuppK_iff hd.ne_zero).mpr ⟨hPm, hPpr.irreducible, hPd⟩)
    rw [h0, zero_mul]
  have hsum_W : (∑ P ∈ (irredSuppK Wm).filter (fun P => 2 ≤ multK Wm P), multK Wm P * P.natDegree) =
      ∑ P ∈ S, (if 2 ≤ multK Wm P then multK Wm P else 0) * P.natDegree := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun P => 2 ≤ multK Wm P)]
    have hfilt : S.filter (fun P => 2 ≤ multK Wm P) = (irredSuppK Wm).filter (fun P => 2 ≤ multK Wm P) := by
      ext P; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hPS, h2⟩ => ⟨(mem_irredSuppK_iff hWm.ne_zero).mpr
        ⟨monic_of_mem_irredSuppK hPS, irreducible_of_mem_irredSuppK hPS,
          (dvd_iff_multK_pos (monic_of_mem_irredSuppK hPS) (prime_of_mem_irredSuppK hPS) hWm.ne_zero).mpr (by omega)⟩, h2⟩,
        fun h => ⟨hsub_W (Finset.mem_filter.mpr h), h.2⟩⟩
    rw [hfilt]
    have h1 : (∑ P ∈ (irredSuppK Wm).filter (fun P => 2 ≤ multK Wm P),
        (if 2 ≤ multK Wm P then multK Wm P else 0) * P.natDegree) =
        ∑ P ∈ (irredSuppK Wm).filter (fun P => 2 ≤ multK Wm P), multK Wm P * P.natDegree :=
      Finset.sum_congr rfl (fun _ hP => by rw [ite_eq_left (Finset.mem_filter.mp hP).2])
    have h2 : (∑ P ∈ S.filter (fun P => ¬ (2 ≤ multK Wm P)),
        (if 2 ≤ multK Wm P then multK Wm P else 0) * P.natDegree) = 0 :=
      Finset.sum_eq_zero (fun _ hP => by rw [ite_eq_right (Finset.mem_filter.mp hP).2, zero_mul])
    rw [h1, h2, add_zero]
  rw [hsum_d, hsum_W, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine (Finset.sum_le_sum (fun P hPS => ?_)).trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
  have hPm := monic_of_mem_irredSuppK (Finset.mem_filter.mp hPS).1
  have hPpr := prime_of_mem_irredSuppK (Finset.mem_filter.mp hPS).1
  have h2ab : 2 ≤ multK (d * Wm) P := (Finset.mem_filter.mp hPS).2
  rw [multK_mul_eq hd.ne_zero hWm.ne_zero hPm hPpr] at h2ab ⊢
  set a := multK d P; set b := multK Wm P
  have hle : a + b ≤ 2 * a + (if 2 ≤ b then b else 0) := by split_ifs <;> omega
  have hmul := Nat.mul_le_mul_right P.natDegree hle
  calc (a + b) * P.natDegree ≤ (2 * a + (if 2 ≤ b then b else 0)) * P.natDegree := hmul
    _ = 2 * (a * P.natDegree) + (if 2 ≤ b then b else 0) * P.natDegree := by ring

omit [Fintype K] [CharP K 2] in
/-- **Patch 2 Deterministic `j₀`-Smooth Multiplication Bound**:
for monic `d` and nonzero `W`, `(j0SmoothSqfK j₀ (d * W)).natDegree ≤ d.natDegree + (j0SmoothSqfK j₀ W).natDegree`. -/
theorem natDegree_j0SmoothSqfK_mul_le {j₀ : ℕ} {d W : K[X]} (hd : d.Monic) (hW : W ≠ 0) :
    (j0SmoothSqfK j₀ (d * W)).natDegree ≤ d.natDegree + (j0SmoothSqfK j₀ W).natDegree := by
  set c := W.leadingCoeff
  have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hW
  set Wm := Polynomial.C c⁻¹ * W
  have hWm : Wm.Monic := by
    dsimp only [Wm]; rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀ hc]
  have h1 : j0SmoothSqfK j₀ (d * W) = j0SmoothSqfK j₀ (d * Wm) := by
    have heq : d * Wm = Polynomial.C c⁻¹ * (d * W) := by dsimp only [Wm]; ring
    rw [heq, j0SmoothSqfK_C_mul (inv_ne_zero hc)]
  have h2 : j0SmoothSqfK j₀ W = j0SmoothSqfK j₀ Wm := (j0SmoothSqfK_C_mul (inv_ne_zero hc) (j₀ := j₀) (F := W)).symm
  rw [h1, h2]
  unfold j0SmoothSqfK
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1),
    Polynomial.natDegree_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)]
  set S_all := (irredSuppK (sqfreePartK (d * Wm))).filter (fun P => P.natDegree ≤ j₀)
  set S_W := (irredSuppK (sqfreePartK Wm)).filter (fun P => P.natDegree ≤ j₀)
  have hsub : S_all ⊆ irredSuppK d ∪ S_W := fun P hP => by
    obtain ⟨hPsf, hPdeg⟩ := Finset.mem_filter.mp hP
    obtain ⟨hPS, hmult1⟩ := mem_irredSuppK_sqfreePartK.mp hPsf
    have hPm := monic_of_mem_irredSuppK hPS; have hPpr := prime_of_mem_irredSuppK hPS
    rw [multK_mul_eq hd.ne_zero hWm.ne_zero hPm hPpr] at hmult1
    by_cases hmd : multK d P = 0
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem_irredSuppK_sqfreePartK.mpr ⟨?_, by omega⟩, hPdeg⟩)
      exact (mem_irredSuppK_iff hWm.ne_zero).mpr ⟨hPm, hPpr.irreducible,
        (dvd_iff_multK_pos hPm hPpr hWm.ne_zero).mpr (by omega)⟩
    · refine Finset.mem_union_left _ ((mem_irredSuppK_iff hd.ne_zero).mpr ⟨hPm, hPpr.irreducible,
        (dvd_iff_multK_pos hPm hPpr hd.ne_zero).mpr (Nat.pos_of_ne_zero hmd)⟩)
  have hsum_d : ∑ P ∈ irredSuppK d, P.natDegree ≤ d.natDegree := by
    have hprod_dvd : (∏ P ∈ irredSuppK d, P) ∣ d :=
      (prod_monic_primes_dvd_iff_K (fun _ hP => monic_of_mem_irredSuppK hP)
        (fun _ hP => prime_of_mem_irredSuppK hP) d).mpr (fun _ hP => ((mem_irredSuppK_iff hd.ne_zero).mp hP).2.2)
    rw [← Polynomial.natDegree_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK hP)]
    exact Polynomial.natDegree_le_of_dvd hprod_dvd hd.ne_zero
  calc ∑ P ∈ S_all, P.natDegree
      ≤ ∑ P ∈ irredSuppK d ∪ S_W, P.natDegree := Finset.sum_le_sum_of_subset hsub
    _ ≤ (∑ P ∈ irredSuppK d, P.natDegree) + ∑ P ∈ S_W, P.natDegree := by
        have := Finset.sum_union_inter (s₁ := irredSuppK d) (s₂ := S_W) (f := Polynomial.natDegree); omega
    _ ≤ d.natDegree + ∑ P ∈ S_W, P.natDegree := Nat.add_le_add_right hsum_d _

omit [Fintype K] [CharP K 2] in
/-- **Patch 2 Deterministic GCD Multiplication Bound**:
for monic `d₁, d₂` and nonzero `W₁, W₂`,
`(monicGcdK (d₁ * W₁) (d₂ * W₂)).natDegree ≤ d₁.natDegree + d₂.natDegree + (monicGcdK W₁ W₂).natDegree`. -/
theorem natDegree_monicGcdK_mul_le {d₁ d₂ W₁ W₂ : K[X]}
    (hd₁ : d₁.Monic) (hd₂ : d₂.Monic) (hW₁ : W₁ ≠ 0) (hW₂ : W₂ ≠ 0) :
    (monicGcdK (d₁ * W₁) (d₂ * W₂)).natDegree ≤
      d₁.natDegree + d₂.natDegree + (monicGcdK W₁ W₂).natDegree := by
  set G := monicGcdK (d₁ * W₁) (d₂ * W₂)
  set G₀ := monicGcdK W₁ W₂
  have hGm : G.Monic := monicGcdK_monic _ _
  have hG0m : G₀.Monic := monicGcdK_monic _ _
  have hT_mon : (d₁ * d₂ * G₀).Monic := (hd₁.mul hd₂).mul hG0m
  have hG_dvd : G ∣ d₁ * d₂ * G₀ := by
    have hG_L : G ∣ d₁ * W₁ := monicGcdK_dvd_left (Or.inl (mul_ne_zero hd₁.ne_zero hW₁))
    have hG_R : G ∣ d₂ * W₂ := monicGcdK_dvd_right (Or.inl (mul_ne_zero hd₁.ne_zero hW₁))
    conv_lhs => rw [monic_eq_prod_irredSuppK hGm]
    have hpw_cop : ∀ P ∈ irredSuppK G, ∀ Q ∈ irredSuppK G, P ≠ Q →
        IsCoprime (P ^ multK G P) (Q ^ multK G Q) := fun P hP Q hQ hne =>
      ((prime_of_mem_irredSuppK hP).irreducible.coprime_iff_not_dvd.mpr (fun hd =>
        hne (monic_prime_dvd_prime_eq (monic_of_mem_irredSuppK hP) (monic_of_mem_irredSuppK hQ)
          (prime_of_mem_irredSuppK hP) (prime_of_mem_irredSuppK hQ) hd))).pow_left.pow_right
    have hprod_dvd : ∀ (S : Finset K[X]), S ⊆ irredSuppK G →
        (∀ P ∈ S, P ^ multK G P ∣ d₁ * d₂ * G₀) → (∏ P ∈ S, P ^ multK G P) ∣ d₁ * d₂ * G₀ := by
      intro S; induction S using Finset.induction_on with
      | empty => intro _ _; simp
      | insert a s ha ih =>
        intro hsub hdiv
        rw [Finset.prod_insert ha]
        have hcop_as : IsCoprime (a ^ multK G a) (∏ P ∈ s, P ^ multK G P) :=
          IsCoprime.prod_right (fun P hP => hpw_cop a (hsub (Finset.mem_insert_self a s)) P
            (hsub (Finset.mem_insert_of_mem hP)) (fun heq => ha (heq ▸ hP)))
        exact hcop_as.mul_dvd (hdiv a (Finset.mem_insert_self a s))
          (ih (fun P hP => hsub (Finset.mem_insert_of_mem hP)) (fun P hP => hdiv P (Finset.mem_insert_of_mem hP)))
    refine hprod_dvd (irredSuppK G) Subset.rfl (fun P hP => ?_)
    have hPm := monic_of_mem_irredSuppK hP; have hPpr := prime_of_mem_irredSuppK hP
    have hle1 : multK G P ≤ multK d₁ P + multK W₁ P := by
      rw [← multK_mul_eq hd₁.ne_zero hW₁ hPm hPpr]
      exact (pow_dvd_iff_multK_le hPm hPpr (mul_ne_zero hd₁.ne_zero hW₁) _).mp
        (dvd_trans ((pow_dvd_iff_multK_le hPm hPpr hGm.ne_zero _).mpr le_rfl) hG_L)
    have hle2 : multK G P ≤ multK d₂ P + multK W₂ P := by
      rw [← multK_mul_eq hd₂.ne_zero hW₂ hPm hPpr]
      exact (pow_dvd_iff_multK_le hPm hPpr (mul_ne_zero hd₂.ne_zero hW₂) _).mp
        (dvd_trans ((pow_dvd_iff_multK_le hPm hPpr hGm.ne_zero _).mpr le_rfl) hG_R)
    have hG0_min : min (multK W₁ P) (multK W₂ P) ≤ multK G₀ P := by
      have hd1 : P ^ min (multK W₁ P) (multK W₂ P) ∣ W₁ :=
        (pow_dvd_iff_multK_le hPm hPpr hW₁ _).mpr (min_le_left _ _)
      have hd2 : P ^ min (multK W₁ P) (multK W₂ P) ∣ W₂ :=
        (pow_dvd_iff_multK_le hPm hPpr hW₂ _).mpr (min_le_right _ _)
      exact (pow_dvd_iff_multK_le hPm hPpr hG0m.ne_zero _).mp (dvd_monicGcdK (Or.inl hW₁) hd1 hd2)
    have hmult_T : multK (d₁ * d₂ * G₀) P = multK d₁ P + multK d₂ P + multK G₀ P := by
      rw [multK_mul_eq (mul_ne_zero hd₁.ne_zero hd₂.ne_zero) hG0m.ne_zero hPm hPpr,
        multK_mul_eq hd₁.ne_zero hd₂.ne_zero hPm hPpr]
    refine (pow_dvd_iff_multK_le hPm hPpr hT_mon.ne_zero _).mpr ?_
    rw [hmult_T]; omega
  calc G.natDegree ≤ (d₁ * d₂ * G₀).natDegree := Polynomial.natDegree_le_of_dvd hG_dvd hT_mon.ne_zero
    _ = d₁.natDegree + d₂.natDegree + G₀.natDegree := by
        rw [Polynomial.natDegree_mul (mul_ne_zero hd₁.ne_zero hd₂.ne_zero) hG0m.ne_zero,
          Polynomial.natDegree_mul hd₁.ne_zero hd₂.ne_zero]

omit [Fintype K] [CharP K 2] in
/-- General degree bound for `buildBadModK` allowing `Q₁.natDegree ≤ B_max` and `Q₂.natDegree ≤ B_max`. -/
theorem buildBadModK_natDegree_le_of_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M_cnt B_max j₀ hstar D₀ D_gcd : ℕ} (hcard : Fintype.card ι = M_cnt)
    {Q₁ Q₂ : K[X]} (hQ1m : Q₁.Monic) (hQ2m : Q₂.Monic) (hQ1B : Q₁.natDegree ≤ B_max) (hQ2B : Q₂.natDegree ≤ B_max)
    (Mof : ι → K[X])
    (hgcd : ∀ i j, i ≠ j → (monicGcdK (Mof i) (Mof j)).natDegree ≤ D_gcd)
    (hsqf : ∀ i, (sqfullPartK (Mof i)).natDegree ≤ hstar)
    (hsm : ∀ i, (j0SmoothSqfK j₀ (Mof i)).natDegree ≤ D₀) :
    (buildBadModK Q₁ Q₂ j₀ Mof).natDegree ≤ 1 + 2 * B_max + M_cnt ^ 2 * D_gcd + M_cnt * hstar + M_cnt * D₀ := by
  unfold buildBadModK
  have h1 : (Polynomial.X * Q₁ * Q₂).natDegree ≤ 1 + 2 * B_max := by
    rw [Polynomial.natDegree_mul (Polynomial.monic_X.mul hQ1m).ne_zero hQ2m.ne_zero,
      Polynomial.natDegree_mul Polynomial.X_ne_zero hQ1m.ne_zero, Polynomial.natDegree_X]; omega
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
/-- Exact coprime quotient splitting by `g = monicGcdK a b` for monic `a`. -/
theorem coprime_quotient_by_monicGcdK {a b : K[X]} (ha : a.Monic) :
    let g := monicGcdK a b
    let a' := a /ₘ g
    let b' := b /ₘ g
    g.Monic ∧ a'.Monic ∧ a = g * a' ∧ b = g * b' ∧ IsCoprime a' b' := by
  intro g a' b'
  have hgm : g.Monic := monicGcdK_monic a b
  have hga : g ∣ a := monicGcdK_dvd_left (Or.inl ha.ne_zero)
  have hgb : g ∣ b := monicGcdK_dvd_right (Or.inl ha.ne_zero)
  have ha_eq : a = g * a' := by
    have h := Polynomial.modByMonic_add_div a g
    rw [(Polynomial.modByMonic_eq_zero_iff_dvd hgm).mpr hga, zero_add] at h
    exact h.symm
  have hb_eq : b = g * b' := by
    have h := Polynomial.modByMonic_add_div b g
    rw [(Polynomial.modByMonic_eq_zero_iff_dvd hgm).mpr hgb, zero_add] at h
    exact h.symm
  have ha'm : a'.Monic := by
    have hlc : a.leadingCoeff = g.leadingCoeff * a'.leadingCoeff := by
      conv_lhs => rw [ha_eq]
      exact Polynomial.leadingCoeff_mul g a'
    rw [ha.leadingCoeff, hgm.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hcop : IsCoprime a' b' := by
    by_contra hnc
    have hgcd_nu : ¬ IsUnit (EuclideanDomain.gcd a' b') := fun hu => by
      obtain ⟨u, hu_eq⟩ := hu
      have hgab := EuclideanDomain.gcd_eq_gcd_ab a' b'
      rw [← hu_eq] at hgab
      exact hnc ⟨↑u⁻¹ * EuclideanDomain.gcdA a' b', ↑u⁻¹ * EuclideanDomain.gcdB a' b', by
        have h1 : (↑u⁻¹ : K[X]) * ↑u = 1 := Units.inv_mul u
        calc (↑u⁻¹ * EuclideanDomain.gcdA a' b') * a' + (↑u⁻¹ * EuclideanDomain.gcdB a' b') * b'
            = ↑u⁻¹ * (a' * EuclideanDomain.gcdA a' b' + b' * EuclideanDomain.gcdB a' b') := by ring
          _ = ↑u⁻¹ * ↑u := by rw [← hgab]
          _ = 1 := h1⟩
    have hgcd0 : EuclideanDomain.gcd a' b' ≠ 0 := fun h0 =>
      ha'm.ne_zero ((EuclideanDomain.gcd_eq_zero_iff.mp h0).1)
    obtain ⟨P, hPirr, hPgcd⟩ := WfDvdMonoid.exists_irreducible_factor hgcd_nu hgcd0
    have hPa' : P ∣ a' := dvd_trans hPgcd (EuclideanDomain.gcd_dvd_left _ _)
    have hPb' : P ∣ b' := dvd_trans hPgcd (EuclideanDomain.gcd_dvd_right _ _)
    have hgP_a : g * P ∣ a := by rw [ha_eq]; exact mul_dvd_mul_left g hPa'
    have hgP_b : g * P ∣ b := by rw [hb_eq]; exact mul_dvd_mul_left g hPb'
    have hgP_g : g * P ∣ g := dvd_monicGcdK (Or.inl ha.ne_zero) hgP_a hgP_b
    have hP_1 : P ∣ 1 := (mul_dvd_mul_iff_left hgm.ne_zero).mp (by simpa using hgP_g)
    exact hPirr.not_isUnit (isUnit_of_dvd_one hP_1)
  exact ⟨hgm, ha'm, ha_eq, hb_eq, hcop⟩

/-- Exact cross-determinant identity connecting `(G_E, G_D)` to `b₁ * b₂ * (b₁ * h₂ + b₂ * h₁)`. -/
theorem cross_det_frob_identity_Fq {b₁ b₂ h₁ h₂ g₁ g₂ S₁ S₂ R₁ R₂ h₁' h₂' : K[X]}
    (hb₁ : b₁ = g₁ * (S₁ * R₁ ^ 2)) (hb₂ : b₂ = g₂ * (S₂ * R₂ ^ 2))
    (hh₁ : h₁ = g₁ * h₁') (hh₂ : h₂ = g₂ * h₂') :
    let c₁ := S₁ * R₁
    let c₂ := S₂ * R₂
    let E₁ := split0K (S₁ * h₁')
    let D₁ := split1K (S₁ * h₁')
    let E₂ := split0K (S₂ * h₂')
    let D₂ := split1K (S₂ * h₂')
    (g₁ * g₂ * R₁ * R₂ * (c₂ * E₁ + c₁ * E₂)) ^ 2 +
      Polynomial.X * (g₁ * g₂ * R₁ * R₂ * (c₂ * D₁ + c₁ * D₂)) ^ 2 =
      b₁ * b₂ * (b₁ * h₂ + b₂ * h₁) := by
  intro c₁ c₂ E₁ D₁ E₂ D₂
  have hsp1 : E₁ ^ 2 + Polynomial.X * D₁ ^ 2 = S₁ * h₁' := (frobenius_split_exists_K (S₁ * h₁')).symm
  have hsp2 : E₂ ^ 2 + Polynomial.X * D₂ ^ 2 = S₂ * h₂' := (frobenius_split_exists_K (S₂ * h₂')).symm
  have hinner : (c₂ * E₁ + c₁ * E₂) ^ 2 + Polynomial.X * (c₂ * D₁ + c₁ * D₂) ^ 2 =
      c₂ ^ 2 * (S₁ * h₁') + c₁ ^ 2 * (S₂ * h₂') := by
    rw [CharTwo.add_sq, CharTwo.add_sq]
    calc (c₂ * E₁) ^ 2 + (c₁ * E₂) ^ 2 + Polynomial.X * ((c₂ * D₁) ^ 2 + (c₁ * D₂) ^ 2)
        = c₂ ^ 2 * (E₁ ^ 2 + Polynomial.X * D₁ ^ 2) + c₁ ^ 2 * (E₂ ^ 2 + Polynomial.X * D₂ ^ 2) := by ring
      _ = _ := by rw [hsp1, hsp2]
  calc (g₁ * g₂ * R₁ * R₂ * (c₂ * E₁ + c₁ * E₂)) ^ 2 +
        Polynomial.X * (g₁ * g₂ * R₁ * R₂ * (c₂ * D₁ + c₁ * D₂)) ^ 2
      = (g₁ * g₂ * R₁ * R₂) ^ 2 * ((c₂ * E₁ + c₁ * E₂) ^ 2 + Polynomial.X * (c₂ * D₁ + c₁ * D₂) ^ 2) := by ring
    _ = (g₁ * g₂ * R₁ * R₂) ^ 2 * (c₂ ^ 2 * (S₁ * h₁') + c₁ ^ 2 * (S₂ * h₂')) := by rw [hinner]
    _ = b₁ * b₂ * (b₁ * h₂ + b₂ * h₁) := by rw [hb₁, hb₂, hh₁, hh₂]; dsimp only [c₁, c₂]; ring

/-! ## Section 2: Composite-Modulus Single-Conductor Bad-Set Density & `MonicDegK` Cross-GCD -/

set_option maxHeartbeats 1600000 in
/-- Composite-modulus single-conductor bad-set density bound on `degreeLT K m_d`,
scaling linearly with `fBadModK Q` (`IsCoprime Q C`, `Q.natDegree ≤ B_max`). -/
theorem density_isBadGeneralCondK_degLT_le {m B_max m_d d_max mBox_d : ℕ}
    (hm10k : 10000 ≤ m) (hB1 : 1 ≤ B_max) (hB_le_m : 500 * B_max ≤ m)
    (P : SemiprimeParamsK K 1 m)
    (hm_d : m_d = m ∨ m_d = m + 1)
    {Q C : K[X]} (hQm : Q.Monic) (hQB : Q.natDegree ≤ B_max) (hcop : IsCoprime Q C)
    (hd_max : d_max = m + Q.natDegree ∨ d_max = m + Q.natDegree + 1)
    (hmB : mBox_d = m - P.K_top ∨ mBox_d = m + 1 - P.K_top)
    (hdeg_le : ∀ t : Polynomial.degreeLT K m_d, Q * t.1 + C ≠ 0 → (Q * t.1 + C).natDegree ≤ d_max) :
    letI : Fintype (Polynomial.degreeLT K m_d) := fintypeDegreeLTK K m_d
    let Csqf : ℝ := (1 - (qK K : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2
    let B_log : ℝ := ((vdcExpThreshold 16 4 : ℝ) + 20) / Real.log (qK K : ℝ) +
      (16 * (3 * 16 + 2 + 1) + 20 : ℝ) + 2 * (5 / Real.log (qK K : ℝ) + 2) + 20
    (((Finset.univ : Finset (Polynomial.degreeLT K m_d)).filter
      (fun t => isBadSingleCondK (m + Q.natDegree - P.κ₀) d_max P.j₀ P.hstar P.D₀
        (mBox_d - P.j₀) d_max ((mBox_d - P.j₀) / 2) ((mBox_d + 1) / 2) (Q * t.1 + C))).card : ℝ) /
      (qK K : ℝ) ^ m_d ≤
      fBadModK (K := K) Q * (4 + 2 * Csqf + 6 * B_log + 32) * ((B_max : ℝ) + Real.log (m : ℝ)) / (m : ℝ) := by
  let _ : Fintype (Polynomial.degreeLT K m_d) := fintypeDegreeLTK K m_d
  intro Csqf B_log
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqge2 : (2 : ℝ) ≤ (qK K : ℝ) := qK_cast_ge_two (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by linarith
  have hlogq : 0 < Real.log (qK K : ℝ) := Real.log_pos (by linarith)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hFge1 : (1 : ℝ) ≤ fBadModK (K := K) Q := fBadModK_ge_one Q
  have hlogm1 : (1 : ℝ) ≤ Real.log (m : ℝ) := by
    have h3 : Real.exp 1 ≤ (m : ℝ) := by
      have := Real.exp_one_lt_d9; have : (10000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm10k
      linarith
    have := Real.log_le_log (Real.exp_pos 1) h3; rwa [Real.log_exp] at this
  set Bq := Q.natDegree
  set F0 := (Finset.univ : Finset (Polynomial.degreeLT K m_d)).filter
    (fun t => Q * t.1 + C = 0 ∨ (Q * t.1 + C).natDegree < m_d + Bq - P.κ₀)
  set F1 := (Finset.univ : Finset (Polynomial.degreeLT K m_d)).filter
    (fun t => Q * t.1 + C ≠ 0 ∧ (Q * t.1 + C).natDegree ≤ d_max ∧ P.hstar < (sqfullPartK (Q * t.1 + C)).natDegree)
  set F2 := (Finset.univ : Finset (Polynomial.degreeLT K m_d)).filter
    (fun t => Q * t.1 + C ≠ 0 ∧ P.D₀ < (j0SmoothSqfK P.j₀ (Q * t.1 + C)).natDegree)
  set F3 := (Finset.univ : Finset (Polynomial.degreeLT K m_d)).filter
    (fun t => Q * t.1 + C ≠ 0 ∧ (Q * t.1 + C).natDegree ≤ d_max ∧
      ∃ p ∈ irredSuppK (Q * t.1 + C), mBox_d - P.j₀ ≤ p.natDegree ∧ p.natDegree ≤ d_max)
  set F4 := (Finset.univ : Finset (Polynomial.degreeLT K m_d)).filter
    (fun t => ∃ p ∈ irredSuppK (Q * t.1 + C), (mBox_d - P.j₀) / 2 ≤ p.natDegree ∧ p.natDegree ≤ (mBox_d + 1) / 2)
  set Fbad := (Finset.univ : Finset (Polynomial.degreeLT K m_d)).filter
    (fun t => isBadSingleCondK (m + Bq - P.κ₀) d_max P.j₀ P.hstar P.D₀
      (mBox_d - P.j₀) d_max ((mBox_d - P.j₀) / 2) ((mBox_d + 1) / 2) (Q * t.1 + C))
  have hcov : Fbad ⊆ F0 ∪ F1 ∪ F2 ∪ F3 ∪ F4 := by
    intro t ht; have hb := (Finset.mem_filter.mp ht).2; unfold isBadSingleCondK at hb
    by_cases h0 : Q * t.1 + C = 0
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h0⟩))))
    · rcases hb with h0' | hlt | hsq | hsm | htop | hmid
      · exact absurd h0' h0
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (by omega)⟩))))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, hdeg_le t h0, hsq⟩))))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, hsm⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, hdeg_le t h0, htop⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmid⟩)
  have hcard_u : (Fbad.card : ℝ) ≤
      (F0.card : ℝ) + (F1.card : ℝ) + (F2.card : ℝ) + (F3.card : ℝ) + (F4.card : ℝ) := by
    have hnat : Fbad.card ≤ F0.card + F1.card + F2.card + F3.card + F4.card :=
      (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)) _))
    exact_mod_cast hnat
  have hfit := P.hfit; have hKt := P.hK_top; have hD0d := P.hD0_def
  have hfit_lin : 200 * (P.j₀ + P.κ₀ + P.hstar + P.j₁ + 10) ≤ m := by nlinarith
  have hu_nn : (0 : ℝ) ≤ ((B_max : ℝ) + Real.log (m : ℝ)) / (m : ℝ) := by positivity
  have hd0 : (F0.card : ℝ) / (qK K : ℝ) ^ m_d ≤ ((B_max : ℝ) + Real.log (m : ℝ)) / (m : ℝ) := by
    refine (density_degDrop_apModQ_le (m := m_d) (B := Bq) (ρ := P.κ₀) (by omega) hQm rfl (C := C)).trans (P.hqκ0.trans ?_)
    rw [div_le_div_iff₀ (by positivity) hm_pos]
    have : (1 : ℝ) ≤ (B_max : ℝ) + Real.log (m : ℝ) := by linarith [show (0 : ℝ) ≤ (B_max : ℝ) by positivity]
    nlinarith [pow_le_pow_right₀ hm1R (by decide : 1 ≤ 5)]
  have hd1 : (F1.card : ℝ) / (qK K : ℝ) ^ m_d ≤ (2 * Csqf) * ((B_max : ℝ) + Real.log (m : ℝ)) / (m : ℝ) := by
    have h1 := density_apModQ_sqfull_tail_le_coprime (m := m_d) (d_max := d_max) (hstar := P.hstar) hcop
    have h2 : (qK K : ℝ) ^ ((d_max : ℝ) / 2 - (m_d : ℝ)) ≤ 1 / (m : ℝ) ^ 2 := by
      refine (Real.rpow_le_rpow_of_exponent_le hqge1 ?_).trans P.hsqf_hi
      have hBdiv : B_max ≤ m / (50 * 1 ^ 2) := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
      have hle_R : (d_max : ℝ) ≤ ((m + m / (50 * 1 ^ 2) + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : d_max ≤ m + m / (50 * 1 ^ 2) + 1)
      have hm_R : (m : ℝ) ≤ (m_d : ℝ) := by exact_mod_cast (by omega : m ≤ m_d)
      linarith
    have h1m : 1 / (m : ℝ) ^ 2 ≤ ((B_max : ℝ) + Real.log (m : ℝ)) / (m : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hm_pos]; nlinarith [show (0 : ℝ) ≤ (B_max : ℝ) by positivity]
    have hCnn : 0 ≤ Csqf := by dsimp only [Csqf]; positivity
    refine h1.trans ?_
    calc Csqf * ((qK K : ℝ) ^ (-(P.hstar : ℝ) / 2) + (qK K : ℝ) ^ ((d_max : ℝ) / 2 - (m_d : ℝ)))
        ≤ Csqf * (1 / (m : ℝ) ^ 2 + 1 / (m : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (add_le_add P.hqhst h2) hCnn
      _ = 2 * Csqf * (1 / (m : ℝ) ^ 2) := by ring
      _ ≤ 2 * Csqf * (((B_max : ℝ) + Real.log (m : ℝ)) / (m : ℝ)) := mul_le_mul_of_nonneg_left h1m (by positivity)
      _ = _ := by ring
  have hd2 : (F2.card : ℝ) / (qK K : ℝ) ^ m_d ≤ ((B_max : ℝ) + Real.log (m : ℝ)) / (m : ℝ) := by
    have hD0_le : P.D₀ ≤ m / 100 := by simp [hD0d]
    have h1 := density_apModQ_j0_smooth_tail_le_coprime (m := m_d) (j₀ := P.j₀) (D₀ := P.D₀)
      (by omega) (by have := P.hj0_1; positivity : (0 : ℝ) < 1 / (2 * (P.j₀ : ℝ))) hcop
    refine h1.trans (P.hrk_sm.trans ?_)
    rw [div_le_div_iff₀ (by positivity) hm_pos]; nlinarith [show (0 : ℝ) ≤ (B_max : ℝ) by positivity]
  have hnum_le : ((P.K_top + P.j₀ + 4 : ℕ) : ℝ) ≤ B_log * Real.log (m : ℝ) := by
    rw [hKt]; push_cast; have := P.hj0_log; have := P.hκ0_log; dsimp only [B_log]; nlinarith
  have hd3 : (F3.card : ℝ) / (qK K : ℝ) ^ m_d ≤
      fBadModK (K := K) Q * (3 * B_log + 32) * ((B_max : ℝ) + Real.log (m : ℝ)) / (m : ℝ) := by
    refine (density_apModQ_topBand_le_coprime (m := m_d) (aTop := mBox_d - P.j₀) (d_max := d_max)
      (by omega) (by omega) (by omega) (by omega) hQm hcop).trans ?_
    have ha1 : ((m_d + 1 - (mBox_d - P.j₀) : ℕ) : ℝ) / ((mBox_d - P.j₀ : ℕ) : ℝ) ≤ 3 * B_log * Real.log (m : ℝ) / (m : ℝ) := by
      have hden_pos : (0 : ℝ) < ((mBox_d - P.j₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < mBox_d - P.j₀)
      have hden_ge : (m : ℝ) ≤ 3 * ((mBox_d - P.j₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ 3 * (mBox_d - P.j₀))
      have hnum : ((m_d + 1 - (mBox_d - P.j₀) : ℕ) : ℝ) ≤ B_log * Real.log (m : ℝ) := by
        refine le_trans ?_ hnum_le; exact_mod_cast (by omega : m_d + 1 - (mBox_d - P.j₀) ≤ P.K_top + P.j₀ + 4)
      rw [div_le_div_iff₀ hden_pos hm_pos]
      nlinarith [mul_le_mul hnum hden_ge hm_pos.le (by dsimp only [B_log]; positivity)]
    have ha2 : 8 * fBadModK (K := K) Q * ((d_max - m_d : ℕ) : ℝ) / (m_d : ℝ) ≤
        fBadModK (K := K) Q * 32 * (B_max : ℝ) / (m : ℝ) := by
      have hmd_pos : (0 : ℝ) < (m_d : ℝ) := by exact_mod_cast (by omega : 0 < m_d)
      have hnum : ((d_max - m_d : ℕ) : ℝ) ≤ 2 * (B_max : ℝ) := by exact_mod_cast (by omega : d_max - m_d ≤ 2 * B_max)
      have hmle : (m : ℝ) ≤ (m_d : ℝ) := by exact_mod_cast (by omega : m ≤ m_d)
      rw [div_le_div_iff₀ hmd_pos hm_pos]
      have hF0 : 0 ≤ fBadModK (K := K) Q := by linarith
      calc 8 * fBadModK (K := K) Q * ((d_max - m_d : ℕ) : ℝ) * (m : ℝ)
          ≤ 8 * fBadModK (K := K) Q * (2 * (B_max : ℝ)) * (m_d : ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hnum (by positivity)) hmle hm_pos.le (by positivity)
        _ = fBadModK (K := K) Q * 16 * (B_max : ℝ) * (m_d : ℝ) := by ring
        _ ≤ fBadModK (K := K) Q * 32 * (B_max : ℝ) * (m_d : ℝ) := by
            have hnn : 0 ≤ fBadModK (K := K) Q * (B_max : ℝ) * (m_d : ℝ) := by positivity
            linarith
    have hBnn : (0 : ℝ) ≤ B_log := by dsimp only [B_log]; positivity
    have ha1' : 3 * B_log * Real.log (m : ℝ) / (m : ℝ) ≤
        fBadModK (K := K) Q * (3 * B_log) * Real.log (m : ℝ) / (m : ℝ) := by
      have hnn : 0 ≤ 3 * B_log * Real.log (m : ℝ) / (m : ℝ) := by positivity
      calc 3 * B_log * Real.log (m : ℝ) / (m : ℝ) = 1 * (3 * B_log * Real.log (m : ℝ) / (m : ℝ)) := (one_mul _).symm
        _ ≤ fBadModK (K := K) Q * (3 * B_log * Real.log (m : ℝ) / (m : ℝ)) := mul_le_mul_of_nonneg_right hFge1 hnn
        _ = _ := by ring
    have h1' : fBadModK (K := K) Q * (3 * B_log) * Real.log (m : ℝ) / (m : ℝ) +
        fBadModK (K := K) Q * 32 * (B_max : ℝ) / (m : ℝ) ≤
        fBadModK (K := K) Q * (3 * B_log + 32) * ((B_max : ℝ) + Real.log (m : ℝ)) / (m : ℝ) := by
      rw [← add_div]; refine div_le_div_of_nonneg_right ?_ hm_pos.le
      have hF0 : 0 ≤ fBadModK (K := K) Q := by linarith
      nlinarith [show (0 : ℝ) ≤ (B_max : ℝ) by positivity, mul_nonneg hF0 hBnn]
    linarith
  have hd4 : (F4.card : ℝ) / (qK K : ℝ) ^ m_d ≤ (3 * B_log) * ((B_max : ℝ) + Real.log (m : ℝ)) / (m : ℝ) := by
    refine (density_apModQ_prime_band_le_coprime (m := m_d) (aBand := (mBox_d - P.j₀) / 2)
      (bBand := (mBox_d + 1) / 2) (by omega) (by omega) hcop).trans ?_
    have hden_pos : (0 : ℝ) < (((mBox_d - P.j₀) / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < (mBox_d - P.j₀) / 2)
    have hden_ge : (m : ℝ) ≤ 3 * (((mBox_d - P.j₀) / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ 3 * ((mBox_d - P.j₀) / 2))
    have hnum : (((mBox_d + 1) / 2 + 1 - (mBox_d - P.j₀) / 2 : ℕ) : ℝ) ≤ B_log * Real.log (m : ℝ) := by
      refine le_trans ?_ hnum_le
      exact_mod_cast (by omega : (mBox_d + 1) / 2 + 1 - (mBox_d - P.j₀) / 2 ≤ P.K_top + P.j₀ + 4)
    have hBnn : (0 : ℝ) ≤ B_log := by dsimp only [B_log]; positivity
    rw [div_le_div_iff₀ hden_pos hm_pos]
    have h2 : (((mBox_d + 1) / 2 + 1 - (mBox_d - P.j₀) / 2 : ℕ) : ℝ) * (m : ℝ) ≤
        3 * B_log * Real.log (m : ℝ) * (((mBox_d - P.j₀) / 2 : ℕ) : ℝ) := by
      nlinarith [mul_le_mul hnum hden_ge hm_pos.le (by positivity)]
    have h3 : 3 * B_log * Real.log (m : ℝ) * (((mBox_d - P.j₀) / 2 : ℕ) : ℝ) ≤
        3 * B_log * ((B_max : ℝ) + Real.log (m : ℝ)) * (((mBox_d - P.j₀) / 2 : ℕ) : ℝ) := by
      have hB0 : (0 : ℝ) ≤ (B_max : ℝ) := by positivity
      have hBd : 0 ≤ 3 * B_log * (((mBox_d - P.j₀) / 2 : ℕ) : ℝ) := by positivity
      nlinarith
    linarith
  have hBnn : (0 : ℝ) ≤ B_log := by dsimp only [B_log]; positivity
  have hCnn : (0 : ℝ) ≤ Csqf := by dsimp only [Csqf]; positivity
  calc (Fbad.card : ℝ) / (qK K : ℝ) ^ m_d
      ≤ ((F0.card : ℝ) + (F1.card : ℝ) + (F2.card : ℝ) + (F3.card : ℝ) + (F4.card : ℝ)) / (qK K : ℝ) ^ m_d :=
        div_le_div_of_nonneg_right hcard_u (by positivity)
    _ = (F0.card : ℝ) / (qK K : ℝ) ^ m_d + (F1.card : ℝ) / (qK K : ℝ) ^ m_d + (F2.card : ℝ) / (qK K : ℝ) ^ m_d +
        (F3.card : ℝ) / (qK K : ℝ) ^ m_d + (F4.card : ℝ) / (qK K : ℝ) ^ m_d := by ring
    _ ≤ ((2 + 2 * Csqf + 3 * B_log) + fBadModK (K := K) Q * (3 * B_log + 32)) *
          (((B_max : ℝ) + Real.log (m : ℝ)) / (m : ℝ)) := by
        have hsum := add_le_add (add_le_add (add_le_add (add_le_add hd0 hd1) hd2) hd3) hd4
        refine hsum.trans (le_of_eq (by ring))
    _ ≤ (fBadModK (K := K) Q * (4 + 2 * Csqf + 6 * B_log + 32)) *
          (((B_max : ℝ) + Real.log (m : ℝ)) / (m : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ hu_nn
        have hnon : 0 ≤ 2 + 2 * Csqf + 3 * B_log := by linarith
        nlinarith
    _ = _ := by ring

/-- Composite-modulus cross-gcd bound on `MonicDegK K m` (`IsCoprime Q₁ D₁`). -/
theorem density_monicDegK_apModQ_cross_gcd_le_coprime {m j₁ D_gcd : ℕ} (hj1 : 1 ≤ j₁) (hDm : D_gcd + j₁ ≤ m)
    {α : ℝ} (hα0 : 0 < α) (hαhalf : α ≤ 1 / 2)
    {Q₁ Q₂ D₁ D₂ : K[X]} (hcop1 : IsCoprime Q₁ D₁) (hGD0 : Q₂ * D₁ + Q₁ * D₂ ≠ 0) :
    letI : Fintype (MonicDegK K m) := fintypeMonicDegK K m
    (((Finset.univ : Finset (MonicDegK K m)).filter
        (fun a => D_gcd < (monicGcdK (Q₁ * a.1 + D₁) (Q₂ * a.1 + D₂)).natDegree)).card : ℝ) /
      (qK K : ℝ) ^ m ≤
      ((Q₂ * D₁ + Q₁ * D₂).natDegree : ℝ) * (qK K : ℝ) ^ (-(j₁ : ℤ)) +
      (qK K : ℝ) ^ (-α * (D_gcd : ℝ)) * Real.exp (4 * (j₁ : ℝ) * (qK K : ℝ) ^ (α * (j₁ : ℝ))) := by
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  let _ : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  set D₁' := Q₁ * Polynomial.X ^ m + D₁
  set D₂' := Q₂ * Polynomial.X ^ m + D₂
  have hcop1' : IsCoprime Q₁ D₁' := by
    obtain ⟨u, v, huv⟩ := hcop1
    exact ⟨u - v * Polynomial.X ^ m, v, by dsimp only [D₁']; linear_combination huv⟩
  have hGD_eq : Q₂ * D₁' + Q₁ * D₂' = Q₂ * D₁ + Q₁ * D₂ := by
    dsimp only [D₁', D₂']
    have h2z : (2 : K[X]) = 0 := two_eq_zero_polyK
    linear_combination (Q₁ * Q₂ * Polynomial.X ^ m) * h2z
  have hsub_mem : ∀ a : MonicDegK K m, a.1 - Polynomial.X ^ m ∈ Polynomial.degreeLT K m := fun a => by
    rw [Polynomial.mem_degreeLT]
    by_cases h0 : a.1 - Polynomial.X ^ m = 0
    · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · rw [Polynomial.degree_eq_natDegree h0]
      have hlt : (a.1 - Polynomial.X ^ m).natDegree < m := by
        refine Nat.lt_of_le_of_ne ((Polynomial.natDegree_sub_le _ _).trans (max_le a.2.2.le (by rw [Polynomial.natDegree_X_pow]))) ?_
        intro heq
        have hlc := Polynomial.leadingCoeff_ne_zero.mpr h0
        have ha1 : a.1.coeff m = 1 := by rcases a with ⟨f, hfm, hfd⟩; dsimp only; rw [← hfd]; exact hfm.leadingCoeff
        have hx1 : (Polynomial.X ^ m : K[X]).coeff m = 1 := Polynomial.coeff_X_pow_self m
        rw [Polynomial.leadingCoeff, heq, Polynomial.coeff_sub, ha1, hx1, sub_self] at hlc
        exact hlc rfl
      exact_mod_cast hlt
  have hadd_mem : ∀ t : Polynomial.degreeLT K m, (Polynomial.X ^ m + t.1).Monic ∧ (Polynomial.X ^ m + t.1).natDegree = m := fun t => by
    have ht_lt : t.1.degree < (Polynomial.X ^ m : K[X]).degree := by
      rw [Polynomial.degree_X_pow]; exact Polynomial.mem_degreeLT.mp t.2
    refine ⟨?_, ?_⟩
    · rw [Polynomial.Monic, Polynomial.leadingCoeff_add_of_degree_lt' ht_lt, (Polynomial.monic_X_pow m).leadingCoeff]
    · rw [Polynomial.natDegree_add_eq_left_of_degree_lt ht_lt, Polynomial.natDegree_X_pow]
  have hcard_eq : ((Finset.univ : Finset (MonicDegK K m)).filter
        (fun a => D_gcd < (monicGcdK (Q₁ * a.1 + D₁) (Q₂ * a.1 + D₂)).natDegree)).card =
      ((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
        (fun t => D_gcd < (monicGcdK (Q₁ * t.1 + D₁') (Q₂ * t.1 + D₂')).natDegree)).card := by
    refine Finset.card_bij (fun a _ => (⟨a.1 - Polynomial.X ^ m, hsub_mem a⟩ : Polynomial.degreeLT K m))
      ?_ ?_ ?_
    · intro a ha
      have hgt := (Finset.mem_filter.mp ha).2
      have h1 : Q₁ * (a.1 - Polynomial.X ^ m) + D₁' = Q₁ * a.1 + D₁ := by dsimp only [D₁']; ring
      have h2 : Q₂ * (a.1 - Polynomial.X ^ m) + D₂' = Q₂ * a.1 + D₂ := by dsimp only [D₂']; ring
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [h1, h2]; exact hgt⟩
    · intro a₁ _ a₂ _ heq
      have hval : a₁.1 - Polynomial.X ^ m = a₂.1 - Polynomial.X ^ m := congrArg Subtype.val heq
      exact Subtype.ext (sub_left_inj.mp hval)
    · intro t ht
      have hgt := (Finset.mem_filter.mp ht).2
      refine ⟨⟨Polynomial.X ^ m + t.1, hadd_mem t⟩, ?_, ?_⟩
      · have h1 : Q₁ * (Polynomial.X ^ m + t.1) + D₁ = Q₁ * t.1 + D₁' := by dsimp only [D₁']; ring
        have h2 : Q₂ * (Polynomial.X ^ m + t.1) + D₂ = Q₂ * t.1 + D₂' := by dsimp only [D₂']; ring
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [h1, h2]; exact hgt⟩
      · exact Subtype.ext (add_sub_cancel_left _ _)
  rw [hcard_eq, ← hGD_eq]
  exact density_apModQ_cross_gcd_le_coprime hj1 hDm hα0 hαhalf hcop1' (hGD_eq.symm ▸ hGD0)

/-! ## Section 3: Step 1 & Step 2 General-Λ VdC Bounds with `g_r * c_r` Absorption & `d_r` Factors -/

/-- Numerical inputs used in the general single-row VdC estimate. The analytic
order and the cutoff exponent can be chosen independently of the two-axis parameters. -/
structure GeneralRowParams (K : Type*) [Fintype K] (m order E_A : ℕ) where
  j₀ : ℕ
  κ₀ : ℕ
  hstar : ℕ
  j₁ : ℕ
  D₀ : ℕ
  D_gcd : ℕ
  K_top : ℕ
  hK_top : K_top = 2*κ₀+8
  hj0_1 : 1 ≤ j₀
  hfit : 400*(j₀+κ₀+hstar+j₁+10) ≤ m
  hD0_def : D₀ = m/100
  hDgcd_def : D_gcd = m/100
  orderFit : vdcExpThreshold 8 order ≤ E_A
  hW16_1 : ((2:ℝ)^(3*(8*1)+2)*(1:ℝ))^16 ≤ (qK K:ℝ)^j₀
  hqj0 : (qK K:ℝ)^(-(j₀:ℤ)) ≤ (m:ℝ)^(-(E_A:ℤ))
  hqmb16 : (qK K:ℝ)^(-(((m-K_top)/16:ℕ):ℤ)) ≤ (m:ℝ)^(-(E_A:ℤ))

/-- Recover the original third-order row parameters. -/
def GeneralRowParams.ofSemiprime {m : ℕ} (P : SemiprimeParamsK K 1 m) :
    GeneralRowParams K m 3 (vdcExpThreshold 16 4) :=
  { j₀ := P.j₀, κ₀ := P.κ₀, hstar := P.hstar, j₁ := P.j₁
    D₀ := P.D₀, D_gcd := P.D_gcd, K_top := P.K_top, hK_top := P.hK_top
    hj0_1 := P.hj0_1, hfit := P.hfit, hD0_def := P.hD0_def, hDgcd_def := P.hDgcd_def
    hW16_1 := P.hW16_1, hqj0 := P.hqj0, hqmb16 := P.hqmb16
    orderFit := by
      unfold vdcExpThreshold
      have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by decide : 3 * 8 + 1 ≤ 3 * 16 + 1)
      omega }

set_option maxHeartbeats 1600000 in
/-- The row estimate at an arbitrary selected VdC order. -/
theorem good_row_step1_general_le_pow {m B_max m₀ order E_A : ℕ} (_hm10k : 10000 ≤ m)
    (_hB1 : 1 ≤ B_max) (hB_le_m : 500 * B_max ≤ m) (hm₀ : m₀ = m ∨ m₀ = m + 1)
    (P : GeneralRowParams K m order E_A)
    (gof cof bof' hof' Eof Dof dof cDof Dtilde : Bool → K[X])
    (hgm : ∀ r, (gof r).Monic) (hcm : ∀ r, (cof r).Monic)
    (hgc_deg : ∀ r, (gof r * cof r).natDegree ≤ B_max)
    (hdm : ∀ r, (dof r).Monic) (hcd_eq : ∀ r, cof r = dof r * cDof r)
    (hDd_eq : ∀ r, Dof r = dof r * Dtilde r)
    (hE_deg : ∀ r, (Eof r).natDegree ≤ m + (cof r).natDegree + 1)
    (hD_deg : ∀ r, (Dof r).natDegree ≤ m + (cof r).natDegree)
    {α₀ : Type*} [Fintype α₀] (val₀ : α₀ → K[X])
    (hpart₀ : ∀ f : K[X] → ℤ,
      letI : Fintype (Polynomial.degreeLT K P.K_top) := fintypeDegreeLTK K P.K_top
      (∑ a₀ : α₀, f (val₀ a₀)) =
        ∑ top : Polynomial.degreeLT K P.K_top,
          ∑ x ∈ subBoxK ((m₀ - P.K_top + 1) / 2) ((m₀ - P.K_top) / 2) 0,
            f ((if m₀ = m then Polynomial.X ^ m₀ else 0) + top.1 * Polynomial.X ^ (m₀ - P.K_top) + frobNormMapK x))
    (v₁ : K[X]) (hv₁_deg : v₁.natDegree ≤ m)
    (hgood_s : ∀ r : Bool, ¬ isBadSingleCondK (m + (cDof r).natDegree - P.κ₀) (m + (cDof r).natDegree)
      P.j₀ P.hstar P.D₀ (m₀ - P.K_top - P.j₀) (m + (cDof r).natDegree)
      ((m₀ - P.K_top - P.j₀) / 2) ((m₀ - P.K_top + 1) / 2) (cDof r * v₁ + Dtilde r))
    (hgood_g : (monicGcdK (cDof false * v₁ + Dtilde false) (cDof true * v₁ + Dtilde true)).natDegree ≤ P.D_gcd) :
    |∑ a₀ : α₀, (∏ r : Bool,
        ((if IsCoprime (gof r) (bof' r * ((val₀ a₀) ^ 2 + Polynomial.X * v₁ ^ 2) + hof' r) then (1 : ℤ) else 0) *
          muK ((cof r * val₀ a₀ + Eof r) ^ 2 + Polynomial.X * (cof r * v₁ + Dof r) ^ 2) : ℤ) : ℝ)| /
      (qK K : ℝ) ^ m₀ ≤
      vdcPowConst 8 1 4 / (m : ℝ) ^ order := by
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by linarith [qK_cast_ge_two (K := K)]
  have hfit_lin : 200 * (P.j₀ + P.κ₀ + P.hstar + P.j₁ + 10) ≤ m := by have := P.hfit; nlinarith
  have hc_deg : ∀ r, (cof r).natDegree ≤ B_max := fun r => by
    have h1 := hgc_deg r
    rw [Polynomial.natDegree_mul (hgm r).ne_zero (hcm r).ne_zero] at h1; omega
  have hd_dvd_c : ∀ r, dof r ∣ cof r := fun r => ⟨cDof r, hcd_eq r⟩
  have hd_deg : ∀ r, (dof r).natDegree ≤ B_max := fun r =>
    (Polynomial.natDegree_le_of_dvd (hd_dvd_c r) (hcm r).ne_zero).trans (hc_deg r)
  have hcD_m : ∀ r, (cDof r).Monic := fun r => by
    have hlc : (cof r).leadingCoeff = (dof r).leadingCoeff * (cDof r).leadingCoeff := by
      conv_lhs => rw [hcd_eq r]; exact Polynomial.leadingCoeff_mul _ _
    rw [(hcm r).leadingCoeff, (hdm r).leadingCoeff, one_mul] at hlc; exact hlc.symm
  have hcd_sum : ∀ r, (cof r).natDegree = (dof r).natDegree + (cDof r).natDegree := fun r => by
    conv_lhs => rw [hcd_eq r]
    exact Polynomial.natDegree_mul (hdm r).ne_zero (hcD_m r).ne_zero
  set mBox₀ := m₀ - P.K_top
  let f_row : K[X] → ℤ := fun z =>
    ∏ r : Bool, ((if IsCoprime (gof r) (bof' r * (z ^ 2 + Polynomial.X * v₁ ^ 2) + hof' r) then (1 : ℤ) else 0) *
      muK ((cof r * z + Eof r) ^ 2 + Polynomial.X * (cof r * v₁ + Dof r) ^ 2))
  have hsum_row : (∑ a₀ : α₀, (∏ r : Bool,
      ((if IsCoprime (gof r) (bof' r * ((val₀ a₀) ^ 2 + Polynomial.X * v₁ ^ 2) + hof' r) then (1 : ℤ) else 0) *
        muK ((cof r * val₀ a₀ + Eof r) ^ 2 + Polynomial.X * (cof r * v₁ + Dof r) ^ 2) : ℤ) : ℝ)) =
      ((∑ a₀ : α₀, f_row (val₀ a₀) : ℤ) : ℝ) := by
    rw [Int.cast_sum]; exact Finset.sum_congr rfl (fun _ _ => by dsimp only [f_row]; rw [Int.cast_prod])
  rw [hsum_row, hpart₀ f_row]
  let _ : Fintype (Polynomial.degreeLT K P.K_top) := fintypeDegreeLTK K P.K_top
  refine avg_top_subBox_le (m_d := m₀) (K_top := P.K_top) (by have := P.hK_top; omega) _ (fun top => ?_)
  set z_base : K[X] := (if m₀ = m then Polynomial.X ^ m₀ else 0) + top.1 * Polynomial.X ^ mBox₀
  have hzbase_deg : z_base.natDegree ≤ m₀ := by
    dsimp only [z_base]; refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · split_ifs
      · rw [Polynomial.natDegree_X_pow]
      · rw [Polynomial.natDegree_zero]; exact Nat.zero_le _
    · by_cases ht0 : top.1 = 0
      · rw [ht0, zero_mul, Polynomial.natDegree_zero]; exact Nat.zero_le _
      · have htlt := natDegree_lt_of_mem_degreeLTK top.2 ht0
        rw [Polynomial.natDegree_mul ht0 (pow_ne_zero mBox₀ Polynomial.X_ne_zero), Polynomial.natDegree_X_pow]
        have := P.hK_top; dsimp only [mBox₀]; omega
  let Wof : Bool → K[X] := fun r => cDof r * v₁ + Dtilde r
  let Vof : Bool → K[X] := fun r => cof r * v₁ + Dof r
  have hVW : ∀ r, Vof r = dof r * Wof r := fun r => by
    dsimp only [Vof, Wof]; rw [hcd_eq r, hDd_eq r]; ring
  have hW_ne : ∀ r, Wof r ≠ 0 := fun r h0 => hgood_s r (Or.inl h0)
  have hV_ne : ∀ r, Vof r ≠ 0 := fun r => by rw [hVW r]; exact mul_ne_zero (hdm r).ne_zero (hW_ne r)
  have hW_deg_lo : ∀ r, m + (cDof r).natDegree - P.κ₀ ≤ (Wof r).natDegree := fun r => by
    by_contra hlt; push Not at hlt; exact hgood_s r (Or.inr (Or.inl hlt))
  have hV_deg_lo : ∀ r, m + (cof r).natDegree - P.κ₀ ≤ (Vof r).natDegree := fun r => by
    rw [hVW r, Polynomial.natDegree_mul (hdm r).ne_zero (hW_ne r), hcd_sum r]
    have := hW_deg_lo r; omega
  have hV_deg_hi : ∀ r, (Vof r).natDegree ≤ m + (cof r).natDegree := fun r =>
    (Polynomial.natDegree_add_le _ _).trans (max_le
      (Polynomial.natDegree_mul_le.trans (by omega)) (hD_deg r))
  have hW_deg_hi : ∀ r, (Wof r).natDegree ≤ m + (cDof r).natDegree := fun r => by
    have h1 := hV_deg_hi r
    rw [hVW r, Polynomial.natDegree_mul (hdm r).ne_zero (hW_ne r), hcd_sum r] at h1; omega
  let Mof : Bool → K[X] := fun r => Polynomial.C (Vof r).leadingCoeff⁻¹ * Vof r
  let Λof : Bool → K[X] := fun r => Polynomial.C (Vof r).leadingCoeff⁻¹ * cof r
  let caffOf : Bool → K[X] × K[X] := fun r =>
    splitPairK (Polynomial.C (Vof r).leadingCoeff⁻¹ * (cof r * z_base + Eof r))
  let indOf : Bool → (K[X] × K[X]) → ℤ := fun r x =>
    if IsCoprime (gof r) (bof' r * ((z_base + frobNormMapK x) ^ 2 + Polynomial.X * v₁ ^ 2) + hof' r) then 1 else 0
  have hMm : ∀ r, (Mof r).Monic := fun r => by
    dsimp only [Mof]; rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr (hV_ne r))]
  have hMd : ∀ r, (Mof r).natDegree = (Vof r).natDegree := fun r =>
    Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (hV_ne r)))
  have hcrt_all : ∀ r : Bool, ∃ ε : ℤ, |ε| = 1 ∧
      ∀ x ∈ subBoxK ((mBox₀ + 1) / 2) (mBox₀ / 2) 0,
        muK ((cof r * (z_base + frobNormMapK x) + Eof r) ^ 2 + Polynomial.X * (Vof r) ^ 2) =
          ε * chiSingleHcanK (Mof r) 0 (genLamAffineK (Λof r) (caffOf r) x) *
            ∏ p ∈ irredSuppK (sqfreePartK (Mof r)), chiMultiPK_genLam (Λof r) (caffOf r) (Mof r) {0} p x := fun r => by
    have hQzE : (cof r * z_base + Eof r).natDegree ≤ m + (cof r).natDegree + 1 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le
        (Polynomial.natDegree_mul_le.trans (by omega)) (hE_deg r))
    have hVlo := hV_deg_lo r; have hKt := P.hK_top
    have hdeg_ok :
        ((cof r * z_base + Eof r).natDegree ≤ (Vof r).natDegree ∧ (cof r).natDegree + mBox₀ ≤ (Vof r).natDegree + 1) ∨
        ((Vof r).natDegree < (cof r * z_base + Eof r).natDegree ∧
          (cof r * z_base + Eof r).natDegree + (cof r).natDegree + mBox₀ ≤ 2 * (Vof r).natDegree + 1) := by
      by_cases hle : (cof r * z_base + Eof r).natDegree ≤ (Vof r).natDegree
      · left; exact ⟨hle, by dsimp only [mBox₀]; omega⟩
      · right; exact ⟨by omega, by dsimp only [mBox₀]; omega⟩
    exact genLam_single_crt_split_K (α := (mBox₀ + 1) / 2) (β := mBox₀ / 2) (B := (cof r).natDegree) (m' := mBox₀)
      (by omega) (by omega) (by dsimp only [mBox₀]; omega) (hcm r) rfl (hV_ne r) (by omega) hdeg_ok
  choose εof hε_abs hε_eq using hcrt_all
  set εtot : ℤ := ∏ r : Bool, εof r
  have hεtot : |εtot| = 1 := by dsimp only [εtot]; rw [Finset.abs_prod]; exact Finset.prod_eq_one (fun r _ => hε_abs r)
  have hsum_fac : ((∑ x ∈ subBoxK ((mBox₀ + 1) / 2) (mBox₀ / 2) 0, f_row (z_base + frobNormMapK x) : ℤ) : ℝ) =
      (εtot : ℝ) * ∑ x ∈ subBoxK ((mBox₀ + 1) / 2) (mBox₀ / 2) 0,
        (∏ r : Bool,
          (indOf r x * chiSingleHcanK (Mof r) 0 (genLamAffineK (Λof r) (caffOf r) x) *
            ∏ p ∈ irredSuppK (sqfreePartK (Mof r)), chiMultiPK_genLam (Λof r) (caffOf r) (Mof r) {0} p x) : ℝ) := by
    rw [Int.cast_sum, Finset.mul_sum]; refine Finset.sum_congr rfl (fun x hx => ?_)
    have hpt_z : f_row (z_base + frobNormMapK x) = εtot * ∏ r : Bool,
        (indOf r x * chiSingleHcanK (Mof r) 0 (genLamAffineK (Λof r) (caffOf r) x) *
          ∏ p ∈ irredSuppK (sqfreePartK (Mof r)), chiMultiPK_genLam (Λof r) (caffOf r) (Mof r) {0} p x) := by
      dsimp only [f_row, εtot, indOf]; rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun r _ => by rw [hε_eq r x hx]; ring)
    exact_mod_cast hpt_z
  rw [hsum_fac, abs_mul, show |(εtot : ℝ)| = 1 by exact_mod_cast hεtot, one_mul]
  set Q₁_bad := gof false * cof false
  set Q₂_bad := gof true * cof true
  have hQ1m : Q₁_bad.Monic := (hgm false).mul (hcm false)
  have hQ2m : Q₂_bad.Monic := (hgm true).mul (hcm true)
  set R₁ := buildBadModK Q₁_bad Q₂_bad P.j₀ Mof
  have hR1m : R₁.Monic := buildBadModK_monic hQ1m hQ2m P.j₀ Mof
  have hgc_dvd_R1 : ∀ r : Bool, gof r * cof r ∣ R₁ := fun r => by
    cases r
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right dvd_rfl _) _) _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right dvd_rfl _) _) _) _
  have hM_dvd_V : ∀ r, Mof r ∣ Vof r := fun r => ⟨Polynomial.C (Vof r).leadingCoeff, by
    dsimp only [Mof]; rw [mul_comm, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr (hV_ne r)), map_one, one_mul]⟩
  have hM_gcd_le : ∀ r₁ r₂ : Bool, r₁ ≠ r₂ → (monicGcdK (Mof r₁) (Mof r₂)).natDegree ≤ 2 * B_max + P.D_gcd := fun r₁ r₂ hne => by
    have hdg := dvd_monicGcdK (Or.inl (hV_ne r₁))
      (dvd_trans (monicGcdK_dvd_left (Or.inl (hMm r₁).ne_zero)) (hM_dvd_V r₁))
      (dvd_trans (monicGcdK_dvd_right (Or.inl (hMm r₁).ne_zero)) (hM_dvd_V r₂))
    have h1 := (Polynomial.natDegree_le_of_dvd hdg (monicGcdK_monic _ _).ne_zero)
    rw [hVW r₁, hVW r₂] at h1
    have h2 := h1.trans (natDegree_monicGcdK_mul_le (hdm r₁) (hdm r₂) (hW_ne r₁) (hW_ne r₂))
    have h3 : (monicGcdK (Wof r₁) (Wof r₂)).natDegree ≤ P.D_gcd := by
      cases r₁ <;> cases r₂
      · exact absurd rfl hne
      · exact hgood_g
      · have hsym := dvd_monicGcdK (Or.inl (hW_ne false))
          (monicGcdK_dvd_right (Or.inl (hW_ne true))) (monicGcdK_dvd_left (Or.inl (hW_ne true)))
        exact (Polynomial.natDegree_le_of_dvd hsym (monicGcdK_monic _ _).ne_zero).trans hgood_g
      · exact absurd rfl hne
    have := hd_deg r₁; have := hd_deg r₂; omega
  have hM_sqf_le : ∀ r, (sqfullPartK (Mof r)).natDegree ≤ 2 * B_max + P.hstar := fun r => by
    rw [sqfullPartK_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (hV_ne r))), hVW r]
    have h1 := natDegree_sqfullPartK_mul_le (hdm r) (hW_ne r)
    have h2 : (sqfullPartK (Wof r)).natDegree ≤ P.hstar := by
      by_contra hgt; push Not at hgt; exact hgood_s r (Or.inr (Or.inr (Or.inl hgt)))
    have := hd_deg r; omega
  have hM_sm_le : ∀ r, (j0SmoothSqfK P.j₀ (Mof r)).natDegree ≤ B_max + P.D₀ := fun r => by
    rw [j0SmoothSqfK_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (hV_ne r))), hVW r]
    have h1 := natDegree_j0SmoothSqfK_mul_le (j₀ := P.j₀) (hdm r) (hW_ne r)
    have h2 : (j0SmoothSqfK P.j₀ (Wof r)).natDegree ≤ P.D₀ := by
      by_contra hgt; push Not at hgt; exact hgood_s r (Or.inr (Or.inr (Or.inr (Or.inl hgt))))
    have := hd_deg r; omega
  have hR1_deg : R₁.natDegree ≤ 1 + 2 * B_max + 2 ^ 2 * (2 * B_max + P.D_gcd) +
      2 * (2 * B_max + P.hstar) + 2 * (B_max + P.D₀) :=
    buildBadModK_natDegree_le_of_le (M_cnt := 2) (by simp) hQ1m hQ2m (hgc_deg false) (hgc_deg true)
      Mof hM_gcd_le hM_sqf_le hM_sm_le
  have hR1_small : 4 * R₁.natDegree ≤ mBox₀ := by
    have h2 := P.hD0_def; have h3 := P.hDgcd_def; have h4 := P.hK_top
    have hd0 : P.D₀ ≤ m / 100 := by simp [h2]
    have hdg : P.D_gcd ≤ m / 100 := by simp [h3]
    dsimp only [mBox₀]; omega
  have hind_inv1 : ∀ r x t₁ t₂, indOf r (x.1 + R₁ * t₁, x.2 + R₁ * t₂) = indOf r x := fun r x t₁ t₂ => by
    dsimp only [indOf]
    have hgR : gof r ∣ R₁ := dvd_trans (dvd_mul_right (gof r) (cof r)) (hgc_dvd_R1 r)
    have hfn_diff : gof r ∣ frobNormMapK (x.1 + R₁ * t₁, x.2 + R₁ * t₂) - frobNormMapK x := by
      unfold frobNormMapK; dsimp only; rw [CharTwo.add_sq, CharTwo.add_sq, mul_pow, mul_pow]
      rw [show (x.1 ^ 2 + R₁ ^ 2 * t₁ ^ 2 + Polynomial.X * (x.2 ^ 2 + R₁ ^ 2 * t₂ ^ 2)) -
        (x.1 ^ 2 + Polynomial.X * x.2 ^ 2) = R₁ ^ 2 * (t₁ ^ 2 + Polynomial.X * t₂ ^ 2) by ring]
      exact dvd_mul_of_dvd_left (dvd_trans hgR ⟨R₁, sq R₁⟩) _
    set z1 := z_base + frobNormMapK x
    set z2 := z_base + frobNormMapK (x.1 + R₁ * t₁, x.2 + R₁ * t₂)
    have hdiff : gof r ∣ (bof' r * (z2 ^ 2 + Polynomial.X * v₁ ^ 2) + hof' r) -
        (bof' r * (z1 ^ 2 + Polynomial.X * v₁ ^ 2) + hof' r) := by
      have heq : (bof' r * (z2 ^ 2 + Polynomial.X * v₁ ^ 2) + hof' r) -
          (bof' r * (z1 ^ 2 + Polynomial.X * v₁ ^ 2) + hof' r) =
          bof' r * ((z2 - z1) * (z2 + z1)) := by ring
      rw [heq]
      have hz21 : z2 - z1 = frobNormMapK (x.1 + R₁ * t₁, x.2 + R₁ * t₂) - frobNormMapK x := by
        dsimp only [z1, z2]; ring
      rw [hz21]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hfn_diff _) _
    obtain ⟨q_d, hqd⟩ := hdiff
    have hiff : IsCoprime (gof r) (bof' r * (z2 ^ 2 + Polynomial.X * v₁ ^ 2) + hof' r) ↔
        IsCoprime (gof r) (bof' r * (z1 ^ 2 + Polynomial.X * v₁ ^ 2) + hof' r) := by
      constructor
      · rintro ⟨u, v, huv⟩
        exact ⟨u + v * q_d, v, by linear_combination huv - v * hqd⟩
      · rintro ⟨u, v, huv⟩
        exact ⟨u - v * q_d, v, by linear_combination huv + v * hqd⟩
    simp_rw [hiff]
  have hqmb16' : (qK K : ℝ) ^ (-((mBox₀ / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)) := by
    refine le_trans ?_ P.hqmb16
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (Nat.div_le_div_right (by dsimp only [mBox₀]; omega)))
  have hsum_ge : (mBox₀ + 1) / 2 ≤ ∑ p ∈ (Finset.univ : Finset Bool).biUnion
      (fun r => (irredSuppK (sqfreePartK (Mof r))).filter (fun p => ¬ (p ∣ R₁))), p.natDegree := by
    have h1 := large_primes_deg_ge_of_one hR1m Mof false (hMm false)
    have h2 := hMd false; have h3 := hV_deg_lo false
    have h4 := hM_sqf_le false; have h5 := P.hfit; have h6 := P.hK_top
    dsimp only [mBox₀] at hR1_small ⊢; omega
  have hpack1 : (4 * 2 + 1) * (m - mBox₀ + P.j₀) ≤ m := by
    have hK := P.hK_top; dsimp only [mBox₀]; omega
  have hvdc := subBox_genLam_prod_avg_le_pow (M_cnt := 2) (A := order)
    (E_A := E_A) (m := m) (mBox := mBox₀) (j₀ := P.j₀) (d_max := m + B_max)
    (by omega) (by simp) (by omega) (by have := P.hK_top; dsimp only [mBox₀]; omega)
    P.hj0_1 (by have := P.hK_top; dsimp only [mBox₀]; omega)
    (by omega) P.orderFit hpack1
    (by simpa using P.hW16_1)
    P.hqj0 hqmb16' hR1m (by omega) (by omega) Mof Λof caffOf indOf hMm
    (fun r => by rw [hMd r]; exact (hV_deg_hi r).trans (by have := hc_deg r; omega))
    (fun r x => by dsimp only [indOf]; split_ifs <;> norm_num) hind_inv1
    (fun r => dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ r)) _) _)
    (fun r₁ r₂ hne => dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (Finset.dvd_prod_of_mem (fun p : Bool × Bool => monicGcdK (Mof p.1) (Mof p.2))
        (a := (r₁, r₂)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)) _) _) _)
    (fun r p _ hpnr hplam => by
      have hu : IsUnit (Polynomial.C (Vof r).leadingCoeff⁻¹) :=
        Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (hV_ne r))))
      exact hpnr (dvd_trans ((hu.dvd_mul_left).mp hplam) (dvd_trans (dvd_mul_left (cof r) (gof r)) (hgc_dvd_R1 r))))
    (fun r p hp hple => dvd_mul_of_dvd_right
      (dvd_trans (Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr ⟨hp, hple⟩))
        (Finset.dvd_prod_of_mem (j0SmoothSqfK P.j₀ ∘ Mof) (Finset.mem_univ r))) _)
    hsum_ge
    (fun r p hp hpnr htop => by
      have hpV : p ∈ irredSuppK (Vof r) := by
        have := (mem_irredSuppK_sqfreePartK.mp hp).1
        rwa [irredSuppK_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (hV_ne r)))] at this
      have hPm := monic_of_mem_irredSuppK hpV; have hPpr := prime_of_mem_irredSuppK hpV
      have hp_dvd_V : p ∣ dof r * Wof r := hVW r ▸ ((mem_irredSuppK_iff (hV_ne r)).mp hpV).2.2
      have hpW : p ∈ irredSuppK (Wof r) := by
        rcases hPpr.dvd_or_dvd hp_dvd_V with hpd | hpW
        · exact absurd (dvd_trans hpd (dvd_trans (hd_dvd_c r) (dvd_trans (dvd_mul_left (cof r) (gof r)) (hgc_dvd_R1 r)))) hpnr
        · exact (mem_irredSuppK_iff (hW_ne r)).mpr ⟨hPm, hPpr.irreducible, hpW⟩
      have hp_deg_le : p.natDegree ≤ m + (cDof r).natDegree :=
        (Polynomial.natDegree_le_of_dvd ((mem_irredSuppK_iff (hW_ne r)).mp hpW).2.2 (hW_ne r)).trans (hW_deg_hi r)
      exact hgood_s r (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hpW, htop.1, hp_deg_le⟩))))))
    (fun r p hp hpnr hmid => by
      have hpV : p ∈ irredSuppK (Vof r) := by
        have := (mem_irredSuppK_sqfreePartK.mp hp).1
        rwa [irredSuppK_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (hV_ne r)))] at this
      have hPm := monic_of_mem_irredSuppK hpV; have hPpr := prime_of_mem_irredSuppK hpV
      have hp_dvd_V : p ∣ dof r * Wof r := hVW r ▸ ((mem_irredSuppK_iff (hV_ne r)).mp hpV).2.2
      have hpW : p ∈ irredSuppK (Wof r) := by
        rcases hPpr.dvd_or_dvd hp_dvd_V with hpd | hpW
        · exact absurd (dvd_trans hpd (dvd_trans (hd_dvd_c r) (dvd_trans (dvd_mul_left (cof r) (gof r)) (hgc_dvd_R1 r)))) hpnr
        · exact (mem_irredSuppK_iff (hW_ne r)).mpr ⟨hPm, hPpr.irreducible, hpW⟩
      exact hgood_s r (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨p, hpW, hmid⟩))))))
  simpa using hvdc

set_option maxHeartbeats 1600000 in
/-- **Step 1 Good-Row General-Λ VdC Bound** with `g_r * c_r` absorption and `d_r = gcd(c_r, D_r)` factors. -/
theorem good_row_step1_general_le {m B_max m₀ : ℕ} (_hm10k : 10000 ≤ m)
    (_hB1 : 1 ≤ B_max) (hB_le_m : 500 * B_max ≤ m) (hm₀ : m₀ = m ∨ m₀ = m + 1)
    (P : SemiprimeParamsK K 1 m)
    (gof cof bof' hof' Eof Dof dof cDof Dtilde : Bool → K[X])
    (hgm : ∀ r, (gof r).Monic) (hcm : ∀ r, (cof r).Monic)
    (hgc_deg : ∀ r, (gof r * cof r).natDegree ≤ B_max)
    (hdm : ∀ r, (dof r).Monic) (hcd_eq : ∀ r, cof r = dof r * cDof r)
    (hDd_eq : ∀ r, Dof r = dof r * Dtilde r)
    (hE_deg : ∀ r, (Eof r).natDegree ≤ m + (cof r).natDegree + 1)
    (hD_deg : ∀ r, (Dof r).natDegree ≤ m + (cof r).natDegree)
    {α₀ : Type*} [Fintype α₀] (val₀ : α₀ → K[X])
    (hpart₀ : ∀ f : K[X] → ℤ,
      letI : Fintype (Polynomial.degreeLT K P.K_top) := fintypeDegreeLTK K P.K_top
      (∑ a₀ : α₀, f (val₀ a₀)) =
        ∑ top : Polynomial.degreeLT K P.K_top,
          ∑ x ∈ subBoxK ((m₀ - P.K_top + 1) / 2) ((m₀ - P.K_top) / 2) 0,
            f ((if m₀ = m then Polynomial.X ^ m₀ else 0) + top.1 * Polynomial.X ^ (m₀ - P.K_top) + frobNormMapK x))
    (v₁ : K[X]) (hv₁_deg : v₁.natDegree ≤ m)
    (hgood_s : ∀ r : Bool, ¬ isBadSingleCondK (m + (cDof r).natDegree - P.κ₀) (m + (cDof r).natDegree)
      P.j₀ P.hstar P.D₀ (m₀ - P.K_top - P.j₀) (m + (cDof r).natDegree)
      ((m₀ - P.K_top - P.j₀) / 2) ((m₀ - P.K_top + 1) / 2) (cDof r * v₁ + Dtilde r))
    (hgood_g : (monicGcdK (cDof false * v₁ + Dtilde false) (cDof true * v₁ + Dtilde true)).natDegree ≤ P.D_gcd) :
    |∑ a₀ : α₀, (∏ r : Bool,
        ((if IsCoprime (gof r) (bof' r * ((val₀ a₀) ^ 2 + Polynomial.X * v₁ ^ 2) + hof' r) then (1 : ℤ) else 0) *
          muK ((cof r * val₀ a₀ + Eof r) ^ 2 + Polynomial.X * (cof r * v₁ + Dof r) ^ 2) : ℤ) : ℝ)| /
      (qK K : ℝ) ^ m₀ ≤
      vdcPowConst 8 1 4 / (m : ℝ) ^ 3 := by
  exact good_row_step1_general_le_pow _hm10k _hB1 hB_le_m hm₀ (GeneralRowParams.ofSemiprime P)
    gof cof bof' hof' Eof Dof dof cDof Dtilde hgm hcm hgc_deg hdm hcd_eq hDd_eq hE_deg hD_deg
    val₀ hpart₀ v₁ hv₁_deg hgood_s hgood_g

set_option maxHeartbeats 1600000 in
/-- **Step 2 `T`-Dual Cross-Good Column-Pair General-Λ VdC Bound** with `g_r * c_r` absorption & `e_r = gcd(c_r, E_r)` factors. -/
theorem good_col_step2_general_le {m B_max m₁ m₀ : ℕ} (hm10k : 10000 ≤ m)
    (_hB1 : 1 ≤ B_max) (hB_le_m : 500 * B_max ≤ m) (hm₁ : m₁ = m) (hm₀ : m₀ = m ∨ m₀ = m + 1)
    (P : SemiprimeParamsK K 1 m)
    (gof cof bof' hof' Eof Dof eof cEof Etilde : Bool → K[X])
    (hgm : ∀ r, (gof r).Monic) (hcm : ∀ r, (cof r).Monic)
    (hgc_deg : ∀ r, (gof r * cof r).natDegree ≤ B_max)
    (hem : ∀ r, (eof r).Monic) (hce_eq : ∀ r, cof r = eof r * cEof r)
    (hEe_eq : ∀ r, Eof r = eof r * Etilde r)
    (hE_deg : ∀ r, (Eof r).natDegree ≤ m + (cof r).natDegree + 1)
    (hD_deg : ∀ r, (Dof r).natDegree ≤ m + (cof r).natDegree)
    {α₁ : Type*} [Fintype α₁] (val₁ : α₁ → K[X])
    (hpart₁ : ∀ f : K[X] → ℤ,
      letI : Fintype (Polynomial.degreeLT K P.K_top) := fintypeDegreeLTK K P.K_top
      (∑ a₁ : α₁, f (val₁ a₁)) =
        ∑ top : Polynomial.degreeLT K P.K_top,
          ∑ x ∈ subBoxK ((m₁ - P.K_top + 1) / 2) ((m₁ - P.K_top) / 2) 0,
            f ((if m₀ = m then 0 else Polynomial.X ^ m₁) + top.1 * Polynomial.X ^ (m₁ - P.K_top) + frobNormMapK x))
    (v₀ v₀' : K[X]) (hv₀_deg : v₀.natDegree ≤ m₀) (hv₀'_deg : v₀'.natDegree ≤ m₀)
    (hg0 : ∀ r : Bool, ¬ isBadSingleCondK (m + (cEof r).natDegree - P.κ₀) (m + (cEof r).natDegree + 1)
      P.j₀ P.hstar P.D₀ (m₁ - P.K_top - P.j₀) (m + (cEof r).natDegree + 1)
      ((m₁ - P.K_top - P.j₀) / 2) ((m₁ - P.K_top + 1) / 2) (cEof r * v₀ + Etilde r))
    (hg0' : ∀ r : Bool, ¬ isBadSingleCondK (m + (cEof r).natDegree - P.κ₀) (m + (cEof r).natDegree + 1)
      P.j₀ P.hstar P.D₀ (m₁ - P.K_top - P.j₀) (m + (cEof r).natDegree + 1)
      ((m₁ - P.K_top - P.j₀) / 2) ((m₁ - P.K_top + 1) / 2) (cEof r * v₀' + Etilde r))
    (hgcd0 : (monicGcdK (cEof false * v₀ + Etilde false) (cEof true * v₀ + Etilde true)).natDegree ≤ P.D_gcd)
    (hgcd0' : (monicGcdK (cEof false * v₀' + Etilde false) (cEof true * v₀' + Etilde true)).natDegree ≤ P.D_gcd)
    (hgp : ∀ r₁ r₂ : Bool,
      (monicGcdK (cEof r₁ * v₀ + Etilde r₁) (cEof r₂ * v₀' + Etilde r₂)).natDegree ≤ P.D_gcd) :
    |∑ a₁ : α₁,
        ((∏ r : Bool,
          (if IsCoprime (gof r) (bof' r * (v₀ ^ 2 + Polynomial.X * (val₁ a₁) ^ 2) + hof' r) then (1 : ℤ) else 0) *
          muK ((cof r * v₀ + Eof r) ^ 2 + Polynomial.X * (cof r * val₁ a₁ + Dof r) ^ 2) : ℤ) : ℝ) *
        ((∏ r : Bool,
          (if IsCoprime (gof r) (bof' r * (v₀' ^ 2 + Polynomial.X * (val₁ a₁) ^ 2) + hof' r) then (1 : ℤ) else 0) *
          muK ((cof r * v₀' + Eof r) ^ 2 + Polynomial.X * (cof r * val₁ a₁ + Dof r) ^ 2) : ℤ) : ℝ)| /
      (qK K : ℝ) ^ m₁ ≤
      vdcPowConst 16 1 8 / (m : ℝ) ^ 4 := by
  have hfit_lin : 200 * (P.j₀ + P.κ₀ + P.hstar + P.j₁ + 10) ≤ m := by have := P.hfit; nlinarith
  have hc_deg : ∀ r, (cof r).natDegree ≤ B_max := fun r => by
    have h1 := hgc_deg r
    rw [Polynomial.natDegree_mul (hgm r).ne_zero (hcm r).ne_zero] at h1; omega
  have he_dvd_c : ∀ r, eof r ∣ cof r := fun r => ⟨cEof r, hce_eq r⟩
  have he_deg : ∀ r, (eof r).natDegree ≤ B_max := fun r =>
    (Polynomial.natDegree_le_of_dvd (he_dvd_c r) (hcm r).ne_zero).trans (hc_deg r)
  have hcE_m : ∀ r, (cEof r).Monic := fun r => by
    have hlc : (cof r).leadingCoeff = (eof r).leadingCoeff * (cEof r).leadingCoeff := by
      conv_lhs => rw [hce_eq r]; exact Polynomial.leadingCoeff_mul _ _
    rw [(hcm r).leadingCoeff, (hem r).leadingCoeff, one_mul] at hlc; exact hlc.symm
  have hce_sum : ∀ r, (cof r).natDegree = (eof r).natDegree + (cEof r).natDegree := fun r => by
    conv_lhs => rw [hce_eq r]
    exact Polynomial.natDegree_mul (hem r).ne_zero (hcE_m r).ne_zero
  set mBox₁ := m₁ - P.K_top
  let f_col : K[X] → ℤ := fun z =>
    ∏ sr : Bool × Bool,
      ((if IsCoprime (gof sr.2) (bof' sr.2 * ((if sr.1 then v₀' else v₀) ^ 2 + Polynomial.X * z ^ 2) + hof' sr.2) then (1 : ℤ) else 0) *
        muK ((cof sr.2 * (if sr.1 then v₀' else v₀) + Eof sr.2) ^ 2 + Polynomial.X * (cof sr.2 * z + Dof sr.2) ^ 2))
  have hsum_col : (∑ a₁ : α₁,
      ((∏ r : Bool,
        (if IsCoprime (gof r) (bof' r * (v₀ ^ 2 + Polynomial.X * (val₁ a₁) ^ 2) + hof' r) then (1 : ℤ) else 0) *
        muK ((cof r * v₀ + Eof r) ^ 2 + Polynomial.X * (cof r * val₁ a₁ + Dof r) ^ 2) : ℤ) : ℝ) *
      ((∏ r : Bool,
        (if IsCoprime (gof r) (bof' r * (v₀' ^ 2 + Polynomial.X * (val₁ a₁) ^ 2) + hof' r) then (1 : ℤ) else 0) *
        muK ((cof r * v₀' + Eof r) ^ 2 + Polynomial.X * (cof r * val₁ a₁ + Dof r) ^ 2) : ℤ) : ℝ)) =
      ((∑ a₁ : α₁, f_col (val₁ a₁) : ℤ) : ℝ) := by
    rw [Int.cast_sum]; refine Finset.sum_congr rfl (fun a₁ _ => ?_)
    have heq : (∏ r : Bool,
        (if IsCoprime (gof r) (bof' r * (v₀ ^ 2 + Polynomial.X * (val₁ a₁) ^ 2) + hof' r) then (1 : ℤ) else 0) *
        muK ((cof r * v₀ + Eof r) ^ 2 + Polynomial.X * (cof r * val₁ a₁ + Dof r) ^ 2)) *
        (∏ r : Bool,
        (if IsCoprime (gof r) (bof' r * (v₀' ^ 2 + Polynomial.X * (val₁ a₁) ^ 2) + hof' r) then (1 : ℤ) else 0) *
        muK ((cof r * v₀' + Eof r) ^ 2 + Polynomial.X * (cof r * val₁ a₁ + Dof r) ^ 2)) =
        f_col (val₁ a₁) := by
      simp only [f_col, Fintype.prod_prod_type, Fintype.prod_bool, ↓reduceIte, Bool.false_eq_true]; ring
    exact_mod_cast heq
  rw [hsum_col, hpart₁ f_col]
  let _ : Fintype (Polynomial.degreeLT K P.K_top) := fintypeDegreeLTK K P.K_top
  refine avg_top_subBox_le (m_d := m₁) (K_top := P.K_top) (by have := P.hK_top; omega) _ (fun top => ?_)
  set z_base : K[X] := (if m₀ = m then 0 else Polynomial.X ^ m₁) + top.1 * Polynomial.X ^ mBox₁
  have hzbase_deg : z_base.natDegree ≤ m₁ := by
    dsimp only [z_base]; refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · split_ifs
      · rw [Polynomial.natDegree_zero]; exact Nat.zero_le _
      · rw [Polynomial.natDegree_X_pow]
    · by_cases ht0 : top.1 = 0
      · rw [ht0, zero_mul, Polynomial.natDegree_zero]; exact Nat.zero_le _
      · have htlt := natDegree_lt_of_mem_degreeLTK top.2 ht0
        rw [Polynomial.natDegree_mul ht0 (pow_ne_zero mBox₁ Polynomial.X_ne_zero), Polynomial.natDegree_X_pow]
        have := P.hK_top; dsimp only [mBox₁]; omega
  let Wof : Bool × Bool → K[X] := fun sr => cEof sr.2 * (if sr.1 then v₀' else v₀) + Etilde sr.2
  let Uof : Bool × Bool → K[X] := fun sr => cof sr.2 * (if sr.1 then v₀' else v₀) + Eof sr.2
  have hUW : ∀ sr, Uof sr = eof sr.2 * Wof sr := fun sr => by
    dsimp only [Uof, Wof]; rw [hce_eq sr.2, hEe_eq sr.2]; ring
  have hW_good : ∀ sr, ¬ isBadSingleCondK (m + (cEof sr.2).natDegree - P.κ₀) (m + (cEof sr.2).natDegree + 1)
      P.j₀ P.hstar P.D₀ (mBox₁ - P.j₀) (m + (cEof sr.2).natDegree + 1)
      ((mBox₁ - P.j₀) / 2) ((mBox₁ + 1) / 2) (Wof sr) := fun sr => by
    rcases sr with ⟨s, r⟩; cases s
    · simpa [Wof, mBox₁] using hg0 r
    · simpa [Wof, mBox₁] using hg0' r
  have hW_ne : ∀ sr, Wof sr ≠ 0 := fun sr h0 => hW_good sr (Or.inl h0)
  have hU_ne : ∀ sr, Uof sr ≠ 0 := fun sr => by rw [hUW sr]; exact mul_ne_zero (hem sr.2).ne_zero (hW_ne sr)
  have hW_lo : ∀ sr, m + (cEof sr.2).natDegree - P.κ₀ ≤ (Wof sr).natDegree := fun sr => by
    by_contra hlt; push Not at hlt; exact hW_good sr (Or.inr (Or.inl hlt))
  have hU_lo : ∀ sr, m + (cof sr.2).natDegree - P.κ₀ ≤ (Uof sr).natDegree := fun sr => by
    rw [hUW sr, Polynomial.natDegree_mul (hem sr.2).ne_zero (hW_ne sr), hce_sum sr.2]
    have := hW_lo sr; omega
  have hU_hi : ∀ sr, (Uof sr).natDegree ≤ m + (cof sr.2).natDegree + 1 := fun sr =>
    (Polynomial.natDegree_add_le _ _).trans (max_le
      (Polynomial.natDegree_mul_le.trans (by
        rcases sr with ⟨s, r⟩; cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega))
      (hE_deg sr.2))
  have hW_hi : ∀ sr, (Wof sr).natDegree ≤ m + (cEof sr.2).natDegree + 1 := fun sr => by
    have h1 := hU_hi sr
    rw [hUW sr, Polynomial.natDegree_mul (hem sr.2).ne_zero (hW_ne sr), hce_sum sr.2] at h1; omega
  let Mof : Bool × Bool → K[X] := fun sr => tdualModK (Uof sr).leadingCoeff (Uof sr)
  let Λof : Bool × Bool → K[X] := fun sr =>
    if Polynomial.X ∣ Uof sr then Polynomial.C (Uof sr).leadingCoeff⁻¹ * cof sr.2
    else Polynomial.C (Uof sr).leadingCoeff⁻¹ * Polynomial.X * cof sr.2
  let caffOf : Bool × Bool → K[X] × K[X] := fun sr =>
    if Polynomial.X ∣ Uof sr then splitPairK (Polynomial.C (Uof sr).leadingCoeff⁻¹ * (cof sr.2 * z_base + Dof sr.2))
    else splitPairK (Polynomial.C (Uof sr).leadingCoeff⁻¹ * Polynomial.X * (cof sr.2 * z_base + Dof sr.2))
  let indOf : Bool × Bool → (K[X] × K[X]) → ℤ := fun sr x =>
    (if IsCoprime (gof sr.2) (bof' sr.2 * ((if sr.1 then v₀' else v₀) ^ 2 + Polynomial.X * (z_base + frobNormMapK x) ^ 2) + hof' sr.2) then (1 : ℤ) else 0) *
      (if Polynomial.X ∣ Uof sr ∧ Polynomial.X ∣ cof sr.2 * (z_base + frobNormMapK x) + Dof sr.2 then 0 else 1)
  have hMm : ∀ sr, (Mof sr).Monic := fun sr => tdualModK_monic (Polynomial.leadingCoeff_ne_zero.mpr (hU_ne sr)) rfl
  have hMd : ∀ sr, (Mof sr).natDegree = if Polynomial.X ∣ Uof sr then (Uof sr).natDegree - 1 else (Uof sr).natDegree :=
    fun sr => tdualModK_natDegree (Polynomial.leadingCoeff_ne_zero.mpr (hU_ne sr)) rfl
  have hcrt_all : ∀ sr : Bool × Bool, ∃ ε : ℤ, |ε| = 1 ∧
      ∀ x ∈ subBoxK ((mBox₁ + 1) / 2) (mBox₁ / 2) 0,
        muK ((Uof sr) ^ 2 + Polynomial.X * (cof sr.2 * (z_base + frobNormMapK x) + Dof sr.2) ^ 2) =
          ε * (if Polynomial.X ∣ Uof sr ∧ Polynomial.X ∣ cof sr.2 * (z_base + frobNormMapK x) + Dof sr.2 then (0 : ℤ) else 1) *
            chiSingleHcanK (Mof sr) 0 (genLamAffineK (Λof sr) (caffOf sr) x) *
            ∏ p ∈ irredSuppK (sqfreePartK (Mof sr)), chiMultiPK_genLam (Λof sr) (caffOf sr) (Mof sr) {0} p x := fun sr => by
    have hQzD : (cof sr.2 * z_base + Dof sr.2).natDegree ≤ m + (cof sr.2).natDegree :=
      (Polynomial.natDegree_add_le _ _).trans (max_le
        (Polynomial.natDegree_mul_le.trans (by omega)) (hD_deg sr.2))
    have hUlo := hU_lo sr; have hKt := P.hK_top
    have hdeg_ok :
        ((cof sr.2 * z_base + Dof sr.2).natDegree + 1 ≤ (Uof sr).natDegree - 1 ∧ (cof sr.2).natDegree + mBox₁ + 1 ≤ (Uof sr).natDegree) ∨
        ((Uof sr).natDegree < (cof sr.2 * z_base + Dof sr.2).natDegree + 1 ∧
          (cof sr.2 * z_base + Dof sr.2).natDegree + 1 + (cof sr.2).natDegree + mBox₁ + 1 ≤ 2 * ((Uof sr).natDegree - 1) + 1) ∨
        ((cof sr.2 * z_base + Dof sr.2).natDegree + 1 = (Uof sr).natDegree ∧
          (Uof sr).natDegree + (cof sr.2).natDegree + mBox₁ + 1 ≤ 2 * ((Uof sr).natDegree - 1) + 1) := by
      by_cases h1 : (cof sr.2 * z_base + Dof sr.2).natDegree + 1 ≤ (Uof sr).natDegree - 1
      · left; exact ⟨h1, by dsimp only [mBox₁]; omega⟩
      · by_cases h2 : (Uof sr).natDegree < (cof sr.2 * z_base + Dof sr.2).natDegree + 1
        · right; left; exact ⟨h2, by dsimp only [mBox₁]; omega⟩
        · right; right; exact ⟨by omega, by dsimp only [mBox₁]; omega⟩
    exact genLam_tdual_single_crt_split_K (α := (mBox₁ + 1) / 2) (β := mBox₁ / 2) (B := (cof sr.2).natDegree) (m' := mBox₁)
      (by omega) (by omega) (by dsimp only [mBox₁]; omega) (hcm sr.2) rfl (hU_ne sr) (by omega) hdeg_ok
  choose εof hε_abs hε_eq using hcrt_all
  set εtot : ℤ := ∏ sr : Bool × Bool, εof sr
  have hεtot : |εtot| = 1 := by dsimp only [εtot]; rw [Finset.abs_prod]; exact Finset.prod_eq_one (fun sr _ => hε_abs sr)
  have hsum_fac : ((∑ x ∈ subBoxK ((mBox₁ + 1) / 2) (mBox₁ / 2) 0, f_col (z_base + frobNormMapK x) : ℤ) : ℝ) =
      (εtot : ℝ) * ∑ x ∈ subBoxK ((mBox₁ + 1) / 2) (mBox₁ / 2) 0,
        (∏ sr : Bool × Bool,
          (indOf sr x * chiSingleHcanK (Mof sr) 0 (genLamAffineK (Λof sr) (caffOf sr) x) *
            ∏ p ∈ irredSuppK (sqfreePartK (Mof sr)), chiMultiPK_genLam (Λof sr) (caffOf sr) (Mof sr) {0} p x) : ℝ) := by
    rw [Int.cast_sum, Finset.mul_sum]; refine Finset.sum_congr rfl (fun x hx => ?_)
    have hpt_z : f_col (z_base + frobNormMapK x) = εtot * ∏ sr : Bool × Bool,
        (indOf sr x * chiSingleHcanK (Mof sr) 0 (genLamAffineK (Λof sr) (caffOf sr) x) *
          ∏ p ∈ irredSuppK (sqfreePartK (Mof sr)), chiMultiPK_genLam (Λof sr) (caffOf sr) (Mof sr) {0} p x) := by
      dsimp only [f_col, εtot, indOf]; rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun sr _ => by rw [hε_eq sr x hx]; ring)
    exact_mod_cast hpt_z
  rw [hsum_fac, abs_mul, show |(εtot : ℝ)| = 1 by exact_mod_cast hεtot, one_mul]
  set Q₁_bad := gof false * cof false
  set Q₂_bad := gof true * cof true
  have hQ1m : Q₁_bad.Monic := (hgm false).mul (hcm false)
  have hQ2m : Q₂_bad.Monic := (hgm true).mul (hcm true)
  set R₂ := buildBadModK Q₁_bad Q₂_bad P.j₀ Mof
  have hR2m : R₂.Monic := buildBadModK_monic hQ1m hQ2m P.j₀ Mof
  have hXR2 : Polynomial.X ∣ R₂ := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dvd_rfl _) _) _) _) _
  have hgc_dvd_R2 : ∀ r : Bool, gof r * cof r ∣ R₂ := fun r => by
    cases r
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right dvd_rfl _) _) _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right dvd_rfl _) _) _) _
  have hM_dvd_U : ∀ sr, Mof sr ∣ Uof sr := fun sr => by
    have h1 := C_inv_mul_eq_tdualModK (Uof sr).leadingCoeff (G := Uof sr)
    have hc := Polynomial.leadingCoeff_ne_zero.mpr (hU_ne sr)
    exact ⟨Polynomial.C (Uof sr).leadingCoeff * (if Polynomial.X ∣ Uof sr then Polynomial.X else 1), by
      calc Uof sr = Polynomial.C (Uof sr).leadingCoeff * (Polynomial.C (Uof sr).leadingCoeff⁻¹ * Uof sr) := by
            rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
        _ = _ := by rw [h1]; ring⟩
  have hM_gcd_le : ∀ s₁ s₂ : Bool × Bool, s₁ ≠ s₂ → (monicGcdK (Mof s₁) (Mof s₂)).natDegree ≤ 2 * B_max + P.D_gcd := fun s₁ s₂ hne => by
    have hle := Polynomial.natDegree_le_of_dvd (dvd_monicGcdK (Or.inl (hU_ne s₁))
      (dvd_trans (monicGcdK_dvd_left (Or.inl (hMm s₁).ne_zero)) (hM_dvd_U s₁))
      (dvd_trans (monicGcdK_dvd_right (Or.inl (hMm s₁).ne_zero)) (hM_dvd_U s₂))) (monicGcdK_monic _ _).ne_zero
    rw [hUW s₁, hUW s₂] at hle
    have hle2 := hle.trans (natDegree_monicGcdK_mul_le (hem s₁.2) (hem s₂.2) (hW_ne s₁) (hW_ne s₂))
    have hW_gcd : (monicGcdK (Wof s₁) (Wof s₂)).natDegree ≤ P.D_gcd := by
      rcases s₁ with ⟨b₁, r₁⟩; rcases s₂ with ⟨b₂, r₂⟩
      cases b₁ <;> cases b₂
      · cases r₁ <;> cases r₂
        · exact absurd rfl hne
        · exact hgcd0
        · exact (Polynomial.natDegree_le_of_dvd (dvd_monicGcdK (Or.inl (hW_ne (false, false)))
            (monicGcdK_dvd_right (Or.inl (hW_ne (false, true)))) (monicGcdK_dvd_left (Or.inl (hW_ne (false, true)))))
            (monicGcdK_monic _ _).ne_zero).trans hgcd0
        · exact absurd rfl hne
      · exact hgp r₁ r₂
      · exact (Polynomial.natDegree_le_of_dvd (dvd_monicGcdK (Or.inl (hW_ne (false, r₂)))
          (monicGcdK_dvd_right (Or.inl (hW_ne (true, r₁)))) (monicGcdK_dvd_left (Or.inl (hW_ne (true, r₁)))))
          (monicGcdK_monic _ _).ne_zero).trans (hgp r₂ r₁)
      · cases r₁ <;> cases r₂
        · exact absurd rfl hne
        · exact hgcd0'
        · exact (Polynomial.natDegree_le_of_dvd (dvd_monicGcdK (Or.inl (hW_ne (true, false)))
            (monicGcdK_dvd_right (Or.inl (hW_ne (true, true)))) (monicGcdK_dvd_left (Or.inl (hW_ne (true, true)))))
            (monicGcdK_monic _ _).ne_zero).trans hgcd0'
        · exact absurd rfl hne
    have := he_deg s₁.2; have := he_deg s₂.2; omega
  have hM_sqf_le : ∀ sr, (sqfullPartK (Mof sr)).natDegree ≤ 2 * B_max + P.hstar := fun sr => by
    have hc := Polynomial.leadingCoeff_ne_zero.mpr (hU_ne sr)
    have hle : (sqfullPartK (Mof sr)).natDegree ≤ (sqfullPartK (Uof sr)).natDegree := by
      have h0 := Polynomial.natDegree_le_of_dvd (sqfullPartK_tdualModK_dvd hc (hU_ne sr)) (sqfullPartK_monic _).ne_zero
      rwa [sqfullPartK_C_mul (inv_ne_zero hc)] at h0
    rw [hUW sr] at hle
    have h1 := hle.trans (natDegree_sqfullPartK_mul_le (hem sr.2) (hW_ne sr))
    have h2 : (sqfullPartK (Wof sr)).natDegree ≤ P.hstar := by
      by_contra hgt; push Not at hgt; exact hW_good sr (Or.inr (Or.inr (Or.inl hgt)))
    have := he_deg sr.2; omega
  have hM_sm_le : ∀ sr, (j0SmoothSqfK P.j₀ (Mof sr)).natDegree ≤ B_max + P.D₀ + 1 := fun sr => by
    have hc := Polynomial.leadingCoeff_ne_zero.mpr (hU_ne sr)
    have hle_j : (j0SmoothSqfK P.j₀ (Mof sr)).natDegree ≤ (j0SmoothSqfK P.j₀ (Uof sr)).natDegree + 1 := by
      unfold j0SmoothSqfK
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1),
        Polynomial.natDegree_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)]
      set S1 := (irredSuppK (sqfreePartK (Mof sr))).filter (fun p => p.natDegree ≤ P.j₀)
      set S2 := (irredSuppK (sqfreePartK (Uof sr))).filter (fun p => p.natDegree ≤ P.j₀)
      have hsub : S1.erase Polynomial.X ⊆ S2 := fun p hp => by
        obtain ⟨hpneX, hpf⟩ := Finset.mem_erase.mp hp; obtain ⟨hpm, hple⟩ := Finset.mem_filter.mp hpf
        have h1 := (mem_irredSuppK_sqfreePartK_tdualModK_iff_of_ne_X hc (hU_ne sr) hpneX).mp hpm
        rw [sqfreePartK_C_mul (inv_ne_zero hc)] at h1; exact Finset.mem_filter.mpr ⟨h1, hple⟩
      by_cases hX : Polynomial.X ∈ S1
      · rw [← Finset.add_sum_erase S1 Polynomial.natDegree hX, Polynomial.natDegree_X]
        have := Finset.sum_le_sum_of_subset (f := Polynomial.natDegree) hsub; omega
      · rw [← Finset.erase_eq_of_notMem hX]; have := Finset.sum_le_sum_of_subset (f := Polynomial.natDegree) hsub; omega
    rw [hUW sr] at hle_j
    have h1 := natDegree_j0SmoothSqfK_mul_le (j₀ := P.j₀) (hem sr.2) (hW_ne sr)
    have h2 : (j0SmoothSqfK P.j₀ (Wof sr)).natDegree ≤ P.D₀ := by
      by_contra hgt; push Not at hgt; exact hW_good sr (Or.inr (Or.inr (Or.inr (Or.inl hgt))))
    have := he_deg sr.2; omega
  have hR2_deg : R₂.natDegree ≤ 1 + 2 * B_max + 4 ^ 2 * (2 * B_max + P.D_gcd) +
      4 * (2 * B_max + P.hstar) + 4 * (B_max + P.D₀ + 1) :=
    buildBadModK_natDegree_le_of_le (M_cnt := 4) (by simp) hQ1m hQ2m (hgc_deg false) (hgc_deg true)
      Mof hM_gcd_le hM_sqf_le hM_sm_le
  have hR2_small : 3 * R₂.natDegree ≤ mBox₁ := by
    have h2 := P.hD0_def; have h3 := P.hDgcd_def; have h4 := P.hK_top
    have hd0 : P.D₀ ≤ m / 100 := by simp [h2]
    have hdg : P.D_gcd ≤ m / 100 := by simp [h3]
    dsimp only [mBox₁]; omega
  have hsum_ge2 : (mBox₁ + 1) / 2 ≤ ∑ p ∈ (Finset.univ : Finset (Bool × Bool)).biUnion
      (fun sr => (irredSuppK (sqfreePartK (Mof sr))).filter (fun p => ¬ (p ∣ R₂))), p.natDegree := by
    have h1 := large_primes_deg_ge_of_one hR2m Mof (false, false) (hMm _)
    have h2 := hMd (false, false); have h3 := hU_lo (false, false)
    have h4 := hM_sqf_le (false, false); have h5 := P.hfit; have h6 := P.hK_top
    dsimp only [mBox₁] at hR2_small ⊢; split_ifs at h2 <;> omega
  have hind_inv2 : ∀ sr x t₁ t₂, indOf sr (x.1 + R₂ * t₁, x.2 + R₂ * t₂) = indOf sr x := fun sr x t₁ t₂ => by
    dsimp only [indOf]
    have hfn_diff_R : R₂ ∣ frobNormMapK (x.1 + R₂ * t₁, x.2 + R₂ * t₂) - frobNormMapK x := by
      unfold frobNormMapK; dsimp only; rw [CharTwo.add_sq, CharTwo.add_sq, mul_pow, mul_pow]
      rw [show (x.1 ^ 2 + R₂ ^ 2 * t₁ ^ 2 + Polynomial.X * (x.2 ^ 2 + R₂ ^ 2 * t₂ ^ 2)) -
        (x.1 ^ 2 + Polynomial.X * x.2 ^ 2) = R₂ ^ 2 * (t₁ ^ 2 + Polynomial.X * t₂ ^ 2) by ring]
      exact dvd_mul_of_dvd_left ⟨R₂, sq R₂⟩ _
    have hfn_diff_X : Polynomial.X ∣ frobNormMapK (x.1 + R₂ * t₁, x.2 + R₂ * t₂) - frobNormMapK x :=
      dvd_trans hXR2 hfn_diff_R
    have hfn_diff_g : gof sr.2 ∣ frobNormMapK (x.1 + R₂ * t₁, x.2 + R₂ * t₂) - frobNormMapK x :=
      dvd_trans (dvd_trans (dvd_mul_right (gof sr.2) (cof sr.2)) (hgc_dvd_R2 sr.2)) hfn_diff_R
    have hiff_X : (Polynomial.X ∣ cof sr.2 * (z_base + frobNormMapK (x.1 + R₂ * t₁, x.2 + R₂ * t₂)) + Dof sr.2) ↔
        (Polynomial.X ∣ cof sr.2 * (z_base + frobNormMapK x) + Dof sr.2) := by
      have hdiff : Polynomial.X ∣ (cof sr.2 * (z_base + frobNormMapK (x.1 + R₂ * t₁, x.2 + R₂ * t₂)) + Dof sr.2) -
          (cof sr.2 * (z_base + frobNormMapK x) + Dof sr.2) := by
        rw [show (cof sr.2 * (z_base + frobNormMapK (x.1 + R₂ * t₁, x.2 + R₂ * t₂)) + Dof sr.2) -
          (cof sr.2 * (z_base + frobNormMapK x) + Dof sr.2) =
          cof sr.2 * (frobNormMapK (x.1 + R₂ * t₁, x.2 + R₂ * t₂) - frobNormMapK x) by ring]
        exact dvd_mul_of_dvd_right hfn_diff_X _
      exact ⟨fun h => by have := dvd_sub h hdiff; rwa [sub_sub_cancel] at this,
        fun h => by have := dvd_add hdiff h; rwa [sub_add_cancel] at this⟩
    set z1 := z_base + frobNormMapK x
    set z2 := z_base + frobNormMapK (x.1 + R₂ * t₁, x.2 + R₂ * t₂)
    have hdiff_g : gof sr.2 ∣ (bof' sr.2 * ((if sr.1 then v₀' else v₀) ^ 2 + Polynomial.X * z2 ^ 2) + hof' sr.2) -
        (bof' sr.2 * ((if sr.1 then v₀' else v₀) ^ 2 + Polynomial.X * z1 ^ 2) + hof' sr.2) := by
      have heq : (bof' sr.2 * ((if sr.1 then v₀' else v₀) ^ 2 + Polynomial.X * z2 ^ 2) + hof' sr.2) -
          (bof' sr.2 * ((if sr.1 then v₀' else v₀) ^ 2 + Polynomial.X * z1 ^ 2) + hof' sr.2) =
          bof' sr.2 * Polynomial.X * ((z2 - z1) * (z2 + z1)) := by ring
      rw [heq]
      have hz21 : z2 - z1 = frobNormMapK (x.1 + R₂ * t₁, x.2 + R₂ * t₂) - frobNormMapK x := by
        dsimp only [z1, z2]; ring
      rw [hz21]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hfn_diff_g _) _
    obtain ⟨q_d, hqd⟩ := hdiff_g
    have hiff_g : IsCoprime (gof sr.2) (bof' sr.2 * ((if sr.1 then v₀' else v₀) ^ 2 + Polynomial.X * z2 ^ 2) + hof' sr.2) ↔
        IsCoprime (gof sr.2) (bof' sr.2 * ((if sr.1 then v₀' else v₀) ^ 2 + Polynomial.X * z1 ^ 2) + hof' sr.2) := by
      constructor
      · rintro ⟨u, v, huv⟩; exact ⟨u + v * q_d, v, by linear_combination huv - v * hqd⟩
      · rintro ⟨u, v, huv⟩; exact ⟨u - v * q_d, v, by linear_combination huv + v * hqd⟩
    simp_rw [hiff_X, hiff_g]
  have hpack2 : (4 * 4 + 1) * (m - mBox₁ + P.j₀) ≤ m := by
    have hK := P.hK_top; dsimp only [mBox₁]; omega
  have hvdc := subBox_genLam_prod_avg_le_pow (M_cnt := 4) (A := 4)
    (E_A := vdcExpThreshold 16 4) (m := m) (mBox := mBox₁) (j₀ := P.j₀) (d_max := m + B_max + 1)
    (by omega) (by simp) (by omega)
    (by have := P.hK_top; dsimp only [mBox₁]; omega)
    P.hj0_1 (by have := P.hK_top; dsimp only [mBox₁]; omega)
    (by omega) (by simp) hpack2
    (by simpa using P.hW16_2)
    P.hqj0 (by simpa [mBox₁, hm₁] using P.hqmb16) hR2m (by omega) (by omega) Mof Λof caffOf indOf hMm
    (fun sr => by rw [hMd sr]; have := hU_hi sr; have := hc_deg sr.2; split_ifs <;> omega)
    (fun sr x => by dsimp only [indOf]; split_ifs <;> norm_num) hind_inv2
    (fun sr => dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ sr)) _) _)
    (fun s₁ s₂ hne => dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (Finset.dvd_prod_of_mem (fun p : (Bool × Bool) × (Bool × Bool) => monicGcdK (Mof p.1) (Mof p.2))
        (a := (s₁, s₂)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)) _) _) _)
    (fun sr p hp hpnr hplam => by
      have hPpr := prime_of_mem_irredSuppK hp
      have hu : IsUnit (Polynomial.C (Uof sr).leadingCoeff⁻¹) :=
        Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (hU_ne sr))))
      have hQR : cof sr.2 ∣ R₂ := dvd_trans (dvd_mul_left (cof sr.2) (gof sr.2)) (hgc_dvd_R2 sr.2)
      dsimp only [Λof] at hplam; split_ifs at hplam
      · exact hpnr (dvd_trans ((hu.dvd_mul_left).mp hplam) hQR)
      · rw [mul_assoc] at hplam
        rcases hPpr.dvd_or_dvd ((hu.dvd_mul_left).mp hplam) with hpX | hpQ
        · exact hpnr (dvd_trans hpX hXR2)
        · exact hpnr (dvd_trans hpQ hQR))
    (fun sr p hp hple => dvd_mul_of_dvd_right
      (dvd_trans (Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr ⟨hp, hple⟩))
        (Finset.dvd_prod_of_mem (j0SmoothSqfK P.j₀ ∘ Mof) (Finset.mem_univ sr))) _)
    hsum_ge2
    (fun sr p hp hpnr htop => by
      have hpneX : p ≠ Polynomial.X := fun h => hpnr (h ▸ hXR2)
      have hc := Polynomial.leadingCoeff_ne_zero.mpr (hU_ne sr)
      have h1 := (mem_irredSuppK_sqfreePartK_tdualModK_iff_of_ne_X hc (hU_ne sr) hpneX).mp hp
      rw [sqfreePartK_C_mul (inv_ne_zero hc)] at h1
      have hpU := (mem_irredSuppK_sqfreePartK.mp h1).1
      have hPm := monic_of_mem_irredSuppK hpU; have hPpr := prime_of_mem_irredSuppK hpU
      have hp_dvd_U : p ∣ eof sr.2 * Wof sr := hUW sr ▸ ((mem_irredSuppK_iff (hU_ne sr)).mp hpU).2.2
      have hpW : p ∈ irredSuppK (Wof sr) := by
        rcases hPpr.dvd_or_dvd hp_dvd_U with hpe | hpW
        · exact absurd (dvd_trans hpe (dvd_trans (he_dvd_c sr.2) (dvd_trans (dvd_mul_left (cof sr.2) (gof sr.2)) (hgc_dvd_R2 sr.2)))) hpnr
        · exact (mem_irredSuppK_iff (hW_ne sr)).mpr ⟨hPm, hPpr.irreducible, hpW⟩
      have hp_deg_le : p.natDegree ≤ m + (cEof sr.2).natDegree + 1 :=
        (Polynomial.natDegree_le_of_dvd ((mem_irredSuppK_iff (hW_ne sr)).mp hpW).2.2 (hW_ne sr)).trans (hW_hi sr)
      exact hW_good sr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hpW, htop.1, hp_deg_le⟩))))))
    (fun sr p hp hpnr hmid => by
      have hpneX : p ≠ Polynomial.X := fun h => hpnr (h ▸ hXR2)
      have hc := Polynomial.leadingCoeff_ne_zero.mpr (hU_ne sr)
      have h1 := (mem_irredSuppK_sqfreePartK_tdualModK_iff_of_ne_X hc (hU_ne sr) hpneX).mp hp
      rw [sqfreePartK_C_mul (inv_ne_zero hc)] at h1
      have hpU := (mem_irredSuppK_sqfreePartK.mp h1).1
      have hPm := monic_of_mem_irredSuppK hpU; have hPpr := prime_of_mem_irredSuppK hpU
      have hp_dvd_U : p ∣ eof sr.2 * Wof sr := hUW sr ▸ ((mem_irredSuppK_iff (hU_ne sr)).mp hpU).2.2
      have hpW : p ∈ irredSuppK (Wof sr) := by
        rcases hPpr.dvd_or_dvd hp_dvd_U with hpe | hpW
        · exact absurd (dvd_trans hpe (dvd_trans (he_dvd_c sr.2) (dvd_trans (dvd_mul_left (cof sr.2) (gof sr.2)) (hgc_dvd_R2 sr.2)))) hpnr
        · exact (mem_irredSuppK_iff (hW_ne sr)).mpr ⟨hPm, hPpr.irreducible, hpW⟩
      exact hW_good sr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨p, hpW, hmid⟩))))))
  simpa using hvdc

end GeneralChar2Field

end SuperPolyChar2.Part36b2a
