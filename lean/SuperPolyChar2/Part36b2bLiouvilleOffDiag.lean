import SuperPolyChar2.Part36b2aUnifiedOffDiagMu

/-!
# Frontier 5B v2 — Part 36b2b: Unified Off-Diagonal Liouville Correlation Bound for Arbitrary Sublinear Conductors

Lifts the unified off-diagonal Möbius correlation bound `Part36b2a.abs_offdiag_general_mu_corr_le`
to the Liouville function `lambdaK` over any characteristic-2 finite field `K`, proving
`abs_offdiag_general_lambda_corr_le`:
for all `A ≥ A₀`, `1 ≤ B`, `2000 * B ≤ A`, monic `b₁, b₂` of degree `B`, nonzero `h` with
`h.natDegree ≤ A + B + 1`, and non-degenerate `b₁ * b₂ * (b₁ + b₂) * h ∉ □ ∪ X · □`:
```
|(1 / q^A) * ∑ a : MonicDegK K A, lambdaK (b₁ * a.1 + h) * lambdaK (b₂ * a.1 + h)|
  ≤ C_off * (fBadModK b₁ + fBadModK b₂) ^ 2 * ((B + log A) / A) ^ 2.
```

Key ingredients (incorporating all Referee fixes for Liouville & moving `N`):
1. **Exact Liouville Square-Divisor Identity (`lambdaK_eq_sum_sqDiv_K`)**:
   Over any char-2 finite field `K`, `lambdaK f = ∑_{d monic, deg d ≤ N} 1_{d^2 ∣ f} * muK (f /ₘ d^2)`
   with at most one nonzero summand (`d = R` where `C c⁻¹ * f = S * R^2`), giving exact `1`-boundedness
   of both `lambdaHeadK K k₀ f` and `lambdaTailK K k₀ f`.
2. **Pre-Stripping `g_r = gcd(b_r, h)`**:
   Using complete multiplicativity `lambdaK (b_r * a + h) = lambdaK g_r * lambdaK (b_r' * a + h_r')`
   forces `IsCoprime b_r' h_r'`, ensuring `IsCoprime b_r' d` for every square divisor `d^2 ∣ b_r' * a + h_r'`
   and covering the full moving-`N` tail `k₀ < deg d ≤ (A + B + 1) / 2`.
3. **CRT Head Bijection & Exact Cross-Determinant Preservation**:
   Each compatible `(d₁, d₂)` restricts `a = D^2 * G + r₀` (`D = lcm(d₁, d₂) = g * u₁ * u₂`),
   giving `b̃₁ = b₁' * u₂^2`, `b̃₂ = b₂' * u₁^2` with exact square equivalence
   `(g₁ g₂ d₁ d₂)^2 * b̃₁ b̃₂ (b̃₁ h̃₂ + b̃₂ h̃₁) = (u₁ u₂ D)^2 * b₁ b₂ (b₁ + b₂) * h` and
   summable weighted `fBadModK` factor `≤ 16 * exp 3` via `Part36b1a.avg_fBadModK_sq_le`.
-/

namespace SuperPolyChar2.Part36b2b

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
open SuperPolyChar2.Part36a
open SuperPolyChar2.Part36b1a
open SuperPolyChar2.Part36b1b
open SuperPolyChar2.Part36b2a
open scoped Classical

section GeneralChar2Field

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-! ## Section 1: Exact Liouville Square-Divisor Identity & Head/Tail Bounds -/

/-- Head truncation of `lambdaK` to monic square divisors of degree `≤ k₀`. -/
noncomputable def lambdaHeadK (K : Type*) [Field K] [Fintype K] [CharP K 2] (k₀ : ℕ) (f : K[X]) : ℤ :=
  ∑ d ∈ monicDegLeFinsetK K k₀, if d ^ 2 ∣ f then muK (f /ₘ d ^ 2) else 0

/-- Tail remainder `lambdaK f - lambdaHeadK K k₀ f`. -/
noncomputable def lambdaTailK (K : Type*) [Field K] [Fintype K] [CharP K 2] (k₀ : ℕ) (f : K[X]) : ℤ :=
  lambdaK f - lambdaHeadK K k₀ f

omit [Fintype K] [CharP K 2] in
private theorem multK_mul_eq_36b2b {A B P : K[X]} (hA : A ≠ 0) (hB : B ≠ 0) (hPm : P.Monic) (hPpr : Prime P) :
    multK (A * B) P = multK A P + multK B P := by
  have hAB : A * B ≠ 0 := mul_ne_zero hA hB
  set ea := multK A P with hea
  set eb := multK B P with heb
  apply le_antisymm
  · by_contra hgt; push Not at hgt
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
      have heq1 : A * B = P ^ (ea + eb) * (qA * qB) := by rw [hqA, hqB, pow_add]; ring
      rw [heq1, pow_succ] at hd
      exact (mul_dvd_mul_iff_left (pow_ne_zero _ hPm.ne_zero)).mp hd
    exact (hPpr.dvd_or_dvd hP_qAqB).elim hPndA hPndB
  · refine (pow_dvd_iff_multK_le hPm hPpr hAB _).mp ?_
    rw [pow_add]
    exact mul_dvd_mul ((pow_dvd_iff_multK_le hPm hPpr hA ea).mpr (le_of_eq hea))
      ((pow_dvd_iff_multK_le hPm hPpr hB eb).mpr (le_of_eq heb))

omit [Fintype K] [CharP K 2] in
private theorem monic_eq_of_sqfree_mul_sq_eq {S₁ R₁ S₂ R₂ : K[X]}
    (hS₁m : S₁.Monic) (hS₁sf : Squarefree S₁) (hR₁m : R₁.Monic)
    (hS₂m : S₂.Monic) (hS₂sf : Squarefree S₂) (hR₂m : R₂.Monic)
    (heq : S₁ * R₁ ^ 2 = S₂ * R₂ ^ 2) : R₁ = R₂ := by
  have hmult_eq : ∀ P : K[X], P.Monic → Prime P → multK R₁ P = multK R₂ P := fun P hPm hPpr => by
    have h1 := multK_mul_eq_36b2b hS₁m.ne_zero (hR₁m.pow 2).ne_zero hPm hPpr
    have h2 := multK_mul_eq_36b2b hS₂m.ne_zero (hR₂m.pow 2).ne_zero hPm hPpr
    have hr1 : multK (R₁ ^ 2) P = 2 * multK R₁ P := by
      rw [sq, multK_mul_eq_36b2b hR₁m.ne_zero hR₁m.ne_zero hPm hPpr]; ring
    have hr2 : multK (R₂ ^ 2) P = 2 * multK R₂ P := by
      rw [sq, multK_mul_eq_36b2b hR₂m.ne_zero hR₂m.ne_zero hPm hPpr]; ring
    have hs1 : multK S₁ P ≤ 1 := by
      by_contra hgt; push Not at hgt
      have hP2 : P * P ∣ S₁ := by
        rw [← sq]; exact (pow_dvd_iff_multK_le hPm hPpr hS₁m.ne_zero 2).mpr hgt
      exact hPpr.not_isUnit (hS₁sf P hP2)
    have hs2 : multK S₂ P ≤ 1 := by
      by_contra hgt; push Not at hgt
      have hP2 : P * P ∣ S₂ := by
        rw [← sq]; exact (pow_dvd_iff_multK_le hPm hPpr hS₂m.ne_zero 2).mpr hgt
      exact hPpr.not_isUnit (hS₂sf P hP2)
    have heq_m : multK (S₁ * R₁ ^ 2) P = multK (S₂ * R₂ ^ 2) P := congrArg (fun f => multK f P) heq
    omega
  have hsupp : irredSuppK R₁ = irredSuppK R₂ := by
    ext P
    rw [mem_irredSuppK_iff hR₁m.ne_zero, mem_irredSuppK_iff hR₂m.ne_zero]
    constructor
    · rintro ⟨hPm, hIrr, hd⟩
      have hPpr := UniqueFactorizationMonoid.irreducible_iff_prime.mp hIrr
      refine ⟨hPm, hIrr, (dvd_iff_multK_pos hPm hPpr hR₂m.ne_zero).mpr ?_⟩
      rw [← hmult_eq P hPm hPpr]; exact (dvd_iff_multK_pos hPm hPpr hR₁m.ne_zero).mp hd
    · rintro ⟨hPm, hIrr, hd⟩
      have hPpr := UniqueFactorizationMonoid.irreducible_iff_prime.mp hIrr
      refine ⟨hPm, hIrr, (dvd_iff_multK_pos hPm hPpr hR₁m.ne_zero).mpr ?_⟩
      rw [hmult_eq P hPm hPpr]; exact (dvd_iff_multK_pos hPm hPpr hR₂m.ne_zero).mp hd
  rw [monic_eq_prod_irredSuppK hR₁m, monic_eq_prod_irredSuppK hR₂m, hsupp]
  exact Finset.prod_congr rfl (fun P hP => by rw [hmult_eq P (monic_of_mem_irredSuppK hP) (prime_of_mem_irredSuppK hP)])

/-- Characterization of `lambdaHeadK K k₀ f` for any `f : K[X]`:
if `f = C c * S * R ^ 2` (`c ≠ 0`, `S, R` monic, `S` squarefree), then `lambdaHeadK K k₀ f` equals
`lambdaK f` if `R.natDegree ≤ k₀` and `0` otherwise. -/
theorem lambdaHeadK_eq_ite {k₀ : ℕ} {f : K[X]} (hf : f ≠ 0) :
    ∃ S R : K[X], S.Monic ∧ Squarefree S ∧ R.Monic ∧
      f = Polynomial.C f.leadingCoeff * (S * R ^ 2) ∧
      R.natDegree ≤ f.natDegree / 2 ∧
      lambdaHeadK K k₀ f = if R.natDegree ≤ k₀ then lambdaK f else 0 := by
  set c := f.leadingCoeff
  have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
  set M := Polynomial.C c⁻¹ * f
  have hMm : M.Monic := by
    dsimp only [M]; rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀ hc]
  have hMd : M.natDegree = f.natDegree := Polynomial.natDegree_C_mul (inv_ne_zero hc)
  obtain ⟨S, R, hSm, hSsf, hRm, hMfac⟩ := exists_monic_sqfree_core_mul_sq hMm
  have hf_eq : f = Polynomial.C c * (S * R ^ 2) := by
    calc f = Polynomial.C c * M := by dsimp only [M]; rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
      _ = Polynomial.C c * (S * R ^ 2) := by rw [hMfac]
  have hR_deg : R.natDegree ≤ f.natDegree / 2 := by
    have h1 : f.natDegree = S.natDegree + 2 * R.natDegree := by
      rw [← hMd, hMfac, Polynomial.natDegree_mul hSm.ne_zero (hRm.pow 2).ne_zero, hRm.natDegree_pow 2]
    omega
  have hlam_eq : lambdaK f = muK (f /ₘ R ^ 2) := by
    have hquo : f /ₘ R ^ 2 = Polynomial.C c * S := by
      have h1 := Polynomial.modByMonic_add_div f (R ^ 2)
      have hdvd : R ^ 2 ∣ f := ⟨Polynomial.C c * S, by rw [hf_eq]; ring⟩
      rw [(Polynomial.modByMonic_eq_zero_iff_dvd (hRm.pow 2)).mpr hdvd, zero_add] at h1
      exact mul_left_cancel₀ (hRm.pow 2).ne_zero (h1.trans (by rw [hf_eq]; ring))
    have hlam_R2 : lambdaK (R ^ 2) = 1 := by
      rw [sq, lambdaK_mul]; unfold lambdaK
      rw [ite_eq_right hRm.ne_zero, ← sq, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow]
    rw [hquo, muK_C_mul hc, hf_eq, lambdaK_C_mul hc, lambdaK_mul, hlam_R2, mul_one,
      lambdaK_eq_muK_of_squarefree hSsf]
  have hterm_zero : ∀ d ∈ monicDegLeFinsetK K k₀, d ≠ R →
      (if d ^ 2 ∣ f then muK (f /ₘ d ^ 2) else 0) = 0 := fun d hd hne => by
    obtain ⟨hdm, _⟩ := mem_monicDegLeFinsetK.mp hd
    split_ifs with hdvd
    · by_cases hsf : Squarefree (f /ₘ d ^ 2)
      · have hquo_eq : f = d ^ 2 * (f /ₘ d ^ 2) := by
          have h1 := Polynomial.modByMonic_add_div f (d ^ 2)
          rw [(Polynomial.modByMonic_eq_zero_iff_dvd (hdm.pow 2)).mpr hdvd, zero_add] at h1
          exact h1.symm
        set T := Polynomial.C c⁻¹ * (f /ₘ d ^ 2)
        have hMT : M = T * d ^ 2 := by
          dsimp only [M, T]
          exact (congrArg (Polynomial.C c⁻¹ * ·) hquo_eq).trans (by ring)
        have hTm : T.Monic := by
          have hlc : M.leadingCoeff = T.leadingCoeff * (d ^ 2).leadingCoeff := by
            conv_lhs => rw [hMT]; exact Polynomial.leadingCoeff_mul _ _
          rw [hMm.leadingCoeff, (hdm.pow 2).leadingCoeff, mul_one] at hlc; exact hlc.symm
        have hTsf : Squarefree T := by
          intro x hx
          have h1 : x * x ∣ f /ₘ d ^ 2 := by
            have hu : IsUnit (Polynomial.C c⁻¹) := Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hc))
            exact hu.dvd_mul_left.mp hx
          exact hsf x h1
        exact absurd (monic_eq_of_sqfree_mul_sq_eq hTm hTsf hdm hSm hSsf hRm (hMT.symm.trans hMfac)) hne
      · unfold muK; rw [ite_eq_right hsf]
    · rfl
  refine ⟨S, R, hSm, hSsf, hRm, hf_eq, hR_deg, ?_⟩
  unfold lambdaHeadK
  by_cases hRle : R.natDegree ≤ k₀
  · rw [ite_eq_left hRle]
    have hRmem : R ∈ monicDegLeFinsetK K k₀ := mem_monicDegLeFinsetK.mpr ⟨hRm, hRle⟩
    rw [Finset.sum_eq_single R (fun d hd hne => hterm_zero d hd hne) (fun h => absurd hRmem h)]
    have hR2f : R ^ 2 ∣ f := ⟨Polynomial.C c * S, by rw [hf_eq]; ring⟩
    rw [ite_eq_left hR2f, hlam_eq]
  · rw [ite_eq_right hRle]
    refine Finset.sum_eq_zero (fun d hd => hterm_zero d hd (fun heq => hRle ?_))
    rw [← heq]; exact (mem_monicDegLeFinsetK.mp hd).2

/-- Exact Liouville square-divisor identity over `K`: for `N ≥ f.natDegree / 2`, `lambdaHeadK K N f = lambdaK f`. -/
theorem lambdaK_eq_sum_sqDiv_K {N : ℕ} {f : K[X]} (hN : f.natDegree / 2 ≤ N) :
    lambdaK f = lambdaHeadK K N f := by
  by_cases hf : f = 0
  · subst hf; simp only [lambdaK_zero, lambdaHeadK]
    symm; refine Finset.sum_eq_zero (fun d _ => ?_)
    split_ifs <;> simp [Polynomial.zero_divByMonic, muK_zero]
  · obtain ⟨_, R, _, _, _, _, hRdeg, hhead⟩ := lambdaHeadK_eq_ite (K := K) (k₀ := N) hf
    rw [hhead, ite_eq_left (hRdeg.trans hN)]

/-- Both `lambdaHeadK` and `lambdaTailK` are `1`-bounded on ALL `f : K[X]` (including `f = 0`). -/
theorem abs_lambdaHeadK_and_tail_le_one (k₀ : ℕ) (f : K[X]) :
    |lambdaHeadK K k₀ f| ≤ 1 ∧ |lambdaTailK K k₀ f| ≤ 1 := by
  by_cases hf : f = 0
  · subst hf
    have hh0 : lambdaHeadK K k₀ 0 = 0 := by
      unfold lambdaHeadK; refine Finset.sum_eq_zero (fun d _ => ?_)
      split_ifs <;> simp [Polynomial.zero_divByMonic, muK_zero]
    simp [lambdaTailK, hh0]
  · have hlam_abs : |lambdaK f| ≤ 1 := by
      unfold lambdaK; rw [ite_eq_right hf, abs_pow, abs_neg, abs_one, one_pow]
    obtain ⟨_, R, _, _, _, _, _, hhead⟩ := lambdaHeadK_eq_ite (K := K) (k₀ := k₀) hf
    unfold lambdaTailK; rw [hhead]
    split_ifs <;> simp [hlam_abs]

/-- Support witness for `lambdaTailK`: if `lambdaTailK K k₀ f ≠ 0`, then `f ≠ 0` and there exists
monic `d` with `k₀ < d.natDegree ≤ f.natDegree / 2` and `d ^ 2 ∣ f`. -/
theorem exists_sqDiv_of_lambdaTailK_ne_zero {k₀ : ℕ} {f : K[X]} (hne : lambdaTailK K k₀ f ≠ 0) :
    f ≠ 0 ∧ ∃ d : K[X], d.Monic ∧ k₀ < d.natDegree ∧ d.natDegree ≤ f.natDegree / 2 ∧ d ^ 2 ∣ f := by
  have hf : f ≠ 0 := by
    intro h0; subst h0
    have hh0 : lambdaHeadK K k₀ 0 = 0 := by
      unfold lambdaHeadK; refine Finset.sum_eq_zero (fun d _ => ?_)
      split_ifs <;> simp [Polynomial.zero_divByMonic, muK_zero]
    exact hne (by simp [lambdaTailK, hh0])
  obtain ⟨S, R, _, _, hRm, hf_eq, hRdeg, hhead⟩ := lambdaHeadK_eq_ite (K := K) (k₀ := k₀) hf
  have hgt : k₀ < R.natDegree := by
    by_contra hle; push Not at hle
    exact hne (by unfold lambdaTailK; rw [hhead, ite_eq_left hle, sub_self])
  exact ⟨hf, R, hRm, hgt, hRdeg, ⟨Polynomial.C f.leadingCoeff * S, by
    calc f = Polynomial.C f.leadingCoeff * (S * R ^ 2) := hf_eq
      _ = R ^ 2 * (Polynomial.C f.leadingCoeff * S) := by ring⟩⟩

/-! ## Section 2: Weighted `fBadModK` Series & Square-Cancellation Helpers -/

omit [CharP K 2] in
private theorem fBadModK_sq_eq (u : K[X]) : fBadModK (K := K) (u ^ 2) = fBadModK (K := K) u := by
  unfold fBadModK
  by_cases hu : u = 0
  · subst hu; simp
  · have hsupp : irredSuppK (u ^ 2) = irredSuppK u := by
      ext P; rw [mem_irredSuppK_iff (pow_ne_zero 2 hu), mem_irredSuppK_iff hu]
      constructor
      · rintro ⟨hPm, hIrr, hd⟩
        exact ⟨hPm, hIrr, (UniqueFactorizationMonoid.irreducible_iff_prime.mp hIrr).dvd_of_dvd_pow hd⟩
      · rintro ⟨hPm, hIrr, hd⟩
        exact ⟨hPm, hIrr, dvd_trans hd (dvd_pow_self u (by decide))⟩
    rw [hsupp]

/-- Geometric-series bound `∑_{d monic, deg d ≤ k₀} 1 / q^(2 * deg d) ≤ 2`. -/
theorem sum_monicDegLe_inv_sq_le (k₀ : ℕ) :
    ∑ d ∈ monicDegLeFinsetK K k₀, (1 : ℝ) / (qK K : ℝ) ^ (2 * d.natDegree) ≤ 2 := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqge2 : (2 : ℝ) ≤ (qK K : ℝ) := qK_cast_ge_two (K := K)
  have hpart : monicDegLeFinsetK K k₀ = (Finset.range (k₀ + 1)).biUnion (fun j =>
      letI : Fintype (MonicDegK K j) := fintypeMonicDegK K j
      (Finset.univ : Finset (MonicDegK K j)).image Subtype.val) := by
    ext f; simp only [mem_monicDegLeFinsetK, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hfm, hle⟩; exact ⟨f.natDegree, by omega, ⟨f, hfm, rfl⟩, rfl⟩
    · rintro ⟨j, hj, ⟨g, hgm, hgd⟩, rfl⟩; exact ⟨hgm, by dsimp only; omega⟩
  have hdisj : (Finset.range (k₀ + 1) : Set ℕ).PairwiseDisjoint (fun j =>
      letI : Fintype (MonicDegK K j) := fintypeMonicDegK K j
      (Finset.univ : Finset (MonicDegK K j)).image Subtype.val) := by
    intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]; intro f hi hj
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi; obtain ⟨b, _, hba⟩ := Finset.mem_image.mp hj
    exact hij (a.2.2.symm.trans ((congrArg Polynomial.natDegree hba).symm.trans b.2.2))
  rw [hpart, Finset.sum_biUnion hdisj]
  have hper_j : ∀ j ∈ Finset.range (k₀ + 1),
      (∑ d ∈ (letI : Fintype (MonicDegK K j) := fintypeMonicDegK K j
        (Finset.univ : Finset (MonicDegK K j)).image Subtype.val), (1 : ℝ) / (qK K : ℝ) ^ (2 * d.natDegree)) ≤
      (1 / (2 : ℝ)) ^ j := fun j _ => by
    let _ : Fintype (MonicDegK K j) := fintypeMonicDegK K j
    rw [Finset.sum_image (fun a _ b _ h => Subtype.ext h)]
    have hcongr : (∑ a : MonicDegK K j, (1 : ℝ) / (qK K : ℝ) ^ (2 * a.1.natDegree)) =
        ((qK K : ℝ) ^ j) * ((1 : ℝ) / (qK K : ℝ) ^ (2 * j)) := by
      rw [Finset.sum_congr rfl (fun a _ => by rw [a.2.2]), Finset.sum_const, Finset.card_univ, card_monicDegK, nsmul_eq_mul, Nat.cast_pow]
    rw [hcongr]
    have heq : (qK K : ℝ) ^ j * (1 / (qK K : ℝ) ^ (2 * j)) = ((qK K : ℝ)⁻¹) ^ j := by
      rw [two_mul, pow_add, inv_pow]; field_simp [hqpos.ne']
    rw [heq, one_div]
    exact pow_le_pow_left₀ (by positivity) ((inv_le_inv₀ hqpos (by norm_num)).mpr hqge2) j
  calc _ ≤ ∑ j ∈ Finset.range (k₀ + 1), (1 / (2 : ℝ)) ^ j := Finset.sum_le_sum hper_j
    _ = 2 - 2 * (1 / (2 : ℝ)) ^ (k₀ + 1) := by rw [geom_sum_eq (by norm_num)]; ring
    _ ≤ 2 := by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (k₀ + 1)]

/-- Weighted `fBadModK` second-moment series bound:
`∑_{u monic, deg u ≤ k₀} (fBadModK u)^2 / q^(2 * deg u) ≤ 2 * exp 3`. -/
theorem sum_monicDegLe_fBadModK_sq_weighted_le (k₀ : ℕ) :
    ∑ u ∈ monicDegLeFinsetK K k₀, (fBadModK (K := K) u) ^ 2 / (qK K : ℝ) ^ (2 * u.natDegree) ≤
      2 * Real.exp 3 := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqge2 : (2 : ℝ) ≤ (qK K : ℝ) := qK_cast_ge_two (K := K)
  have hpart : monicDegLeFinsetK K k₀ = (Finset.range (k₀ + 1)).biUnion (fun j =>
      letI : Fintype (MonicDegK K j) := fintypeMonicDegK K j
      (Finset.univ : Finset (MonicDegK K j)).image Subtype.val) := by
    ext f; simp only [mem_monicDegLeFinsetK, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hfm, hle⟩; exact ⟨f.natDegree, by omega, ⟨f, hfm, rfl⟩, rfl⟩
    · rintro ⟨j, hj, ⟨g, hgm, hgd⟩, rfl⟩; exact ⟨hgm, by dsimp only; omega⟩
  have hdisj : (Finset.range (k₀ + 1) : Set ℕ).PairwiseDisjoint (fun j =>
      letI : Fintype (MonicDegK K j) := fintypeMonicDegK K j
      (Finset.univ : Finset (MonicDegK K j)).image Subtype.val) := by
    intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]; intro f hi hj
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi; obtain ⟨b, _, hba⟩ := Finset.mem_image.mp hj
    exact hij (a.2.2.symm.trans ((congrArg Polynomial.natDegree hba).symm.trans b.2.2))
  rw [hpart, Finset.sum_biUnion hdisj]
  have hper_j : ∀ j ∈ Finset.range (k₀ + 1),
      (∑ u ∈ (letI : Fintype (MonicDegK K j) := fintypeMonicDegK K j
        (Finset.univ : Finset (MonicDegK K j)).image Subtype.val),
        (fBadModK (K := K) u) ^ 2 / (qK K : ℝ) ^ (2 * u.natDegree)) ≤
      Real.exp 3 * (1 / (2 : ℝ)) ^ j := fun j _ => by
    let _ : Fintype (MonicDegK K j) := fintypeMonicDegK K j
    rw [Finset.sum_image (fun a _ b _ h => Subtype.ext h)]
    have havg := avg_fBadModK_sq_le (K := K) j
    have hrew : (∑ a : MonicDegK K j, (fBadModK (K := K) a.1) ^ 2 / (qK K : ℝ) ^ (2 * a.1.natDegree)) =
        ((1 / (qK K : ℝ) ^ j) * ∑ a : MonicDegK K j, (fBadModK (K := K) a.1) ^ 2) * ((qK K : ℝ)⁻¹) ^ j := by
      rw [Finset.sum_congr rfl (fun a _ => by rw [a.2.2]), ← Finset.sum_div, two_mul, pow_add, inv_pow]
      field_simp [hqpos.ne']
    rw [hrew]
    have hpow_le : ((qK K : ℝ)⁻¹) ^ j ≤ (1 / (2 : ℝ)) ^ j :=
      pow_le_pow_left₀ (by positivity) (by rw [one_div]; exact (inv_le_inv₀ hqpos (by norm_num)).mpr hqge2) j
    exact mul_le_mul havg hpow_le (by positivity) (Real.exp_pos 3).le
  calc _ ≤ ∑ j ∈ Finset.range (k₀ + 1), Real.exp 3 * (1 / (2 : ℝ)) ^ j := Finset.sum_le_sum hper_j
    _ = Real.exp 3 * ∑ j ∈ Finset.range (k₀ + 1), (1 / (2 : ℝ)) ^ j := (Finset.mul_sum _ _ _).symm
    _ = Real.exp 3 * (2 - 2 * (1 / (2 : ℝ)) ^ (k₀ + 1)) := by rw [geom_sum_eq (by norm_num)]; ring
    _ ≤ 2 * Real.exp 3 := by nlinarith [Real.exp_pos 3, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (k₀ + 1)]

omit [Fintype K] [CharP K 2] in
/-- Square cancellation in `K[X]`: if `P.Monic` and `P ^ 2 * F = Q ^ 2`, then `∃ U, F = U ^ 2`. -/
theorem exists_sq_of_sq_mul_eq_sq {P F Q : K[X]} (hPm : P.Monic) (heq : P ^ 2 * F = Q ^ 2) :
    ∃ U : K[X], F = U ^ 2 := by
  by_cases hQ : Q = 0
  · refine ⟨0, ?_⟩
    rw [hQ, zero_pow (by decide)] at heq
    rw [zero_pow (by decide)]
    exact (mul_eq_zero.mp heq).resolve_left (hPm.pow 2).ne_zero
  · have hP_dvd_Q : P ∣ Q := by
      conv_lhs => rw [monic_eq_prod_irredSuppK hPm]
      have hpw : ∀ p ∈ irredSuppK P, ∀ q ∈ irredSuppK P, p ≠ q →
          IsCoprime (p ^ multK P p) (q ^ multK P q) := fun p hp q hq hne =>
        ((prime_of_mem_irredSuppK hp).irreducible.coprime_iff_not_dvd.mpr (fun hd =>
          hne (monic_prime_dvd_prime_eq (monic_of_mem_irredSuppK hp) (monic_of_mem_irredSuppK hq)
            (prime_of_mem_irredSuppK hp) (prime_of_mem_irredSuppK hq) hd))).pow_left.pow_right
      have hprod_dvd : ∀ S : Finset K[X], S ⊆ irredSuppK P →
          (∀ p ∈ S, p ^ multK P p ∣ Q) → (∏ p ∈ S, p ^ multK P p) ∣ Q := by
        intro S; induction S using Finset.induction_on with
        | empty => intro _ _; simp
        | insert a s ha ih =>
          intro hsub hdiv; rw [Finset.prod_insert ha]
          have hcop : IsCoprime (a ^ multK P a) (∏ p ∈ s, p ^ multK P p) :=
            IsCoprime.prod_right (fun p hp => hpw a (hsub (Finset.mem_insert_self a s)) p
              (hsub (Finset.mem_insert_of_mem hp)) (fun h => ha (h ▸ hp)))
          exact hcop.mul_dvd (hdiv a (Finset.mem_insert_self a s))
            (ih (fun p hp => hsub (Finset.mem_insert_of_mem hp)) (fun p hp => hdiv p (Finset.mem_insert_of_mem hp)))
      refine hprod_dvd (irredSuppK P) Subset.rfl (fun p hp => ?_)
      have hpm := monic_of_mem_irredSuppK hp; have hppr := prime_of_mem_irredSuppK hp
      have h2le : 2 * multK P p ≤ 2 * multK Q p := by
        have hd : p ^ (2 * multK P p) ∣ Q ^ 2 := by
          rw [← heq, mul_comm 2, pow_mul]
          exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd ((pow_dvd_iff_multK_le hpm hppr hPm.ne_zero _).mpr le_rfl) 2) F
        have h1 := (pow_dvd_iff_multK_le hpm hppr (pow_ne_zero 2 hQ) _).mp hd
        rw [sq, multK_mul_eq_36b2b hQ hQ hpm hppr] at h1; omega
      exact (pow_dvd_iff_multK_le hpm hppr hQ _).mpr (by omega)
    obtain ⟨U, hU⟩ := hP_dvd_Q
    refine ⟨U, mul_left_cancel₀ (hPm.pow 2).ne_zero ?_⟩
    rw [heq, hU]; ring

/-! ## Section 3: Moving-`N` Tail Density Bound on `MonicDegK K A` -/

/-- For coprime `(b', h')` with `b'` monic of degree `≤ B`, `2000 * B ≤ A`, `h'.natDegree ≤ A + B + 1`,
and `1 ≤ k₀ ≤ A / 4`, the fraction of `a : MonicDegK K A` with `lambdaTailK K k₀ (b' * a + h') ≠ 0`
is at most `2 * q^(-k₀) + 2 * q^((B + 1 : ℝ)/2 - A/2)`. -/
theorem density_lambdaTailK_ap_le {A B k₀ : ℕ} (_hA4 : 4 ≤ A) (_hBA : 2 * B + 2 ≤ A)
    {b' h' : K[X]} (_hb'm : b'.Monic) (hb'B : b'.natDegree ≤ B) (hcop : IsCoprime b' h')
    (hh'd : h'.natDegree ≤ A + B + 1) :
    letI : Fintype (MonicDegK K A) := fintypeMonicDegK K A
    (((Finset.univ : Finset (MonicDegK K A)).filter
        (fun a => lambdaTailK K k₀ (b' * a.1 + h') ≠ 0)).card : ℝ) / (qK K : ℝ) ^ A ≤
      2 * ((qK K : ℝ) ^ k₀)⁻¹ + 2 * (qK K : ℝ) ^ (((A + B + 1) / 2 : ℕ) : ℝ) / (qK K : ℝ) ^ A := by
  let _ : Fintype (MonicDegK K A) := fintypeMonicDegK K A
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqge2 : (2 : ℝ) ≤ (qK K : ℝ) := qK_cast_ge_two (K := K)
  set D_max := (A + B + 1) / 2
  set Bad := (Finset.univ : Finset (MonicDegK K A)).filter (fun a => lambdaTailK K k₀ (b' * a.1 + h') ≠ 0)
  set D_lo := (monicDegLeFinsetK K D_max).filter (fun d => k₀ < d.natDegree ∧ 2 * d.natDegree ≤ A ∧ IsCoprime b' d)
  set D_hi := (monicDegLeFinsetK K D_max).filter (fun d => k₀ < d.natDegree ∧ A < 2 * d.natDegree ∧ IsCoprime b' d)
  have hcov : Bad ⊆ (D_lo ∪ D_hi).biUnion (fun d =>
      (Finset.univ : Finset (MonicDegK K A)).filter (fun a => d ^ 2 ∣ b' * a.1 + h')) := by
    intro a ha
    have hne := (Finset.mem_filter.mp ha).2
    obtain ⟨_, d, hdm, hdgt, hdle, hd2⟩ := exists_sqDiv_of_lambdaTailK_ne_zero hne
    have hdeg_f : (b' * a.1 + h').natDegree ≤ A + B + 1 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le
        (Polynomial.natDegree_mul_le.trans (by rw [a.2.2]; omega)) hh'd)
    have hd_Dmax : d.natDegree ≤ D_max := hdle.trans (Nat.div_le_div_right hdeg_f)
    have hcop_d : IsCoprime b' d := by
      obtain ⟨u, v, huv⟩ := hcop; obtain ⟨t, ht⟩ := hd2
      exact ⟨u - v * a.1, v * (d * t), by linear_combination huv - v * ht⟩
    have hdmem : d ∈ monicDegLeFinsetK K D_max := mem_monicDegLeFinsetK.mpr ⟨hdm, hd_Dmax⟩
    refine Finset.mem_biUnion.mpr ⟨d, ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hd2⟩⟩
    by_cases hleA : 2 * d.natDegree ≤ A
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hdmem, hdgt, hleA, hcop_d⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hdmem, hdgt, by omega, hcop_d⟩)
  -- Shift `MonicDegK K A` counts to `degreeLT K A`
  have hshift_card : ∀ d : K[X],
      ((Finset.univ : Finset (MonicDegK K A)).filter (fun a => d ^ 2 ∣ b' * a.1 + h')).card =
      (letI : Fintype (Polynomial.degreeLT K A) := fintypeDegreeLTK K A
       ((Finset.univ : Finset (Polynomial.degreeLT K A)).filter
        (fun t => d ^ 2 ∣ b' * t.1 + (b' * Polynomial.X ^ A + h'))).card) := fun d => by
    let _ : Fintype (Polynomial.degreeLT K A) := fintypeDegreeLTK K A
    exact card_monicDegK_ap_pred_eq b' h' (fun f => d ^ 2 ∣ f)
  have hcard_lo : ∀ d ∈ D_lo,
      (((Finset.univ : Finset (MonicDegK K A)).filter (fun a => d ^ 2 ∣ b' * a.1 + h')).card : ℝ) / (qK K : ℝ) ^ A =
      (1 : ℝ) / (qK K : ℝ) ^ (2 * d.natDegree) := fun d hd => by
    obtain ⟨hdmem, _, hleA, hcop_d⟩ := Finset.mem_filter.mp hd
    have hdm := (mem_monicDegLeFinsetK.mp hdmem).1
    rw [hshift_card d]
    have hdeg2 : (d ^ 2).natDegree = 2 * d.natDegree := hdm.natDegree_pow 2
    rw [card_degreeLTK_ap_dvd (hdm.pow 2) hcop_d.pow_right (hdeg2 ▸ hleA), hdeg2]
    push_cast
    rw [show (qK K : ℝ) ^ A = (qK K : ℝ) ^ (A - 2 * d.natDegree) * (qK K : ℝ) ^ (2 * d.natDegree) by
      rw [← pow_add, Nat.sub_add_cancel hleA]]
    field_simp [hqpos.ne']
  have hcard_hi : ∀ d ∈ D_hi,
      (((Finset.univ : Finset (MonicDegK K A)).filter (fun a => d ^ 2 ∣ b' * a.1 + h')).card : ℝ) ≤ 1 := fun d hd => by
    obtain ⟨hdmem, _, hgtA, hcop_d⟩ := Finset.mem_filter.mp hd
    have hdm := (mem_monicDegLeFinsetK.mp hdmem).1
    rw [hshift_card d]
    have hdeg2 : (d ^ 2).natDegree = 2 * d.natDegree := hdm.natDegree_pow 2
    exact_mod_cast card_degreeLTK_ap_dvd_le_one (N := A) (hdm.pow 2) hcop_d.pow_right (hdeg2 ▸ hgtA.le)
  have hsum_lo : (∑ d ∈ D_lo, (1 : ℝ) / (qK K : ℝ) ^ (2 * d.natDegree)) ≤ 2 * ((qK K : ℝ) ^ k₀)⁻¹ := by
    have hsub : D_lo ⊆ (Finset.Icc (k₀ + 1) D_max).biUnion (fun j =>
        letI : Fintype (MonicDegK K j) := fintypeMonicDegK K j
        (Finset.univ : Finset (MonicDegK K j)).image Subtype.val) := fun d hd => by
      obtain ⟨hdmem, hdgt, _, _⟩ := Finset.mem_filter.mp hd
      obtain ⟨hdm, hdle⟩ := mem_monicDegLeFinsetK.mp hdmem
      refine Finset.mem_biUnion.mpr ⟨d.natDegree, Finset.mem_Icc.mpr ⟨by omega, hdle⟩, ?_⟩
      let _ : Fintype (MonicDegK K d.natDegree) := fintypeMonicDegK K d.natDegree
      exact Finset.mem_image.mpr ⟨⟨d, hdm, rfl⟩, Finset.mem_univ _, rfl⟩
    have hdisj : (Finset.Icc (k₀ + 1) D_max : Set ℕ).PairwiseDisjoint (fun j =>
        letI : Fintype (MonicDegK K j) := fintypeMonicDegK K j
        (Finset.univ : Finset (MonicDegK K j)).image Subtype.val) := by
      intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]; intro f hi hj
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi; obtain ⟨b, _, hba⟩ := Finset.mem_image.mp hj
      exact hij (a.2.2.symm.trans ((congrArg Polynomial.natDegree hba).symm.trans b.2.2))
    calc _ ≤ ∑ d ∈ (Finset.Icc (k₀ + 1) D_max).biUnion (fun j =>
              letI : Fintype (MonicDegK K j) := fintypeMonicDegK K j
              (Finset.univ : Finset (MonicDegK K j)).image Subtype.val),
              (1 : ℝ) / (qK K : ℝ) ^ (2 * d.natDegree) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = ∑ j ∈ Finset.Icc (k₀ + 1) D_max, ((qK K : ℝ)⁻¹) ^ j := by
            rw [Finset.sum_biUnion hdisj]
            refine Finset.sum_congr rfl (fun j _ => ?_)
            let _ : Fintype (MonicDegK K j) := fintypeMonicDegK K j
            rw [Finset.sum_image (fun a _ b _ h => Subtype.ext h),
              Finset.sum_congr rfl (fun a _ => by rw [a.2.2]), Finset.sum_const, Finset.card_univ,
              card_monicDegK, nsmul_eq_mul, Nat.cast_pow, two_mul, pow_add, inv_pow]
            field_simp [hqpos.ne']
      _ ≤ ∑ j ∈ Finset.range (D_max + 1), ((qK K : ℝ)⁻¹) ^ (k₀ + 1 + j) := by
            have hinj : ∀ j ∈ Finset.Icc (k₀ + 1) D_max, j - (k₀ + 1) ∈ Finset.range (D_max + 1) :=
              fun j hj => Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hj).2; omega)
            have heq_sub : ∑ j ∈ Finset.Icc (k₀ + 1) D_max, ((qK K : ℝ)⁻¹) ^ j =
                ∑ t ∈ (Finset.Icc (k₀ + 1) D_max).image (fun j => j - (k₀ + 1)), ((qK K : ℝ)⁻¹) ^ (k₀ + 1 + t) := by
              rw [Finset.sum_image (fun a ha b hb h => by
                have := (Finset.mem_Icc.mp ha).1; have := (Finset.mem_Icc.mp hb).1; omega)]
              exact Finset.sum_congr rfl (fun j hj => by congr 1; have := (Finset.mem_Icc.mp hj).1; omega)
            rw [heq_sub]
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) (fun _ _ _ => by positivity)
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht; exact hinj j hj
      _ = ((qK K : ℝ)⁻¹) ^ (k₀ + 1) * ∑ j ∈ Finset.range (D_max + 1), ((qK K : ℝ)⁻¹) ^ j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by rw [pow_add])
      _ ≤ ((qK K : ℝ)⁻¹) ^ (k₀ + 1) * 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc ∑ j ∈ Finset.range (D_max + 1), ((qK K : ℝ)⁻¹) ^ j
                ≤ ∑ j ∈ Finset.range (D_max + 1), (1 / (2 : ℝ)) ^ j := Finset.sum_le_sum (fun j _ =>
                  pow_le_pow_left₀ (by positivity) (by rw [one_div]; exact (inv_le_inv₀ hqpos (by norm_num)).mpr hqge2) j)
              _ = 2 - 2 * (1 / (2 : ℝ)) ^ (D_max + 1) := by rw [geom_sum_eq (by norm_num)]; ring
              _ ≤ 2 := by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (D_max + 1)]
      _ ≤ 2 * ((qK K : ℝ) ^ k₀)⁻¹ := by
            rw [pow_succ, ← inv_pow]
            have hqinv : (qK K : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
            nlinarith [pow_nonneg (inv_nonneg.mpr hqpos.le) k₀]
  have hsum_hi : (D_hi.card : ℝ) ≤ 2 * (qK K : ℝ) ^ (D_max : ℝ) := by
    have hle : D_hi.card ≤ (monicDegLeFinsetK K D_max).card := Finset.card_le_card (Finset.filter_subset _ _)
    have hcard_le : ((monicDegLeFinsetK K D_max).card : ℝ) ≤ 2 * (qK K : ℝ) ^ D_max := by
      have hpart : monicDegLeFinsetK K D_max = (Finset.range (D_max + 1)).biUnion (fun j =>
          letI : Fintype (MonicDegK K j) := fintypeMonicDegK K j
          (Finset.univ : Finset (MonicDegK K j)).image Subtype.val) := by
        ext f; simp only [mem_monicDegLeFinsetK, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hfm, hle'⟩; exact ⟨f.natDegree, by omega, ⟨f, hfm, rfl⟩, rfl⟩
        · rintro ⟨j, hj, ⟨g, hgm, hgd⟩, rfl⟩; exact ⟨hgm, by dsimp only; omega⟩
      have hnat : (monicDegLeFinsetK K D_max).card ≤ ∑ j ∈ Finset.range (D_max + 1), qK K ^ j := by
        rw [hpart]
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun j _ => ?_))
        let _ : Fintype (MonicDegK K j) := fintypeMonicDegK K j
        rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ, card_monicDegK]
      calc ((monicDegLeFinsetK K D_max).card : ℝ)
          ≤ ∑ j ∈ Finset.range (D_max + 1), (qK K : ℝ) ^ j := by exact_mod_cast hnat
        _ = ((qK K : ℝ) ^ (D_max + 1) - 1) / ((qK K : ℝ) - 1) :=
            geom_sum_eq (ne_of_gt (by linarith : (1 : ℝ) < (qK K : ℝ))) (D_max + 1)
        _ ≤ 2 * (qK K : ℝ) ^ D_max := by
            rw [div_le_iff₀ (by linarith : (0 : ℝ) < (qK K : ℝ) - 1), pow_succ]
            have hnn : (0 : ℝ) ≤ (qK K : ℝ) ^ D_max := by positivity
            nlinarith
    rw [Real.rpow_natCast]
    exact (Nat.cast_le.mpr hle).trans hcard_le
  have h1 : (Bad.card : ℝ) ≤
      (∑ d ∈ D_lo, (((Finset.univ : Finset (MonicDegK K A)).filter (fun a => d ^ 2 ∣ b' * a.1 + h')).card : ℝ)) +
      (∑ d ∈ D_hi, (((Finset.univ : Finset (MonicDegK K A)).filter (fun a => d ^ 2 ∣ b' * a.1 + h')).card : ℝ)) := by
    have hnat : Bad.card ≤
        (∑ d ∈ D_lo, ((Finset.univ : Finset (MonicDegK K A)).filter (fun a => d ^ 2 ∣ b' * a.1 + h')).card) +
        (∑ d ∈ D_hi, ((Finset.univ : Finset (MonicDegK K A)).filter (fun a => d ^ 2 ∣ b' * a.1 + h')).card) := by
      have h1' := (Finset.card_le_card hcov).trans Finset.card_biUnion_le
      have hdisj_lh : Disjoint D_lo D_hi := by
        rw [Finset.disjoint_left]; intro d h1' h2'
        have := (Finset.mem_filter.mp h1').2.2.1; have := (Finset.mem_filter.mp h2').2.2.1; omega
      rwa [Finset.sum_union hdisj_lh] at h1'
    exact_mod_cast hnat
  calc (Bad.card : ℝ) / (qK K : ℝ) ^ A
      ≤ (∑ d ∈ D_lo, (((Finset.univ : Finset (MonicDegK K A)).filter (fun a => d ^ 2 ∣ b' * a.1 + h')).card : ℝ) / (qK K : ℝ) ^ A) +
        (∑ d ∈ D_hi, (((Finset.univ : Finset (MonicDegK K A)).filter (fun a => d ^ 2 ∣ b' * a.1 + h')).card : ℝ)) / (qK K : ℝ) ^ A := by
          rw [← Finset.sum_div, ← add_div]; exact div_le_div_of_nonneg_right h1 (by positivity)
    _ ≤ 2 * ((qK K : ℝ) ^ k₀)⁻¹ + (D_hi.card : ℝ) / (qK K : ℝ) ^ A := by
          refine add_le_add ?_ (div_le_div_of_nonneg_right ?_ (by positivity))
          · rw [Finset.sum_congr rfl hcard_lo]; exact hsum_lo
          · exact (Finset.sum_le_sum hcard_hi).trans_eq (by simp)
    _ ≤ 2 * ((qK K : ℝ) ^ k₀)⁻¹ + 2 * (qK K : ℝ) ^ (D_max : ℝ) / (qK K : ℝ) ^ A :=
          add_le_add le_rfl (div_le_div_of_nonneg_right hsum_hi (by positivity))

private theorem sum_monicDegLe_lcm_fBadModK_le (k₀ : ℕ) :
    ∑ p ∈ monicDegLeFinsetK K k₀ ×ˢ monicDegLeFinsetK K k₀,
      ((fBadModK (K := K) (p.1 /ₘ monicGcdK p.1 p.2)) ^ 2 + (fBadModK (K := K) (p.2 /ₘ monicGcdK p.1 p.2)) ^ 2) /
        (qK K : ℝ) ^ (2 * (monicGcdK p.1 p.2 * (p.1 /ₘ monicGcdK p.1 p.2) * (p.2 /ₘ monicGcdK p.1 p.2)).natDegree) ≤
    16 * Real.exp 3 := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  set Dset := monicDegLeFinsetK K k₀
  let φ : K[X] × K[X] → K[X] × K[X] × K[X] := fun p =>
    (monicGcdK p.1 p.2, p.1 /ₘ monicGcdK p.1 p.2, p.2 /ₘ monicGcdK p.1 p.2)
  have hφ_sub : (Dset ×ˢ Dset).image φ ⊆ Dset ×ˢ (Dset ×ˢ Dset) := by
    intro t ht; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    obtain ⟨hd₁m, hd₁le⟩ := mem_monicDegLeFinsetK.mp hp1
    obtain ⟨hd₂m, hd₂le⟩ := mem_monicDegLeFinsetK.mp hp2
    obtain ⟨hgm, hu₁m, hd₁_g, hd₂_g, _⟩ := coprime_quotient_by_monicGcdK (b := p.2) hd₁m
    have hu₂m : (p.2 /ₘ monicGcdK p.1 p.2).Monic := by
      have hlc : p.2.leadingCoeff = (monicGcdK p.1 p.2).leadingCoeff * (p.2 /ₘ monicGcdK p.1 p.2).leadingCoeff := by
        conv_lhs => rw [hd₂_g]; exact Polynomial.leadingCoeff_mul _ _
      rw [hd₂m.leadingCoeff, hgm.leadingCoeff, one_mul] at hlc; exact hlc.symm
    have hgle : (monicGcdK p.1 p.2).natDegree ≤ k₀ :=
      (Polynomial.natDegree_le_of_dvd ⟨p.1 /ₘ monicGcdK p.1 p.2, hd₁_g⟩ hd₁m.ne_zero).trans hd₁le
    have hu1le : (p.1 /ₘ monicGcdK p.1 p.2).natDegree ≤ k₀ :=
      (Polynomial.natDegree_le_of_dvd ⟨monicGcdK p.1 p.2, hd₁_g.trans (mul_comm _ _)⟩ hd₁m.ne_zero).trans hd₁le
    have hu2le : (p.2 /ₘ monicGcdK p.1 p.2).natDegree ≤ k₀ :=
      (Polynomial.natDegree_le_of_dvd ⟨monicGcdK p.1 p.2, hd₂_g.trans (mul_comm _ _)⟩ hd₂m.ne_zero).trans hd₂le
    exact Finset.mem_product.mpr ⟨mem_monicDegLeFinsetK.mpr ⟨hgm, hgle⟩,
      Finset.mem_product.mpr ⟨mem_monicDegLeFinsetK.mpr ⟨hu₁m, hu1le⟩,
        mem_monicDegLeFinsetK.mpr ⟨hu₂m, hu2le⟩⟩⟩
  have hφ_inj : Set.InjOn φ ↑(Dset ×ˢ Dset) := fun p₁ hp₁ p₂ hp₂ heq => by
    have hm1 : p₁.1.Monic := (mem_monicDegLeFinsetK.mp (Finset.mem_product.mp hp₁).1).1
    have hm2 : p₂.1.Monic := (mem_monicDegLeFinsetK.mp (Finset.mem_product.mp hp₂).1).1
    obtain ⟨_, _, h1a, h1b, _⟩ := coprime_quotient_by_monicGcdK (b := p₁.2) hm1
    obtain ⟨_, _, h2a, h2b, _⟩ := coprime_quotient_by_monicGcdK (b := p₂.2) hm2
    have hg : monicGcdK p₁.1 p₁.2 = monicGcdK p₂.1 p₂.2 := congrArg Prod.fst heq
    have hu1 : p₁.1 /ₘ monicGcdK p₁.1 p₁.2 = p₂.1 /ₘ monicGcdK p₂.1 p₂.2 := congrArg (fun x => x.2.1) heq
    have hu2 : p₁.2 /ₘ monicGcdK p₁.1 p₁.2 = p₂.2 /ₘ monicGcdK p₂.1 p₂.2 := congrArg (fun x => x.2.2) heq
    refine Prod.ext ?_ ?_
    · calc p₁.1 = monicGcdK p₁.1 p₁.2 * (p₁.1 /ₘ monicGcdK p₁.1 p₁.2) := h1a
        _ = monicGcdK p₂.1 p₂.2 * (p₂.1 /ₘ monicGcdK p₂.1 p₂.2) := by rw [hu1, hg]
        _ = p₂.1 := h2a.symm
    · calc p₁.2 = monicGcdK p₁.1 p₁.2 * (p₁.2 /ₘ monicGcdK p₁.1 p₁.2) := h1b
        _ = monicGcdK p₂.1 p₂.2 * (p₂.2 /ₘ monicGcdK p₂.1 p₂.2) := by rw [hu2, hg]
        _ = p₂.2 := h2b.symm
  let w : K[X] × K[X] × K[X] → ℝ := fun t =>
    ((fBadModK (K := K) t.2.1) ^ 2 + (fBadModK (K := K) t.2.2) ^ 2) /
      ((qK K : ℝ) ^ (2 * t.1.natDegree) * (qK K : ℝ) ^ (2 * t.2.1.natDegree) * (qK K : ℝ) ^ (2 * t.2.2.natDegree))
  have hsum_eq : (∑ p ∈ Dset ×ˢ Dset,
      ((fBadModK (K := K) (p.1 /ₘ monicGcdK p.1 p.2)) ^ 2 + (fBadModK (K := K) (p.2 /ₘ monicGcdK p.1 p.2)) ^ 2) /
        (qK K : ℝ) ^ (2 * (monicGcdK p.1 p.2 * (p.1 /ₘ monicGcdK p.1 p.2) * (p.2 /ₘ monicGcdK p.1 p.2)).natDegree)) =
      ∑ t ∈ (Dset ×ˢ Dset).image φ, w t := by
    rw [Finset.sum_image hφ_inj]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    have hm1 := (mem_monicDegLeFinsetK.mp (Finset.mem_product.mp hp).1).1
    have hm2 := (mem_monicDegLeFinsetK.mp (Finset.mem_product.mp hp).2).1
    obtain ⟨hgm, hu₁m, _, hd₂_g, _⟩ := coprime_quotient_by_monicGcdK (b := p.2) hm1
    have hu₂m : (p.2 /ₘ monicGcdK p.1 p.2).Monic := by
      have hlc : p.2.leadingCoeff = (monicGcdK p.1 p.2).leadingCoeff * (p.2 /ₘ monicGcdK p.1 p.2).leadingCoeff := by
        conv_lhs => rw [hd₂_g]; exact Polynomial.leadingCoeff_mul _ _
      rw [hm2.leadingCoeff, hgm.leadingCoeff, one_mul] at hlc; exact hlc.symm
    dsimp only [w, φ]
    have hdeg : (monicGcdK p.1 p.2 * (p.1 /ₘ monicGcdK p.1 p.2) * (p.2 /ₘ monicGcdK p.1 p.2)).natDegree =
        (monicGcdK p.1 p.2).natDegree + (p.1 /ₘ monicGcdK p.1 p.2).natDegree + (p.2 /ₘ monicGcdK p.1 p.2).natDegree := by
      rw [Polynomial.natDegree_mul (hgm.mul hu₁m).ne_zero hu₂m.ne_zero, Polynomial.natDegree_mul hgm.ne_zero hu₁m.ne_zero]
    rw [hdeg, show 2 * ((monicGcdK p.1 p.2).natDegree + (p.1 /ₘ monicGcdK p.1 p.2).natDegree + (p.2 /ₘ monicGcdK p.1 p.2).natDegree) =
      2 * (monicGcdK p.1 p.2).natDegree + 2 * (p.1 /ₘ monicGcdK p.1 p.2).natDegree + 2 * (p.2 /ₘ monicGcdK p.1 p.2).natDegree by ring,
      pow_add, pow_add]
  rw [hsum_eq]
  have hS0 := sum_monicDegLe_inv_sq_le (K := K) k₀
  have hS1 := sum_monicDegLe_fBadModK_sq_weighted_le (K := K) k₀
  have hS0_nn : 0 ≤ ∑ d ∈ Dset, (1 : ℝ) / (qK K : ℝ) ^ (2 * d.natDegree) := Finset.sum_nonneg (fun _ _ => by positivity)
  have hS1_nn : 0 ≤ ∑ u ∈ Dset, (fBadModK (K := K) u) ^ 2 / (qK K : ℝ) ^ (2 * u.natDegree) := Finset.sum_nonneg (fun _ _ => by positivity)
  calc ∑ t ∈ (Dset ×ˢ Dset).image φ, w t
      ≤ ∑ t ∈ Dset ×ˢ (Dset ×ˢ Dset), w t :=
        Finset.sum_le_sum_of_subset_of_nonneg hφ_sub (fun _ _ _ => by dsimp only [w]; positivity)
    _ = (∑ g ∈ Dset, (1 : ℝ) / (qK K : ℝ) ^ (2 * g.natDegree)) *
          ((∑ u₁ ∈ Dset, (fBadModK (K := K) u₁) ^ 2 / (qK K : ℝ) ^ (2 * u₁.natDegree)) *
            (∑ u₂ ∈ Dset, (1 : ℝ) / (qK K : ℝ) ^ (2 * u₂.natDegree)) +
           (∑ u₁ ∈ Dset, (1 : ℝ) / (qK K : ℝ) ^ (2 * u₁.natDegree)) *
            (∑ u₂ ∈ Dset, (fBadModK (K := K) u₂) ^ 2 / (qK K : ℝ) ^ (2 * u₂.natDegree))) := by
        rw [Finset.sum_product]
        simp_rw [Finset.sum_product]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun g _ => ?_)
        rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun u₁ _ => ?_)
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun u₂ _ => ?_)
        dsimp only [w]; field_simp [hqpos.ne']
    _ ≤ 2 * (2 * Real.exp 3 * 2 + 2 * (2 * Real.exp 3)) := by
        have ha := mul_le_mul hS1 hS0 hS0_nn (by positivity)
        have hb := mul_le_mul hS0 hS1 hS1_nn (by norm_num)
        exact mul_le_mul hS0 (add_le_add ha hb) (add_nonneg (mul_nonneg hS1_nn hS0_nn) (mul_nonneg hS0_nn hS1_nn)) (by norm_num)
    _ = 16 * Real.exp 3 := by ring

/-! ## Section 4: Unified Off-Diagonal Liouville Correlation Bound -/

set_option maxHeartbeats 1600000 in
/-- Per-pair CRT head bound for `(d₁, d₂) ∈ (monicDegLeFinsetK K k₀)^2` via `Part36b2a`. -/
private theorem offdiag_lambda_head_pair_le
    {A B k₀ A₀_mu : ℕ} {C_mu Ck : ℝ}
    (hCmu_pos : 0 < C_mu) (hCk_pos : 0 < Ck)
    (hB1 : 1 ≤ B) (hBA : 2000 * B ≤ A) (hk0_small : 10000 * k₀ ≤ A)
    (hA0_ge : 2 * A₀_mu + 400 ≤ A) (hk0_le_R : (k₀ : ℝ) ≤ Ck * Real.log (A : ℝ))
    (hmu_bound : ∀ (A' B_max : ℕ), A₀_mu ≤ A' → 1 ≤ B_max → 1000 * B_max ≤ A' →
      ∀ (b₁ b₂ h₁ h₂ : K[X]),
        b₁.Monic → b₂.Monic → b₁.natDegree ≤ B_max → b₂.natDegree ≤ B_max →
        h₁.natDegree ≤ A' + b₁.natDegree + 1 → h₂.natDegree ≤ A' + b₂.natDegree + 1 →
        (∀ U : K[X], b₁ * b₂ * (b₁ * h₂ + b₂ * h₁) ≠ U ^ 2) →
        (∀ V : K[X], Polynomial.X * (b₁ * b₂ * (b₁ * h₂ + b₂ * h₁)) ≠ V ^ 2) →
        letI : Fintype (MonicDegK K A') := fintypeMonicDegK K A'
        |(1 / (qK K : ℝ) ^ A') *
          ∑ a : MonicDegK K A', ((muK (b₁ * a.1 + h₁) * muK (b₂ * a.1 + h₂) : ℤ) : ℝ)| ≤
          C_mu * (fBadModK (K := K) b₁ + fBadModK (K := K) b₂) ^ 2 *
            (((B_max : ℝ) + Real.log (A' : ℝ)) / (A' : ℝ)) ^ 2)
    {b₁ b₂ h g₁ b₁' h₁' g₂ b₂' h₂' d₁ d₂ : K[X]}
    (hb₁m : b₁.Monic) (hb₂m : b₂.Monic) (hb₁'m : b₁'.Monic) (hb₂'m : b₂'.Monic)
    (hb₁_g : b₁ = g₁ * b₁') (hh₁_g : h = g₁ * h₁') (hcop₁' : IsCoprime b₁' h₁')
    (hb₂_g : b₂ = g₂ * b₂') (hh₂_g : h = g₂ * h₂') (hcop₂' : IsCoprime b₂' h₂')
    (hb₁'_deg : b₁'.natDegree + g₁.natDegree = B) (hb₂'_deg : b₂'.natDegree + g₂.natDegree = B)
    (hh₁'_deg : h₁'.natDegree ≤ A + b₁'.natDegree + 1) (hh₂'_deg : h₂'.natDegree ≤ A + b₂'.natDegree + 1)
    (hnd1 : ∀ U : K[X], b₁ * b₂ * (b₁ + b₂) * h ≠ U ^ 2)
    (hnd2 : ∀ V : K[X], Polynomial.X * (b₁ * b₂ * (b₁ + b₂) * h) ≠ V ^ 2)
    (hd₁ : d₁ ∈ monicDegLeFinsetK K k₀) (hd₂ : d₂ ∈ monicDegLeFinsetK K k₀) :
    letI : Fintype (MonicDegK K A) := fintypeMonicDegK K A
    |(1 / (qK K : ℝ) ^ A) * ∑ a : MonicDegK K A,
      (((if d₁ ^ 2 ∣ b₁' * a.1 + h₁' then muK ((b₁' * a.1 + h₁') /ₘ d₁ ^ 2) else 0) *
        (if d₂ ^ 2 ∣ b₂' * a.1 + h₂' then muK ((b₂' * a.1 + h₂') /ₘ d₂ ^ 2) else 0) : ℤ) : ℝ)| ≤
    (1 / (qK K : ℝ) ^ (2 * (monicGcdK d₁ d₂ * (d₁ /ₘ monicGcdK d₁ d₂) * (d₂ /ₘ monicGcdK d₁ d₂)).natDegree)) *
      (8 * C_mu * (2 * Ck + 1) ^ 2 * (fBadModK (K := K) b₁ + fBadModK (K := K) b₂) ^ 2 *
        ((fBadModK (K := K) (d₁ /ₘ monicGcdK d₁ d₂)) ^ 2 + (fBadModK (K := K) (d₂ /ₘ monicGcdK d₁ d₂)) ^ 2) *
        (((B : ℝ) + Real.log (A : ℝ)) / (A : ℝ)) ^ 2) := by
  let _ : Fintype (MonicDegK K A) := fintypeMonicDegK K A
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
  set Ftot : ℝ := fBadModK (K := K) b₁ + fBadModK (K := K) b₂
  obtain ⟨hd₁m, hd₁le⟩ := mem_monicDegLeFinsetK.mp hd₁
  obtain ⟨hd₂m, hd₂le⟩ := mem_monicDegLeFinsetK.mp hd₂
  obtain ⟨hgm, hu₁m, hd₁_g, hd₂_g, hcop_u⟩ := coprime_quotient_by_monicGcdK (b := d₂) hd₁m
  set g := monicGcdK d₁ d₂; set u₁ := d₁ /ₘ g; set u₂ := d₂ /ₘ g
  have hu₂m : u₂.Monic := by
    have hlc : d₂.leadingCoeff = g.leadingCoeff * u₂.leadingCoeff := by
      conv_lhs => rw [hd₂_g]; exact Polynomial.leadingCoeff_mul _ _
    rw [hd₂m.leadingCoeff, hgm.leadingCoeff, one_mul] at hlc; exact hlc.symm
  set D := g * u₁ * u₂
  have hDm : D.Monic := (hgm.mul hu₁m).mul hu₂m
  have hD_eq1 : D = d₁ * u₂ := by dsimp only [D]; rw [hd₁_g]
  have hD_eq2 : D = d₂ * u₁ := by dsimp only [D]; rw [hd₂_g]; ring
  have hu₁_le : u₁.natDegree ≤ k₀ :=
    (Polynomial.natDegree_le_of_dvd ⟨g, hd₁_g.trans (mul_comm _ _)⟩ hd₁m.ne_zero).trans hd₁le
  have hu₂_le : u₂.natDegree ≤ k₀ :=
    (Polynomial.natDegree_le_of_dvd ⟨g, hd₂_g.trans (mul_comm _ _)⟩ hd₂m.ne_zero).trans hd₂le
  have hD_deg : D.natDegree ≤ 2 * k₀ := by
    rw [hD_eq1, Polynomial.natDegree_mul hd₁m.ne_zero hu₂m.ne_zero]; omega
  set S_pair := (Finset.univ : Finset (MonicDegK K A)).filter
    (fun a => d₁ ^ 2 ∣ b₁' * a.1 + h₁' ∧ d₂ ^ 2 ∣ b₂' * a.1 + h₂')
  have hsum_filt : (∑ a : MonicDegK K A,
      (((if d₁ ^ 2 ∣ b₁' * a.1 + h₁' then muK ((b₁' * a.1 + h₁') /ₘ d₁ ^ 2) else 0) *
        (if d₂ ^ 2 ∣ b₂' * a.1 + h₂' then muK ((b₂' * a.1 + h₂') /ₘ d₂ ^ 2) else 0) : ℤ) : ℝ)) =
      ∑ a ∈ S_pair, ((muK ((b₁' * a.1 + h₁') /ₘ d₁ ^ 2) * muK ((b₂' * a.1 + h₂') /ₘ d₂ ^ 2) : ℤ) : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : MonicDegK K A => d₁ ^ 2 ∣ b₁' * a.1 + h₁' ∧ d₂ ^ 2 ∣ b₂' * a.1 + h₂')]
    have h1 : (∑ a ∈ S_pair, (((if d₁ ^ 2 ∣ b₁' * a.1 + h₁' then muK ((b₁' * a.1 + h₁') /ₘ d₁ ^ 2) else 0) *
        (if d₂ ^ 2 ∣ b₂' * a.1 + h₂' then muK ((b₂' * a.1 + h₂') /ₘ d₂ ^ 2) else 0) : ℤ) : ℝ)) =
        ∑ a ∈ S_pair, ((muK ((b₁' * a.1 + h₁') /ₘ d₁ ^ 2) * muK ((b₂' * a.1 + h₂') /ₘ d₂ ^ 2) : ℤ) : ℝ) :=
      Finset.sum_congr rfl (fun a ha => by
        have ⟨h1', h2'⟩ := (Finset.mem_filter.mp ha).2
        rw [ite_eq_left h1', ite_eq_left h2'])
    have h2 : (∑ a ∈ Finset.univ.filter (fun a : MonicDegK K A => ¬ (d₁ ^ 2 ∣ b₁' * a.1 + h₁' ∧ d₂ ^ 2 ∣ b₂' * a.1 + h₂')),
        (((if d₁ ^ 2 ∣ b₁' * a.1 + h₁' then muK ((b₁' * a.1 + h₁') /ₘ d₁ ^ 2) else 0) *
          (if d₂ ^ 2 ∣ b₂' * a.1 + h₂' then muK ((b₂' * a.1 + h₂') /ₘ d₂ ^ 2) else 0) : ℤ) : ℝ)) = 0 :=
      Finset.sum_eq_zero (fun a ha => by
        have hnot := (Finset.mem_filter.mp ha).2
        by_cases h1' : d₁ ^ 2 ∣ b₁' * a.1 + h₁'
        · have h2' : ¬ (d₂ ^ 2 ∣ b₂' * a.1 + h₂') := fun h => hnot ⟨h1', h⟩
          simp [ite_eq_right h2']
        · simp [ite_eq_right h1'])
    change (∑ a ∈ S_pair, _) + _ = _; rw [h1, h2, add_zero]
  rw [hsum_filt]
  by_cases hemp : S_pair = ∅
  · rw [hemp, Finset.sum_empty, mul_zero, abs_zero]; positivity
  · obtain ⟨a_star, ha_star⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    obtain ⟨hstar1, hstar2⟩ := (Finset.mem_filter.mp ha_star).2
    have hcop_b1d1 : IsCoprime b₁' d₁ := by
      obtain ⟨u, v, huv⟩ := hcop₁'; obtain ⟨t, ht⟩ := hstar1
      exact ⟨u - v * a_star.1, v * (d₁ * t), by linear_combination huv - v * ht⟩
    have hcop_b2d2 : IsCoprime b₂' d₂ := by
      obtain ⟨u, v, huv⟩ := hcop₂'; obtain ⟨t, ht⟩ := hstar2
      exact ⟨u - v * a_star.1, v * (d₂ * t), by linear_combination huv - v * ht⟩
    set r₀ := a_star.1 %ₘ D ^ 2
    have hD2m : (D ^ 2).Monic := hDm.pow 2
    have hD2deg : (D ^ 2).natDegree = 2 * D.natDegree := hDm.natDegree_pow 2
    have hr0_deg_lt : r₀.degree < (2 * D.natDegree : ℕ) := by
      rw [← hD2deg, ← Polynomial.degree_eq_natDegree hD2m.ne_zero]
      exact Polynomial.degree_modByMonic_lt a_star.1 hD2m
    have hD2_diff : D ^ 2 ∣ a_star.1 - r₀ := ⟨a_star.1 /ₘ D ^ 2, by
      have h1 := Polynomial.modByMonic_add_div a_star.1 (D ^ 2)
      dsimp only [r₀]; linear_combination -h1⟩
    have hd1_r0 : d₁ ^ 2 ∣ b₁' * r₀ + h₁' := by
      have hdiff : d₁ ^ 2 ∣ (b₁' * a_star.1 + h₁') - (b₁' * r₀ + h₁') := by
        rw [show (b₁' * a_star.1 + h₁') - (b₁' * r₀ + h₁') = b₁' * (a_star.1 - r₀) by ring]
        exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow_of_dvd ⟨u₂, hD_eq1⟩ 2) hD2_diff) b₁'
      have := dvd_sub hstar1 hdiff; rwa [sub_sub_cancel] at this
    have hd2_r0 : d₂ ^ 2 ∣ b₂' * r₀ + h₂' := by
      have hdiff : d₂ ^ 2 ∣ (b₂' * a_star.1 + h₂') - (b₂' * r₀ + h₂') := by
        rw [show (b₂' * a_star.1 + h₂') - (b₂' * r₀ + h₂') = b₂' * (a_star.1 - r₀) by ring]
        exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow_of_dvd ⟨u₁, hD_eq2⟩ 2) hD2_diff) b₂'
      have := dvd_sub hstar2 hdiff; rwa [sub_sub_cancel] at this
    have hcrt_iff : ∀ a : K[X], (d₁ ^ 2 ∣ b₁' * a + h₁' ∧ d₂ ^ 2 ∣ b₂' * a + h₂') ↔ D ^ 2 ∣ a - r₀ := fun a => by
      constructor
      · rintro ⟨h1, h2⟩
        have ha1 : d₁ ^ 2 ∣ a - r₀ := hcop_b1d1.pow_right.symm.dvd_of_dvd_mul_left (by
          rw [show b₁' * (a - r₀) = (b₁' * a + h₁') - (b₁' * r₀ + h₁') by ring]; exact dvd_sub h1 hd1_r0)
        have ha2 : d₂ ^ 2 ∣ a - r₀ := hcop_b2d2.pow_right.symm.dvd_of_dvd_mul_left (by
          rw [show b₂' * (a - r₀) = (b₂' * a + h₂') - (b₂' * r₀ + h₂') by ring]; exact dvd_sub h2 hd2_r0)
        rw [hd₁_g, mul_pow] at ha1; rw [hd₂_g, mul_pow] at ha2
        obtain ⟨q1, hq1⟩ := ha1
        have hu1_y : u₁ ^ 2 ∣ u₁ ^ 2 * q1 := dvd_mul_right _ _
        have hu2_y : u₂ ^ 2 ∣ u₁ ^ 2 * q1 := by
          have hmul : g ^ 2 * u₂ ^ 2 ∣ g ^ 2 * (u₁ ^ 2 * q1) := by rw [← mul_assoc, ← hq1]; exact ha2
          exact (mul_dvd_mul_iff_left (hgm.pow 2).ne_zero).mp hmul
        have hu12 : u₁ ^ 2 * u₂ ^ 2 ∣ u₁ ^ 2 * q1 := (hcop_u.pow_left.pow_right).mul_dvd hu1_y hu2_y
        obtain ⟨t, ht⟩ := hu12
        exact ⟨t, by rw [hq1, mul_assoc, ht]; dsimp only [D]; ring⟩
      · intro hD2
        constructor
        · have h1 : d₁ ^ 2 ∣ b₁' * (a - r₀) :=
            dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow_of_dvd ⟨u₂, hD_eq1⟩ 2) hD2) b₁'
          have := dvd_add h1 hd1_r0
          rwa [show b₁' * (a - r₀) + (b₁' * r₀ + h₁') = b₁' * a + h₁' by ring] at this
        · have h2 : d₂ ^ 2 ∣ b₂' * (a - r₀) :=
            dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow_of_dvd ⟨u₁, hD_eq2⟩ 2) hD2) b₂'
          have := dvd_add h2 hd2_r0
          rwa [show b₂' * (a - r₀) + (b₂' * r₀ + h₂') = b₂' * a + h₂' by ring] at this
    set A' := A - 2 * D.natDegree
    have hA'_ge : A₀_mu ≤ A' := by dsimp only [A']; omega
    let _ : Fintype (MonicDegK K A') := fintypeMonicDegK K A'
    set btilde₁ := b₁' * u₂ ^ 2
    set btilde₂ := b₂' * u₁ ^ 2
    set htilde₁ := (b₁' * r₀ + h₁') /ₘ d₁ ^ 2
    set htilde₂ := (b₂' * r₀ + h₂') /ₘ d₂ ^ 2
    have hht1_eq : d₁ ^ 2 * htilde₁ = b₁' * r₀ + h₁' := by
      have h1 := Polynomial.modByMonic_add_div (b₁' * r₀ + h₁') (d₁ ^ 2)
      rw [(Polynomial.modByMonic_eq_zero_iff_dvd (hd₁m.pow 2)).mpr hd1_r0, zero_add] at h1; exact h1
    have hht2_eq : d₂ ^ 2 * htilde₂ = b₂' * r₀ + h₂' := by
      have h1 := Polynomial.modByMonic_add_div (b₂' * r₀ + h₂') (d₂ ^ 2)
      rw [(Polynomial.modByMonic_eq_zero_iff_dvd (hd₂m.pow 2)).mpr hd2_r0, zero_add] at h1; exact h1
    have hbij_sum : (∑ a ∈ S_pair, ((muK ((b₁' * a.1 + h₁') /ₘ d₁ ^ 2) * muK ((b₂' * a.1 + h₂') /ₘ d₂ ^ 2) : ℤ) : ℝ)) =
        ∑ G : MonicDegK K A', ((muK (btilde₁ * G.1 + htilde₁) * muK (btilde₂ * G.1 + htilde₂) : ℤ) : ℝ) := by
      symm
      refine Finset.sum_bij (fun (G : MonicDegK K A') _ =>
          (⟨D ^ 2 * G.1 + r₀, by
            have hDGm : (D ^ 2 * G.1).Monic := hD2m.mul G.2.1
            have hDGd : (D ^ 2 * G.1).natDegree = A := by
              rw [Polynomial.natDegree_mul hD2m.ne_zero G.2.1.ne_zero, hD2deg, G.2.2]; dsimp only [A']; omega
            have hlt : r₀.degree < (D ^ 2 * G.1).degree := by
              rw [Polynomial.degree_eq_natDegree hDGm.ne_zero, hDGd]
              exact hr0_deg_lt.trans (WithBot.coe_lt_coe.mpr (by omega : 2 * D.natDegree < A))
            exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff_add_of_degree_lt' hlt, hDGm.leadingCoeff],
              by rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, hDGd]⟩⟩ : MonicDegK K A))
        ?_ ?_ ?_ ?_
      · intro G _; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcrt_iff _).mpr ⟨G.1, by ring⟩⟩
      · intro G₁ _ G₂ _ heq
        have hval : D ^ 2 * G₁.1 + r₀ = D ^ 2 * G₂.1 + r₀ := congrArg Subtype.val heq
        exact Subtype.ext (mul_left_cancel₀ hD2m.ne_zero (add_right_cancel hval))
      · intro a ha
        obtain ⟨G_poly, hG_eq⟩ := (hcrt_iff a.1).mp (Finset.mem_filter.mp ha).2
        have ha_eq : a.1 = D ^ 2 * G_poly + r₀ := by linear_combination hG_eq
        have hG0 : G_poly ≠ 0 := fun h0 => by
          rw [h0, mul_zero, zero_add] at ha_eq
          have hdegA : a.1.degree = (A : ℕ) := by rw [Polynomial.degree_eq_natDegree a.2.1.ne_zero, a.2.2]
          rw [ha_eq] at hdegA
          rw [hdegA] at hr0_deg_lt
          have : A < 2 * D.natDegree := WithBot.coe_lt_coe.mp hr0_deg_lt
          omega
        have hDG_deg : (D ^ 2 * G_poly).natDegree = 2 * D.natDegree + G_poly.natDegree := by
          rw [Polynomial.natDegree_mul hD2m.ne_zero hG0, hD2deg]
        have hlt_r : r₀.degree < (D ^ 2 * G_poly).degree := by
          rw [Polynomial.degree_eq_natDegree (mul_ne_zero hD2m.ne_zero hG0), hDG_deg]
          exact hr0_deg_lt.trans_le (WithBot.coe_le_coe.mpr (Nat.le_add_right _ _))
        have hG_deg : G_poly.natDegree = A' := by
          have h1 : a.1.natDegree = (D ^ 2 * G_poly).natDegree := by
            rw [ha_eq, Polynomial.natDegree_add_eq_left_of_degree_lt hlt_r]
          rw [a.2.2, hDG_deg] at h1; dsimp only [A']; omega
        have hG_mon : G_poly.Monic := by
          have h1 : a.1.leadingCoeff = (D ^ 2 * G_poly).leadingCoeff := by
            rw [ha_eq, Polynomial.leadingCoeff_add_of_degree_lt' hlt_r]
          rw [a.2.1.leadingCoeff, Polynomial.leadingCoeff_mul, hD2m.leadingCoeff, one_mul] at h1
          exact h1.symm
        exact ⟨⟨G_poly, hG_mon, hG_deg⟩, Finset.mem_univ _, Subtype.ext ha_eq.symm⟩
      · intro G _
        have hq1 : (b₁' * (D ^ 2 * G.1 + r₀) + h₁') /ₘ d₁ ^ 2 = btilde₁ * G.1 + htilde₁ := by
          have hdvd1 : d₁ ^ 2 ∣ b₁' * (D ^ 2 * G.1 + r₀) + h₁' := ((hcrt_iff _).mpr ⟨G.1, by ring⟩).1
          have h1 := Polynomial.modByMonic_add_div (b₁' * (D ^ 2 * G.1 + r₀) + h₁') (d₁ ^ 2)
          rw [(Polynomial.modByMonic_eq_zero_iff_dvd (hd₁m.pow 2)).mpr hdvd1, zero_add] at h1
          refine mul_left_cancel₀ (hd₁m.pow 2).ne_zero (h1.trans ?_)
          dsimp only [btilde₁]; rw [hD_eq1, mul_pow]; linear_combination -hht1_eq
        have hq2 : (b₂' * (D ^ 2 * G.1 + r₀) + h₂') /ₘ d₂ ^ 2 = btilde₂ * G.1 + htilde₂ := by
          have hdvd2 : d₂ ^ 2 ∣ b₂' * (D ^ 2 * G.1 + r₀) + h₂' := ((hcrt_iff _).mpr ⟨G.1, by ring⟩).2
          have h2 := Polynomial.modByMonic_add_div (b₂' * (D ^ 2 * G.1 + r₀) + h₂') (d₂ ^ 2)
          rw [(Polynomial.modByMonic_eq_zero_iff_dvd (hd₂m.pow 2)).mpr hdvd2, zero_add] at h2
          refine mul_left_cancel₀ (hd₂m.pow 2).ne_zero (h2.trans ?_)
          dsimp only [btilde₂]; rw [hD_eq2, mul_pow]; linear_combination -hht2_eq
        rw [hq1, hq2]
    rw [hbij_sum]
    have hbt1m : btilde₁.Monic := hb₁'m.mul (hu₂m.pow 2)
    have hbt2m : btilde₂.Monic := hb₂'m.mul (hu₁m.pow 2)
    have hbt1d : btilde₁.natDegree = b₁'.natDegree + 2 * u₂.natDegree := by
      dsimp only [btilde₁]; rw [Polynomial.natDegree_mul hb₁'m.ne_zero (hu₂m.pow 2).ne_zero, hu₂m.natDegree_pow 2]
    have hbt2d : btilde₂.natDegree = b₂'.natDegree + 2 * u₁.natDegree := by
      dsimp only [btilde₂]; rw [Polynomial.natDegree_mul hb₂'m.ne_zero (hu₁m.pow 2).ne_zero, hu₁m.natDegree_pow 2]
    set B_max' := B + 2 * k₀
    have hht1_deg : htilde₁.natDegree ≤ A' + btilde₁.natDegree + 1 := by
      by_cases h0 : htilde₁ = 0
      · simp [h0]
      · have hsum_deg : 2 * d₁.natDegree + htilde₁.natDegree = (b₁' * r₀ + h₁').natDegree := by
          rw [← hht1_eq, Polynomial.natDegree_mul (hd₁m.pow 2).ne_zero h0, hd₁m.natDegree_pow 2]
        have hr0_nat : r₀.natDegree ≤ 2 * D.natDegree := by
          by_cases hr : r₀ = 0
          · simp [hr]
          · rw [Polynomial.degree_eq_natDegree hr] at hr0_deg_lt; exact (WithBot.coe_lt_coe.mp hr0_deg_lt).le
        have hbr_deg : (b₁' * r₀ + h₁').natDegree ≤ A + b₁'.natDegree + 1 :=
          (Polynomial.natDegree_add_le _ _).trans (max_le
            (Polynomial.natDegree_mul_le.trans (by omega)) hh₁'_deg)
        have hD_d1 : D.natDegree = d₁.natDegree + u₂.natDegree := by
          rw [hD_eq1, Polynomial.natDegree_mul hd₁m.ne_zero hu₂m.ne_zero]
        dsimp only [A']; omega
    have hht2_deg : htilde₂.natDegree ≤ A' + btilde₂.natDegree + 1 := by
      by_cases h0 : htilde₂ = 0
      · simp [h0]
      · have hsum_deg : 2 * d₂.natDegree + htilde₂.natDegree = (b₂' * r₀ + h₂').natDegree := by
          rw [← hht2_eq, Polynomial.natDegree_mul (hd₂m.pow 2).ne_zero h0, hd₂m.natDegree_pow 2]
        have hr0_nat : r₀.natDegree ≤ 2 * D.natDegree := by
          by_cases hr : r₀ = 0
          · simp [hr]
          · rw [Polynomial.degree_eq_natDegree hr] at hr0_deg_lt; exact (WithBot.coe_lt_coe.mp hr0_deg_lt).le
        have hbr_deg : (b₂' * r₀ + h₂').natDegree ≤ A + b₂'.natDegree + 1 :=
          (Polynomial.natDegree_add_le _ _).trans (max_le
            (Polynomial.natDegree_mul_le.trans (by omega)) hh₂'_deg)
        have hD_d2 : D.natDegree = d₂.natDegree + u₁.natDegree := by
          rw [hD_eq2, Polynomial.natDegree_mul hd₂m.ne_zero hu₁m.ne_zero]
        dsimp only [A']; omega
    have hdet_id : (g₁ * g₂ * d₁ * d₂) ^ 2 * (btilde₁ * btilde₂ * (btilde₁ * htilde₂ + btilde₂ * htilde₁)) =
        (u₁ * u₂ * D) ^ 2 * (b₁ * b₂ * (b₁ + b₂) * h) := by
      have hmid : d₁ ^ 2 * d₂ ^ 2 * (btilde₁ * htilde₂ + btilde₂ * htilde₁) =
          D ^ 2 * (b₁' * h₂' + b₂' * h₁') := by
        have h1 : d₁ ^ 2 * d₂ ^ 2 * (btilde₁ * htilde₂ + btilde₂ * htilde₁) =
            (d₁ * u₂) ^ 2 * b₁' * (d₂ ^ 2 * htilde₂) + (d₂ * u₁) ^ 2 * b₂' * (d₁ ^ 2 * htilde₁) := by
          dsimp only [btilde₁, btilde₂]; ring
        rw [h1, ← hD_eq1, ← hD_eq2, hht1_eq, hht2_eq]
        have h2z : (2 : K[X]) = 0 := two_eq_zero_polyK
        linear_combination (D ^ 2 * b₁' * b₂' * r₀) * h2z
      have hg_part : (g₁ * g₂) * (b₁' * h₂' + b₂' * h₁') = (b₁ + b₂) * h := by
        calc (g₁ * g₂) * (b₁' * h₂' + b₂' * h₁')
            = (g₁ * b₁') * (g₂ * h₂') + (g₂ * b₂') * (g₁ * h₁') := by ring
          _ = b₁ * h + b₂ * h := by rw [← hb₁_g, ← hb₂_g, ← hh₁_g, ← hh₂_g]
          _ = (b₁ + b₂) * h := by ring
      calc (g₁ * g₂ * d₁ * d₂) ^ 2 * (btilde₁ * btilde₂ * (btilde₁ * htilde₂ + btilde₂ * htilde₁))
          = (g₁ * g₂) * ((g₁ * b₁') * (g₂ * b₂') * (u₁ * u₂) ^ 2) *
              (d₁ ^ 2 * d₂ ^ 2 * (btilde₁ * htilde₂ + btilde₂ * htilde₁)) := by
            dsimp only [btilde₁, btilde₂]; ring
        _ = (g₁ * g₂) * (b₁ * b₂ * (u₁ * u₂) ^ 2) * (D ^ 2 * (b₁' * h₂' + b₂' * h₁')) := by
            rw [← hb₁_g, ← hb₂_g, hmid]
        _ = (u₁ * u₂ * D) ^ 2 * (b₁ * b₂ * ((g₁ * g₂) * (b₁' * h₂' + b₂' * h₁'))) := by ring
        _ = (u₁ * u₂ * D) ^ 2 * (b₁ * b₂ * (b₁ + b₂) * h) := by rw [hg_part]; ring
    have hnd1' : ∀ U : K[X], btilde₁ * btilde₂ * (btilde₁ * htilde₂ + btilde₂ * htilde₁) ≠ U ^ 2 := fun U hU => by
      have hsq : (u₁ * u₂ * D) ^ 2 * (b₁ * b₂ * (b₁ + b₂) * h) = (g₁ * g₂ * d₁ * d₂ * U) ^ 2 := by
        rw [← hdet_id, hU]; ring
      obtain ⟨U₀, hU₀⟩ := exists_sq_of_sq_mul_eq_sq ((hu₁m.mul hu₂m).mul hDm) hsq
      exact hnd1 U₀ hU₀
    have hnd2' : ∀ V : K[X], Polynomial.X * (btilde₁ * btilde₂ * (btilde₁ * htilde₂ + btilde₂ * htilde₁)) ≠ V ^ 2 := fun V hV => by
      have hsq : (u₁ * u₂ * D) ^ 2 * (Polynomial.X * (b₁ * b₂ * (b₁ + b₂) * h)) = (g₁ * g₂ * d₁ * d₂ * V) ^ 2 := by
        have h1 : (u₁ * u₂ * D) ^ 2 * (Polynomial.X * (b₁ * b₂ * (b₁ + b₂) * h)) =
            Polynomial.X * ((u₁ * u₂ * D) ^ 2 * (b₁ * b₂ * (b₁ + b₂) * h)) := by ring
        rw [h1, ← hdet_id]
        calc Polynomial.X * ((g₁ * g₂ * d₁ * d₂) ^ 2 * (btilde₁ * btilde₂ * (btilde₁ * htilde₂ + btilde₂ * htilde₁)))
            = (g₁ * g₂ * d₁ * d₂) ^ 2 * (Polynomial.X * (btilde₁ * btilde₂ * (btilde₁ * htilde₂ + btilde₂ * htilde₁))) := by ring
          _ = (g₁ * g₂ * d₁ * d₂) ^ 2 * V ^ 2 := by rw [hV]
          _ = (g₁ * g₂ * d₁ * d₂ * V) ^ 2 := by ring
      obtain ⟨V₀, hV₀⟩ := exists_sq_of_sq_mul_eq_sq ((hu₁m.mul hu₂m).mul hDm) hsq
      exact hnd2 V₀ hV₀
    have hmu_app := hmu_bound A' B_max' hA'_ge (by omega) (by dsimp only [A', B_max']; omega)
      btilde₁ btilde₂ htilde₁ htilde₂ hbt1m hbt2m (by dsimp only [B_max']; omega) (by dsimp only [B_max']; omega)
      hht1_deg hht2_deg hnd1' hnd2'
    have hfB_le : (fBadModK (K := K) btilde₁ + fBadModK (K := K) btilde₂) ^ 2 ≤
        2 * Ftot ^ 2 * ((fBadModK (K := K) u₁) ^ 2 + (fBadModK (K := K) u₂) ^ 2) := by
      have h1 : fBadModK (K := K) btilde₁ ≤ fBadModK (K := K) b₁ * fBadModK (K := K) u₂ := by
        dsimp only [btilde₁]
        refine (fBadModK_mul_le hb₁'m.ne_zero (hu₂m.pow 2).ne_zero).trans ?_
        rw [fBadModK_sq_eq u₂]
        exact mul_le_mul_of_nonneg_right (fBadModK_le_of_dvd hb₁m.ne_zero ⟨g₁, hb₁_g.trans (mul_comm _ _)⟩) (fBadModK_pos u₂).le
      have h2 : fBadModK (K := K) btilde₂ ≤ fBadModK (K := K) b₂ * fBadModK (K := K) u₁ := by
        dsimp only [btilde₂]
        refine (fBadModK_mul_le hb₂'m.ne_zero (hu₁m.pow 2).ne_zero).trans ?_
        rw [fBadModK_sq_eq u₁]
        exact mul_le_mul_of_nonneg_right (fBadModK_le_of_dvd hb₂m.ne_zero ⟨g₂, hb₂_g.trans (mul_comm _ _)⟩) (fBadModK_pos u₁).le
      have hsum : fBadModK (K := K) btilde₁ + fBadModK (K := K) btilde₂ ≤
          Ftot * (fBadModK (K := K) u₁ + fBadModK (K := K) u₂) := by
        dsimp only [Ftot]
        nlinarith [fBadModK_pos (K := K) b₁, fBadModK_pos (K := K) b₂, fBadModK_pos (K := K) u₁, fBadModK_pos (K := K) u₂]
      have hsq := pow_le_pow_left₀ (add_nonneg (fBadModK_pos (K := K) btilde₁).le (fBadModK_pos (K := K) btilde₂).le) hsum 2
      have h2ab : (fBadModK (K := K) u₁ + fBadModK (K := K) u₂) ^ 2 ≤
          2 * ((fBadModK (K := K) u₁) ^ 2 + (fBadModK (K := K) u₂) ^ 2) := by
        nlinarith [sq_nonneg (fBadModK (K := K) u₁ - fBadModK (K := K) u₂)]
      calc (fBadModK (K := K) btilde₁ + fBadModK (K := K) btilde₂) ^ 2
          ≤ Ftot ^ 2 * (fBadModK (K := K) u₁ + fBadModK (K := K) u₂) ^ 2 := by rw [mul_pow] at hsq; exact hsq
        _ ≤ Ftot ^ 2 * (2 * ((fBadModK (K := K) u₁) ^ 2 + (fBadModK (K := K) u₂) ^ 2)) :=
            mul_le_mul_of_nonneg_left h2ab (sq_nonneg _)
        _ = _ := by ring
    have hfrac_le : (((B_max' : ℝ) + Real.log (A' : ℝ)) / (A' : ℝ)) ^ 2 ≤
        4 * (2 * Ck + 1) ^ 2 * (((B : ℝ) + Real.log (A : ℝ)) / (A : ℝ)) ^ 2 := by
      have hA'_pos : (0 : ℝ) < (A' : ℝ) := by exact_mod_cast (by dsimp only [A']; omega : 0 < A')
      have hA_le_2A' : (A : ℝ) ≤ 2 * (A' : ℝ) := by exact_mod_cast (by dsimp only [A']; omega : A ≤ 2 * A')
      have hlogA'_le : Real.log (A' : ℝ) ≤ Real.log (A : ℝ) :=
        Real.log_le_log hA'_pos (by exact_mod_cast (by dsimp only [A']; omega : A' ≤ A))
      have hlogA'_nn : 0 ≤ Real.log (A' : ℝ) := Real.log_nonneg (by exact_mod_cast (by dsimp only [A']; omega : 1 ≤ A'))
      have hnum_le : (B_max' : ℝ) + Real.log (A' : ℝ) ≤ (2 * Ck + 1) * ((B : ℝ) + Real.log (A : ℝ)) := by
        dsimp only [B_max']; push_cast; nlinarith [show (0 : ℝ) ≤ (B : ℝ) by positivity]
      have hdiv : ((B_max' : ℝ) + Real.log (A' : ℝ)) / (A' : ℝ) ≤
          (2 * (2 * Ck + 1)) * (((B : ℝ) + Real.log (A : ℝ)) / (A : ℝ)) := by
        rw [← mul_div_assoc, div_le_div_iff₀ hA'_pos hA_pos]
        have h1 := mul_le_mul hnum_le hA_le_2A' hA_pos.le (by positivity)
        linarith
      have hsq := pow_le_pow_left₀ (div_nonneg (by positivity) hA'_pos.le) hdiv 2
      calc _ ≤ (2 * (2 * Ck + 1) * (((B : ℝ) + Real.log (A : ℝ)) / (A : ℝ))) ^ 2 := hsq
        _ = 4 * (2 * Ck + 1) ^ 2 * (((B : ℝ) + Real.log (A : ℝ)) / (A : ℝ)) ^ 2 := by ring
    have hscale : (1 / (qK K : ℝ) ^ A) =
        (1 / (qK K : ℝ) ^ (2 * D.natDegree)) * (1 / (qK K : ℝ) ^ A') := by
      have hpow : (qK K : ℝ) ^ A = (qK K : ℝ) ^ (2 * D.natDegree) * (qK K : ℝ) ^ A' := by
        rw [← pow_add]; congr 1; dsimp only [A']; omega
      rw [hpow]; ring
    rw [hscale, mul_assoc, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (qK K : ℝ) ^ (2 * D.natDegree))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc _ ≤ C_mu * (fBadModK (K := K) btilde₁ + fBadModK (K := K) btilde₂) ^ 2 *
            (((B_max' : ℝ) + Real.log (A' : ℝ)) / (A' : ℝ)) ^ 2 := hmu_app
      _ ≤ C_mu * (2 * Ftot ^ 2 * ((fBadModK (K := K) u₁) ^ 2 + (fBadModK (K := K) u₂) ^ 2)) *
            (4 * (2 * Ck + 1) ^ 2 * (((B : ℝ) + Real.log (A : ℝ)) / (A : ℝ)) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hfB_le hCmu_pos.le) hfrac_le (sq_nonneg _)
            (mul_nonneg hCmu_pos.le (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (add_nonneg (sq_nonneg _) (sq_nonneg _))))
      _ = _ := by ring

private theorem abs_offdiag_lambda_tail_le
    {A B k₀ : ℕ} (hB1 : 1 ≤ B) (hBA : 2000 * B ≤ A)
    (hqk0_le : ((qK K : ℝ) ^ k₀)⁻¹ ≤ 1 / (A : ℝ) ^ 2)
    (hqhi_le : (qK K : ℝ) ^ (((A + B + 1) / 2 : ℕ) : ℝ) / (qK K : ℝ) ^ A ≤ 1 / (A : ℝ) ^ 2)
    {b₁' h₁' b₂' h₂' : K[X]}
    (hb₁'m : b₁'.Monic) (hb₂'m : b₂'.Monic)
    (hb₁'_le : b₁'.natDegree ≤ B) (hb₂'_le : b₂'.natDegree ≤ B)
    (hcop₁' : IsCoprime b₁' h₁') (hcop₂' : IsCoprime b₂' h₂')
    (hh₁'_le : h₁'.natDegree ≤ A + B + 1) (hh₂'_le : h₂'.natDegree ≤ A + B + 1) :
    letI : Fintype (MonicDegK K A) := fintypeMonicDegK K A
    |(1 / (qK K : ℝ) ^ A) * ∑ a : MonicDegK K A, ((lambdaTailK K k₀ (b₁' * a.1 + h₁') * lambdaK (b₂' * a.1 + h₂') : ℤ) : ℝ)| +
    |(1 / (qK K : ℝ) ^ A) * ∑ a : MonicDegK K A, ((lambdaHeadK K k₀ (b₁' * a.1 + h₁') * lambdaTailK K k₀ (b₂' * a.1 + h₂') : ℤ) : ℝ)| ≤
    8 / (A : ℝ) ^ 2 := by
  let _ : Fintype (MonicDegK K A) := fintypeMonicDegK K A
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hlam_le : ∀ f : K[X], |(lambdaK f : ℝ)| ≤ 1 := fun f => by
    unfold lambdaK; split_ifs <;> simp
  have ht1 : |(1 / (qK K : ℝ) ^ A) * ∑ a : MonicDegK K A, ((lambdaTailK K k₀ (b₁' * a.1 + h₁') * lambdaK (b₂' * a.1 + h₂') : ℤ) : ℝ)| ≤
      4 / (A : ℝ) ^ 2 := by
    rw [abs_mul, abs_of_pos (div_pos one_pos (pow_pos hqpos A))]
    have h1 : |∑ a : MonicDegK K A, ((lambdaTailK K k₀ (b₁' * a.1 + h₁') * lambdaK (b₂' * a.1 + h₂') : ℤ) : ℝ)| ≤
        (((Finset.univ : Finset (MonicDegK K A)).filter (fun a => lambdaTailK K k₀ (b₁' * a.1 + h₁') ≠ 0)).card : ℝ) := by
      calc _ ≤ ∑ a : MonicDegK K A, |((lambdaTailK K k₀ (b₁' * a.1 + h₁') * lambdaK (b₂' * a.1 + h₂') : ℤ) : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a : MonicDegK K A, if lambdaTailK K k₀ (b₁' * a.1 + h₁') ≠ 0 then (1 : ℝ) else 0 :=
            Finset.sum_le_sum (fun a _ => by
              split_ifs with hne
              · rw [Int.cast_mul, abs_mul]
                have ha : |(lambdaTailK K k₀ (b₁' * a.1 + h₁') : ℝ)| ≤ 1 := by exact_mod_cast (abs_lambdaHeadK_and_tail_le_one k₀ _).2
                have hb := hlam_le (b₂' * a.1 + h₂')
                nlinarith only [ha, hb, abs_nonneg (lambdaTailK K k₀ (b₁' * a.1 + h₁') : ℝ), abs_nonneg (lambdaK (b₂' * a.1 + h₂') : ℝ)]
              · push Not at hne; simp [hne])
        _ = _ := by rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hd := density_lambdaTailK_ap_le (K := K) (A := A) (B := B) (k₀ := k₀)
      (by omega) (by omega) hb₁'m hb₁'_le hcop₁' hh₁'_le
    calc (1 / (qK K : ℝ) ^ A) * _ ≤ (((Finset.univ : Finset (MonicDegK K A)).filter
            (fun a => lambdaTailK K k₀ (b₁' * a.1 + h₁') ≠ 0)).card : ℝ) / (qK K : ℝ) ^ A := by
          rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right h1 (pow_nonneg hqpos.le A)
      _ ≤ 2 * ((qK K : ℝ) ^ k₀)⁻¹ + 2 * (qK K : ℝ) ^ (((A + B + 1) / 2 : ℕ) : ℝ) / (qK K : ℝ) ^ A := hd
      _ ≤ 4 / (A : ℝ) ^ 2 := by
          have h2 : 2 * (qK K : ℝ) ^ (((A + B + 1) / 2 : ℕ) : ℝ) / (qK K : ℝ) ^ A =
              2 * ((qK K : ℝ) ^ (((A + B + 1) / 2 : ℕ) : ℝ) / (qK K : ℝ) ^ A) := by ring
          have h4 : 2 * (1 / (A : ℝ) ^ 2) + 2 * (1 / (A : ℝ) ^ 2) = 4 / (A : ℝ) ^ 2 := by ring
          linarith only [hqk0_le, hqhi_le, h2, h4]
  have ht2 : |(1 / (qK K : ℝ) ^ A) * ∑ a : MonicDegK K A, ((lambdaHeadK K k₀ (b₁' * a.1 + h₁') * lambdaTailK K k₀ (b₂' * a.1 + h₂') : ℤ) : ℝ)| ≤
      4 / (A : ℝ) ^ 2 := by
    rw [abs_mul, abs_of_pos (div_pos one_pos (pow_pos hqpos A))]
    have h1 : |∑ a : MonicDegK K A, ((lambdaHeadK K k₀ (b₁' * a.1 + h₁') * lambdaTailK K k₀ (b₂' * a.1 + h₂') : ℤ) : ℝ)| ≤
        (((Finset.univ : Finset (MonicDegK K A)).filter (fun a => lambdaTailK K k₀ (b₂' * a.1 + h₂') ≠ 0)).card : ℝ) := by
      calc _ ≤ ∑ a : MonicDegK K A, |((lambdaHeadK K k₀ (b₁' * a.1 + h₁') * lambdaTailK K k₀ (b₂' * a.1 + h₂') : ℤ) : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a : MonicDegK K A, if lambdaTailK K k₀ (b₂' * a.1 + h₂') ≠ 0 then (1 : ℝ) else 0 :=
            Finset.sum_le_sum (fun a _ => by
              split_ifs with hne
              · rw [Int.cast_mul, abs_mul]
                have ha : |(lambdaHeadK K k₀ (b₁' * a.1 + h₁') : ℝ)| ≤ 1 := by exact_mod_cast (abs_lambdaHeadK_and_tail_le_one k₀ _).1
                have hb : |(lambdaTailK K k₀ (b₂' * a.1 + h₂') : ℝ)| ≤ 1 := by exact_mod_cast (abs_lambdaHeadK_and_tail_le_one k₀ _).2
                nlinarith only [ha, hb, abs_nonneg (lambdaHeadK K k₀ (b₁' * a.1 + h₁') : ℝ), abs_nonneg (lambdaTailK K k₀ (b₂' * a.1 + h₂') : ℝ)]
              · push Not at hne; simp [hne])
        _ = _ := by rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hd := density_lambdaTailK_ap_le (K := K) (A := A) (B := B) (k₀ := k₀)
      (by omega) (by omega) hb₂'m hb₂'_le hcop₂' hh₂'_le
    calc (1 / (qK K : ℝ) ^ A) * _ ≤ (((Finset.univ : Finset (MonicDegK K A)).filter
            (fun a => lambdaTailK K k₀ (b₂' * a.1 + h₂') ≠ 0)).card : ℝ) / (qK K : ℝ) ^ A := by
          rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right h1 (pow_nonneg hqpos.le A)
      _ ≤ 2 * ((qK K : ℝ) ^ k₀)⁻¹ + 2 * (qK K : ℝ) ^ (((A + B + 1) / 2 : ℕ) : ℝ) / (qK K : ℝ) ^ A := hd
      _ ≤ 4 / (A : ℝ) ^ 2 := by
          have h2 : 2 * (qK K : ℝ) ^ (((A + B + 1) / 2 : ℕ) : ℝ) / (qK K : ℝ) ^ A =
              2 * ((qK K : ℝ) ^ (((A + B + 1) / 2 : ℕ) : ℝ) / (qK K : ℝ) ^ A) := by ring
          have h4 : 2 * (1 / (A : ℝ) ^ 2) + 2 * (1 / (A : ℝ) ^ 2) = 4 / (A : ℝ) ^ 2 := by ring
          linarith only [hqk0_le, hqhi_le, h2, h4]
  exact (add_le_add ht1 ht2).trans_eq (by ring)

private theorem abs_offdiag_lambda_head_le
    {A B k₀ : ℕ} {C_mu Ck : ℝ} (hCmu_pos : 0 < C_mu)
    {b₁ b₂ b₁' h₁' b₂' h₂' : K[X]}
    (hper_pair : ∀ d₁ ∈ monicDegLeFinsetK K k₀, ∀ d₂ ∈ monicDegLeFinsetK K k₀,
      letI : Fintype (MonicDegK K A) := fintypeMonicDegK K A
      |(1 / (qK K : ℝ) ^ A) * ∑ a : MonicDegK K A,
        (((if d₁ ^ 2 ∣ b₁' * a.1 + h₁' then muK ((b₁' * a.1 + h₁') /ₘ d₁ ^ 2) else 0) *
          (if d₂ ^ 2 ∣ b₂' * a.1 + h₂' then muK ((b₂' * a.1 + h₂') /ₘ d₂ ^ 2) else 0) : ℤ) : ℝ)| ≤
      (1 / (qK K : ℝ) ^ (2 * (monicGcdK d₁ d₂ * (d₁ /ₘ monicGcdK d₁ d₂) * (d₂ /ₘ monicGcdK d₁ d₂)).natDegree)) *
        (8 * C_mu * (2 * Ck + 1) ^ 2 * (fBadModK (K := K) b₁ + fBadModK (K := K) b₂) ^ 2 *
          ((fBadModK (K := K) (d₁ /ₘ monicGcdK d₁ d₂)) ^ 2 + (fBadModK (K := K) (d₂ /ₘ monicGcdK d₁ d₂)) ^ 2) *
          (((B : ℝ) + Real.log (A : ℝ)) / (A : ℝ)) ^ 2)) :
    letI : Fintype (MonicDegK K A) := fintypeMonicDegK K A
    |(1 / (qK K : ℝ) ^ A) *
      ∑ a : MonicDegK K A, ((lambdaHeadK K k₀ (b₁' * a.1 + h₁') * lambdaHeadK K k₀ (b₂' * a.1 + h₂') : ℤ) : ℝ)| ≤
    128 * Real.exp 3 * C_mu * (2 * Ck + 1) ^ 2 * (fBadModK (K := K) b₁ + fBadModK (K := K) b₂) ^ 2 *
      (((B : ℝ) + Real.log (A : ℝ)) / (A : ℝ)) ^ 2 := by
  let _ : Fintype (MonicDegK K A) := fintypeMonicDegK K A
  set Dset := monicDegLeFinsetK K k₀
  set Ftot : ℝ := fBadModK (K := K) b₁ + fBadModK (K := K) b₂
  have hsum_weights := sum_monicDegLe_lcm_fBadModK_le (K := K) k₀
  have hexpand : (1 / (qK K : ℝ) ^ A) *
      ∑ a : MonicDegK K A, ((lambdaHeadK K k₀ (b₁' * a.1 + h₁') * lambdaHeadK K k₀ (b₂' * a.1 + h₂') : ℤ) : ℝ) =
      ∑ p ∈ Dset ×ˢ Dset, (1 / (qK K : ℝ) ^ A) * ∑ a : MonicDegK K A,
        (((if p.1 ^ 2 ∣ b₁' * a.1 + h₁' then muK ((b₁' * a.1 + h₁') /ₘ p.1 ^ 2) else 0) *
          (if p.2 ^ 2 ∣ b₂' * a.1 + h₂' then muK ((b₂' * a.1 + h₂') /ₘ p.2 ^ 2) else 0) : ℤ) : ℝ) := by
    have hinner : ∀ a : MonicDegK K A,
        ((lambdaHeadK K k₀ (b₁' * a.1 + h₁') * lambdaHeadK K k₀ (b₂' * a.1 + h₂') : ℤ) : ℝ) =
        ∑ p ∈ Dset ×ˢ Dset,
          (((if p.1 ^ 2 ∣ b₁' * a.1 + h₁' then muK ((b₁' * a.1 + h₁') /ₘ p.1 ^ 2) else 0) *
            (if p.2 ^ 2 ∣ b₂' * a.1 + h₂' then muK ((b₂' * a.1 + h₂') /ₘ p.2 ^ 2) else 0) : ℤ) : ℝ) := fun a => by
      unfold lambdaHeadK
      rw [Finset.sum_mul_sum, ← Finset.sum_product', Int.cast_sum]
    rw [Finset.sum_congr rfl (fun a _ => hinner a), Finset.sum_comm, Finset.mul_sum]
  rw [hexpand]
  calc _ ≤ ∑ p ∈ Dset ×ˢ Dset, |(1 / (qK K : ℝ) ^ A) * ∑ a : MonicDegK K A,
            (((if p.1 ^ 2 ∣ b₁' * a.1 + h₁' then muK ((b₁' * a.1 + h₁') /ₘ p.1 ^ 2) else 0) *
              (if p.2 ^ 2 ∣ b₂' * a.1 + h₂' then muK ((b₂' * a.1 + h₂') /ₘ p.2 ^ 2) else 0) : ℤ) : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ Dset ×ˢ Dset,
          (1 / (qK K : ℝ) ^ (2 * (monicGcdK p.1 p.2 * (p.1 /ₘ monicGcdK p.1 p.2) * (p.2 /ₘ monicGcdK p.1 p.2)).natDegree)) *
            (8 * C_mu * (2 * Ck + 1) ^ 2 * Ftot ^ 2 *
              ((fBadModK (K := K) (p.1 /ₘ monicGcdK p.1 p.2)) ^ 2 + (fBadModK (K := K) (p.2 /ₘ monicGcdK p.1 p.2)) ^ 2) *
              (((B : ℝ) + Real.log (A : ℝ)) / (A : ℝ)) ^ 2) :=
          Finset.sum_le_sum (fun p hp => hper_pair p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2)
    _ = (8 * C_mu * (2 * Ck + 1) ^ 2 * Ftot ^ 2 * (((B : ℝ) + Real.log (A : ℝ)) / (A : ℝ)) ^ 2) *
          ∑ p ∈ Dset ×ˢ Dset,
            ((fBadModK (K := K) (p.1 /ₘ monicGcdK p.1 p.2)) ^ 2 + (fBadModK (K := K) (p.2 /ₘ monicGcdK p.1 p.2)) ^ 2) /
              (qK K : ℝ) ^ (2 * (monicGcdK p.1 p.2 * (p.1 /ₘ monicGcdK p.1 p.2) * (p.2 /ₘ monicGcdK p.1 p.2)).natDegree) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
    _ ≤ (8 * C_mu * (2 * Ck + 1) ^ 2 * Ftot ^ 2 * (((B : ℝ) + Real.log (A : ℝ)) / (A : ℝ)) ^ 2) * (16 * Real.exp 3) :=
          mul_le_mul_of_nonneg_left hsum_weights
            (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCmu_pos.le) (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _))
    _ = 128 * Real.exp 3 * C_mu * (2 * Ck + 1) ^ 2 * Ftot ^ 2 * (((B : ℝ) + Real.log (A : ℝ)) / (A : ℝ)) ^ 2 := by ring

/-- **Unified Off-Diagonal General-Conductor Liouville Correlation Bound (Theorem 5B-1 Liouville Core)**:
uniform over ALL monic `b₁, b₂` of degree `B` (`2000 * B ≤ A`) and ALL nonzero shifts `h`
of degree `≤ A + B + 1` with non-degenerate cross-determinant `b₁ * b₂ * (b₁ + b₂) * h ∉ □ ∪ X · □`. -/
theorem abs_offdiag_general_lambda_corr_le :
    ∃ A₀ : ℕ, 400 ≤ A₀ ∧ ∃ C_off : ℝ, 0 < C_off ∧
      ∀ (A B : ℕ), A₀ ≤ A → 1 ≤ B → 2000 * B ≤ A →
      ∀ (b₁ b₂ h : K[X]),
        b₁.Monic → b₂.Monic → b₁.natDegree = B → b₂.natDegree = B →
        h ≠ 0 → h.natDegree ≤ A + B + 1 →
        (∀ U : K[X], b₁ * b₂ * (b₁ + b₂) * h ≠ U ^ 2) →
        (∀ V : K[X], Polynomial.X * (b₁ * b₂ * (b₁ + b₂) * h) ≠ V ^ 2) →
        letI : Fintype (MonicDegK K A) := fintypeMonicDegK K A
        |(1 / (qK K : ℝ) ^ A) *
          ∑ a : MonicDegK K A, ((lambdaK (b₁ * a.1 + h) * lambdaK (b₂ * a.1 + h) : ℤ) : ℝ)| ≤
          C_off * (fBadModK (K := K) b₁ + fBadModK (K := K) b₂) ^ 2 *
            (((B : ℝ) + Real.log (A : ℝ)) / (A : ℝ)) ^ 2 := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqge2 : (2 : ℝ) ≤ (qK K : ℝ) := qK_cast_ge_two (K := K)
  have hlogq : 0 < Real.log (qK K : ℝ) := Real.log_pos (by linarith)
  obtain ⟨A₀_mu, hA0_mu, C_mu, hCmu_pos, hmu_bound⟩ := abs_offdiag_general_mu_corr_le (K := K)
  set Ck : ℝ := 4 / Real.log (qK K : ℝ) + 4
  have hCk_ge4 : 4 ≤ Ck := by dsimp only [Ck]; linarith [div_pos (by norm_num : (0 : ℝ) < 4) hlogq]
  obtain ⟨A_big, hAbig⟩ := exists_nat_gt ((160000 * Ck) ^ 2 + 100000)
  set A₀ := max (max (2 * A₀_mu + 400) A_big) 10000
  set C_off : ℝ := 128 * Real.exp 3 * C_mu * (2 * Ck + 1) ^ 2 + 16
  refine ⟨A₀, by dsimp only [A₀]; omega, C_off, by dsimp only [C_off]; positivity,
    fun A B hA hB1 hBA b₁ b₂ h hb₁m hb₂m hb₁B hb₂B hh0 hhd hnd1 hnd2 => ?_⟩
  let _ : Fintype (MonicDegK K A) := fintypeMonicDegK K A
  have hA10k : 10000 ≤ A := le_trans (le_max_right _ _) hA
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
  have hlogA1 : (1 : ℝ) ≤ Real.log (A : ℝ) := by
    have h3 : Real.exp 1 ≤ (A : ℝ) := by
      have hA10kR : (10000 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA10k
      linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h3; rwa [Real.log_exp] at this
  have hlogA_sqrt : Real.log (A : ℝ) ≤ 4 * Real.sqrt (A : ℝ) := by
    have h1 : Real.log (Real.sqrt (A : ℝ)) ≤ Real.sqrt (A : ℝ) :=
      (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hA_pos)).trans (by linarith)
    rw [Real.sqrt_eq_rpow, Real.log_rpow hA_pos] at h1
    rw [Real.sqrt_eq_rpow]; linarith
  have hsqrt_gt : 160000 * Ck < Real.sqrt (A : ℝ) := by
    have hlt : (160000 * Ck) ^ 2 < (A : ℝ) := by
      have h1 : (A_big : ℝ) ≤ (A : ℝ) := by exact_mod_cast (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hA))
      linarith
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 160000 * Ck)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt
  set k₀ := Nat.ceil (4 * Real.log (A : ℝ) / Real.log (qK K : ℝ)) + 2
  have hk0_le_R : (k₀ : ℝ) ≤ Ck * Real.log (A : ℝ) := by
    have hceil_le : (Nat.ceil (4 * Real.log (A : ℝ) / Real.log (qK K : ℝ)) : ℝ) ≤
        (4 / Real.log (qK K : ℝ)) * Real.log (A : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (div_nonneg (by linarith) hlogq.le)).le.trans (le_of_eq (by ring))
    have hrew2 : Ck * Real.log (A : ℝ) = (4 / Real.log (qK K : ℝ)) * Real.log (A : ℝ) + 4 * Real.log (A : ℝ) := by
      dsimp only [Ck]; ring
    dsimp only [k₀]; push_cast; linarith
  have hk0_small_R : 10000 * (k₀ : ℝ) ≤ (A : ℝ) := by
    have hsq : Real.sqrt (A : ℝ) * Real.sqrt (A : ℝ) = (A : ℝ) := Real.mul_self_sqrt hA_pos.le
    calc 10000 * (k₀ : ℝ) ≤ 10000 * (Ck * Real.log (A : ℝ)) := by nlinarith only [hk0_le_R]
      _ ≤ (40000 * Ck) * Real.sqrt (A : ℝ) := by nlinarith only [hlogA_sqrt, hCk_ge4]
      _ ≤ Real.sqrt (A : ℝ) * Real.sqrt (A : ℝ) := mul_le_mul_of_nonneg_right (by linarith only [hsqrt_gt, hCk_ge4]) (Real.sqrt_nonneg _)
      _ = (A : ℝ) := hsq
  have hk0_small : 10000 * k₀ ≤ A := by exact_mod_cast hk0_small_R
  have hqk0_le : ((qK K : ℝ) ^ k₀)⁻¹ ≤ 1 / (A : ℝ) ^ 2 := by
    rw [one_div, inv_le_inv₀ (pow_pos hqpos k₀) (sq_pos_of_pos hA_pos), ← Real.rpow_natCast, ← Real.rpow_natCast,
      Real.rpow_def_of_pos hA_pos, Real.rpow_def_of_pos hqpos]
    refine Real.exp_le_exp.mpr ?_
    have hc := Nat.le_ceil (4 * Real.log (A : ℝ) / Real.log (qK K : ℝ))
    rw [div_le_iff₀ hlogq] at hc
    have hk0_ge : 4 * Real.log (A : ℝ) ≤ (k₀ : ℝ) * Real.log (qK K : ℝ) := by
      dsimp only [k₀]; push_cast; nlinarith only [hc, hlogq]
    push_cast; nlinarith only [hk0_ge, hlogA1]
  have hqhi_le : (qK K : ℝ) ^ (((A + B + 1) / 2 : ℕ) : ℝ) / (qK K : ℝ) ^ A ≤ 1 / (A : ℝ) ^ 2 := by
    have hexp_le : (((A + B + 1) / 2 : ℕ) : ℝ) - (A : ℝ) ≤ -(k₀ : ℝ) := by
      have hnat : (A + B + 1) / 2 + k₀ ≤ A := by omega
      have hR : (((A + B + 1) / 2 : ℕ) : ℝ) + (k₀ : ℝ) ≤ (A : ℝ) := by exact_mod_cast hnat
      linarith
    calc (qK K : ℝ) ^ (((A + B + 1) / 2 : ℕ) : ℝ) / (qK K : ℝ) ^ A
        = (qK K : ℝ) ^ ((((A + B + 1) / 2 : ℕ) : ℝ) - (A : ℝ)) := by
          rw [← Real.rpow_natCast (qK K : ℝ) A, Real.rpow_sub hqpos]
      _ ≤ (qK K : ℝ) ^ (-(k₀ : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le
      _ = ((qK K : ℝ) ^ k₀)⁻¹ := by rw [Real.rpow_neg hqpos.le, Real.rpow_natCast]
      _ ≤ 1 / (A : ℝ) ^ 2 := hqk0_le
  -- Step 1: Pre-strip `g_r = monicGcdK b_r h` using complete multiplicativity of `lambdaK`!
  obtain ⟨hg₁m, hb₁'m, hb₁_g, hh₁_g, hcop₁'⟩ := coprime_quotient_by_monicGcdK (b := h) hb₁m
  obtain ⟨hg₂m, hb₂'m, hb₂_g, hh₂_g, hcop₂'⟩ := coprime_quotient_by_monicGcdK (b := h) hb₂m
  set g₁ := monicGcdK b₁ h; set b₁' := b₁ /ₘ g₁; set h₁' := h /ₘ g₁
  set g₂ := monicGcdK b₂ h; set b₂' := b₂ /ₘ g₂; set h₂' := h /ₘ g₂
  have hb₁'_deg : b₁'.natDegree + g₁.natDegree = B := by
    rw [← hb₁B, hb₁_g, Polynomial.natDegree_mul hg₁m.ne_zero hb₁'m.ne_zero]; ring
  have hb₂'_deg : b₂'.natDegree + g₂.natDegree = B := by
    rw [← hb₂B, hb₂_g, Polynomial.natDegree_mul hg₂m.ne_zero hb₂'m.ne_zero]; ring
  have hh₁'_ne : h₁' ≠ 0 := fun h0 => hh0 (by rw [hh₁_g, h0, mul_zero])
  have hh₂'_ne : h₂' ≠ 0 := fun h0 => hh0 (by rw [hh₂_g, h0, mul_zero])
  have hh₁'_deg : h₁'.natDegree ≤ A + b₁'.natDegree + 1 := by
    have h1 : g₁.natDegree + h₁'.natDegree = h.natDegree := by
      conv_rhs => rw [hh₁_g]; exact Polynomial.natDegree_mul hg₁m.ne_zero hh₁'_ne
    omega
  have hh₂'_deg : h₂'.natDegree ≤ A + b₂'.natDegree + 1 := by
    have h1 : g₂.natDegree + h₂'.natDegree = h.natDegree := by
      conv_rhs => rw [hh₂_g]; exact Polynomial.natDegree_mul hg₂m.ne_zero hh₂'_ne
    omega
  set ε_g : ℤ := lambdaK g₁ * lambdaK g₂
  have hε_g_abs : |ε_g| = 1 := by
    have hlam1 : ∀ f : K[X], f ≠ 0 → |lambdaK f| = 1 := fun f hf => by
      unfold lambdaK; rw [ite_eq_right hf, abs_pow, abs_neg, abs_one, one_pow]
    dsimp only [ε_g]; rw [abs_mul, hlam1 g₁ hg₁m.ne_zero, hlam1 g₂ hg₂m.ne_zero, mul_one]
  have hstrip_sum : |(1 / (qK K : ℝ) ^ A) *
      ∑ a : MonicDegK K A, ((lambdaK (b₁ * a.1 + h) * lambdaK (b₂ * a.1 + h) : ℤ) : ℝ)| =
      |(1 / (qK K : ℝ) ^ A) *
        ∑ a : MonicDegK K A, ((lambdaK (b₁' * a.1 + h₁') * lambdaK (b₂' * a.1 + h₂') : ℤ) : ℝ)| := by
    have hpt : ∀ a : MonicDegK K A,
        ((lambdaK (b₁ * a.1 + h) * lambdaK (b₂ * a.1 + h) : ℤ) : ℝ) =
        (ε_g : ℝ) * ((lambdaK (b₁' * a.1 + h₁') * lambdaK (b₂' * a.1 + h₂') : ℤ) : ℝ) := fun a => by
      have hz : lambdaK (b₁ * a.1 + h) * lambdaK (b₂ * a.1 + h) =
          ε_g * (lambdaK (b₁' * a.1 + h₁') * lambdaK (b₂' * a.1 + h₂')) := by
        have h1 : b₁ * a.1 + h = g₁ * (b₁' * a.1 + h₁') := by rw [hb₁_g, hh₁_g]; ring
        have h2 : b₂ * a.1 + h = g₂ * (b₂' * a.1 + h₂') := by rw [hb₂_g, hh₂_g]; ring
        rw [h1, h2, lambdaK_mul, lambdaK_mul]; dsimp only [ε_g]; ring
      exact_mod_cast hz
    rw [Finset.sum_congr rfl (fun a _ => hpt a), ← Finset.mul_sum, ← mul_assoc,
      mul_comm (1 / (qK K : ℝ) ^ A), mul_assoc, abs_mul,
      show |(ε_g : ℝ)| = 1 by exact_mod_cast hε_g_abs, one_mul]
  rw [hstrip_sum]
  -- Step 2: Split `lambdaK = lambdaHeadK k₀ + lambdaTailK k₀`
  have hsplit_pt : ∀ a : MonicDegK K A,
      ((lambdaK (b₁' * a.1 + h₁') * lambdaK (b₂' * a.1 + h₂') : ℤ) : ℝ) =
      ((lambdaHeadK K k₀ (b₁' * a.1 + h₁') * lambdaHeadK K k₀ (b₂' * a.1 + h₂') : ℤ) : ℝ) +
      ((lambdaTailK K k₀ (b₁' * a.1 + h₁') * lambdaK (b₂' * a.1 + h₂') : ℤ) : ℝ) +
      ((lambdaHeadK K k₀ (b₁' * a.1 + h₁') * lambdaTailK K k₀ (b₂' * a.1 + h₂') : ℤ) : ℝ) := fun a => by
    have hz : lambdaK (b₁' * a.1 + h₁') * lambdaK (b₂' * a.1 + h₂') =
        lambdaHeadK K k₀ (b₁' * a.1 + h₁') * lambdaHeadK K k₀ (b₂' * a.1 + h₂') +
        lambdaTailK K k₀ (b₁' * a.1 + h₁') * lambdaK (b₂' * a.1 + h₂') +
        lambdaHeadK K k₀ (b₁' * a.1 + h₁') * lambdaTailK K k₀ (b₂' * a.1 + h₂') := by
      unfold lambdaTailK; ring
    exact_mod_cast hz
  have htail_bound := abs_offdiag_lambda_tail_le hB1 hBA hqk0_le hqhi_le
    hb₁'m hb₂'m (by omega) (by omega) hcop₁' hcop₂' (by omega) (by omega)
  have hhead_bound := abs_offdiag_lambda_head_le (A := A) (B := B) (k₀ := k₀) (Ck := Ck) hCmu_pos
    (b₁ := b₁) (b₂ := b₂) (b₁' := b₁') (h₁' := h₁') (b₂' := b₂') (h₂' := h₂')
    (fun d₁ hd₁ d₂ hd₂ => offdiag_lambda_head_pair_le hCmu_pos (by linarith only [hCk_ge4]) hB1 hBA hk0_small
      (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hA)) hk0_le_R hmu_bound
      hb₁m hb₂m hb₁'m hb₂'m hb₁_g hh₁_g hcop₁' hb₂_g hh₂_g hcop₂' hb₁'_deg hb₂'_deg
      hh₁'_deg hh₂'_deg hnd1 hnd2 hd₁ hd₂)
  set Ftot : ℝ := fBadModK (K := K) b₁ + fBadModK (K := K) b₂
  have hFtot_ge2 : (2 : ℝ) ≤ Ftot := by
    dsimp only [Ftot]; linarith only [fBadModK_ge_one (K := K) b₁, fBadModK_ge_one (K := K) b₂]
  have htail_to_u : 8 / (A : ℝ) ^ 2 ≤ 16 * Ftot ^ 2 * (((B : ℝ) + Real.log (A : ℝ)) / (A : ℝ)) ^ 2 := by
    have h1 : (1 : ℝ) ≤ ((B : ℝ) + Real.log (A : ℝ)) ^ 2 := by
      have hBnn : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
      have hsum1 : (1 : ℝ) ≤ (B : ℝ) + Real.log (A : ℝ) := by linarith only [hBnn, hlogA1]
      nlinarith only [hsum1]
    have hFsq : (1 : ℝ) ≤ Ftot ^ 2 := by nlinarith only [hFtot_ge2]
    rw [div_pow]
    have hnum : (8 : ℝ) ≤ 16 * Ftot ^ 2 * ((B : ℝ) + Real.log (A : ℝ)) ^ 2 := by nlinarith only [hFsq, h1]
    calc 8 / (A : ℝ) ^ 2 ≤ (16 * Ftot ^ 2 * ((B : ℝ) + Real.log (A : ℝ)) ^ 2) / (A : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right hnum (sq_nonneg _)
      _ = 16 * Ftot ^ 2 * (((B : ℝ) + Real.log (A : ℝ)) ^ 2 / (A : ℝ) ^ 2) := by ring
  set sH : ℝ := (1 / (qK K : ℝ) ^ A) * ∑ a : MonicDegK K A, ((lambdaHeadK K k₀ (b₁' * a.1 + h₁') * lambdaHeadK K k₀ (b₂' * a.1 + h₂') : ℤ) : ℝ)
  set sT1 : ℝ := (1 / (qK K : ℝ) ^ A) * ∑ a : MonicDegK K A, ((lambdaTailK K k₀ (b₁' * a.1 + h₁') * lambdaK (b₂' * a.1 + h₂') : ℤ) : ℝ)
  set sT2 : ℝ := (1 / (qK K : ℝ) ^ A) * ∑ a : MonicDegK K A, ((lambdaHeadK K k₀ (b₁' * a.1 + h₁') * lambdaTailK K k₀ (b₂' * a.1 + h₂') : ℤ) : ℝ)
  have hsum_split : (1 / (qK K : ℝ) ^ A) *
      ∑ a : MonicDegK K A, ((lambdaK (b₁' * a.1 + h₁') * lambdaK (b₂' * a.1 + h₂') : ℤ) : ℝ) =
      sH + (sT1 + sT2) := by
    dsimp only [sH, sT1, sT2]
    rw [Finset.sum_congr rfl (fun a _ => hsplit_pt a), Finset.sum_add_distrib, Finset.sum_add_distrib]; ring
  rw [hsum_split]
  have htri : |sH + (sT1 + sT2)| ≤ |sH| + (|sT1| + |sT2|) :=
    (abs_add_le sH (sT1 + sT2)).trans (add_le_add le_rfl (abs_add_le sT1 sT2))
  calc |sH + (sT1 + sT2)| ≤ |sH| + (|sT1| + |sT2|) := htri
    _ ≤ 128 * Real.exp 3 * C_mu * (2 * Ck + 1) ^ 2 * Ftot ^ 2 * (((B : ℝ) + Real.log (A : ℝ)) / (A : ℝ)) ^ 2 +
          16 * Ftot ^ 2 * (((B : ℝ) + Real.log (A : ℝ)) / (A : ℝ)) ^ 2 :=
          add_le_add hhead_bound (htail_bound.trans htail_to_u)
    _ = C_off * (fBadModK (K := K) b₁ + fBadModK (K := K) b₂) ^ 2 * (((B : ℝ) + Real.log (A : ℝ)) / (A : ℝ)) ^ 2 := by
          dsimp only [C_off, Ftot]; ring

end GeneralChar2Field

end SuperPolyChar2.Part36b2b
