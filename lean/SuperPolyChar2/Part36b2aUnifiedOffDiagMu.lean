import SuperPolyChar2.Part36b2a1GeneralOffDiagSteps

/-!
# Frontier 5B v2 — Part 36b2a: Unified Off-Diagonal Möbius Correlation Bound for Arbitrary Sublinear Conductors

Assembles bs_offdiag_general_mu_corr_le from the Step 1 / Step 2 General-Λ bounds and
composite-modulus AP density bounds in Part36b2a1GeneralOffDiagSteps.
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

/-! ## Section 4: Unified Off-Diagonal Möbius Correlation Bound -/

set_option maxHeartbeats 1600000 in
/-- **Unified Off-Diagonal General-Conductor Möbius Correlation Bound (Theorem 5B-1 Core)**:
uniform over ALL monic `b₁, b₂` of degree `≤ B_max` (`1000 * B_max ≤ A`) and ALL shifts `h₁, h₂`
of degree `≤ A + b_r.natDegree + 1` with non-degenerate cross-determinant
`b₁ * b₂ * (b₁ * h₂ + b₂ * h₁) ∉ □ ∪ X · □`. -/
theorem abs_offdiag_general_mu_corr_le :
    ∃ A₀ : ℕ, 200 ≤ A₀ ∧ ∃ C_off : ℝ, 0 < C_off ∧
      ∀ (A B_max : ℕ), A₀ ≤ A → 1 ≤ B_max → 1000 * B_max ≤ A →
      ∀ (b₁ b₂ h₁ h₂ : K[X]),
        b₁.Monic → b₂.Monic → b₁.natDegree ≤ B_max → b₂.natDegree ≤ B_max →
        h₁.natDegree ≤ A + b₁.natDegree + 1 → h₂.natDegree ≤ A + b₂.natDegree + 1 →
        (∀ U : K[X], b₁ * b₂ * (b₁ * h₂ + b₂ * h₁) ≠ U ^ 2) →
        (∀ V : K[X], Polynomial.X * (b₁ * b₂ * (b₁ * h₂ + b₂ * h₁)) ≠ V ^ 2) →
        letI : Fintype (MonicDegK K A) := fintypeMonicDegK K A
        |(1 / (qK K : ℝ) ^ A) *
          ∑ a : MonicDegK K A, ((muK (b₁ * a.1 + h₁) * muK (b₂ * a.1 + h₂) : ℤ) : ℝ)| ≤
          C_off * (fBadModK (K := K) b₁ + fBadModK (K := K) b₂) ^ 2 *
            (((B_max : ℝ) + Real.log (A : ℝ)) / (A : ℝ)) ^ 2 := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqge2 : (2 : ℝ) ≤ (qK K : ℝ) := qK_cast_ge_two (K := K)
  have hlogq : 0 < Real.log (qK K : ℝ) := Real.log_pos (by linarith)
  obtain ⟨M₀, hM0, hP_ex⟩ := exists_semiprime_params_K (K := K) (k := 1) le_rfl
  set Csqf : ℝ := (1 - (qK K : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2
  set B_log : ℝ := ((vdcExpThreshold 16 4 : ℝ) + 20) / Real.log (qK K : ℝ) +
    (16 * (3 * 16 + 2 + 1) + 20 : ℝ) + 2 * (5 / Real.log (qK K : ℝ) + 2) + 20
  set C_single : ℝ := 4 + 2 * Csqf + 6 * B_log + 32
  set Cδ : ℝ := C_single + 8
  set C₁ : ℝ := vdcPowConst 8 1 4
  set CL2 : ℝ := 12 + vdcPowConst 16 1 8
  set C_m : ℝ := C₁ + Cδ ^ 2 + Real.sqrt (Cδ * CL2)
  set C_off : ℝ := 16 * C_m
  have hCs_pos : 0 < C_single := by dsimp only [C_single, Csqf, B_log]; positivity
  have hCδ_pos : 0 < Cδ := by dsimp only [Cδ]; positivity
  have hC1_nn : 0 ≤ C₁ := by unfold C₁ vdcPowConst vdcTailConst vdcWalshConst; positivity
  have hCL2_nn : 0 ≤ CL2 := by unfold CL2 vdcPowConst vdcTailConst vdcWalshConst; positivity
  have hCm_pos : 0 < C_m := by dsimp only [C_m]; have := Real.sqrt_nonneg (Cδ * CL2); nlinarith
  refine ⟨2 * M₀ + 2, by nlinarith, C_off, by dsimp only [C_off]; positivity,
    fun A B_max hA hB1 hBA b₁ b₂ h₁ h₂ hb₁m hb₂m hb₁B hb₂B hh₁d hh₂d hnd1 hnd2 => ?_⟩
  let _ : Fintype (MonicDegK K A) := fintypeMonicDegK K A
  set m := A / 2
  have hm_ge : M₀ ≤ m := by omega
  have hm10k : 10000 ≤ m := by nlinarith
  have hB_le_m : 500 * B_max ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
  have hlogm1 : (1 : ℝ) ≤ Real.log (m : ℝ) := by
    have h3 : Real.exp 1 ≤ (m : ℝ) := by
      have := Real.exp_one_lt_d9; have : (10000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm10k
      linarith
    have := Real.log_le_log (Real.exp_pos 1) h3; rwa [Real.log_exp] at this
  have hlog_le : Real.log (m : ℝ) ≤ Real.log (A : ℝ) :=
    Real.log_le_log hm_pos (by exact_mod_cast (by omega : m ≤ A))
  set Ftot : ℝ := fBadModK (K := K) b₁ + fBadModK (K := K) b₂
  have hF1 : (1 : ℝ) ≤ fBadModK (K := K) b₁ := fBadModK_ge_one b₁
  have hF2 : (1 : ℝ) ≤ fBadModK (K := K) b₂ := fBadModK_ge_one b₂
  have hFtot_ge2 : (2 : ℝ) ≤ Ftot := by dsimp only [Ftot]; linarith
  -- Decompose `(b_r, h_r)` via `g_r = gcd(b_r, h_r)` and `b_r' = S_r * R_r^2`
  obtain ⟨hg₁m, hb₁'m, hb₁_g, hh₁_g, hcop₁'⟩ := coprime_quotient_by_monicGcdK (b := h₁) hb₁m
  obtain ⟨hg₂m, hb₂'m, hb₂_g, hh₂_g, hcop₂'⟩ := coprime_quotient_by_monicGcdK (b := h₂) hb₂m
  set g₁ := monicGcdK b₁ h₁; set b₁' := b₁ /ₘ g₁; set h₁' := h₁ /ₘ g₁
  set g₂ := monicGcdK b₂ h₂; set b₂' := b₂ /ₘ g₂; set h₂' := h₂ /ₘ g₂
  -- If either `g₁` or `g₂` is not squarefree, every term in the sum vanishes identically!
  by_cases hgsf : Squarefree g₁ ∧ Squarefree g₂
  swap
  · have hzero : ∀ a : MonicDegK K A, ((muK (b₁ * a.1 + h₁) * muK (b₂ * a.1 + h₂) : ℤ) : ℝ) = 0 := fun a => by
      have h1 : b₁ * a.1 + h₁ = g₁ * (b₁' * a.1 + h₁') := by rw [hb₁_g, hh₁_g]; ring
      have h2 : b₂ * a.1 + h₂ = g₂ * (b₂' * a.1 + h₂') := by rw [hb₂_g, hh₂_g]; ring
      have hnsf : ¬ Squarefree (b₁ * a.1 + h₁) ∨ ¬ Squarefree (b₂ * a.1 + h₂) := by
        by_contra hboth; push Not at hboth
        exact hgsf ⟨Squarefree.of_mul_left (h1 ▸ hboth.1), Squarefree.of_mul_left (h2 ▸ hboth.2)⟩
      rcases hnsf with hnsf1 | hnsf2
      · have : muK (b₁ * a.1 + h₁) = 0 := by unfold muK; rw [ite_eq_right hnsf1]
        simp [this]
      · have : muK (b₂ * a.1 + h₂) = 0 := by unfold muK; rw [ite_eq_right hnsf2]
        simp [this]
    simp only [Finset.sum_congr rfl (fun a _ => hzero a), Finset.sum_const_zero, mul_zero, abs_zero]
    positivity
  obtain ⟨hg₁sf, hg₂sf⟩ := hgsf
  obtain ⟨S₁, R₁, hS₁m, hS₁sf, hR₁m, hb₁'_fac⟩ := exists_monic_sqfree_core_mul_sq hb₁'m
  obtain ⟨S₂, R₂, hS₂m, hS₂sf, hR₂m, hb₂'_fac⟩ := exists_monic_sqfree_core_mul_sq hb₂'m
  set c₁ := S₁ * R₁; set c₂ := S₂ * R₂
  have hc₁m : c₁.Monic := hS₁m.mul hR₁m
  have hc₂m : c₂.Monic := hS₂m.mul hR₂m
  have hb₁_full : b₁ = g₁ * (S₁ * R₁ ^ 2) := by rw [hb₁_g, hb₁'_fac]
  have hb₂_full : b₂ = g₂ * (S₂ * R₂ ^ 2) := by rw [hb₂_g, hb₂'_fac]
  obtain ⟨hdeg_id1, hgc1_le⟩ := exact_deg_core_identity_Fq hg₁m hS₁m hR₁m hb₁_full
  obtain ⟨hdeg_id2, hgc2_le⟩ := exact_deg_core_identity_Fq hg₂m hS₂m hR₂m hb₂_full
  set E₁ := split0K (S₁ * h₁'); set D₁ := split1K (S₁ * h₁')
  set E₂ := split0K (S₂ * h₂'); set D₂ := split1K (S₂ * h₂')
  -- Coprimality of `S_r` with `h_r'`
  have hcopS1 : IsCoprime S₁ h₁' := by
    have := hcop₁'; rw [hb₁'_fac] at this; exact this.of_mul_left_left
  have hcopS2 : IsCoprime S₂ h₂' := by
    have := hcop₂'; rw [hb₂'_fac] at this; exact this.of_mul_left_left
  -- Exact Möbius Frobenius freezing identity with global sign `ε_glob`
  set ε_glob : ℤ := muK g₁ * muK S₁ * (muK g₂ * muK S₂)
  have hε_abs : |ε_glob| = 1 := by
    have hmu_abs : ∀ f : K[X], Squarefree f → |muK f| = 1 := fun f hsf => by
      unfold muK; rw [ite_eq_left hsf, abs_pow, abs_neg, abs_one, one_pow]
    dsimp only [ε_glob]; rw [abs_mul, abs_mul, abs_mul, hmu_abs g₁ hg₁sf, hmu_abs S₁ hS₁sf,
      hmu_abs g₂ hg₂sf, hmu_abs S₂ hS₂sf]; norm_num
  have hmu_fac : ∀ (b g b' S R h h' : K[X]),
      b = g * b' → h = g * h' → b' = S * R ^ 2 → Squarefree g → Squarefree S → IsCoprime S h' →
      ∀ a : K[X], muK (b * a + h) =
        (muK g * muK S) *
          ((if IsCoprime g (b' * (split0K a ^ 2 + Polynomial.X * split1K a ^ 2) + h') then (1 : ℤ) else 0) *
            muK ((S * R * split0K a + split0K (S * h')) ^ 2 +
              Polynomial.X * (S * R * split1K a + split1K (S * h')) ^ 2)) := fun b g b' S R h h' hbg hhg hb'f hgsf' hSsf' hcopS' a => by
    have hsp := frobenius_split_exists_K a
    have h1 : b * a + h = g * (b' * a + h') := by rw [hbg, hhg]; ring
    have ha_eq : b' * (split0K a ^ 2 + Polynomial.X * split1K a ^ 2) + h' = b' * a + h' := by rw [← hsp]
    rw [ha_eq, h1]
    by_cases hcop_g : IsCoprime g (b' * a + h')
    · rw [ite_eq_left hcop_g, one_mul, muK_mul_coprime hcop_g]
      obtain ⟨hf1, hf2⟩ := mobius_frob_freeze_identity_Fq hb'f hSsf' hcopS' a
      rw [hf1, hf2]; ring
    · rw [ite_eq_right hcop_g, zero_mul, mul_zero]
      have hnsf : ¬ Squarefree (g * (b' * a + h')) := by
        intro hsf_prod
        by_cases h0 : b' * a + h' = 0
        · rw [h0, mul_zero] at hsf_prod; exact hsf_prod.ne_zero rfl
        · have hgcd_nu : ¬ IsUnit (EuclideanDomain.gcd g (b' * a + h')) := fun hu => by
            obtain ⟨u, hu_eq⟩ := hu
            have hgab := EuclideanDomain.gcd_eq_gcd_ab g (b' * a + h')
            rw [← hu_eq] at hgab
            exact hcop_g ⟨↑u⁻¹ * EuclideanDomain.gcdA g (b' * a + h'), ↑u⁻¹ * EuclideanDomain.gcdB g (b' * a + h'), by
              have h1' : (↑u⁻¹ : K[X]) * ↑u = 1 := Units.inv_mul u
              calc (↑u⁻¹ * EuclideanDomain.gcdA g (b' * a + h')) * g +
                    (↑u⁻¹ * EuclideanDomain.gcdB g (b' * a + h')) * (b' * a + h')
                  = ↑u⁻¹ * (g * EuclideanDomain.gcdA g (b' * a + h') +
                      (b' * a + h') * EuclideanDomain.gcdB g (b' * a + h')) := by ring
                _ = ↑u⁻¹ * ↑u := by rw [← hgab]
                _ = 1 := h1'⟩
          have hgcd0 : EuclideanDomain.gcd g (b' * a + h') ≠ 0 := fun h0' =>
            hgsf'.ne_zero ((EuclideanDomain.gcd_eq_zero_iff.mp h0').1)
          obtain ⟨P, hPirr, hPgcd⟩ := WfDvdMonoid.exists_irreducible_factor hgcd_nu hgcd0
          have hP2 : P * P ∣ g * (b' * a + h') :=
            mul_dvd_mul (dvd_trans hPgcd (EuclideanDomain.gcd_dvd_left _ _))
              (dvd_trans hPgcd (EuclideanDomain.gcd_dvd_right _ _))
          exact hPirr.not_isUnit (hsf_prod P hP2)
      unfold muK; rw [ite_eq_right hnsf]
  -- Non-degeneracy of cross-determinants `G_D = c₂ D₁ + c₁ D₂` and `G_E = c₂ E₁ + c₁ E₂`
  have hcross_id := cross_det_frob_identity_Fq hb₁_full hb₂_full hh₁_g hh₂_g
  have hGD_ne : c₂ * D₁ + c₁ * D₂ ≠ 0 := fun h0 => by
    have h1 := hcross_id
    dsimp only [c₁, c₂, D₁, D₂, E₁, E₂] at h0 h1
    rw [h0, mul_zero, zero_pow (by decide), mul_zero, add_zero] at h1
    exact hnd1 _ h1.symm
  have hGE_ne : c₂ * E₁ + c₁ * E₂ ≠ 0 := fun h0 => by
    have h1 := hcross_id
    dsimp only [c₁, c₂, D₁, D₂, E₁, E₂] at h0 h1
    rw [h0, mul_zero, zero_pow (by decide), zero_add] at h1
    have h2 : Polynomial.X * (b₁ * b₂ * (b₁ * h₂ + b₂ * h₁)) =
        (Polynomial.X * (g₁ * g₂ * R₁ * R₂ * (S₂ * R₂ * split1K (S₁ * h₁') + S₁ * R₁ * split1K (S₂ * h₂')))) ^ 2 := by
      rw [← h1]; ring
    exact hnd2 _ h2
  -- Bool-indexed families and Patch 2 `(d_r, cD_r, D̃_r)` and `(e_r, cE_r, Ẽ_r)` quotients
  let bof : Bool → K[X] := fun r => if r then b₂ else b₁
  let gof : Bool → K[X] := fun r => if r then g₂ else g₁
  let bof' : Bool → K[X] := fun r => if r then b₂' else b₁'
  let hof' : Bool → K[X] := fun r => if r then h₂' else h₁'
  let cof : Bool → K[X] := fun r => if r then c₂ else c₁
  let Eof : Bool → K[X] := fun r => if r then E₂ else E₁
  let Dof : Bool → K[X] := fun r => if r then D₂ else D₁
  let dof : Bool → K[X] := fun r => monicGcdK (cof r) (Dof r)
  let cDof : Bool → K[X] := fun r => cof r /ₘ dof r
  let Dtilde : Bool → K[X] := fun r => Dof r /ₘ dof r
  let eof : Bool → K[X] := fun r => monicGcdK (cof r) (Eof r)
  let cEof : Bool → K[X] := fun r => cof r /ₘ eof r
  let Etilde : Bool → K[X] := fun r => Eof r /ₘ eof r
  have hgm : ∀ r, (gof r).Monic := fun r => by cases r <;> assumption
  have hcm : ∀ r, (cof r).Monic := fun r => by cases r <;> assumption
  have hgc_deg : ∀ r, (gof r * cof r).natDegree ≤ B_max := fun r => by
    cases r
    · exact hgc1_le.trans hb₁B
    · exact hgc2_le.trans hb₂B
  have hc_deg : ∀ r, (cof r).natDegree ≤ B_max := fun r => by
    have h1 := hgc_deg r; rw [Polynomial.natDegree_mul (hgm r).ne_zero (hcm r).ne_zero] at h1; omega
  have hSh_deg : ∀ r, (if r then S₂ * h₂' else S₁ * h₁').natDegree ≤ A + 2 * (cof r).natDegree + 1 := fun r => by
    cases r
    · simp only [Bool.false_eq_true, ↓reduceIte, cof, c₁]
      by_cases h0 : h₁' = 0
      · simp [h0]
      · have hh1'd : h₁'.natDegree + g₁.natDegree = h₁.natDegree := by
          conv_rhs => rw [hh₁_g]
          rw [Polynomial.natDegree_mul hg₁m.ne_zero h0]; ring
        have hmul : (S₁ * h₁').natDegree ≤ S₁.natDegree + h₁'.natDegree := Polynomial.natDegree_mul_le
        omega
    · simp only [↓reduceIte, cof, c₂]
      by_cases h0 : h₂' = 0
      · simp [h0]
      · have hh2'd : h₂'.natDegree + g₂.natDegree = h₂.natDegree := by
          conv_rhs => rw [hh₂_g]
          rw [Polynomial.natDegree_mul hg₂m.ne_zero h0]; ring
        have hmul : (S₂ * h₂').natDegree ≤ S₂.natDegree + h₂'.natDegree := Polynomial.natDegree_mul_le
        omega
  have hE_deg : ∀ r, (Eof r).natDegree ≤ m + (cof r).natDegree + 1 := fun r => by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun j hj => ?_)
    have hSh := hSh_deg r
    cases r
    · simp only [Bool.false_eq_true, ↓reduceIte, cof] at hSh hj
      simp only [Eof, E₁, Bool.false_eq_true, ↓reduceIte]
      rw [coeff_split0K, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
    · simp only [↓reduceIte, cof] at hSh hj
      simp only [Eof, E₂, ↓reduceIte]
      rw [coeff_split0K, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
  have hD_deg : ∀ r, (Dof r).natDegree ≤ m + (cof r).natDegree := fun r => by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun j hj => ?_)
    have hSh := hSh_deg r
    cases r
    · simp only [Bool.false_eq_true, ↓reduceIte, cof] at hSh hj
      simp only [Dof, D₁, Bool.false_eq_true, ↓reduceIte]
      rw [coeff_split1K, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
    · simp only [↓reduceIte, cof] at hSh hj
      simp only [Dof, D₂, ↓reduceIte]
      rw [coeff_split1K, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
  have hD_quot : ∀ r, (dof r).Monic ∧ (cDof r).Monic ∧ cof r = dof r * cDof r ∧ Dof r = dof r * Dtilde r ∧ IsCoprime (cDof r) (Dtilde r) :=
    fun r => coprime_quotient_by_monicGcdK (b := Dof r) (hcm r)
  have hE_quot : ∀ r, (eof r).Monic ∧ (cEof r).Monic ∧ cof r = eof r * cEof r ∧ Eof r = eof r * Etilde r ∧ IsCoprime (cEof r) (Etilde r) :=
    fun r => coprime_quotient_by_monicGcdK (b := Eof r) (hcm r)
  have hc_dvd_b : ∀ r, cof r ∣ bof r := fun r => by
    cases r
    · exact ⟨g₁ * R₁, by simp only [cof, bof, Bool.false_eq_true, ↓reduceIte, c₁]; rw [hb₁_full]; ring⟩
    · exact ⟨g₂ * R₂, by simp only [cof, bof, ↓reduceIte, c₂]; rw [hb₂_full]; ring⟩
  have hfBad_cD : ∀ r, fBadModK (K := K) (cDof r) ≤ fBadModK (K := K) (bof r) := fun r => by
    have hbm : (bof r).Monic := by cases r <;> assumption
    exact fBadModK_le_of_dvd hbm.ne_zero (dvd_trans ⟨dof r, by rw [(hD_quot r).2.2.1]; ring⟩ (hc_dvd_b r))
  have hfBad_cE : ∀ r, fBadModK (K := K) (cEof r) ≤ fBadModK (K := K) (bof r) := fun r => by
    have hbm : (bof r).Monic := by cases r <;> assumption
    exact fBadModK_le_of_dvd hbm.ne_zero (dvd_trans ⟨eof r, by rw [(hE_quot r).2.2.1]; ring⟩ (hc_dvd_b r))
  have hDtilde_deg : ∀ r, (Dtilde r).natDegree ≤ m + (cDof r).natDegree := fun r => by
    by_cases h0 : Dtilde r = 0
    · simp [h0]
    · have h1 := hD_deg r
      rw [(hD_quot r).2.2.2.1, Polynomial.natDegree_mul (hD_quot r).1.ne_zero h0] at h1
      have h2 : (cof r).natDegree = (dof r).natDegree + (cDof r).natDegree := by
        conv_lhs => rw [(hD_quot r).2.2.1]; exact Polynomial.natDegree_mul (hD_quot r).1.ne_zero (hD_quot r).2.1.ne_zero
      omega
  have hEtilde_deg : ∀ r, (Etilde r).natDegree ≤ m + (cEof r).natDegree + 1 := fun r => by
    by_cases h0 : Etilde r = 0
    · simp [h0]
    · have h1 := hE_deg r
      rw [(hE_quot r).2.2.2.1, Polynomial.natDegree_mul (hE_quot r).1.ne_zero h0] at h1
      have h2 : (cof r).natDegree = (eof r).natDegree + (cEof r).natDegree := by
        conv_lhs => rw [(hE_quot r).2.2.1]; exact Polynomial.natDegree_mul (hE_quot r).1.ne_zero (hE_quot r).2.1.ne_zero
      omega
  have hcD_deg : ∀ r, (cDof r).natDegree ≤ B_max := fun r =>
    (Polynomial.natDegree_le_of_dvd ⟨dof r, by rw [(hD_quot r).2.2.1]; ring⟩ (hcm r).ne_zero).trans (hc_deg r)
  have hcE_deg : ∀ r, (cEof r).natDegree ≤ B_max := fun r =>
    (Polynomial.natDegree_le_of_dvd ⟨eof r, by rw [(hE_quot r).2.2.1]; ring⟩ (hcm r).ne_zero).trans (hc_deg r)
  have hGD_tilde_ne : cDof true * Dtilde false + cDof false * Dtilde true ≠ 0 := fun h0 => by
    have hmul : dof false * dof true * (cDof true * Dtilde false + cDof false * Dtilde true) = c₂ * D₁ + c₁ * D₂ := by
      have h1 := (hD_quot false).2.2.1; have h2 := (hD_quot true).2.2.1
      have h3 := (hD_quot false).2.2.2.1; have h4 := (hD_quot true).2.2.2.1
      simp only [cof, Dof, Bool.false_eq_true, ↓reduceIte] at h1 h2 h3 h4
      rw [h1, h2, h3, h4]; ring
    rw [h0, mul_zero] at hmul; exact hGD_ne hmul.symm
  have hGE_tilde_ne : cEof true * Etilde false + cEof false * Etilde true ≠ 0 := fun h0 => by
    have hmul : eof false * eof true * (cEof true * Etilde false + cEof false * Etilde true) = c₂ * E₁ + c₁ * E₂ := by
      have h1 := (hE_quot false).2.2.1; have h2 := (hE_quot true).2.2.1
      have h3 := (hE_quot false).2.2.2.1; have h4 := (hE_quot true).2.2.2.1
      simp only [cof, Eof, Bool.false_eq_true, ↓reduceIte] at h1 h2 h3 h4
      rw [h1, h2, h3, h4]; ring
    rw [h0, mul_zero] at hmul; exact hGE_ne hmul.symm
  obtain ⟨P⟩ := hP_ex m hm_ge
  have hfit_lin_top : 200 * (P.j₀ + P.κ₀ + P.hstar + P.j₁ + 10) ≤ m := by have := P.hfit; nlinarith
  have hDg_le_top : P.D_gcd ≤ m / 100 := by rw [P.hDgcd_def]; simp
  -- Core 2D Quadrant matrix bound (parametrized over `α₁, α₀`)
  have hquad_core : ∀ (α₁ α₀ : Type _) [Fintype α₁] [Fintype α₀] [DecidableEq α₁] [DecidableEq α₀]
      (val₁ : α₁ → K[X]) (val₀ : α₀ → K[X]) (m₁ m₀ : ℕ),
      (m₁ = m) → (m₀ = m ∨ m₀ = m + 1) →
      (Fintype.card α₁ = qK K ^ m₁) → (Fintype.card α₀ = qK K ^ m₀) →
      (∀ a₁ : α₁, (val₁ a₁).natDegree ≤ m₁) → (∀ a₀ : α₀, (val₀ a₀).natDegree ≤ m₀) →
      (∀ f : K[X] → ℤ,
        letI : Fintype (Polynomial.degreeLT K P.K_top) := fintypeDegreeLTK K P.K_top
        (∑ a₀ : α₀, f (val₀ a₀)) =
          ∑ top : Polynomial.degreeLT K P.K_top,
            ∑ x ∈ subBoxK ((m₀ - P.K_top + 1) / 2) ((m₀ - P.K_top) / 2) 0,
              f ((if m₀ = m then Polynomial.X ^ m₀ else 0) + top.1 * Polynomial.X ^ (m₀ - P.K_top) + frobNormMapK x)) →
      (∀ f : K[X] → ℤ,
        letI : Fintype (Polynomial.degreeLT K P.K_top) := fintypeDegreeLTK K P.K_top
        (∑ a₁ : α₁, f (val₁ a₁)) =
          ∑ top : Polynomial.degreeLT K P.K_top,
            ∑ x ∈ subBoxK ((m₁ - P.K_top + 1) / 2) ((m₁ - P.K_top) / 2) 0,
              f ((if m₀ = m then 0 else Polynomial.X ^ m₁) + top.1 * Polynomial.X ^ (m₁ - P.K_top) + frobNormMapK x)) →
      (∀ (Q C : K[X]) (pred : K[X] → Prop),
        letI : Fintype (Polynomial.degreeLT K m₁) := fintypeDegreeLTK K m₁
        ∃ C' : K[X], (IsCoprime Q C → IsCoprime Q C') ∧
          (∀ d : ℕ, C.natDegree ≤ d → Q.natDegree + m₁ ≤ d → C'.natDegree ≤ d) ∧
          ((Finset.univ : Finset α₁).filter (fun a₁ => pred (Q * val₁ a₁ + C))).card =
            ((Finset.univ : Finset (Polynomial.degreeLT K m₁)).filter (fun t => pred (Q * t.1 + C'))).card) →
      (∀ (Q C : K[X]) (pred : K[X] → Prop),
        letI : Fintype (Polynomial.degreeLT K m₀) := fintypeDegreeLTK K m₀
        ∃ C' : K[X], (IsCoprime Q C → IsCoprime Q C') ∧
          (∀ d : ℕ, C.natDegree ≤ d → Q.natDegree + m₀ ≤ d → C'.natDegree ≤ d) ∧
          ((Finset.univ : Finset α₀).filter (fun a₀ => pred (Q * val₀ a₀ + C))).card =
            ((Finset.univ : Finset (Polynomial.degreeLT K m₀)).filter (fun t => pred (Q * t.1 + C'))).card) →
      (∀ (Q₁' Q₂' C₁' C₂' : K[X]), IsCoprime Q₁' C₁' →
        Q₂' * C₁' + Q₁' * C₂' ≠ 0 → (Q₂' * C₁' + Q₁' * C₂').natDegree ≤ 2 * m →
        (((Finset.univ : Finset α₁).filter (fun a₁ =>
          P.D_gcd < (monicGcdK (Q₁' * val₁ a₁ + C₁') (Q₂' * val₁ a₁ + C₂')).natDegree)).card : ℝ) / (qK K : ℝ) ^ m₁ ≤
          3 / (m : ℝ) ^ 4) →
      (∀ (Q₁' Q₂' C₁' C₂' : K[X]), IsCoprime Q₁' C₁' →
        Q₂' * C₁' + Q₁' * C₂' ≠ 0 → (Q₂' * C₁' + Q₁' * C₂').natDegree ≤ 2 * m →
        (((Finset.univ : Finset α₀).filter (fun a₀ =>
          P.D_gcd < (monicGcdK (Q₁' * val₀ a₀ + C₁') (Q₂' * val₀ a₀ + C₂')).natDegree)).card : ℝ) / (qK K : ℝ) ^ m₀ ≤
          3 / (m : ℝ) ^ 4) →
      |(1 / ((qK K : ℝ) ^ m₁ * (qK K : ℝ) ^ m₀)) *
        ∑ a₁ : α₁, ∑ a₀ : α₀,
          (∏ r : Bool,
            ((if IsCoprime (gof r) (bof' r * ((val₀ a₀) ^ 2 + Polynomial.X * (val₁ a₁) ^ 2) + hof' r) then (1 : ℤ) else 0) *
              muK ((cof r * val₀ a₀ + Eof r) ^ 2 + Polynomial.X * (cof r * val₁ a₁ + Dof r) ^ 2) : ℤ) : ℝ)| ≤
        C_m * Ftot ^ 2 * (((B_max : ℝ) + Real.log (m : ℝ)) / (m : ℝ)) ^ 2 := by
    intro α₁ α₀ _ _ _ _ val₁ val₀ m₁ m₀ hm₁ hm₀ hcard₁ hcard₀ hdeg₁ hdeg₀ hpart₀ hpart₁ htr₁ htr₀ hcross₁ hcross₀
    set mBox₀ := m₀ - P.K_top
    set mBox₁ := m₁ - P.K_top
    set S₁ : Finset α₁ := Finset.univ
    set S₀ : Finset α₀ := Finset.univ
    have hS₁card : (S₁.card : ℝ) = (qK K : ℝ) ^ m₁ := by dsimp only [S₁]; rw [Finset.card_univ, hcard₁]; push_cast; rfl
    have hS₀card : (S₀.card : ℝ) = (qK K : ℝ) ^ m₀ := by dsimp only [S₀]; rw [Finset.card_univ, hcard₀]; push_cast; rfl
    have hS₁ne : S₁.Nonempty := Finset.card_pos.mp (by rw [Finset.card_univ, hcard₁]; exact pow_pos (qK_pos (K := K)) _)
    have hS₀ne : S₀.Nonempty := Finset.card_pos.mp (by rw [Finset.card_univ, hcard₀]; exact pow_pos (qK_pos (K := K)) _)
    let Mat : α₁ → α₀ → ℤ := fun a₁ a₀ =>
      ∏ r : Bool,
        ((if IsCoprime (gof r) (bof' r * ((val₀ a₀) ^ 2 + Polynomial.X * (val₁ a₁) ^ 2) + hof' r) then (1 : ℤ) else 0) *
          muK ((cof r * val₀ a₀ + Eof r) ^ 2 + Polynomial.X * (cof r * val₁ a₁ + Dof r) ^ 2))
    have hMat_abs : ∀ a₁ ∈ S₁, ∀ a₀ ∈ S₀, |Mat a₁ a₀| ≤ 1 := fun a₁ _ a₀ _ => by
      dsimp only [Mat]; rw [Finset.abs_prod]
      refine (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun r _ => ?_)).trans_eq Finset.prod_const_one
      rw [abs_mul]; split_ifs
      · simpa using abs_muK_le_one _
      · simp
    set E₁ : Finset α₁ := S₁.filter (fun a₁ =>
      (∃ r : Bool, isBadSingleCondK (m + (cDof r).natDegree - P.κ₀) (m + (cDof r).natDegree)
        P.j₀ P.hstar P.D₀ (mBox₀ - P.j₀) (m + (cDof r).natDegree) ((mBox₀ - P.j₀) / 2) ((mBox₀ + 1) / 2)
        (cDof r * val₁ a₁ + Dtilde r)) ∨
      P.D_gcd < (monicGcdK (cDof false * val₁ a₁ + Dtilde false) (cDof true * val₁ a₁ + Dtilde true)).natDegree)
    set E₀ : Finset α₀ := S₀.filter (fun a₀ =>
      (∃ r : Bool, isBadSingleCondK (m + (cEof r).natDegree - P.κ₀) (m + (cEof r).natDegree + 1)
        P.j₀ P.hstar P.D₀ (mBox₁ - P.j₀) (m + (cEof r).natDegree + 1) ((mBox₁ - P.j₀) / 2) ((mBox₁ + 1) / 2)
        (cEof r * val₀ a₀ + Etilde r)) ∨
      P.D_gcd < (monicGcdK (cEof false * val₀ a₀ + Etilde false) (cEof true * val₀ a₀ + Etilde true)).natDegree)
    -- (1) Good-row average `Q₁ ≤ C₁ / m^3`
    have hQ₁ : (∑ a₁ ∈ S₁ \ E₁, |(∑ a₀ ∈ S₀, (Mat a₁ a₀ : ℝ))|) / ((S₁.card : ℝ) * (S₀.card : ℝ)) ≤ C₁ / (m : ℝ) ^ 3 := by
      have hpt : ∀ a₁ ∈ S₁ \ E₁, |(∑ a₀ ∈ S₀, (Mat a₁ a₀ : ℝ))| / (qK K : ℝ) ^ m₀ ≤ C₁ / (m : ℝ) ^ 3 := fun a₁ ha₁ => by
        have hnb : ¬ ((∃ r : Bool, isBadSingleCondK (m + (cDof r).natDegree - P.κ₀) (m + (cDof r).natDegree)
            P.j₀ P.hstar P.D₀ (mBox₀ - P.j₀) (m + (cDof r).natDegree) ((mBox₀ - P.j₀) / 2) ((mBox₀ + 1) / 2)
            (cDof r * val₁ a₁ + Dtilde r)) ∨
          P.D_gcd < (monicGcdK (cDof false * val₁ a₁ + Dtilde false) (cDof true * val₁ a₁ + Dtilde true)).natDegree) :=
          fun hb => (Finset.mem_sdiff.mp ha₁).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
        push Not at hnb
        have h1 := good_row_step1_general_le hm10k hB1 hB_le_m hm₀ P gof cof bof' hof' Eof Dof dof cDof Dtilde
          hgm hcm hgc_deg (fun r => (hD_quot r).1) (fun r => (hD_quot r).2.2.1) (fun r => (hD_quot r).2.2.2.1)
          hE_deg hD_deg val₀ hpart₀ (val₁ a₁) (hm₁ ▸ hdeg₁ a₁) hnb.1 hnb.2
        simpa [Mat, C₁] using h1
      rw [hS₁card, hS₀card]
      have hcard_le : ((S₁ \ E₁).card : ℝ) ≤ (qK K : ℝ) ^ m₁ := by
        rw [← hS₁card]; exact_mod_cast Finset.card_le_card (Finset.sdiff_subset (s := S₁) (t := E₁))
      calc _ = (∑ a₁ ∈ S₁ \ E₁, |(∑ a₀ ∈ S₀, (Mat a₁ a₀ : ℝ))| / (qK K : ℝ) ^ m₀) / (qK K : ℝ) ^ m₁ := by
            rw [← Finset.sum_div, div_div, mul_comm]
        _ ≤ (∑ _a₁ ∈ S₁ \ E₁, C₁ / (m : ℝ) ^ 3) / (qK K : ℝ) ^ m₁ :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum hpt) (by positivity)
        _ = (((S₁ \ E₁).card : ℝ) / (qK K : ℝ) ^ m₁) * (C₁ / (m : ℝ) ^ 3) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ 1 * (C₁ / (m : ℝ) ^ 3) := mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hcard_le) (by positivity)
        _ = C₁ / (m : ℝ) ^ 3 := one_mul _
    -- (2) Good-column Gram `L²` bound `B_L2 ≤ CL2 / m^4`
    have hB_L2 : (∑ a₁ ∈ S₁, (∑ a₀ ∈ S₀ \ E₀, (Mat a₁ a₀ : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2) ≤
        CL2 / (m : ℝ) ^ 4 := by
      rw [gram_l2_expand_eq, hS₁card, hS₀card]
      set GoodPair : α₀ → α₀ → Prop := fun a₀ a₀' =>
        ∀ r₁ r₂ : Bool, (monicGcdK (cEof r₁ * val₀ a₀ + Etilde r₁) (cEof r₂ * val₀ a₀' + Etilde r₂)).natDegree ≤ P.D_gcd
      have hcross_bad_cnt : ∀ a₀ ∈ S₀ \ E₀,
          (((S₀ \ E₀).filter (fun a₀' => ¬ GoodPair a₀ a₀')).card : ℝ) / (qK K : ℝ) ^ m₀ ≤ 12 / (m : ℝ) ^ 4 := fun a₀ ha₀ => by
        have hnot0 : ¬ ((∃ r : Bool, isBadSingleCondK (m + (cEof r).natDegree - P.κ₀) (m + (cEof r).natDegree + 1)
            P.j₀ P.hstar P.D₀ (mBox₁ - P.j₀) (m + (cEof r).natDegree + 1) ((mBox₁ - P.j₀) / 2) ((mBox₁ + 1) / 2)
            (cEof r * val₀ a₀ + Etilde r)) ∨
          P.D_gcd < (monicGcdK (cEof false * val₀ a₀ + Etilde false) (cEof true * val₀ a₀ + Etilde true)).natDegree) :=
          fun hb => (Finset.mem_sdiff.mp ha₀).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
        push Not at hnot0
        have hW_ne : ∀ r, cEof r * val₀ a₀ + Etilde r ≠ 0 := fun r h0 => hnot0.1 r (Or.inl h0)
        have hW_deg : ∀ r, (cEof r * val₀ a₀ + Etilde r).natDegree ≤ 2 * m := fun r =>
          (Polynomial.natDegree_add_le _ _).trans (max_le
            (Polynomial.natDegree_mul_le.trans (by have := hcE_deg r; have := hdeg₀ a₀; omega))
            (by have := hEtilde_deg r; have := hcE_deg r; omega))
        have hcov : (S₀ \ E₀).filter (fun a₀' => ¬ GoodPair a₀ a₀') ⊆
            ((Finset.univ : Finset Bool) ×ˢ Finset.univ).biUnion (fun p =>
              (Finset.univ : Finset α₀).filter (fun a₀' =>
                P.D_gcd < (monicGcdK (cEof p.2 * val₀ a₀' + Etilde p.2) (cEof p.1 * val₀ a₀ + Etilde p.1)).natDegree)) := by
          intro a₀' ha'
          have hng := (Finset.mem_filter.mp ha').2
          dsimp only [GoodPair] at hng; push Not at hng
          obtain ⟨r₁, r₂, hgt⟩ := hng
          have hsym : (monicGcdK (cEof r₁ * val₀ a₀ + Etilde r₁) (cEof r₂ * val₀ a₀' + Etilde r₂)).natDegree =
              (monicGcdK (cEof r₂ * val₀ a₀' + Etilde r₂) (cEof r₁ * val₀ a₀ + Etilde r₁)).natDegree := by
            have h1 : monicGcdK (cEof r₁ * val₀ a₀ + Etilde r₁) (cEof r₂ * val₀ a₀' + Etilde r₂) ∣
                monicGcdK (cEof r₂ * val₀ a₀' + Etilde r₂) (cEof r₁ * val₀ a₀ + Etilde r₁) :=
              dvd_monicGcdK (Or.inr (hW_ne r₁)) (monicGcdK_dvd_right (Or.inl (hW_ne r₁))) (monicGcdK_dvd_left (Or.inl (hW_ne r₁)))
            have h2 : monicGcdK (cEof r₂ * val₀ a₀' + Etilde r₂) (cEof r₁ * val₀ a₀ + Etilde r₁) ∣
                monicGcdK (cEof r₁ * val₀ a₀ + Etilde r₁) (cEof r₂ * val₀ a₀' + Etilde r₂) :=
              dvd_monicGcdK (Or.inl (hW_ne r₁)) (monicGcdK_dvd_right (Or.inr (hW_ne r₁))) (monicGcdK_dvd_left (Or.inr (hW_ne r₁)))
            exact le_antisymm (Polynomial.natDegree_le_of_dvd h1 (monicGcdK_monic _ _).ne_zero)
              (Polynomial.natDegree_le_of_dvd h2 (monicGcdK_monic _ _).ne_zero)
          exact Finset.mem_biUnion.mpr ⟨(r₁, r₂), Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsym ▸ hgt⟩⟩
        have hnat : ((S₀ \ E₀).filter (fun a₀' => ¬ GoodPair a₀ a₀')).card ≤
            ∑ p ∈ (Finset.univ : Finset Bool) ×ˢ Finset.univ,
              ((Finset.univ : Finset α₀).filter (fun a₀' =>
                P.D_gcd < (monicGcdK (cEof p.2 * val₀ a₀' + Etilde p.2) (cEof p.1 * val₀ a₀ + Etilde p.1)).natDegree)).card :=
          (Finset.card_le_card hcov).trans Finset.card_biUnion_le
        have hper_p : ∀ p : Bool × Bool,
            (((Finset.univ : Finset α₀).filter (fun a₀' =>
              P.D_gcd < (monicGcdK (cEof p.2 * val₀ a₀' + Etilde p.2) (cEof p.1 * val₀ a₀ + Etilde p.1)).natDegree)).card : ℝ) /
              (qK K : ℝ) ^ m₀ ≤ 3 / (m : ℝ) ^ 4 := fun p => by
          obtain ⟨C', hC'cop, _, hceq⟩ := htr₀ (cEof p.2) (Etilde p.2)
            (fun f => P.D_gcd < (monicGcdK f (cEof p.1 * val₀ a₀ + Etilde p.1)).natDegree)
          let _ : Fintype (Polynomial.degreeLT K m₀) := fintypeDegreeLTK K m₀
          have hceq' : ((Finset.univ : Finset α₀).filter (fun a₀' =>
              P.D_gcd < (monicGcdK (cEof p.2 * val₀ a₀' + Etilde p.2) (cEof p.1 * val₀ a₀ + Etilde p.1)).natDegree)).card =
              ((Finset.univ : Finset (Polynomial.degreeLT K m₀)).filter (fun t =>
                P.D_gcd < (monicGcdK (cEof p.2 * t.1 + C') (cEof p.1 * val₀ a₀ + Etilde p.1)).natDegree)).card := by
            convert hceq
          rw [hceq']
          have hαpos : (0 : ℝ) < 1 / (2 * (P.j₁ : ℝ)) := by have := P.hj1_1; positivity
          have hαhalf : 1 / (2 * (P.j₁ : ℝ)) ≤ 1 / 2 := by
            have h1 : (1 : ℝ) ≤ (P.j₁ : ℝ) := by exact_mod_cast P.hj1_1
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          have hgcd := density_apModQ_gcd_with_fixed_G_le_coprime (m := m₀) (j₁ := P.j₁) (D_gcd := P.D_gcd)
            P.hj1_1 (by omega) hαpos hαhalf (hC'cop (hE_quot p.2).2.2.2.2) (hW_ne p.1)
          refine hgcd.trans ?_
          have h1 : ((cEof p.1 * val₀ a₀ + Etilde p.1).natDegree : ℝ) * (qK K : ℝ) ^ (-(P.j₁ : ℤ)) ≤ 2 / (m : ℝ) ^ 5 := by
            calc _ ≤ (2 * (m : ℝ)) * (1 / (m : ℝ) ^ 6) := mul_le_mul (by exact_mod_cast hW_deg p.1) P.hqj1 (by positivity) (by positivity)
              _ = 2 / (m : ℝ) ^ 5 := by field_simp [hm_pos.ne']
          have h2 : 2 / (m : ℝ) ^ 5 + 1 / (m : ℝ) ^ 5 ≤ 3 / (m : ℝ) ^ 4 := by
            rw [show 2 / (m : ℝ) ^ 5 + 1 / (m : ℝ) ^ 5 = 3 / (m : ℝ) ^ 5 by ring]
            exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ hm1R (by decide))
          linarith [P.hrk_gcd]
        calc _ ≤ (∑ p ∈ (Finset.univ : Finset Bool) ×ˢ Finset.univ,
                  (((Finset.univ : Finset α₀).filter _).card : ℝ)) / (qK K : ℝ) ^ m₀ :=
                div_le_div_of_nonneg_right (by exact_mod_cast hnat) (by positivity)
          _ = ∑ p ∈ (Finset.univ : Finset Bool) ×ˢ Finset.univ,
                (((Finset.univ : Finset α₀).filter _).card : ℝ) / (qK K : ℝ) ^ m₀ := Finset.sum_div _ _ _
          _ ≤ ∑ _p ∈ (Finset.univ : Finset Bool) ×ˢ Finset.univ, (3 / (m : ℝ) ^ 4) :=
                Finset.sum_le_sum (fun p _ => hper_p p)
          _ = 12 / (m : ℝ) ^ 4 := by
                rw [Finset.sum_const, Finset.card_product, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]; push_cast; ring
      have hgood_pair : ∀ a₀ ∈ S₀ \ E₀, ∀ a₀' ∈ S₀ \ E₀, GoodPair a₀ a₀' →
          |∑ a₁ ∈ S₁, (Mat a₁ a₀ : ℝ) * (Mat a₁ a₀' : ℝ)| / (qK K : ℝ) ^ m₁ ≤
            vdcPowConst 16 1 8 / (m : ℝ) ^ 4 := fun a₀ ha₀ a₀' ha₀' hgp => by
        have hnb0 : ∀ a ∈ S₀ \ E₀,
            (∀ r : Bool, ¬ isBadSingleCondK (m + (cEof r).natDegree - P.κ₀) (m + (cEof r).natDegree + 1)
              P.j₀ P.hstar P.D₀ (mBox₁ - P.j₀) (m + (cEof r).natDegree + 1)
              ((mBox₁ - P.j₀) / 2) ((mBox₁ + 1) / 2) (cEof r * val₀ a + Etilde r)) ∧
            (monicGcdK (cEof false * val₀ a + Etilde false) (cEof true * val₀ a + Etilde true)).natDegree ≤ P.D_gcd := fun a ha => by
          have hb : ¬ ((∃ r : Bool, isBadSingleCondK (m + (cEof r).natDegree - P.κ₀) (m + (cEof r).natDegree + 1)
              P.j₀ P.hstar P.D₀ (mBox₁ - P.j₀) (m + (cEof r).natDegree + 1)
              ((mBox₁ - P.j₀) / 2) ((mBox₁ + 1) / 2) (cEof r * val₀ a + Etilde r)) ∨
            P.D_gcd < (monicGcdK (cEof false * val₀ a + Etilde false) (cEof true * val₀ a + Etilde true)).natDegree) :=
            fun h' => (Finset.mem_sdiff.mp ha).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)
          push Not at hb; exact hb
        obtain ⟨hg0, hgcd0⟩ := hnb0 a₀ ha₀
        obtain ⟨hg0', hgcd0'⟩ := hnb0 a₀' ha₀'
        have h2 := good_col_step2_general_le hm10k hB1 hB_le_m hm₁ hm₀ P gof cof bof' hof' Eof Dof eof cEof Etilde
          hgm hcm hgc_deg (fun r => (hE_quot r).1) (fun r => (hE_quot r).2.2.1) (fun r => (hE_quot r).2.2.2.1)
          hE_deg hD_deg val₁ hpart₁ (val₀ a₀) (val₀ a₀') (hdeg₀ a₀) (hdeg₀ a₀') hg0 hg0' hgcd0 hgcd0' hgp
        simpa [Mat] using h2
      have hinner : ∀ a₀ ∈ S₀ \ E₀,
          (∑ a₀' ∈ S₀ \ E₀, (∑ a₁ ∈ S₁, (Mat a₁ a₀ : ℝ) * (Mat a₁ a₀' : ℝ))) / ((qK K : ℝ) ^ m₁ * (qK K : ℝ) ^ m₀) ≤
            CL2 / (m : ℝ) ^ 4 := fun a₀ ha₀ => by
        rw [← Finset.sum_filter_add_sum_filter_not (S₀ \ E₀) (GoodPair a₀), add_div]
        have h1 : (∑ a₀' ∈ (S₀ \ E₀).filter (GoodPair a₀), ∑ a₁ ∈ S₁, (Mat a₁ a₀ : ℝ) * (Mat a₁ a₀' : ℝ)) /
            ((qK K : ℝ) ^ m₁ * (qK K : ℝ) ^ m₀) ≤ vdcPowConst 16 1 8 / (m : ℝ) ^ 4 := by
          have hcard_g : (((S₀ \ E₀).filter (GoodPair a₀)).card : ℝ) ≤ (qK K : ℝ) ^ m₀ := by
            rw [← hS₀card]; exact_mod_cast Finset.card_le_card ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
          calc _ = (∑ a₀' ∈ (S₀ \ E₀).filter (GoodPair a₀),
                    (∑ a₁ ∈ S₁, (Mat a₁ a₀ : ℝ) * (Mat a₁ a₀' : ℝ)) / (qK K : ℝ) ^ m₁) / (qK K : ℝ) ^ m₀ := by
                  rw [← Finset.sum_div, div_div]
            _ ≤ (∑ a₀' ∈ (S₀ \ E₀).filter (GoodPair a₀),
                    |∑ a₁ ∈ S₁, (Mat a₁ a₀ : ℝ) * (Mat a₁ a₀' : ℝ)| / (qK K : ℝ) ^ m₁) / (qK K : ℝ) ^ m₀ :=
                  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun _ _ => div_le_div_of_nonneg_right (le_abs_self _) (by positivity))) (by positivity)
            _ ≤ (∑ _a₀' ∈ (S₀ \ E₀).filter (GoodPair a₀), vdcPowConst 16 1 8 / (m : ℝ) ^ 4) / (qK K : ℝ) ^ m₀ :=
                  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun a₀' ha' =>
                    hgood_pair a₀ ha₀ a₀' (Finset.mem_filter.mp ha').1 (Finset.mem_filter.mp ha').2)) (by positivity)
            _ = ((((S₀ \ E₀).filter (GoodPair a₀)).card : ℝ) / (qK K : ℝ) ^ m₀) * (vdcPowConst 16 1 8 / (m : ℝ) ^ 4) := by
                  rw [Finset.sum_const, nsmul_eq_mul]; ring
            _ ≤ 1 * (vdcPowConst 16 1 8 / (m : ℝ) ^ 4) :=
                  mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hcard_g)
                    (div_nonneg (by unfold vdcPowConst vdcTailConst vdcWalshConst; positivity) (by positivity))
            _ = _ := one_mul _
        have h2 : (∑ a₀' ∈ (S₀ \ E₀).filter (fun a₀' => ¬ GoodPair a₀ a₀'), ∑ a₁ ∈ S₁, (Mat a₁ a₀ : ℝ) * (Mat a₁ a₀' : ℝ)) /
            ((qK K : ℝ) ^ m₁ * (qK K : ℝ) ^ m₀) ≤ 12 / (m : ℝ) ^ 4 := by
          have htriv : ∀ a₀' ∈ S₀ \ E₀, (∑ a₁ ∈ S₁, (Mat a₁ a₀ : ℝ) * (Mat a₁ a₀' : ℝ)) ≤ (qK K : ℝ) ^ m₁ := fun a₀' ha₀' => by
            calc _ ≤ ∑ _a₁ ∈ S₁, (1 : ℝ) := Finset.sum_le_sum (fun a₁ ha₁ => by
                    have h1' : |(Mat a₁ a₀ : ℝ)| ≤ 1 := by exact_mod_cast hMat_abs a₁ ha₁ a₀ (Finset.mem_sdiff.mp ha₀).1
                    have h2' : |(Mat a₁ a₀' : ℝ)| ≤ 1 := by exact_mod_cast hMat_abs a₁ ha₁ a₀' (Finset.mem_sdiff.mp ha₀').1
                    exact (le_abs_self _).trans (by rw [abs_mul]; nlinarith [abs_nonneg (Mat a₁ a₀ : ℝ), abs_nonneg (Mat a₁ a₀' : ℝ)]))
              _ = (qK K : ℝ) ^ m₁ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, hS₁card]
          calc _ ≤ (∑ _a₀' ∈ (S₀ \ E₀).filter (fun a₀' => ¬ GoodPair a₀ a₀'), (qK K : ℝ) ^ m₁) /
                  ((qK K : ℝ) ^ m₁ * (qK K : ℝ) ^ m₀) :=
                div_le_div_of_nonneg_right (Finset.sum_le_sum (fun a₀' ha' => htriv a₀' (Finset.mem_filter.mp ha').1)) (by positivity)
            _ = (((S₀ \ E₀).filter (fun a₀' => ¬ GoodPair a₀ a₀')).card : ℝ) / (qK K : ℝ) ^ m₀ := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_comm ((qK K : ℝ) ^ m₁),
                  mul_div_mul_right _ _ (pow_pos hqpos m₁).ne']
            _ ≤ _ := hcross_bad_cnt a₀ ha₀
        dsimp only [CL2]; rw [add_div]; linarith
      have hcard0 : ((S₀ \ E₀).card : ℝ) ≤ (qK K : ℝ) ^ m₀ := by
        rw [← hS₀card]; exact_mod_cast Finset.card_le_card Finset.sdiff_subset
      calc _ = (∑ a₀ ∈ S₀ \ E₀, (∑ a₀' ∈ S₀ \ E₀, ∑ a₁ ∈ S₁, (Mat a₁ a₀ : ℝ) * (Mat a₁ a₀' : ℝ)) /
                ((qK K : ℝ) ^ m₁ * (qK K : ℝ) ^ m₀)) / (qK K : ℝ) ^ m₀ := by
            rw [← Finset.sum_div, div_div, sq]; ring
        _ ≤ (∑ _a₀ ∈ S₀ \ E₀, CL2 / (m : ℝ) ^ 4) / (qK K : ℝ) ^ m₀ :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum hinner) (by positivity)
        _ = (((S₀ \ E₀).card : ℝ) / (qK K : ℝ) ^ m₀) * (CL2 / (m : ℝ) ^ 4) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ 1 * (CL2 / (m : ℝ) ^ 4) := mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hcard0) (by positivity)
        _ = CL2 / (m : ℝ) ^ 4 := one_mul _
    -- (3) Bad row & column density bounds: `|E₁|/|S₁|, |E₀|/|S₀| ≤ Cδ * Ftot * (B_max + log m) / m`
    have hδ_gen : ∀ (γ : Type _) [Fintype γ] [DecidableEq γ] (val : γ → K[X])
        (m_d mBox_d : ℕ) (isEvenRow : Bool) (Qof Cof : Bool → K[X]),
        (m_d = m ∨ m_d = m + 1) →
        (mBox_d = m - P.K_top ∨ mBox_d = m + 1 - P.K_top) →
        (Fintype.card γ = qK K ^ m_d) →
        (∀ r, (Qof r).Monic) → (∀ r, (Qof r).natDegree ≤ B_max) →
        (∀ r, fBadModK (K := K) (Qof r) ≤ fBadModK (K := K) (bof r)) →
        (∀ r, IsCoprime (Qof r) (Cof r)) →
        (∀ r, (Cof r).natDegree ≤ m + (Qof r).natDegree + (if isEvenRow then 1 else 0)) →
        (Qof true * Cof false + Qof false * Cof true ≠ 0) →
        (m_d ≤ m + (if isEvenRow then 1 else 0)) →
        (∀ (Q C : K[X]) (pred : K[X] → Prop),
          letI : Fintype (Polynomial.degreeLT K m_d) := fintypeDegreeLTK K m_d
          ∃ C' : K[X], (IsCoprime Q C → IsCoprime Q C') ∧
            (∀ d : ℕ, C.natDegree ≤ d → Q.natDegree + m_d ≤ d → C'.natDegree ≤ d) ∧
            ((Finset.univ : Finset γ).filter (fun a => pred (Q * val a + C))).card =
              ((Finset.univ : Finset (Polynomial.degreeLT K m_d)).filter (fun t => pred (Q * t.1 + C'))).card) →
        (∀ (Q₁' Q₂' C₁' C₂' : K[X]), IsCoprime Q₁' C₁' →
          Q₂' * C₁' + Q₁' * C₂' ≠ 0 → (Q₂' * C₁' + Q₁' * C₂').natDegree ≤ 2 * m →
          (((Finset.univ : Finset γ).filter (fun a =>
            P.D_gcd < (monicGcdK (Q₁' * val a + C₁') (Q₂' * val a + C₂')).natDegree)).card : ℝ) / (qK K : ℝ) ^ m_d ≤
            3 / (m : ℝ) ^ 4) →
        ((((Finset.univ : Finset γ).filter (fun a =>
          (∃ r : Bool, isBadSingleCondK (m + (Qof r).natDegree - P.κ₀) (m + (Qof r).natDegree + (if isEvenRow then 1 else 0))
            P.j₀ P.hstar P.D₀ (mBox_d - P.j₀) (m + (Qof r).natDegree + (if isEvenRow then 1 else 0))
            ((mBox_d - P.j₀) / 2) ((mBox_d + 1) / 2) (Qof r * val a + Cof r)) ∨
          P.D_gcd < (monicGcdK (Qof false * val a + Cof false) (Qof true * val a + Cof true)).natDegree)).card : ℝ) /
          ((Finset.univ : Finset γ).card : ℝ)) ≤ Cδ * Ftot * ((B_max : ℝ) + Real.log (m : ℝ)) / (m : ℝ) :=
      fun γ _ _ val m_d mBox_d isEvenRow Qof Cof hm_d hmB hcard hQm hQB hfBle hcop hCdeg hcrne hmd_le htr hcr => by
      have hScard : ((Finset.univ : Finset γ).card : ℝ) = (qK K : ℝ) ^ m_d := by rw [Finset.card_univ, hcard]; push_cast; rfl
      rw [hScard]
      set d_of : Bool → ℕ := fun r => m + (Qof r).natDegree + (if isEvenRow then 1 else 0)
      set Eall := (Finset.univ : Finset γ).filter (fun a =>
        (∃ r : Bool, isBadSingleCondK (m + (Qof r).natDegree - P.κ₀) (d_of r)
          P.j₀ P.hstar P.D₀ (mBox_d - P.j₀) (d_of r) ((mBox_d - P.j₀) / 2) ((mBox_d + 1) / 2)
          (Qof r * val a + Cof r)) ∨
        P.D_gcd < (monicGcdK (Qof false * val a + Cof false) (Qof true * val a + Cof true)).natDegree)
      set Ea := (Finset.univ : Finset Bool).biUnion (fun r =>
        (Finset.univ : Finset γ).filter (fun a => isBadSingleCondK (m + (Qof r).natDegree - P.κ₀) (d_of r)
          P.j₀ P.hstar P.D₀ (mBox_d - P.j₀) (d_of r) ((mBox_d - P.j₀) / 2) ((mBox_d + 1) / 2)
          (Qof r * val a + Cof r)))
      set Eb := (Finset.univ : Finset γ).filter (fun a =>
        P.D_gcd < (monicGcdK (Qof false * val a + Cof false) (Qof true * val a + Cof true)).natDegree)
      have hsub : Eall ⊆ Ea ∪ Eb := fun a ha => by
        rcases (Finset.mem_filter.mp ha).2 with ⟨r, hr⟩ | hpg
        · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpg⟩)
      have ha_le : (Ea.card : ℝ) / (qK K : ℝ) ^ m_d ≤
          C_single * Ftot * ((B_max : ℝ) + Real.log (m : ℝ)) / (m : ℝ) := by
        calc _ ≤ (∑ r : Bool, (((Finset.univ : Finset γ).filter
                  (fun a => isBadSingleCondK (m + (Qof r).natDegree - P.κ₀) (d_of r)
                    P.j₀ P.hstar P.D₀ (mBox_d - P.j₀) (d_of r) ((mBox_d - P.j₀) / 2) ((mBox_d + 1) / 2)
                    (Qof r * val a + Cof r))).card : ℝ)) / (qK K : ℝ) ^ m_d :=
              div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_biUnion_le) (by positivity)
          _ = ∑ r : Bool, (((Finset.univ : Finset γ).filter
                (fun a => isBadSingleCondK (m + (Qof r).natDegree - P.κ₀) (d_of r)
                  P.j₀ P.hstar P.D₀ (mBox_d - P.j₀) (d_of r) ((mBox_d - P.j₀) / 2) ((mBox_d + 1) / 2)
                  (Qof r * val a + Cof r))).card : ℝ) / (qK K : ℝ) ^ m_d := Finset.sum_div _ _ _
          _ ≤ ∑ r : Bool, fBadModK (K := K) (bof r) * C_single * ((B_max : ℝ) + Real.log (m : ℝ)) / (m : ℝ) :=
              Finset.sum_le_sum (fun r _ => by
                let _ : Fintype (Polynomial.degreeLT K m_d) := fintypeDegreeLTK K m_d
                obtain ⟨C', hC'cop, hC'deg, hceq⟩ := htr (Qof r) (Cof r)
                  (isBadSingleCondK (m + (Qof r).natDegree - P.κ₀) (d_of r)
                    P.j₀ P.hstar P.D₀ (mBox_d - P.j₀) (d_of r) ((mBox_d - P.j₀) / 2) ((mBox_d + 1) / 2))
                have hceq' : ((Finset.univ : Finset γ).filter
                    (fun a => isBadSingleCondK (m + (Qof r).natDegree - P.κ₀) (d_of r)
                      P.j₀ P.hstar P.D₀ (mBox_d - P.j₀) (d_of r) ((mBox_d - P.j₀) / 2) ((mBox_d + 1) / 2)
                      (Qof r * val a + Cof r))).card =
                    ((Finset.univ : Finset (Polynomial.degreeLT K m_d)).filter
                      (fun t => isBadSingleCondK (m + (Qof r).natDegree - P.κ₀) (d_of r)
                        P.j₀ P.hstar P.D₀ (mBox_d - P.j₀) (d_of r) ((mBox_d - P.j₀) / 2) ((mBox_d + 1) / 2)
                        (Qof r * t.1 + C'))).card := by convert hceq
                rw [hceq']
                have hd_cases : d_of r = m + (Qof r).natDegree ∨ d_of r = m + (Qof r).natDegree + 1 := by
                  dsimp only [d_of]; cases isEvenRow <;> simp
                have h1 := density_isBadGeneralCondK_degLT_le hm10k hB1 hB_le_m P hm_d (hQm r) (hQB r)
                  (hC'cop (hcop r)) hd_cases hmB (fun t _ => by
                    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (hC'deg (d_of r) (hCdeg r) (by dsimp only [d_of]; omega)))
                    by_cases h0 : t.1 = 0
                    · simp [h0]
                    · exact Polynomial.natDegree_mul_le.trans (by have := natDegree_lt_of_mem_degreeLTK t.2 h0; dsimp only [d_of]; omega))
                refine h1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (hfBle r) hCs_pos.le) (by positivity)) hm_pos.le))
          _ = C_single * Ftot * ((B_max : ℝ) + Real.log (m : ℝ)) / (m : ℝ) := by
                rw [Fintype.sum_bool]; simp only [Ftot, bof, Bool.false_eq_true, ↓reduceIte]; ring
      have hb_le : (Eb.card : ℝ) / (qK K : ℝ) ^ m_d ≤ 8 * Ftot * ((B_max : ℝ) + Real.log (m : ℝ)) / (m : ℝ) := by
        have hcr_deg : (Qof true * Cof false + Qof false * Cof true).natDegree ≤ 2 * m :=
          (Polynomial.natDegree_add_le _ _).trans (max_le
            (Polynomial.natDegree_mul_le.trans (by have := hQB true; have := hCdeg false; have := hQB false; split_ifs at * <;> omega))
            (Polynomial.natDegree_mul_le.trans (by have := hQB false; have := hCdeg true; have := hQB true; split_ifs at * <;> omega)))
        have h1 := hcr (Qof false) (Qof true) (Cof false) (Cof true) (hcop false) hcrne hcr_deg
        refine h1.trans ?_
        rw [div_le_div_iff₀ (by positivity) hm_pos]
        have h1m : (1 : ℝ) ≤ (B_max : ℝ) + Real.log (m : ℝ) := by linarith [show (0 : ℝ) ≤ (B_max : ℝ) by positivity]
        have hm4 : (m : ℝ) ≤ (m : ℝ) ^ 4 := by
          simpa using pow_le_pow_right₀ hm1R (by decide : 1 ≤ 4)
        calc 3 * (m : ℝ) ≤ 8 * Ftot * (m : ℝ) := by nlinarith
          _ ≤ 8 * Ftot * ((B_max : ℝ) + Real.log (m : ℝ)) * (m : ℝ) ^ 4 := by
              have hprod : (m : ℝ) ≤ ((B_max : ℝ) + Real.log (m : ℝ)) * (m : ℝ) ^ 4 := by nlinarith
              calc 8 * Ftot * (m : ℝ) ≤ 8 * Ftot * (((B_max : ℝ) + Real.log (m : ℝ)) * (m : ℝ) ^ 4) :=
                    mul_le_mul_of_nonneg_left hprod (by linarith)
                _ = _ := by ring
      have hcu : (Eall.card : ℝ) ≤ (Ea.card : ℝ) + (Eb.card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le Ea Eb)
      calc (Eall.card : ℝ) / (qK K : ℝ) ^ m_d
          ≤ ((Ea.card : ℝ) + (Eb.card : ℝ)) / (qK K : ℝ) ^ m_d := div_le_div_of_nonneg_right hcu (by positivity)
        _ = (Ea.card : ℝ) / (qK K : ℝ) ^ m_d + (Eb.card : ℝ) / (qK K : ℝ) ^ m_d := add_div _ _ _
        _ ≤ Cδ * Ftot * ((B_max : ℝ) + Real.log (m : ℝ)) / (m : ℝ) := by
            have hsum := add_le_add ha_le hb_le
            have heq : C_single * Ftot * ((B_max : ℝ) + Real.log (m : ℝ)) / (m : ℝ) +
                8 * Ftot * ((B_max : ℝ) + Real.log (m : ℝ)) / (m : ℝ) =
                Cδ * Ftot * ((B_max : ℝ) + Real.log (m : ℝ)) / (m : ℝ) := by dsimp only [Cδ]; ring
            linarith
    have hδ1 : (E₁.card : ℝ) / (S₁.card : ℝ) ≤ Cδ * Ftot * ((B_max : ℝ) + Real.log (m : ℝ)) / (m : ℝ) := by
      simpa [E₁, S₁] using hδ_gen α₁ val₁ m₁ mBox₀ false cDof Dtilde (Or.inl hm₁)
        (by dsimp only [mBox₀]; rcases hm₀ with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl])
        hcard₁ (fun r => (hD_quot r).2.1) hcD_deg hfBad_cD (fun r => (hD_quot r).2.2.2.2)
        (fun r => by simpa using hDtilde_deg r) hGD_tilde_ne (by omega) htr₁ hcross₁
    have hδ0 : (E₀.card : ℝ) / (S₀.card : ℝ) ≤ Cδ * Ftot * ((B_max : ℝ) + Real.log (m : ℝ)) / (m : ℝ) := by
      simpa [E₀, S₀] using hδ_gen α₀ val₀ m₀ mBox₁ true cEof Etilde hm₀
        (Or.inl (by dsimp only [mBox₁]; rw [hm₁]))
        hcard₀ (fun r => (hE_quot r).2.1) hcE_deg hfBad_cE (fun r => (hE_quot r).2.2.2.2)
        (fun r => by simpa using hEtilde_deg r) hGE_tilde_ne (by simp; omega) htr₀ hcross₀
    -- (4) Assemble via `Part29c1.quadrant_l1_le_of_good_and_l2`
    set u : ℝ := ((B_max : ℝ) + Real.log (m : ℝ)) / (m : ℝ)
    have hu_nn : 0 ≤ u := by dsimp only [u]; positivity
    have h1m_le_u : 1 / (m : ℝ) ≤ u := by
      dsimp only [u]; rw [div_le_div_iff₀ hm_pos hm_pos]
      nlinarith [show (0 : ℝ) ≤ (B_max : ℝ) by positivity]
    have hquad := quadrant_l1_le_of_good_and_l2 S₁ S₀ E₁ E₀ (Finset.filter_subset _ _) (Finset.filter_subset _ _) hS₁ne hS₀ne Mat hMat_abs
    have hlhs_le : |(1 / ((qK K : ℝ) ^ m₁ * (qK K : ℝ) ^ m₀)) *
        ∑ a₁ : α₁, ∑ a₀ : α₀, (∏ r : Bool,
          ((if IsCoprime (gof r) (bof' r * ((val₀ a₀) ^ 2 + Polynomial.X * (val₁ a₁) ^ 2) + hof' r) then (1 : ℤ) else 0) *
            muK ((cof r * val₀ a₀ + Eof r) ^ 2 + Polynomial.X * (cof r * val₁ a₁ + Dof r) ^ 2) : ℤ) : ℝ)| ≤
        (∑ a₁ ∈ S₁, |(∑ a₀ ∈ S₀, (Mat a₁ a₀ : ℝ))|) / ((S₁.card : ℝ) * (S₀.card : ℝ)) := by
      have hcast : (∑ a₁ : α₁, ∑ a₀ : α₀, (∏ r : Bool,
          ((if IsCoprime (gof r) (bof' r * ((val₀ a₀) ^ 2 + Polynomial.X * (val₁ a₁) ^ 2) + hof' r) then (1 : ℤ) else 0) *
            muK ((cof r * val₀ a₀ + Eof r) ^ 2 + Polynomial.X * (cof r * val₁ a₁ + Dof r) ^ 2) : ℤ) : ℝ)) =
          ∑ a₁ ∈ S₁, ∑ a₀ ∈ S₀, (Mat a₁ a₀ : ℝ) := by
        refine Finset.sum_congr rfl (fun a₁ _ => Finset.sum_congr rfl (fun a₀ _ => by dsimp only [Mat]; rw [Int.cast_prod]))
      rw [hcast, hS₁card, hS₀card, one_div_mul_eq_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (qK K : ℝ) ^ m₁ * (qK K : ℝ) ^ m₀)]
      exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    have hFsq_ge1 : (1 : ℝ) ≤ Ftot ^ 2 := by nlinarith
    have ht1 : C₁ / (m : ℝ) ^ 3 ≤ C₁ * Ftot ^ 2 * u ^ 2 := by
      have h1 : 1 / (m : ℝ) ^ 3 ≤ u ^ 2 := by
        have hsq := pow_le_pow_left₀ (by positivity) h1m_le_u 2
        have h32 : 1 / (m : ℝ) ^ 3 ≤ (1 / (m : ℝ)) ^ 2 := by
          rw [one_div_pow]; exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ hm1R (by decide))
        exact h32.trans hsq
      calc C₁ / (m : ℝ) ^ 3 = C₁ * 1 * (1 / (m : ℝ) ^ 3) := by ring
        _ ≤ C₁ * Ftot ^ 2 * u ^ 2 := mul_le_mul (mul_le_mul_of_nonneg_left hFsq_ge1 hC1_nn) h1 (by positivity) (by positivity)
    have hδ1u : (E₁.card : ℝ) / (S₁.card : ℝ) ≤ Cδ * Ftot * u := by
      dsimp only [u]; rwa [← mul_div_assoc]
    have hδ0u : (E₀.card : ℝ) / (S₀.card : ℝ) ≤ Cδ * Ftot * u := by
      dsimp only [u]; rwa [← mul_div_assoc]
    have hCδF_nn : 0 ≤ Cδ * Ftot * u := mul_nonneg (mul_nonneg hCδ_pos.le (by linarith)) hu_nn
    have ht2 : ((E₁.card : ℝ) / (S₁.card : ℝ)) * ((E₀.card : ℝ) / (S₀.card : ℝ)) ≤ Cδ ^ 2 * Ftot ^ 2 * u ^ 2 := by
      have h1 := mul_le_mul hδ1u hδ0u (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hCδF_nn
      linarith
    have ht3 : Real.sqrt (((E₁.card : ℝ) / (S₁.card : ℝ)) *
        ((∑ a₁ ∈ S₁, (∑ a₀ ∈ S₀ \ E₀, (Mat a₁ a₀ : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2))) ≤
        Real.sqrt (Cδ * CL2) * Ftot ^ 2 * u ^ 2 := by
      have hprod : ((E₁.card : ℝ) / (S₁.card : ℝ)) *
          ((∑ a₁ ∈ S₁, (∑ a₀ ∈ S₀ \ E₀, (Mat a₁ a₀ : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2)) ≤
          (Cδ * CL2) * (Ftot ^ 2 * u ^ 2) ^ 2 := by
        have hsum_nn : 0 ≤ (∑ a₁ ∈ S₁, (∑ a₀ ∈ S₀ \ E₀, (Mat a₁ a₀ : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2) :=
          div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
        have h1 := mul_le_mul hδ1u hB_L2 hsum_nn hCδF_nn
        have hu4 : u / (m : ℝ) ^ 4 ≤ (u ^ 2) ^ 2 := by
          have h3 : (1 / (m : ℝ)) ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ (by positivity) h1m_le_u 3
          have h43 : 1 / (m : ℝ) ^ 4 ≤ (1 / (m : ℝ)) ^ 3 := by
            rw [one_div_pow]; exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ hm1R (by decide))
          calc u / (m : ℝ) ^ 4 = u * (1 / (m : ℝ) ^ 4) := by ring
            _ ≤ u * u ^ 3 := mul_le_mul_of_nonneg_left (h43.trans h3) hu_nn
            _ = (u ^ 2) ^ 2 := by ring
        have hF_le : Ftot ≤ Ftot ^ 4 := by nlinarith
        calc _ ≤ (Cδ * Ftot * u) * (CL2 / (m : ℝ) ^ 4) := h1
          _ = (Cδ * CL2) * (Ftot * (u / (m : ℝ) ^ 4)) := by ring
          _ ≤ (Cδ * CL2) * (Ftot ^ 4 * (u ^ 2) ^ 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hF_le hu4 (by positivity) (by positivity)) (by positivity)
          _ = (Cδ * CL2) * (Ftot ^ 2 * u ^ 2) ^ 2 := by ring
      calc _ ≤ Real.sqrt ((Cδ * CL2) * (Ftot ^ 2 * u ^ 2) ^ 2) := Real.sqrt_le_sqrt hprod
        _ = Real.sqrt (Cδ * CL2) * (Ftot ^ 2 * u ^ 2) := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
        _ = Real.sqrt (Cδ * CL2) * Ftot ^ 2 * u ^ 2 := by ring
    refine hlhs_le.trans (hquad.trans ?_)
    dsimp only [C_m]; linarith
  -- Helpers for cross-gcd and density transfer on `degreeLT` and `MonicDegK`
  have hcr_degLT : ∀ (m_d : ℕ), (m_d = m ∨ m_d = m + 1) →
      ∀ (Q₁' Q₂' C₁' C₂' : K[X]), IsCoprime Q₁' C₁' →
      Q₂' * C₁' + Q₁' * C₂' ≠ 0 → (Q₂' * C₁' + Q₁' * C₂').natDegree ≤ 2 * m →
      letI : Fintype (Polynomial.degreeLT K m_d) := fintypeDegreeLTK K m_d
      (((Finset.univ : Finset (Polynomial.degreeLT K m_d)).filter (fun a =>
        P.D_gcd < (monicGcdK (Q₁' * a.1 + C₁') (Q₂' * a.1 + C₂')).natDegree)).card : ℝ) / (qK K : ℝ) ^ m_d ≤
        3 / (m : ℝ) ^ 4 := fun m_d hm_d Q₁' Q₂' C₁' C₂' hcop1' hGD0 hGDdeg => by
    let _ : Fintype (Polynomial.degreeLT K m_d) := fintypeDegreeLTK K m_d
    have hαpos : (0 : ℝ) < 1 / (2 * (P.j₁ : ℝ)) := by have := P.hj1_1; positivity
    have hαhalf : 1 / (2 * (P.j₁ : ℝ)) ≤ 1 / 2 := by
      have : (1 : ℝ) ≤ (P.j₁ : ℝ) := by exact_mod_cast P.hj1_1
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h1 := density_apModQ_cross_gcd_le_coprime (m := m_d) (j₁ := P.j₁) (D_gcd := P.D_gcd)
      P.hj1_1 (by omega) hαpos hαhalf hcop1' hGD0
    have h2 : ((Q₂' * C₁' + Q₁' * C₂').natDegree : ℝ) * (qK K : ℝ) ^ (-(P.j₁ : ℤ)) ≤ 2 / (m : ℝ) ^ 5 := by
      calc _ ≤ (2 * (m : ℝ)) * (1 / (m : ℝ) ^ 6) := mul_le_mul (by exact_mod_cast hGDdeg) P.hqj1 (by positivity) (by positivity)
        _ = 2 / (m : ℝ) ^ 5 := by field_simp [hm_pos.ne']
    have h3 : 3 / (m : ℝ) ^ 5 ≤ 3 / (m : ℝ) ^ 4 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ hm1R (by decide))
    calc _ ≤ 2 / (m : ℝ) ^ 5 + 1 / (m : ℝ) ^ 5 := h1.trans (add_le_add h2 P.hrk_gcd)
      _ = 3 / (m : ℝ) ^ 5 := by ring
      _ ≤ 3 / (m : ℝ) ^ 4 := h3
  have hcr_monic : ∀ (m_d : ℕ), (m_d = m ∨ m_d = m + 1) →
      ∀ (Q₁' Q₂' C₁' C₂' : K[X]), IsCoprime Q₁' C₁' →
      Q₂' * C₁' + Q₁' * C₂' ≠ 0 → (Q₂' * C₁' + Q₁' * C₂').natDegree ≤ 2 * m →
      letI : Fintype (MonicDegK K m_d) := fintypeMonicDegK K m_d
      (((Finset.univ : Finset (MonicDegK K m_d)).filter (fun a =>
        P.D_gcd < (monicGcdK (Q₁' * a.1 + C₁') (Q₂' * a.1 + C₂')).natDegree)).card : ℝ) / (qK K : ℝ) ^ m_d ≤
        3 / (m : ℝ) ^ 4 := fun m_d hm_d Q₁' Q₂' C₁' C₂' hcop1' hGD0 hGDdeg => by
    let _ : Fintype (MonicDegK K m_d) := fintypeMonicDegK K m_d
    have hαpos : (0 : ℝ) < 1 / (2 * (P.j₁ : ℝ)) := by have := P.hj1_1; positivity
    have hαhalf : 1 / (2 * (P.j₁ : ℝ)) ≤ 1 / 2 := by
      have : (1 : ℝ) ≤ (P.j₁ : ℝ) := by exact_mod_cast P.hj1_1
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h1 := density_monicDegK_apModQ_cross_gcd_le_coprime (m := m_d) (j₁ := P.j₁) (D_gcd := P.D_gcd)
      P.hj1_1 (by omega) hαpos hαhalf hcop1' hGD0
    have h2 : ((Q₂' * C₁' + Q₁' * C₂').natDegree : ℝ) * (qK K : ℝ) ^ (-(P.j₁ : ℤ)) ≤ 2 / (m : ℝ) ^ 5 := by
      calc _ ≤ (2 * (m : ℝ)) * (1 / (m : ℝ) ^ 6) := mul_le_mul (by exact_mod_cast hGDdeg) P.hqj1 (by positivity) (by positivity)
        _ = 2 / (m : ℝ) ^ 5 := by field_simp [hm_pos.ne']
    have h3 : 3 / (m : ℝ) ^ 5 ≤ 3 / (m : ℝ) ^ 4 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ hm1R (by decide))
    calc _ ≤ 2 / (m : ℝ) ^ 5 + 1 / (m : ℝ) ^ 5 := h1.trans (add_le_add h2 P.hrk_gcd)
      _ = 3 / (m : ℝ) ^ 5 := by ring
      _ ≤ 3 / (m : ℝ) ^ 4 := h3
  have htr_degLT : ∀ (m_d : ℕ) (Q C : K[X]) (pred : K[X] → Prop),
      letI : Fintype (Polynomial.degreeLT K m_d) := fintypeDegreeLTK K m_d
      ∃ C' : K[X], (IsCoprime Q C → IsCoprime Q C') ∧
        (∀ d : ℕ, C.natDegree ≤ d → Q.natDegree + m_d ≤ d → C'.natDegree ≤ d) ∧
        ((Finset.univ : Finset (Polynomial.degreeLT K m_d)).filter (fun t => pred (Q * t.1 + C))).card =
          ((Finset.univ : Finset (Polynomial.degreeLT K m_d)).filter (fun t => pred (Q * t.1 + C'))).card :=
    fun _ _ C _ => ⟨C, id, fun _ h _ => h, rfl⟩
  have htr_monic : ∀ (m_d : ℕ) (Q C : K[X]) (pred : K[X] → Prop),
      letI : Fintype (MonicDegK K m_d) := fintypeMonicDegK K m_d
      letI : Fintype (Polynomial.degreeLT K m_d) := fintypeDegreeLTK K m_d
      ∃ C' : K[X], (IsCoprime Q C → IsCoprime Q C') ∧
        (∀ d : ℕ, C.natDegree ≤ d → Q.natDegree + m_d ≤ d → C'.natDegree ≤ d) ∧
        ((Finset.univ : Finset (MonicDegK K m_d)).filter (fun a => pred (Q * a.1 + C))).card =
          ((Finset.univ : Finset (Polynomial.degreeLT K m_d)).filter (fun t => pred (Q * t.1 + C'))).card :=
    fun m_d Q C pred => ⟨Q * Polynomial.X ^ m_d + C,
      fun ⟨u, v, huv⟩ => ⟨u - v * Polynomial.X ^ m_d, v, by linear_combination huv⟩,
      fun d hCd hQd => (Polynomial.natDegree_add_le _ _).trans
        (max_le (Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_X_pow]; exact hQd)) hCd),
      card_monicDegK_ap_pred_eq Q C pred⟩
  -- Pull global sign `ε_glob` out of the sum over `MonicDegK K A`
  have hprod_pt : ∀ a : K[X],
      muK (b₁ * a + h₁) * muK (b₂ * a + h₂) =
        ε_glob * ∏ r : Bool,
          ((if IsCoprime (gof r) (bof' r * (split0K a ^ 2 + Polynomial.X * split1K a ^ 2) + hof' r) then (1 : ℤ) else 0) *
            muK ((cof r * split0K a + Eof r) ^ 2 + Polynomial.X * (cof r * split1K a + Dof r) ^ 2)) := fun a => by
    rw [hmu_fac b₁ g₁ b₁' S₁ R₁ h₁ h₁' hb₁_g hh₁_g hb₁'_fac hg₁sf hS₁sf hcopS1 a,
      hmu_fac b₂ g₂ b₂' S₂ R₂ h₂ h₂' hb₂_g hh₂_g hb₂'_fac hg₂sf hS₂sf hcopS2 a, Fintype.prod_bool]
    simp only [ε_glob, gof, bof', hof', cof, Eof, Dof, c₁, c₂, E₁, E₂, D₁, D₂, Bool.false_eq_true, ↓reduceIte]
    ring
  have hm_to_A : C_m * Ftot ^ 2 * (((B_max : ℝ) + Real.log (m : ℝ)) / (m : ℝ)) ^ 2 ≤
      C_off * Ftot ^ 2 * (((B_max : ℝ) + Real.log (A : ℝ)) / (A : ℝ)) ^ 2 := by
    have hfrac : ((B_max : ℝ) + Real.log (m : ℝ)) / (m : ℝ) ≤ 4 * (((B_max : ℝ) + Real.log (A : ℝ)) / (A : ℝ)) := by
      have hA4m : (A : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast (by omega : A ≤ 4 * m)
      rw [← mul_div_assoc, div_le_div_iff₀ hm_pos hA_pos]
      have h1 := mul_le_mul (by linarith : (B_max : ℝ) + Real.log (m : ℝ) ≤ (B_max : ℝ) + Real.log (A : ℝ))
        hA4m hA_pos.le (by positivity)
      linarith
    have hsq := pow_le_pow_left₀ (by positivity) hfrac 2
    dsimp only [C_off]; nlinarith [mul_pos hCm_pos (sq_pos_of_pos (by linarith : 0 < Ftot))]
  refine le_trans ?_ hm_to_A
  have hpull_eps : |(1 / (qK K : ℝ) ^ A) *
      ∑ a : MonicDegK K A, ((muK (b₁ * a.1 + h₁) * muK (b₂ * a.1 + h₂) : ℤ) : ℝ)| =
      |(1 / (qK K : ℝ) ^ A) *
        ∑ a : MonicDegK K A,
          (∏ r : Bool,
            ((if IsCoprime (gof r) (bof' r * (split0K a.1 ^ 2 + Polynomial.X * split1K a.1 ^ 2) + hof' r) then (1 : ℤ) else 0) *
              muK ((cof r * split0K a.1 + Eof r) ^ 2 + Polynomial.X * (cof r * split1K a.1 + Dof r) ^ 2) : ℤ) : ℝ)| := by
    have hsum_eq : (∑ a : MonicDegK K A, ((muK (b₁ * a.1 + h₁) * muK (b₂ * a.1 + h₂) : ℤ) : ℝ)) =
        (ε_glob : ℝ) * ∑ a : MonicDegK K A,
          (∏ r : Bool,
            ((if IsCoprime (gof r) (bof' r * (split0K a.1 ^ 2 + Polynomial.X * split1K a.1 ^ 2) + hof' r) then (1 : ℤ) else 0) *
              muK ((cof r * split0K a.1 + Eof r) ^ 2 + Polynomial.X * (cof r * split1K a.1 + Dof r) ^ 2) : ℤ) : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun a _ => ?_)
      have h1 := hprod_pt a.1
      rw [h1, Int.cast_mul, Int.cast_prod]
    rw [hsum_eq, ← mul_assoc, mul_comm (1 / (qK K : ℝ) ^ A), mul_assoc, abs_mul,
      show |(ε_glob : ℝ)| = 1 by exact_mod_cast hε_abs, one_mul]
  rw [hpull_eps]
  have hcast_sum : ∀ {n₁ n₂ : ℕ} (hn : n₁ = n₂) (f : K[X] → ℝ),
      letI : Fintype (MonicDegK K n₁) := fintypeMonicDegK K n₁
      letI : Fintype (MonicDegK K n₂) := fintypeMonicDegK K n₂
      (∑ a : MonicDegK K n₁, f a.1) = ∑ a : MonicDegK K n₂, f a.1 := by
    rintro n₁ n₂ rfl f; rfl
  rcases Nat.even_or_odd A with ⟨m', hAm⟩ | ⟨m', hAm⟩
  · have hAeq : A = 2 * m := by dsimp only [m]; omega
    let _ : Fintype (MonicDegK K (2 * m)) := fintypeMonicDegK K (2 * m)
    let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
    let _ : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
    have hsum_eq : (∑ a : MonicDegK K (2 * m), (∏ r : Bool,
        ((if IsCoprime (gof r) (bof' r * (split0K a.1 ^ 2 + Polynomial.X * split1K a.1 ^ 2) + hof' r) then (1 : ℤ) else 0) *
          muK ((cof r * split0K a.1 + Eof r) ^ 2 + Polynomial.X * (cof r * split1K a.1 + Dof r) ^ 2) : ℤ) : ℝ)) =
        ∑ a₁ : Polynomial.degreeLT K m, ∑ a₀ : MonicDegK K m, (∏ r : Bool,
          ((if IsCoprime (gof r) (bof' r * (a₀.1 ^ 2 + Polynomial.X * a₁.1 ^ 2) + hof' r) then (1 : ℤ) else 0) *
            muK ((cof r * a₀.1 + Eof r) ^ 2 + Polynomial.X * (cof r * a₁.1 + Dof r) ^ 2) : ℤ) : ℝ) := by
      have h1 := Fintype.sum_equiv (frobSplitEquivEvenK (K := K) m)
        (fun a : MonicDegK K (2 * m) => (∏ r : Bool,
          ((if IsCoprime (gof r) (bof' r * (split0K a.1 ^ 2 + Polynomial.X * split1K a.1 ^ 2) + hof' r) then (1 : ℤ) else 0) *
            muK ((cof r * split0K a.1 + Eof r) ^ 2 + Polynomial.X * (cof r * split1K a.1 + Dof r) ^ 2) : ℤ) : ℝ))
        (fun p : MonicDegK K m × Polynomial.degreeLT K m => (∏ r : Bool,
          ((if IsCoprime (gof r) (bof' r * (p.1.1 ^ 2 + Polynomial.X * p.2.1 ^ 2) + hof' r) then (1 : ℤ) else 0) *
            muK ((cof r * p.1.1 + Eof r) ^ 2 + Polynomial.X * (cof r * p.2.1 + Dof r) ^ 2) : ℤ) : ℝ))
        (fun _ => rfl)
      rw [h1, Fintype.sum_prod_type, Finset.sum_comm]
    rw [hcast_sum hAeq (fun p => (∏ r : Bool,
        ((if IsCoprime (gof r) (bof' r * (split0K p ^ 2 + Polynomial.X * split1K p ^ 2) + hof' r) then (1 : ℤ) else 0) *
          muK ((cof r * split0K p + Eof r) ^ 2 + Polynomial.X * (cof r * split1K p + Dof r) ^ 2) : ℤ) : ℝ)),
      hsum_eq, show (qK K : ℝ) ^ A = (qK K : ℝ) ^ m * (qK K : ℝ) ^ m by rw [hAeq, ← pow_add, two_mul]]
    exact hquad_core (Polynomial.degreeLT K m) (MonicDegK K m) Subtype.val Subtype.val m m
      rfl (Or.inl rfl) (card_degreeLTK m) (card_monicDegK m)
      (fun a₁ => if h0 : a₁.1 = 0 then by simp [h0] else (natDegree_lt_of_mem_degreeLTK a₁.2 h0).le)
      (fun a₀ => a₀.2.2.le)
      (fun f => by simpa using subBoxPartition_monicDegK (m := m) (K_top := P.K_top) (by have := P.hK_top; omega) f)
      (fun f => by simpa using subBoxPartition_degreeLT (m := m) (K_top := P.K_top) (by have := P.hK_top; omega) f)
      (htr_degLT m) (htr_monic m) (hcr_degLT m (Or.inl rfl)) (hcr_monic m (Or.inl rfl))
  · have hAeq : A = 2 * m + 1 := by dsimp only [m]; omega
    let _ : Fintype (MonicDegK K (2 * m + 1)) := fintypeMonicDegK K (2 * m + 1)
    let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
    let _ : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
    have hsum_eq : (∑ a : MonicDegK K (2 * m + 1), (∏ r : Bool,
        ((if IsCoprime (gof r) (bof' r * (split0K a.1 ^ 2 + Polynomial.X * split1K a.1 ^ 2) + hof' r) then (1 : ℤ) else 0) *
          muK ((cof r * split0K a.1 + Eof r) ^ 2 + Polynomial.X * (cof r * split1K a.1 + Dof r) ^ 2) : ℤ) : ℝ)) =
        ∑ a₁ : MonicDegK K m, ∑ a₀ : Polynomial.degreeLT K (m + 1), (∏ r : Bool,
          ((if IsCoprime (gof r) (bof' r * (a₀.1 ^ 2 + Polynomial.X * a₁.1 ^ 2) + hof' r) then (1 : ℤ) else 0) *
            muK ((cof r * a₀.1 + Eof r) ^ 2 + Polynomial.X * (cof r * a₁.1 + Dof r) ^ 2) : ℤ) : ℝ) := by
      have h1 := Fintype.sum_equiv (frobSplitEquivOddK (K := K) m)
        (fun a : MonicDegK K (2 * m + 1) => (∏ r : Bool,
          ((if IsCoprime (gof r) (bof' r * (split0K a.1 ^ 2 + Polynomial.X * split1K a.1 ^ 2) + hof' r) then (1 : ℤ) else 0) *
            muK ((cof r * split0K a.1 + Eof r) ^ 2 + Polynomial.X * (cof r * split1K a.1 + Dof r) ^ 2) : ℤ) : ℝ))
        (fun p : Polynomial.degreeLT K (m + 1) × MonicDegK K m => (∏ r : Bool,
          ((if IsCoprime (gof r) (bof' r * (p.1.1 ^ 2 + Polynomial.X * p.2.1 ^ 2) + hof' r) then (1 : ℤ) else 0) *
            muK ((cof r * p.1.1 + Eof r) ^ 2 + Polynomial.X * (cof r * p.2.1 + Dof r) ^ 2) : ℤ) : ℝ))
        (fun _ => rfl)
      rw [h1, Fintype.sum_prod_type, Finset.sum_comm]
    rw [hcast_sum hAeq (fun p => (∏ r : Bool,
        ((if IsCoprime (gof r) (bof' r * (split0K p ^ 2 + Polynomial.X * split1K p ^ 2) + hof' r) then (1 : ℤ) else 0) *
          muK ((cof r * split0K p + Eof r) ^ 2 + Polynomial.X * (cof r * split1K p + Dof r) ^ 2) : ℤ) : ℝ)),
      hsum_eq, show (qK K : ℝ) ^ A = (qK K : ℝ) ^ m * (qK K : ℝ) ^ (m + 1) by rw [hAeq, ← pow_add]; congr 1; omega]
    exact hquad_core (MonicDegK K m) (Polynomial.degreeLT K (m + 1)) Subtype.val Subtype.val m (m + 1)
      rfl (Or.inr rfl) (card_monicDegK m) (card_degreeLTK (m + 1))
      (fun a₁ => a₁.2.2.le)
      (fun a₀ => if h0 : a₀.1 = 0 then by simp [h0] else (natDegree_lt_of_mem_degreeLTK a₀.2 h0).le)
      (fun f => by simpa [show m + 1 ≠ m by omega] using subBoxPartition_degreeLT (m := m + 1) (K_top := P.K_top) (by have := P.hK_top; omega) f)
      (fun f => by simpa [show m + 1 ≠ m by omega] using subBoxPartition_monicDegK (m := m) (K_top := P.K_top) (by have := P.hK_top; omega) f)
      (htr_monic m) (htr_degLT (m + 1)) (hcr_monic m (Or.inl rfl)) (hcr_degLT (m + 1) (Or.inr rfl))

end GeneralChar2Field

end SuperPolyChar2.Part36b2a
