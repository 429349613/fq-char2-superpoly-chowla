import SuperPolyChar2.Part51APFibres
import SuperPolyChar2.Part51GoodParameters

/-!
# Frontier 10A: uniform transfer to monic multiples

These results transfer a height-uniform quantitative estimate to Type I
averages. The quantitative estimate is an explicit premise, not an axiom.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SuperPolyChar2.Part51TypeITransfer

open Polynomial
open scoped Classical
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part51 Part32c

variable {K : Type*} [Field K]

/-- Multiplication by a monic polynomial enumerates its monic multiples
    without repetitions, with the exact complementary degree. -/
noncomputable def monicMultipleEquiv {M : K[X]} {n : ℕ} (hM : M.Monic)
    (hMn : M.natDegree ≤ n) :
    MonicDegK K (n-M.natDegree) ≃ {F : MonicDegK K n // M ∣ F.1} :=
  Equiv.ofBijective
    (fun H => ⟨⟨M*H.1, hM.mul H.2.1, by
      rw [natDegree_mul hM.ne_zero H.2.1.ne_zero,H.2.2]
      omega⟩,dvd_mul_right _ _⟩)
    ⟨fun H J h => by
      apply Subtype.ext
      exact mul_left_cancel₀ hM.ne_zero (congrArg (fun F => F.1.1) h),
      fun F => by
        obtain ⟨H,hH⟩ := F.2
        have hH0 : H ≠ 0 := fun e => F.1.2.1.ne_zero (by simp [hH,e])
        have hHm : H.Monic := by
          have h := congrArg leadingCoeff hH
          rw [F.1.2.1.leadingCoeff,leadingCoeff_mul,hM.leadingCoeff,one_mul] at h
          exact h.symm
        have hdeg := congrArg natDegree hH
        rw [F.1.2.2,natDegree_mul hM.ne_zero hH0] at hdeg
        have hHn : H.natDegree = n-M.natDegree := by omega
        exact ⟨⟨H,hHm,hHn⟩,Subtype.ext (Subtype.ext hH.symm)⟩⟩

@[simp] theorem monicMultipleEquiv_val {M : K[X]} {n : ℕ} (hM : M.Monic)
    (hMn : M.natDegree ≤ n) (H : MonicDegK K (n-M.natDegree)) :
    (monicMultipleEquiv hM hMn H).1.1 = M*H.1 := rfl

variable [Fintype K]

noncomputable local instance (n : ℕ) : Fintype (MonicDegK K n) :=
  fintypeMonicDegK K n

/-- The exact number of monic multiples, including the empty range. -/
theorem card_monic_multiples (M : K[X]) (n : ℕ) (hM : M.Monic) :
    Fintype.card {F : MonicDegK K n // M ∣ F.1} =
      if M.natDegree ≤ n then qK K ^ (n-M.natDegree) else 0 := by
  by_cases h : M.natDegree ≤ n
  · rw [ite_eq_left h, ← Fintype.card_congr (monicMultipleEquiv hM h),card_monicDegK]
  · have : IsEmpty {F : MonicDegK K n // M ∣ F.1} := ⟨fun F =>
        h ((natDegree_le_of_dvd F.2 F.1.2.1.ne_zero).trans_eq F.1.2.2)⟩
    rw [ite_eq_right h,Fintype.card_of_isEmpty]

/-- Average over the monic degree layer. -/
noncomputable def monicAvg (n : ℕ) (w : K[X] → ℝ) : ℝ :=
  (∑ F : MonicDegK K n, w F.1) / (qK K : ℝ)^n

/-- Conditional average over the monic multiples (zero on an empty layer). -/
noncomputable def multipleAvg (M : K[X]) (n : ℕ) (w : K[X] → ℝ) : ℝ :=
  (∑ F : {F : MonicDegK K n // M ∣ F.1}, w F.1.1) /
    (Fintype.card {F : MonicDegK K n // M ∣ F.1} : ℝ)

theorem multipleAvg_eq_monicAvg {M : K[X]} {n : ℕ} (hM : M.Monic)
    (hMn : M.natDegree ≤ n) (w : K[X] → ℝ) :
    multipleAvg M n w = monicAvg (n-M.natDegree) (fun H => w (M*H)) := by
  unfold multipleAvg monicAvg
  rw [card_monic_multiples M n hM,ite_eq_left hMn,Nat.cast_pow]
  congr 1
  symm
  exact Fintype.sum_equiv (monicMultipleEquiv hM hMn) _ _ (fun _ => rfl)

/-- The same transfer in the full-degree normalization gives the exact
    probability mass of the conditioning event. -/
theorem full_mass_monic_multiples {M : K[X]} {n : ℕ} (hM : M.Monic)
    (hMn : M.natDegree ≤ n) (w : K[X] → ℝ) :
    (∑ F : {F : MonicDegK K n // M ∣ F.1}, w F.1.1) / (qK K : ℝ)^n =
       (qK K : ℝ)⁻¹^M.natDegree * multipleAvg M n w := by
  have hq : (0 : ℝ) < qK K := by exact_mod_cast Fintype.card_pos (α := K)
  unfold multipleAvg
  rw [card_monic_multiples M n hM,ite_eq_left hMn,Nat.cast_pow,inv_pow,
    ← pow_mul_pow_sub (qK K : ℝ) hMn]
  field_simp

theorem abs_monicAvg_le_one (n : ℕ) (w : K[X] → ℝ) (hw : ∀ F, |w F| ≤ 1) :
    |monicAvg n w| ≤ 1 := by
  have hq : (0 : ℝ) < qK K := by exact_mod_cast Fintype.card_pos (α := K)
  rw [monicAvg,abs_div,abs_of_pos (pow_pos hq _),div_le_one (pow_pos hq _)]
  calc
    _ ≤ ∑ F : MonicDegK K n, |w F.1| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _F : MonicDegK K n, (1 : ℝ) := Finset.sum_le_sum (fun F _ => hw F.1)
    _ = _ := by simp [card_monicDegK]

section Composition

variable [CharP K 2]

/-- Coefficients of the actual composition by multiplication; index zero
    denotes the quadratic term. -/
noncomputable def multipleCoeffs {d : ℕ} (M : K[X]) (c : Fin d → K[X]) (j : Fin d) : K[X] :=
  c j * M^(2^(j : ℕ))

omit [Fintype K] [CharP K 2] in
theorem linearized_multiply {d : ℕ} (Q A B M H : K[X]) (c : Fin d → K[X]) :
    linearized Q A B c (M*H) = linearized Q (A*M) B (multipleCoeffs M c) H := by
  simp only [linearized,multipleCoeffs,frobIter_eq_pow,mul_pow,mul_assoc]

omit [Fintype K] [CharP K 2] in
theorem multipleCoeffs_ne_zero {d : ℕ} {M : K[X]} {c : Fin d → K[X]} {j : Fin d}
    (hM : M ≠ 0) (hc : c j ≠ 0) : multipleCoeffs M c j ≠ 0 :=
  mul_ne_zero hc (pow_ne_zero _ hM)

omit [Fintype K] [CharP K 2] in
theorem multipleCoeffs_degree_le {d : ℕ} (M : K[X]) (c : Fin d → K[X]) (j : Fin d) :
    (multipleCoeffs M c j).natDegree ≤ (c j).natDegree + 2^d*M.natDegree := by
  have hpow : (2:ℕ)^(j : ℕ) ≤ 2^d :=
    (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).monotone j.isLt.le
  unfold multipleCoeffs
  exact natDegree_mul_le.trans (Nat.add_le_add_left
    (natDegree_pow_le.trans (Nat.mul_le_mul_right _ hpow)) _)

/-- The size parameters used by the quantitative estimate. The field and
    the Frobenius rank are held fixed while the polynomials may vary. -/
def HeightLE {d : ℕ} (Q A B : K[X]) (c : Fin d → K[X]) (h : ℕ) : Prop :=
  Q.natDegree ≤ h ∧ A.natDegree ≤ h ∧ B.natDegree ≤ h ∧ ∀ j, (c j).natDegree ≤ h

omit [Fintype K] [CharP K 2] in
theorem HeightLE.multiply {d h : ℕ} {Q A B : K[X]} {c : Fin d → K[X]}
    (hh : HeightLE Q A B c h) (M : K[X]) :
    HeightLE Q (A*M) B (multipleCoeffs M c) (h+2^d*M.natDegree) := by
  obtain ⟨hQ,hA,hB,hc⟩ := hh
  have hpow : 1 ≤ (2 : ℕ)^d := Nat.one_le_of_lt (pow_pos (by decide) _)
  have hmul := Nat.mul_le_mul_right M.natDegree hpow
  rw [one_mul] at hmul
  refine ⟨by omega, natDegree_mul_le.trans (by omega),by omega, ?_⟩
  exact fun j => (multipleCoeffs_degree_le M c j).trans (Nat.add_le_add_right (hc j) _)

omit [CharP K 2] in
theorem actual_monicMultiple_linearized {d n : ℕ} {M : K[X]} (hM : M.Monic)
    (hMn : M.natDegree ≤ n) (Q A B : K[X]) (c : Fin d → K[X]) (w : K[X] → ℝ) :
    multipleAvg M n (fun F => w (linearized Q A B c F)) =
      monicAvg (n-M.natDegree)
        (fun H => w (linearized Q (A*M) B (multipleCoeffs M c) H)) := by
  rw [multipleAvg_eq_monicAvg hM hMn]
  simp only [linearized_multiply]

/-- The actual Type I odd coordinate, with no squarefreeness restriction on M.
    The changing factor is a reduced, coprime progression. -/
theorem actual_typeI_odd_progression {d : ℕ} {A M S Q B : K[X]}
    (c : Fin d → K[X]) (hS : S.Monic) (hAM : A*M = S^2*Q) :
    ∃ g J b : K[X],
      g = monicizeNonzeroK (EuclideanDomain.gcd S (split1K B)) ∧
      g.Monic ∧ J.Monic ∧ S = g*J ∧ split1K B = g*b ∧ IsCoprime J b ∧
      g ∣ A*M ∧
      ∀ F : K[X],
        split1K (linearized 1 A B c (M*F)) =
          g*(J*split1K (Q*F)+b) := by
  obtain ⟨g,J,b,hg,hgm,hJm,hSJ,hBb,hco,_,hp⟩ :=
    Part51APFibres.exists_typeI_reduced_odd_progression (multipleCoeffs M c) hS hAM
  refine ⟨g,J,b,hg,hgm,hJm,hSJ,hBb,hco,?_,?_⟩
  · rw [hAM,hSJ]
    exact (dvd_mul_right g J).trans ((dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans (dvd_mul_right _ _))
  · intro F
    rw [linearized_multiply]
    exact hp F

end Composition

omit [Fintype K] in
/-- The trivial Möbius bound used for divisors above half the input degree. -/
theorem abs_muK_real_le_one (F : K[X]) : |(muK F : ℝ)| ≤ 1 := by
  exact_mod_cast abs_muK_le_one F

omit [Fintype K] in
theorem abs_lambdaK_real_le_one (F : K[X]) : |(lambdaK F : ℝ)| ≤ 1 := by
  unfold lambdaK
  split_ifs <;> simp [Int.cast_pow,abs_pow]

section Quantitative

variable [CharP K 2]

/-- The unnormalized numerator scale of the target decay. -/
noncomputable def decayScale (n : ℕ) : ℝ :=
  Real.sqrt ((n : ℝ) * Real.log (n : ℝ))

theorem decayScale_mono {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    decayScale m ≤ decayScale n := by
  unfold decayScale
  apply Real.sqrt_le_sqrt
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hl : Real.log (m:ℝ) ≤ Real.log (n:ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hmn)
  exact mul_le_mul (by exact_mod_cast hmn) hl (Real.log_nonneg hm1) (by positivity)

/-- Height-uniform quantitative input for transfer. Merely having a separate
    implicit constant for each polynomial family does not provide this bound. -/
def HeightUniformEstimate (K : Type*) [Field K] [Fintype K] [CharP K 2]
    (d : ℕ) (w : K[X] → ℝ) (C : ℝ) : Prop :=
  ∀ (Q A B : K[X]) (c : Fin (d+1) → K[X]) (h m : ℕ),
    HeightLE Q A B c h → Q.Monic → Squarefree Q → A ≠ 0 → c (Fin.last d) ≠ 0 →
    0 < m → |monicAvg m (fun F => w (linearized Q A B c F))| ≤
      C * ((h : ℝ) + 1 + decayScale m) / (m : ℝ)

/-- A single genuinely height-uniform estimate implies the conditional
    Type I rate. For large M the conclusion instead follows from |w| ≤ 1. -/
theorem uniform_typeI_transfer {d h n : ℕ} {Q A B M : K[X]}
    {c : Fin (d+1) → K[X]} {w : K[X] → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hw : ∀ P, |w P| ≤ 1) (hunif : HeightUniformEstimate K d w C)
    (hh : HeightLE Q A B c h) (hQ : Q.Monic) (hQs : Squarefree Q)
    (hA : A ≠ 0) (hc : c (Fin.last d) ≠ 0) (hM : M.Monic)
    (hn : 0 < n) (hscale : 1 ≤ decayScale n) :
    |multipleAvg M n (fun F => w (linearized Q A B c F))| ≤
      max 2 (2*C*((h:ℝ)+2^(d+1)+2)) *
        ((M.natDegree : ℝ) + decayScale n) / (n:ℝ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hr0 : (0:ℝ) ≤ M.natDegree := by positivity
  have hs0 : 0 ≤ (M.natDegree:ℝ) + decayScale n := by linarith
  by_cases hMn : M.natDegree ≤ n
  · rw [actual_monicMultiple_linearized hM hMn]
    by_cases hMd : 2*M.natDegree ≤ n
    · let m := n-M.natDegree
      let r := M.natDegree
      let p : ℕ := 2^(d+1)
      have hmn : m ≤ n := by dsimp [m]; omega
      have hm : 0 < m := by dsimp [m]; omega
      have hm' : (0:ℝ) < m := by exact_mod_cast hm
      have hnm : (n:ℝ) ≤ 2*(m:ℝ) := by
        exact_mod_cast (show n ≤ 2*m by dsimp [m]; omega)
      have hsm := decayScale_mono (Nat.one_le_of_lt hm) hmn
      have hest := hunif Q (A*M) B (multipleCoeffs M c) (h+p*r) m
        (hh.multiply M) hQ hQs (mul_ne_zero hA hM.ne_zero)
        (multipleCoeffs_ne_zero hM.ne_zero hc) hm
      change |monicAvg m _| ≤ _ at hest ⊢
      have hp : (p : ℝ) = 2^(d+1) := by simp [p]
      have H : ((h+p*r : ℕ) : ℝ)+1+decayScale m ≤
          ((h:ℝ)+(p:ℝ)+2)*((r:ℝ)+decayScale n) := by
        push_cast
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) h) hr0,
          mul_nonneg (Nat.cast_nonneg (α := ℝ) h) (show 0 ≤ decayScale n-1 by linarith),
          mul_nonneg (Nat.cast_nonneg (α := ℝ) p) (show 0 ≤ decayScale n by linarith)]
      refine hest.trans ?_
      calc
        _ ≤ (C*(((h:ℝ)+(p:ℝ)+2)*((r:ℝ)+decayScale n)))/(m:ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left H hC) hm'.le
        _ ≤ (2*C*((h:ℝ)+(p:ℝ)+2))*((r:ℝ)+decayScale n)/(n:ℝ) := by
          apply (div_le_div_iff₀ hm' hn').2
          have hnon : 0 ≤ C*(((h:ℝ)+(p:ℝ)+2)*((r:ℝ)+decayScale n)) :=
            mul_nonneg hC (mul_nonneg (by positivity) hs0)
          calc
            _ ≤ C*(((h:ℝ)+(p:ℝ)+2)*((r:ℝ)+decayScale n))*(2*(m:ℝ)) :=
              mul_le_mul_of_nonneg_left hnm hnon
            _ = _ := by ring
        _ ≤ _ := by
          rw [hp]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hs0) hn'.le
    · refine (abs_monicAvg_le_one _ _ (fun H => hw _)).trans ?_
      rw [le_div_iff₀ hn',one_mul]
      have hle : (n:ℝ) ≤ 2*(M.natDegree:ℝ) := by exact_mod_cast (by omega : n ≤ 2*M.natDegree)
      exact hle.trans ((mul_le_mul_of_nonneg_left (show (M.natDegree:ℝ) ≤
        (M.natDegree:ℝ)+decayScale n by linarith) (by norm_num)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hs0))
  · unfold multipleAvg
    rw [card_monic_multiples M n hM,ite_eq_right hMn,Nat.cast_zero,div_zero,abs_zero]
    exact div_nonneg (mul_nonneg ((by norm_num : (0:ℝ) ≤ 2).trans (le_max_left _ _)) hs0) hn'.le

theorem one_le_decayScale {n : ℕ} (hn : 2 ≤ n) : 1 ≤ decayScale n := by
  refine le_trans ?_ (decayScale_mono (by decide : 1 ≤ 2) hn)
  have hl := Real.log_le_sub_one_of_pos (show (0:ℝ) < (2:ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at hl
  unfold decayScale
  push_cast
  apply Real.le_sqrt_of_sq_le
  norm_num at hl ⊢
  linarith

set_option maxHeartbeats 1000000 in
/-- Conditional μ and λ Type I rates, with exact complementary degree and a
    constant independent of M once the height-uniform input is available. -/
theorem uniform_typeI_mu_lambda {d h n : ℕ} {Q A B M : K[X]}
    {c : Fin (d+1) → K[X]} {Cmu Clambda : ℝ}
    (hCmu : 0 ≤ Cmu) (hClambda : 0 ≤ Clambda)
    (hmu : HeightUniformEstimate K d (fun P => (muK P : ℝ)) Cmu)
    (hlambda : HeightUniformEstimate K d (fun P => (lambdaK P : ℝ)) Clambda)
    (hh : HeightLE Q A B c h) (hQ : Q.Monic) (hQs : Squarefree Q)
    (hA : A ≠ 0) (hc : c (Fin.last d) ≠ 0) (hM : M.Monic)
    (hn : 2 ≤ n) :
    |multipleAvg M n (fun F => (muK (linearized Q A B c F) : ℝ))| ≤
      max 2 (2*Cmu*((h:ℝ)+2^(d+1)+2)) * ((M.natDegree : ℝ)+decayScale n)/(n:ℝ) ∧
    |multipleAvg M n (fun F => (lambdaK (linearized Q A B c F) : ℝ))| ≤
      max 2 (2*Clambda*((h:ℝ)+2^(d+1)+2)) * ((M.natDegree : ℝ)+decayScale n)/(n:ℝ) := by
  have hn0 : 0 < n := by omega
  exact ⟨uniform_typeI_transfer (w := fun P => (muK P : ℝ))
      hCmu abs_muK_real_le_one hmu hh hQ hQs hA hc hM hn0 (one_le_decayScale hn),
    uniform_typeI_transfer (w := fun P => (lambdaK P : ℝ))
      hClambda abs_lambdaK_real_le_one hlambda hh hQ hQs hA hc hM hn0 (one_le_decayScale hn)⟩

end Quantitative

end SuperPolyChar2.Part51TypeITransfer
