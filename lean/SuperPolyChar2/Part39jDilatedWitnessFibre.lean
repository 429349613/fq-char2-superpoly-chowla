import SuperPolyChar2.Part37bSquareTails
import SuperPolyChar2.Part37aCofactorBounds
import SuperPolyChar2.Part39cWitnessFibre
import SuperPolyChar2.Part35a1UnifDirAndCrossColl

/-! # Witness-weighted estimates for dilated conductor fibres -/

namespace SuperPolyChar2.Part39j

open Polynomial Finset
open Char2Chowla.Part1 Char2Chowla.Part27a1 Char2Chowla.Part27a2A Char2Chowla.Part27a2B
open Char2Chowla.Part27a3A Char2Chowla.Part27b1A Char2Chowla.Part27b1
open Char2Chowla.Part27b2A Char2Chowla.Part27b2C Char2Chowla.Part27b2D
open Char2Chowla.Part29c1
open SuperPolyChar2.Part32a SuperPolyChar2.Part32b SuperPolyChar2.Part32d
open SuperPolyChar2.Part34 SuperPolyChar2.Part39c
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable local instance (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Fintype (degreeLT F n) := fintypeDegreeLTK F n

/-- Constant-class Möbius factors of absolute value at most one preserve a
weighted bound when a residue-class substitution changes the integrand. -/
theorem weighted_product_le_of_class_factors {X : Type*} [Fintype X] {k : ℕ}
    (w : X → ℝ) (f g : Fin k → X → ℤ) (sign : Fin k → ℤ) (E : ℝ)
    (hs : ∀ i, |sign i| ≤ 1) (heq : ∀ i x, f i x = sign i * g i x)
    (havg : |(∑ x, w x * ((∏ i, g i x : ℤ) : ℝ)) / (Fintype.card X : ℝ)| ≤ E) :
    |(∑ x, w x * ((∏ i, f i x : ℤ) : ℝ)) / (Fintype.card X : ℝ)| ≤ E := by
  have hsign : |((∏ i, sign i : ℤ) : ℝ)| ≤ 1 := by
    rw [← Int.cast_abs]
    exact_mod_cast (show |∏ i, sign i| ≤ 1 by
      rw [Finset.abs_prod]
      exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hs i)).trans_eq
        Finset.prod_const_one)
  simp_rw [heq, Finset.prod_mul_distrib, Int.cast_mul, mul_left_comm _ (↑(∏ i, sign i) : ℝ)]
  rw [← Finset.mul_sum, mul_div_assoc, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hsign).trans havg

/-- The joint conductor on an undifferenced dilated fibre. -/
noncomputable def rows {k : ℕ} (π : K[X]) (c a : Fin k → K[X]) (F : K[X]) (i : Fin k) :=
  axisD π ((c i)^2 * F + a i)

/-- A shared prime above the cutoff makes two components collide. -/
def commonPrime {k : ℕ} (π : K[X]) (c a : Fin k → K[X]) (J : ℕ) (F : K[X]) : Prop :=
  ∃ i l : Fin k, i ≠ l ∧ ∃ P : K[X], P.Monic ∧ Irreducible P ∧ J < P.natDegree ∧
    P ∣ rows π c a F i ∧ P ∣ rows π c a F l

/-- The extra degree inequalities for slopes of positive linear degree. -/
structure DilatedBudget (K : Type*) [Fintype K] (k n r d m δ H J D W y a e : ℕ) : Prop
    extends FibreBudget K k n r d m (H+3*δ) J D W y a e where
  dilSlack : 2*(d+δ)+6*J < 3*m
  dilCofactor : r+δ+J ≤ W
  dilPack : 2*k*(d+δ) < (4*k+1)*(m-J+1)
  dilSize : d+δ ≤ 2*m
  slopeSize : δ ≤ d
  smoothSize : D+J ≤ d

/-- Analytic error after extracting a bounded witness, before adding collisions. -/
noncomputable def dilAxisError (K : Type*) [Fintype K] (k d m δ H J D a : ℕ) : ℝ :=
  vdcPowConst (4*k) 1 (2*k) / (m : ℝ)^a +
    k * (12*(qK K : ℝ)^(-(H : ℝ)/2) + 12*(δ : ℝ)*(qK K : ℝ)^(-((d-δ : ℕ) : ℝ)/2) +
      (qK K : ℝ)^(-(D : ℝ)/(J : ℝ))*Real.exp ((J : ℝ)*(qK K : ℝ)))

set_option maxHeartbeats 800000 in
theorem weighted_dilated_axis_le_of_row_inputs {k n r rB d m δ H J D W y pow e : ℕ}
    (b : DilatedBudget K k n rB d m δ H J D W y pow e)
    (hrB : r ≤ rB) (hpar : n+r = 2*d+1 ∨ n+r = 2*d)
    (π : K[X]) (hπm : π.Monic) (hπi : Irreducible π) (hπd : π.natDegree = r)
    (c a : Fin k → K[X]) (hcδ : ∀ i, (c i).natDegree ≤ δ)
    (hshape : ∀ F : MonicDegK K n, ∀ i, (rows π c a F.1 i).Monic ∧
      (rows π c a F.1 i).natDegree = d+(c i).natDegree ∧
      (axisE π ((c i)^2*F.1+a i)).natDegree ≤ d+(c i).natDegree)
    (hsq : ∀ i, probMonicDegK K n (fun F => H+2*δ < (sqfullPartK (rows π c a F i)).natDegree) ≤
      12*(qK K : ℝ)^(-(H : ℝ)/2) + 12*(δ : ℝ)*(qK K : ℝ)^(-((d-δ : ℕ) : ℝ)/2))
    (hsm : ∀ i, probMonicDegK K n (fun F => D+δ < (j0SmoothSqfK J (rows π c a F i)).natDegree) ≤
      (qK K : ℝ)^(-(D : ℝ)/(J : ℝ))*Real.exp ((J : ℝ)*(qK K : ℝ)))
    (hlarge : ∀ (F : MonicDegK K n) i (P : K[X]), P.Monic → Irreducible P →
      J < P.natDegree → P ∣ rows π c a F.1 i → ¬ P ∣ c i)
    (weight : (Fin k → K[X]) → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hw : ∀ F : MonicDegK K n, |weight (rows π c a F.1)| ≤ M)
    (hmark : ∀ F : MonicDegK K n, weight (rows π c a F.1) ≠ 0 →
      ∀ i, ∃ P : K[X], P.Monic ∧ Irreducible P ∧ P ∣ rows π c a F.1 i ∧
        W < P.natDegree ∧ P.natDegree < y) :
    |(∑ x : degreeLT K n, weight (rows π c a ((monicOfDegLT (K := K) n x).1)) *
      dilCorrIntegrandK c a n x) / (Fintype.card (degreeLT K n) : ℝ)| ≤
      M * (dilAxisError K k d m δ H J D pow + probMonicDegK K n (commonPrime π c a J)) := by
  classical
  have hdeg : π.natDegree + 2*m ≤ n+1 := by have := b.odd; have := b.split; omega
  let S := axisSubgroupK π hdeg
  let f := dilCorrIntegrandK c a n
  let w := fun x : degreeLT K n => weight (rows π c a ((monicOfDegLT (K := K) n x).1))
  let U := fun (i : Fin k) (F : K[X]) => H+2*δ < (sqfullPartK (rows π c a F i)).natDegree
  let V := fun (i : Fin k) (F : K[X]) => D+δ < (j0SmoothSqfK J (rows π c a F i)).natDegree
  let Ex := fun F => (∃ i, U i F ∨ V i F) ∨ commonPrime π c a J F
  let err := vdcPowConst (4*k) 1 (2*k) / (m : ℝ)^pow
  have herr : 0 ≤ err := by unfold err vdcPowConst vdcTailConst vdcWalshConst; positivity
  have hG : 0 < (Fintype.card (degreeLT K n) : ℝ) := by exact_mod_cast Fintype.card_pos
  have htail := tail_union_le (n := n) U V _ _ hsq hsm
  have hex : probMonicDegK K n Ex ≤ _ := tail_union_le (n := n)
    (fun _ : Fin 1 => fun F => ∃ i, U i F ∨ V i F) (fun _ : Fin 1 => commonPrime π c a J)
    _ _ (fun _ => htail) (fun _ => le_rfl) |>.trans' (probMonicDegK_mono
      (fun F (hF : Ex F) => ⟨0, hF⟩))
  have hpt (x : degreeLT K n) : |w x * fibreMean S f x| ≤
      M * (err + (if Ex (monicOfDegLT (K := K) n x).1 then (1 : ℝ) else 0)) := by
    let F := monicOfDegLT (K := K) n x
    rw [abs_mul]
    by_cases hb : Ex F.1
    · rw [ite_eq_left hb]
      exact (mul_le_mul (hw F) (abs_fibreMean_le_one S f (abs_dilCorrIntegrandK_le_one c a n) x)
        (abs_nonneg _) hM).trans (mul_le_mul_of_nonneg_left (by linarith) hM)
    rw [ite_eq_right hb, add_zero]
    by_cases hz : w x = 0
    · rw [hz, abs_zero, zero_mul]; exact mul_nonneg hM herr
    have hgood : ¬ isDilAxisBadK π c a H J D W y δ F.1 := by
      rintro ⟨i,h₁|h₂|h₃⟩
      · exact hb (Or.inl ⟨i,Or.inl h₁⟩)
      · exact hb (Or.inl ⟨i,Or.inr h₂⟩)
      · obtain ⟨P,hm,hi,hd,hlo,hhi⟩ := hmark F hz i
        have hmon := (hshape F i).1
        exact not_rough_of_marker hmon.ne_zero hm hi hd hlo hhi h₃
    have hnc : ¬ hasDilCrossCollK (j := 0) π c a J [] rfl x := by
      rintro ⟨v,u,hne,P,hm,hi,hj,h₁,h₂⟩
      have hne' : v.2 ≠ u.2 := fun h => hne (Prod.ext (Subsingleton.elim _ _) h)
      refine hb (Or.inr ⟨v.2,u.2,hne',P,hm,hi,hj,?_,?_⟩)
      · simpa [rows,bitShiftSum,F] using h₁
      · simpa [rows,bitShiftSum,F] using h₂
    have hloc := good_fibre_avg_le_genLam_dil_of_row_degrees (r₀ := r) (j := 0) (hstar := H)
      (D₀ := D) (Wstar := W) (δ := δ)
      b.k_pos hpar b.split b.m_large b.J_pos (hrB.trans b.r_le)
      (by have := b.remainder; omega) b.dilSlack b.quarter (by have := b.dilCofactor; omega) b.y_le b.y_hi
      (by
        have hbR := b.bad_modulus
        rw [Nat.add_right_comm H (3*δ) D] at hbR
        simpa using (Nat.add_le_add_right hrB (k*(H+D+3*δ))).trans hbR) (by simpa using b.dilPack) b.dilSize
      (by simpa using b.threshold) (by simpa using b.gap) b.J_err
      (by
        refine le_trans ?_ b.R_err
        rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
        apply inv_anti₀ (pow_pos (qK_cast_pos (K := K)) _)
        apply pow_le_pow_right₀ (le_trans (by norm_num : (1:ℝ) ≤ 2) (qK_cast_ge_two (K := K)))
        simp only [pow_zero,Nat.mul_one,Nat.add_right_comm H (3*δ) D]
        omega) b.box_err π hπm hπi hπd c a hcδ hshape [] rfl x
      (fun _ => by simpa [bitShiftSum,F] using hgood)
      (fun _ i P hm hi hj hd => hlarge F i P hm hi hj (by simpa [rows,bitShiftSum,F] using hd)) hnc
    exact mul_le_mul (hw F) (by simpa [S,f,fibreMean,err,deltaListR] using hloc) (abs_nonneg _) hM
  have hinv (x v : degreeLT K n) (hv : v ∈ S) : w (x+v) = w x := by
    obtain ⟨z,rfl⟩ := hv
    apply congrArg weight
    funext i
    exact (by simp only [rows, monicOfDegLT_add]; exact axisD_dil_shift π (c i) _ (a i) z.1)
  change |(∑ x, w x * f x) / _| ≤ _
  rw [← sum_weighted_fibreMean S f w hinv, abs_div, abs_of_pos hG]
  have hraw := (Finset.abs_sum_le_sum_abs _ univ).trans (Finset.sum_le_sum (fun x _ => hpt x))
  refine (div_le_div_of_nonneg_right hraw hG.le).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [show M * ((Fintype.card (degreeLT K n) : ℝ) * err +
      (∑ x : degreeLT K n, if Ex (monicOfDegLT (K := K) n x).1 then (1 : ℝ) else 0)) /
      (Fintype.card (degreeLT K n) : ℝ) = M*(err + probMonicDegK K n Ex) by
        rw [probMonicDegK_eq_avg_degLT, mul_div_assoc, add_div, mul_div_cancel_left₀ _ hG.ne']; congr!]
  apply mul_le_mul_of_nonneg_left _ hM
  simp only [Nat.cast_one, one_mul] at hex
  unfold dilAxisError
  dsimp only [err]
  linarith

/-- Odd-parity specialization with lower-degree inhomogeneous shifts. -/
theorem weighted_dilated_axis_le {k n r d m δ H J D W y pow e : ℕ}
    (b : DilatedBudget K k n r d m δ H J D W y pow e)
    (π : K[X]) (hπm : π.Monic) (hπi : Irreducible π) (hπd : π.natDegree = r)
    (c a : Fin k → K[X]) (hcm : ∀ i, (c i).Monic) (hcδ : ∀ i, (c i).natDegree ≤ δ)
    (ha : ∀ i, (a i).natDegree < n) (hs : ∀ i, (axisD π (a i)).natDegree < d)
    (hlarge : ∀ (F : MonicDegK K n) i (P : K[X]), P.Monic → Irreducible P →
      J < P.natDegree → P ∣ rows π c a F.1 i → ¬ P ∣ c i)
    (weight : (Fin k → K[X]) → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hw : ∀ F : MonicDegK K n, |weight (rows π c a F.1)| ≤ M)
    (hmark : ∀ F : MonicDegK K n, weight (rows π c a F.1) ≠ 0 →
      ∀ i, ∃ P : K[X], P.Monic ∧ Irreducible P ∧ P ∣ rows π c a F.1 i ∧
        W < P.natDegree ∧ P.natDegree < y) :
    |(∑ x : degreeLT K n, weight (rows π c a ((monicOfDegLT (K := K) n x).1)) *
      dilCorrIntegrandK c a n x) / (Fintype.card (degreeLT K n) : ℝ)| ≤
      M * (dilAxisError K k d m δ H J D pow + probMonicDegK K n (commonPrime π c a J)) := by
  have hn : 0 < n := by have := b.split; have := b.m_large; omega
  apply weighted_dilated_axis_le_of_row_inputs b (le_refl _) (Or.inl b.odd)
    π hπm hπi hπd c a hcδ _ _ _ hlarge weight M hM hw hmark
  · intro F i
    exact dil_axisD_monic_and_deg hπm hπd b.odd (hcm i) F.2.1 F.2.2 (ha i)
  · intro i
    exact prob_axisD_dil_sqfull_tail (hstar := H) hπm hπi hπd b.odd b.split hn
      (hcm i) (hcδ i) b.slopeSize (hs i)
  · intro i
    exact prob_axisD_dil_smooth_tail (D₀ := D) b.J_pos hπm hπi hπd b.odd b.split hn
      (hcm i) (hcδ i) b.smoothSize (hs i)

/-- The weighted inequality for the actual shifted Möbius values
`μ(bᵢ F+1)`, with their squarefree-core signs included. -/
theorem weighted_shift_one_mu_le {k n r d m δ H J D W y pow e : ℕ}
    (budget : DilatedBudget K k n r d m δ H J D W y pow e)
    (π : K[X]) (hπm : π.Monic) (hπi : Irreducible π) (hπd : π.natDegree = r)
    (b S R : Fin k → K[X]) (hfac : ∀ i, b i = S i * R i ^ 2)
    (hS : ∀ i, Squarefree (S i)) (hSm : ∀ i, (S i).Monic) (hRm : ∀ i, (R i).Monic)
    (hR : ∀ i, (R i).natDegree ≤ J) (hδ : ∀ i, (S i * R i).natDegree ≤ δ)
    (ha : ∀ i, (S i).natDegree < n) (hs : ∀ i, (axisD π (S i)).natDegree < d)
    (weight : (Fin k → K[X]) → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hw : ∀ F : MonicDegK K n, |weight (rows π (S*R) S F.1)| ≤ M)
    (hmark : ∀ F : MonicDegK K n, weight (rows π (S*R) S F.1) ≠ 0 → ∀ i,
      ∃ P : K[X], P.Monic ∧ Irreducible P ∧ P ∣ rows π (S*R) S F.1 i ∧
        W < P.natDegree ∧ P.natDegree < y) :
    |(∑ x : degreeLT K n, weight (rows π (S*R) S ((monicOfDegLT (K := K) n x).1)) *
      ((∏ i, muK (b i * (monicOfDegLT (K := K) n x).1 + 1) : ℤ) : ℝ)) /
      (Fintype.card (degreeLT K n) : ℝ)| ≤
        M * (dilAxisError K k d m δ H J D pow + probMonicDegK K n (commonPrime π (S*R) S J)) := by
  have hloc := weighted_dilated_axis_le budget π hπm hπi hπd (S*R) S
    (fun i => (hSm i).mul (hRm i)) hδ ha hs
    (fun F i _ _ hpi hpd hd => Part37b.not_dvd_slope_of_large_dil_conductor hπm.ne_zero
      (hS i) (hRm i).ne_zero (hπd ▸ budget.r_le) (hR i) hpi hpd F.1 hd) weight M hM hw hmark
  let sign : ℝ := ((∏ i, muK (S i) : ℤ) : ℝ)
  have hprod (x : degreeLT K n) :
      ((∏ i, muK (b i * (monicOfDegLT (K := K) n x).1 + 1) : ℤ) : ℝ) =
        sign * dilCorrIntegrandK (S*R) S n x := by
    dsimp only [dilCorrIntegrandK, sign]
    rw [← Int.cast_mul, ← Finset.prod_mul_distrib]
    apply congrArg (fun a : ℤ => (a : ℝ))
    exact Finset.prod_congr rfl (fun i _ => by
      simpa only [mul_one, Pi.mul_apply] using
        (Part36a.mobius_frob_freeze_identity_Fq (hfac i) (hS i) isCoprime_one_right
          (monicOfDegLT (K := K) n x).1).1)
  simp_rw [hprod, mul_left_comm _ sign]
  rw [← Finset.mul_sum, mul_div_assoc, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_prod_muK_le_one S)).trans hloc

end SuperPolyChar2.Part39j

namespace SuperPolyChar2.Part39j
open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27a3A Char2Chowla.Part27b1A
open Char2Chowla.Part27b2A Char2Chowla.Part27b2D
open SuperPolyChar2.Part32a SuperPolyChar2.Part32c SuperPolyChar2.Part32d
open SuperPolyChar2.Part33a SuperPolyChar2.Part34
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable local instance (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Fintype (MonicDegK F n) := fintypeMonicDegK F n

/-- A large shared prime divides a fixed nonzero determinant; each admissible
divisor imposes a single residue class on the first row. -/
theorem commonPrime_pair_le_of_row_density {n J : ℕ}
    {π : K[X]}
    (c a : Fin 2 → K[X]) {Δ : K[X]}
    (hΔ : Δ = c 1 * axisD π (a 0) + c 0 * axisD π (a 1))
    (hne : Δ ≠ 0)
    (hunit : ∀ F : MonicDegK K n, ∀ P : K[X], P.Monic → Irreducible P →
      J < P.natDegree → P ∣ rows π c a F.1 0 → ¬ P ∣ c 0)
    (hrow : ∀ P : K[X], P.Monic → Irreducible P → P ∣ Δ → J < P.natDegree → ¬ P ∣ c 0 →
      probMonicDegK K n (fun F => P ∣ rows π c a F 0) ≤ ((qK K : ℝ)^J)⁻¹) :
    probMonicDegK K n (commonPrime π c a J) ≤
      (Δ.natDegree : ℝ) * ((qK K : ℝ)^J)⁻¹ := by
  classical
  let ps := (irredSuppK Δ).filter (fun P => J < P.natDegree ∧ ¬ P ∣ c 0)
  let hit (P : K[X]) := (univ : Finset (MonicDegK K n)).filter (fun F => P ∣ rows π c a F.1 0)
  have cover : (univ : Finset (MonicDegK K n)).filter (fun F => commonPrime π c a J F.1) ⊆
      ps.biUnion hit := by
    intro F hF
    obtain ⟨i,l,hil,P,hm,hi,hj,h₁,h₂⟩ := (mem_filter.mp hF).2
    have hboth : P ∣ rows π c a F.1 0 ∧ P ∣ rows π c a F.1 1 := by
      fin_cases i <;> fin_cases l <;> simp_all
    have hPΔ : P ∣ Δ := by
      have hsum : c 1 * rows π c a F.1 0 + c 0 * rows π c a F.1 1 = Δ := by
        simp only [rows, axisD_dil, hΔ]
        linear_combination ((c 0 * c 1) * axisD π F.1) * (CharTwo.add_self_eq_zero (1 : K[X]))
      rw [← hsum]
      exact dvd_add (dvd_mul_of_dvd_right hboth.1 _) (dvd_mul_of_dvd_right hboth.2 _)
    exact mem_biUnion.mpr ⟨P, mem_filter.mpr ⟨(mem_irredSuppK_iff hne).mpr ⟨hm,hi,hPΔ⟩,
      hj,hunit F P hm hi hj hboth.1⟩, mem_filter.mpr ⟨mem_univ _,hboth.1⟩⟩
  have hq : (0 : ℝ) < qK K := qK_cast_pos
  have hhit (P : K[X]) (hp : P ∈ ps) : ((hit P).card : ℝ) / (qK K : ℝ)^n ≤ ((qK K : ℝ)^J)⁻¹ := by
    obtain ⟨hsupp,hJ,hPc⟩ := mem_filter.mp hp
    obtain ⟨hm,hi,hPΔ⟩ := (mem_irredSuppK_iff hne).mp hsupp
    simpa only [hit,probMonicDegK_eq_div] using hrow P hm hi hPΔ hJ hPc
  have hCard := (card_le_card cover).trans card_biUnion_le
  rw [probMonicDegK_eq_div]
  calc _ ≤ (∑ P ∈ ps, ((hit P).card : ℝ)) / (qK K : ℝ)^n := by
            apply div_le_div_of_nonneg_right _ (pow_nonneg hq.le n)
            exact_mod_cast hCard
       _ ≤ ∑ _P ∈ ps, ((qK K : ℝ)^J)⁻¹ := by
            rw [Finset.sum_div]; exact Finset.sum_le_sum hhit
       _ ≤ _ := by
            rw [Finset.sum_const,nsmul_eq_mul]
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast (card_le_card (Finset.filter_subset _ _)).trans
              (SuperPolyChar2.Part35.card_irredSuppK_le_natDegree_35a hne)


/-- Odd-parity covariance bound when the determinant fits the residue box. -/
theorem commonPrime_pair_le {n r d m J : ℕ}
    {π : K[X]} (hπm : π.Monic) (hπi : Irreducible π) (hπd : π.natDegree = r)
    (hodd : n+r = 2*d+1) (hsplit : d+m = n) (hn : 0 < n)
    (c a : Fin 2 → K[X]) {Δ : K[X]}
    (hΔ : Δ = c 1 * axisD π (a 0) + c 0 * axisD π (a 1))
    (hne : Δ ≠ 0) (hdeg : Δ.natDegree ≤ d)
    (hunit : ∀ F : MonicDegK K n, ∀ P : K[X], P.Monic → Irreducible P →
      J < P.natDegree → P ∣ rows π c a F.1 0 → ¬ P ∣ c 0) :
    probMonicDegK K n (commonPrime π c a J) ≤
      (Δ.natDegree : ℝ) * ((qK K : ℝ)^J)⁻¹ := by
  classical
  refine commonPrime_pair_le_of_row_density c a hΔ hne hunit ?_
  intro P hm hi hPΔ hJ hPc
  have hq : (0 : ℝ) < qK K := qK_cast_pos
  have hq1 : (1 : ℝ) ≤ qK K := by linarith [qK_cast_ge_two (K := K)]
  have hpd := (Polynomial.natDegree_le_of_dvd hPΔ hne).trans hdeg
  let Q := fun X : K[X] => P ∣ c 0 * X + axisD π (a 0)
  have hb := prob_axisD_le (h_s := (0 : K[X])) hπm hπi hπd hodd hsplit (by simpa using hn) Q
  have hx : probMonicDegK K d Q = ((qK K : ℝ)^P.natDegree)⁻¹ := by
    rw [probMonicDegK_eq_div]
    rw [show ((univ : Finset (MonicDegK K d)).filter (fun F => Q F.1)).card =
        qK K ^ (d-P.natDegree) from card_monicDegK_ap_dvd hm (hi.coprime_iff_not_dvd.mpr hPc).symm hpd]
    push_cast
    rw [show (qK K : ℝ)^d = (qK K : ℝ)^(d-P.natDegree)*(qK K : ℝ)^P.natDegree by
      rw [← pow_add, Nat.sub_add_cancel hpd]]
    field_simp
  rw [hx] at hb
  simp only [add_zero] at hb
  have hle : ((qK K : ℝ)^P.natDegree)⁻¹ ≤ ((qK K : ℝ)^J)⁻¹ :=
    inv_anti₀ (pow_pos hq _) (pow_le_pow_right₀ hq1 hJ.le)
  simpa only [rows,axisD_dil,Q] using hb.trans hle

/-- The two affine rows have a common determinant on each axis. -/
noncomputable def pairInput (b S : Fin 2 → K[X]) := S 0 * S 1 * (b 0 + b 1)

omit [Fintype K] in
theorem pairInput_ne_zero {b S : Fin 2 → K[X]} (hb : b 0 ≠ b 1) (hs : ∀ i, (S i).Monic) :
    pairInput b S ≠ 0 :=
  mul_ne_zero (mul_ne_zero (hs 0).ne_zero (hs 1).ne_zero)
    (fun he => hb (add_eq_zero_iff_eq_polyK.mp he))

theorem pairInput_axisD (π : K[X]) {b S R : Fin 2 → K[X]}
    (hfac : ∀ i, b i = S i * R i ^ 2) :
    axisD π (pairInput b S) = (S*R) 1 * axisD π (S 0) + (S*R) 0 * axisD π (S 1) := by
  have h : pairInput b S = ((S*R) 1)^2 * S 0 + ((S*R) 0)^2 * S 1 := by
    simp only [pairInput,hfac,Pi.mul_apply]; ring
  rw [h,axisD_add,axisD_mul_sq,axisD_mul_sq]

omit [Fintype K] [CharP K 2] in
theorem pairInput_degree_le {b S : Fin 2 → K[X]} {B : ℕ} (hb : ∀ i, (b i).natDegree ≤ B)
    (hs : ∀ i, (S i).natDegree ≤ B) : (pairInput b S).natDegree ≤ 3*B := by
  unfold pairInput
  exact Polynomial.natDegree_mul_le.trans (by
    have h₁ := Polynomial.natDegree_mul_le (p := S 0) (q := S 1)
    have h₂ := (Polynomial.natDegree_add_le (b 0) (b 1)).trans (max_le (hb 0) (hb 1))
    have := hs 0; have := hs 1; omega)

/-- Remove the at most one axis on which the determinant vanishes. -/
noncomputable def admissibleAxes (r : ℕ) (V : K[X]) : Finset K[X] := by
  classical
  exact (monicIrredFinsetK K r).filter (fun π => axisD π V ≠ 0)

theorem admissibleAxes_spec {r : ℕ} {V π : K[X]} (hp : π ∈ admissibleAxes r V) :
    π.Monic ∧ Irreducible π ∧ π.natDegree = r ∧ axisD π V ≠ 0 := by
  obtain ⟨hp,hD⟩ := Finset.mem_filter.mp hp
  obtain ⟨hm,hi,hd⟩ := mem_monicIrredFinsetK_iff.mp hp
  exact ⟨hm,hi,hd,hD⟩

theorem admissibleAxes_card {r : ℕ} {V : K[X]} (hV : V ≠ 0) :
    Iq K r ≤ (admissibleAxes r V).card + 1 := by
  classical
  have hbad := SuperPolyChar2.Part37.card_zero_conductor_axes_le_one (monicIrredFinsetK K r)
    (fun P hp => ⟨(mem_monicIrredFinsetK_iff.mp hp).1,(mem_monicIrredFinsetK_iff.mp hp).2.1⟩) hV
  have he := Finset.card_filter_add_card_filter_not (s := monicIrredFinsetK K r)
    (p := fun P => axisD P V = 0)
  have same : (monicIrredFinsetK K r).filter (fun P => ¬ axisD P V = 0) =
      admissibleAxes r V := by ext P; simp [admissibleAxes]
  rw [same] at he
  unfold Iq
  omega

end SuperPolyChar2.Part39j
