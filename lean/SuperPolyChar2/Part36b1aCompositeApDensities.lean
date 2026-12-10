import SuperPolyChar2.Part36aConductorSquaredBarrier
import SuperPolyChar2.Part33bRankinGcdAndDegDrop

/-!
# Frontier 5B v2 — Part 36b1a: Composite-Modulus 1D Selberg & AP Density Bounds

Generalizes `Part33a` and `Part33b` from irreducible `Q` to arbitrary monic `Q` with `IsCoprime Q C`:
1. `fBadModK Q := ∏ P ∈ irredSuppK Q, (1 + q^{-deg P})` and its second-moment average bound
   `avg_fBadModK_sq_le` (`q^{-B} ∑_{b ∈ M_B} fBadModK(b)^2 ≤ exp 3`), eliminating any `log B` loss.
2. Composite-modulus 1D Selberg sieve (`selberg1_ap_irred_card_le_composite`) and all 5 AP density
   bounds (`density_apModQ_prime_band_le_coprime`, `density_apModQ_high_prime_le_coprime`,
   `density_apModQ_topBand_le_coprime`, `density_apModQ_j0_smooth_tail_le_coprime`,
   `density_apModQ_sqfull_tail_le_coprime`, `density_apModQ_gcd_with_fixed_G_le_coprime`,
   `density_apModQ_cross_gcd_le_coprime`).
-/

namespace SuperPolyChar2.Part36b1a

open Polynomial Finset
open Char2Chowla.Part27a1
open Char2Chowla.Part27a3A
open Char2Chowla.Part27b1A
open Char2Chowla.Part27b2A
open Char2Chowla.Part27b2C
open Char2Chowla.Part29b
open Char2Chowla.Part29c1
open SuperPolyChar2.Part33a
open SuperPolyChar2.Part33b
open scoped Classical

section GeneralChar2Field

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-! ## Section 1: Composite-Modulus Euler Factor `fBadModK` & Second-Moment Average -/

private theorem one_le_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have h1 := hf a (Finset.mem_insert_self a t)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    nlinarith

private theorem prod_le_prod_of_subset_real {ι : Type*} {s t : Finset ι} (hst : s ⊆ t)
    (f : ι → ℝ) (hf : ∀ i ∈ t, 1 ≤ f i) : ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  rw [← Finset.prod_sdiff hst]
  have h1 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg (fun i hi => le_trans zero_le_one (hf i (hst hi)))
  have h2 : 1 ≤ ∏ i ∈ t \ s, f i := one_le_prod_real _ f (fun i hi => hf i (Finset.mem_sdiff.mp hi).1)
  nlinarith

/-- Prime-support Euler factor `F_bad(Q) = ∏_{P ∈ irredSuppK Q} (1 + q^{-deg P})`. -/
noncomputable def fBadModK (Q : K[X]) : ℝ :=
  ∏ P ∈ irredSuppK Q, (1 + (qK K : ℝ) ^ (-(P.natDegree : ℤ)))

theorem fBadModK_ge_one (Q : K[X]) : 1 ≤ fBadModK (K := K) Q := by
  unfold fBadModK
  exact one_le_prod_real _ _ (fun P _ => by
    have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
    linarith [zpow_pos hqpos (-(P.natDegree : ℤ))])

theorem fBadModK_pos (Q : K[X]) : 0 < fBadModK (K := K) Q :=
  lt_of_lt_of_le zero_lt_one (fBadModK_ge_one Q)

theorem fBadModK_le_of_dvd {A B : K[X]} (hB0 : B ≠ 0) (hdvd : A ∣ B) :
    fBadModK (K := K) A ≤ fBadModK (K := K) B := by
  by_cases hA0 : A = 0
  · rw [hA0, show fBadModK (K := K) 0 = 1 by simp [fBadModK, irredSuppK]]
    exact fBadModK_ge_one B
  have hsub : irredSuppK A ⊆ irredSuppK B := fun P hP => by
    obtain ⟨hPm, hPirr, hPA⟩ := (mem_irredSuppK_iff hA0).mp hP
    exact (mem_irredSuppK_iff hB0).mpr ⟨hPm, hPirr, dvd_trans hPA hdvd⟩
  unfold fBadModK
  exact prod_le_prod_of_subset_real hsub _ (fun P _ => by
    have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
    linarith [zpow_pos hqpos (-(P.natDegree : ℤ))])

theorem fBadModK_mul_le {A B : K[X]} (hA0 : A ≠ 0) (hB0 : B ≠ 0) :
    fBadModK (K := K) (A * B) ≤ fBadModK (K := K) A * fBadModK (K := K) B := by
  have hsub : irredSuppK (A * B) ⊆ irredSuppK A ∪ irredSuppK B := fun P hP => by
    obtain ⟨hPm, hPirr, hPAB⟩ := (mem_irredSuppK_iff (mul_ne_zero hA0 hB0)).mp hP
    rcases (UniqueFactorizationMonoid.irreducible_iff_prime.mp hPirr).dvd_or_dvd hPAB with h1 | h2
    · exact Finset.mem_union_left _ ((mem_irredSuppK_iff hA0).mpr ⟨hPm, hPirr, h1⟩)
    · exact Finset.mem_union_right _ ((mem_irredSuppK_iff hB0).mpr ⟨hPm, hPirr, h2⟩)
  unfold fBadModK
  have h1 : (∏ P ∈ irredSuppK (A * B), (1 + (qK K : ℝ) ^ (-(P.natDegree : ℤ)))) ≤
      ∏ P ∈ irredSuppK A ∪ irredSuppK B, (1 + (qK K : ℝ) ^ (-(P.natDegree : ℤ))) :=
    prod_le_prod_of_subset_real hsub _ (fun P _ => by
      have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
      linarith [zpow_pos hqpos (-(P.natDegree : ℤ))])
  have h2 : (∏ P ∈ irredSuppK A ∪ irredSuppK B, (1 + (qK K : ℝ) ^ (-(P.natDegree : ℤ)))) *
      (∏ P ∈ irredSuppK A ∩ irredSuppK B, (1 + (qK K : ℝ) ^ (-(P.natDegree : ℤ)))) =
      (∏ P ∈ irredSuppK A, (1 + (qK K : ℝ) ^ (-(P.natDegree : ℤ)))) *
      (∏ P ∈ irredSuppK B, (1 + (qK K : ℝ) ^ (-(P.natDegree : ℤ)))) :=
    Finset.prod_union_inter
  have h3 : 1 ≤ ∏ P ∈ irredSuppK A ∩ irredSuppK B, (1 + (qK K : ℝ) ^ (-(P.natDegree : ℤ))) :=
    one_le_prod_real _ _ (fun P _ => by
      have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
      linarith [zpow_pos hqpos (-(P.natDegree : ℤ))])
  have hpos : 0 ≤ ∏ P ∈ irredSuppK A ∪ irredSuppK B, (1 + (qK K : ℝ) ^ (-(P.natDegree : ℤ))) :=
    Finset.prod_nonneg (fun _ _ => by positivity)
  nlinarith

theorem fBadModK_le_two_of_irred {Q : K[X]} (hQm : Q.Monic) (hQirr : Irreducible Q) :
    fBadModK (K := K) Q ≤ 2 := by
  unfold fBadModK
  have hsupp : irredSuppK Q = {Q} := by
    simpa using irredSuppK_prod_monic_primes {Q} (fun P hP => by
      rw [Finset.mem_singleton.mp hP]
      exact ⟨hQm, UniqueFactorizationMonoid.irreducible_iff_prime.mp hQirr⟩)
  rw [hsupp, Finset.prod_singleton, zpow_neg, zpow_natCast]
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by linarith [qK_cast_ge_two (K := K)]
  linarith [inv_le_one_of_one_le₀ (one_le_pow₀ hqge1 : (1 : ℝ) ≤ (qK K : ℝ) ^ Q.natDegree)]

omit [CharP K 2] in
/-- Exact divisibility count on `MonicDegK K B`: for monic `D` with `D.natDegree ≤ B`,
the number of `b ∈ MonicDegK K B` with `D ∣ b` is `qK K ^ (B - D.natDegree)`. -/
theorem card_monicDegK_dvd {B : ℕ} {D : K[X]} (hDm : D.Monic) (hDle : D.natDegree ≤ B) :
    letI : Fintype (MonicDegK K B) := fintypeMonicDegK K B
    ((Finset.univ : Finset (MonicDegK K B)).filter (fun b => D ∣ b.1)).card =
      qK K ^ (B - D.natDegree) := by
  let _ : Fintype (MonicDegK K B) := fintypeMonicDegK K B
  let _ : Fintype (MonicDegK K (B - D.natDegree)) := fintypeMonicDegK K (B - D.natDegree)
  have hcard : ((Finset.univ : Finset (MonicDegK K B)).filter (fun b => D ∣ b.1)).card =
      (Finset.univ : Finset (MonicDegK K (B - D.natDegree))).card := by
    refine Finset.card_bij
      (fun b hb => ⟨b.1 /ₘ D, by
        have hbm := b.2.1; have hDb := (Finset.mem_filter.mp hb).2
        have hmul : D * (b.1 /ₘ D) = b.1 := by
          have h := Polynomial.modByMonic_add_div b.1 D
          rwa [(Polynomial.modByMonic_eq_zero_iff_dvd hDm).mpr hDb, zero_add] at h
        have hlc : (D * (b.1 /ₘ D)).leadingCoeff = 1 := hmul.symm ▸ hbm.leadingCoeff
        rw [Polynomial.leadingCoeff_mul, hDm.leadingCoeff, one_mul] at hlc
        exact hlc, by
        have hbm := b.2.1; have hbd := b.2.2; have hDb := (Finset.mem_filter.mp hb).2
        have hmul : D * (b.1 /ₘ D) = b.1 := by
          have h := Polynomial.modByMonic_add_div b.1 D
          rwa [(Polynomial.modByMonic_eq_zero_iff_dvd hDm).mpr hDb, zero_add] at h
        have hq0 : b.1 /ₘ D ≠ 0 := fun h0 => hbm.ne_zero (by rw [← hmul, h0, mul_zero])
        have hd := congrArg Polynomial.natDegree hmul
        rw [Polynomial.natDegree_mul hDm.ne_zero hq0, hbd] at hd
        omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun b₁ hb₁ b₂ hb₂ heq => by
        have hq : b₁.1 /ₘ D = b₂.1 /ₘ D := congrArg Subtype.val heq
        have h1 : D * (b₁.1 /ₘ D) = b₁.1 := by
          have h := Polynomial.modByMonic_add_div b₁.1 D
          rwa [(Polynomial.modByMonic_eq_zero_iff_dvd hDm).mpr (Finset.mem_filter.mp hb₁).2, zero_add] at h
        have h2 : D * (b₂.1 /ₘ D) = b₂.1 := by
          have h := Polynomial.modByMonic_add_div b₂.1 D
          rwa [(Polynomial.modByMonic_eq_zero_iff_dvd hDm).mpr (Finset.mem_filter.mp hb₂).2, zero_add] at h
        exact Subtype.ext (by rw [← h1, ← h2, hq]))
      (fun q _ => by
        have hm : (D * q.1).Monic := hDm.mul q.2.1
        have hd : (D * q.1).natDegree = B := by
          rw [Polynomial.natDegree_mul hDm.ne_zero q.2.1.ne_zero, q.2.2]; omega
        refine ⟨⟨D * q.1, hm, hd⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, dvd_mul_right D q.1⟩, ?_⟩
        exact Subtype.ext (Polynomial.mul_divByMonic_cancel_left q.1 hDm))
  rw [hcard, Finset.card_univ, card_monicDegK]

/-- **Second-Moment Bound for `fBadModK` on `MonicDegK K B`**:
`(1 / q^B) * ∑ b : MonicDegK K B, (fBadModK b.1)^2 ≤ exp 3`. -/
theorem avg_fBadModK_sq_le (B : ℕ) :
    letI : Fintype (MonicDegK K B) := fintypeMonicDegK K B
    (1 / (qK K : ℝ) ^ B) * ∑ b : MonicDegK K B, (fBadModK (K := K) b.1) ^ 2 ≤ Real.exp 3 := by
  let _ : Fintype (MonicDegK K B) := fintypeMonicDegK K B
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqge2 : (2 : ℝ) ≤ (qK K : ℝ) := qK_cast_ge_two (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by linarith
  set U := smoothPrimesK K B
  have hUmon : ∀ P ∈ U, P.Monic := fun _ hP => (mem_smoothPrimesK_iff.mp hP).1
  have hUpr : ∀ P ∈ U, Prime P := fun _ hP =>
    UniqueFactorizationMonoid.irreducible_iff_prime.mp (mem_smoothPrimesK_iff.mp hP).2.1
  have hpt : ∀ b : MonicDegK K B, (fBadModK (K := K) b.1) ^ 2 ≤
      ∑ S ∈ U.powerset.filter (fun S => (∑ P ∈ S, P.natDegree) ≤ B),
        if (∏ P ∈ S, P) ∣ b.1 then ∏ P ∈ S, (3 * (qK K : ℝ) ^ (-(P.natDegree : ℤ))) else 0 := fun b => by
    unfold fBadModK
    rw [← Finset.prod_pow]
    have hsq_le : (∏ P ∈ irredSuppK b.1, (1 + (qK K : ℝ) ^ (-(P.natDegree : ℤ))) ^ 2) ≤
        ∏ P ∈ irredSuppK b.1, (1 + 3 * (qK K : ℝ) ^ (-(P.natDegree : ℤ))) := by
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun P _ => ?_)
      set x : ℝ := (qK K : ℝ) ^ (-(P.natDegree : ℤ))
      have hx0 : 0 ≤ x := by positivity
      have hx1 : x ≤ 1 := by
        dsimp only [x]; rw [zpow_neg, zpow_natCast]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ hqge1)
      nlinarith
    refine hsq_le.trans ?_
    rw [Finset.prod_one_add]
    have hsub_pow : (irredSuppK b.1).powerset ⊆ U.powerset.filter (fun S => (∑ P ∈ S, P.natDegree) ≤ B) := by
      intro S hS
      have hSb := Finset.mem_powerset.mp hS
      have hSU : S ⊆ U := fun P hP => by
        obtain ⟨hPm, hPirr, hPdvd⟩ := (mem_irredSuppK_iff b.2.1.ne_zero).mp (hSb hP)
        exact mem_smoothPrimesK_iff.mpr ⟨hPm, hPirr, b.2.2 ▸ Polynomial.natDegree_le_of_dvd hPdvd b.2.1.ne_zero⟩
      have hSdvd : (∏ P ∈ S, P) ∣ b.1 :=
        (prod_monic_primes_dvd_iff_K (fun P hP => hUmon P (hSU hP)) (fun P hP => hUpr P (hSU hP)) b.1).mpr
          (fun P hP => ((mem_irredSuppK_iff b.2.1.ne_zero).mp (hSb hP)).2.2)
      have hSdeg : ∑ P ∈ S, P.natDegree ≤ B := by
        rw [← Polynomial.natDegree_prod_of_monic S _ (fun P hP => hUmon P (hSU hP))]
        exact (Polynomial.natDegree_le_of_dvd hSdvd b.2.1.ne_zero).trans b.2.2.le
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSU, hSdeg⟩
    refine (Finset.sum_le_sum (fun S hS => ?_)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub_pow (fun _ _ _ => by split_ifs <;> positivity))
    have hSb := Finset.mem_powerset.mp hS
    have hSdvd : (∏ P ∈ S, P) ∣ b.1 :=
      (prod_monic_primes_dvd_iff_K (fun P hP => monic_of_mem_irredSuppK (hSb hP))
        (fun P hP => prime_of_mem_irredSuppK (hSb hP)) b.1).mpr
        (fun P hP => ((mem_irredSuppK_iff b.2.1.ne_zero).mp (hSb hP)).2.2)
    rw [ite_eq_left hSdvd]
  set GoodS := U.powerset.filter (fun S => (∑ P ∈ S, P.natDegree) ≤ B)
  have hsum1 : (1 / (qK K : ℝ) ^ B) * ∑ b : MonicDegK K B, (fBadModK (K := K) b.1) ^ 2 ≤
      ∑ S ∈ GoodS, ∏ P ∈ S, (3 * (qK K : ℝ) ^ (-(2 * (P.natDegree : ℤ)))) := by
    calc _ ≤ (1 / (qK K : ℝ) ^ B) * ∑ b : MonicDegK K B, ∑ S ∈ GoodS,
            if (∏ P ∈ S, P) ∣ b.1 then ∏ P ∈ S, (3 * (qK K : ℝ) ^ (-(P.natDegree : ℤ))) else 0 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun b _ => hpt b)) (by positivity)
      _ = ∑ S ∈ GoodS, (1 / (qK K : ℝ) ^ B) *
            (((Finset.univ : Finset (MonicDegK K B)).filter (fun b => (∏ P ∈ S, P) ∣ b.1)).card : ℝ) *
            ∏ P ∈ S, (3 * (qK K : ℝ) ^ (-(P.natDegree : ℤ))) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun S _ => ?_)
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]; ring
      _ = ∑ S ∈ GoodS, ∏ P ∈ S, (3 * (qK K : ℝ) ^ (-(2 * (P.natDegree : ℤ)))) := by
          refine Finset.sum_congr rfl (fun S hS => ?_)
          have hSU := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
          have hSle := (Finset.mem_filter.mp hS).2
          have hDmon : (∏ P ∈ S, P).Monic := Polynomial.monic_prod_of_monic S _ (fun P hP => hUmon P (hSU hP))
          have hDdeg : (∏ P ∈ S, P).natDegree = ∑ P ∈ S, P.natDegree :=
            Polynomial.natDegree_prod_of_monic S _ (fun P hP => hUmon P (hSU hP))
          rw [card_monicDegK_dvd hDmon (hDdeg ▸ hSle), Nat.cast_pow, hDdeg]
          have hqsplit : (1 / (qK K : ℝ) ^ B) * (qK K : ℝ) ^ (B - ∑ P ∈ S, P.natDegree) =
              ∏ P ∈ S, (qK K : ℝ) ^ (-(P.natDegree : ℤ)) := by
            have hpow : (qK K : ℝ) ^ B = (qK K : ℝ) ^ (B - ∑ P ∈ S, P.natDegree) * (qK K : ℝ) ^ (∑ P ∈ S, P.natDegree) := by
              rw [← pow_add, Nat.sub_add_cancel hSle]
            rw [hpow]
            simp_rw [zpow_neg, zpow_natCast]
            rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
            field_simp [hqpos.ne']
          rw [hqsplit, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl (fun P _ => ?_)
          rw [mul_comm _ (3 * _), mul_assoc, ← zpow_add₀ hqpos.ne']
          congr 2; ring
  refine hsum1.trans ?_
  have hsum2 : (∑ S ∈ GoodS, ∏ P ∈ S, (3 * (qK K : ℝ) ^ (-(2 * (P.natDegree : ℤ))))) ≤
      ∏ P ∈ U, (1 + 3 * (qK K : ℝ) ^ (-(2 * (P.natDegree : ℤ)))) := by
    rw [Finset.prod_one_add]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Finset.prod_nonneg (fun _ _ => by positivity))
  refine hsum2.trans ?_
  have hexp1 : (∏ P ∈ U, (1 + 3 * (qK K : ℝ) ^ (-(2 * (P.natDegree : ℤ))))) ≤
      Real.exp (∑ P ∈ U, 3 * (qK K : ℝ) ^ (-(2 * (P.natDegree : ℤ)))) := by
    rw [Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun P _ => by
      linarith [Real.add_one_le_exp (3 * (qK K : ℝ) ^ (-(2 * (P.natDegree : ℤ))))])
  refine hexp1.trans (Real.exp_le_exp.mpr ?_)
  have hpart : U = (Finset.Icc 1 B).biUnion (fun k => monicIrredFinsetK K k) := by
    ext P; simp only [U, mem_smoothPrimesK_iff, Finset.mem_biUnion, Finset.mem_Icc, mem_monicIrredFinsetK_iff]
    exact ⟨fun ⟨hm, hIrr, hle⟩ => ⟨P.natDegree, ⟨Irreducible.natDegree_pos hIrr, hle⟩, hm, hIrr, rfl⟩,
      fun ⟨_, ⟨_, hkj⟩, hm, hIrr, hdeg⟩ => ⟨hm, hIrr, hdeg ▸ hkj⟩⟩
  rw [hpart, Finset.sum_biUnion (fun _ _ _ _ hij => by
    rw [Function.onFun, Finset.disjoint_left]; intro P hi hj
    exact hij ((mem_monicIrredFinsetK_iff.mp hi).2.2.symm.trans (mem_monicIrredFinsetK_iff.mp hj).2.2))]
  have hgeom : (∑ k ∈ Finset.Icc 1 B, 3 * ((2 : ℝ)⁻¹) ^ k) ≤ 3 := by
    rw [← Finset.mul_sum]
    have h1 : (∑ k ∈ Finset.Icc 1 B, ((2 : ℝ)⁻¹) ^ k) ≤ 1 := by
      have hsub : (∑ k ∈ Finset.Icc 1 B, ((2 : ℝ)⁻¹) ^ k) =
          (2 : ℝ)⁻¹ * ∑ j ∈ Finset.range B, ((2 : ℝ)⁻¹) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_nbij (fun k => k - 1)
          (fun k hk => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
          (fun a ha b hb hab => by
            have := Finset.mem_Icc.mp (Finset.mem_coe.mp ha)
            have := Finset.mem_Icc.mp (Finset.mem_coe.mp hb)
            dsimp only at hab; omega)
          (fun j hj => ⟨j + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp (Finset.mem_coe.mp hj); omega⟩), by dsimp only; omega⟩)
          (fun k hk => by
            have hk1 := (Finset.mem_Icc.mp hk).1
            rw [← pow_succ', Nat.sub_add_cancel hk1])
      rw [hsub, geom_sum_eq (by norm_num : (2 : ℝ)⁻¹ ≠ 1)]
      have hrew : (2 : ℝ)⁻¹ * (((2 : ℝ)⁻¹ ^ B - 1) / ((2 : ℝ)⁻¹ - 1)) = 1 - (2 : ℝ)⁻¹ ^ B := by ring
      have hnn : 0 ≤ ((2 : ℝ)⁻¹) ^ B := by positivity
      linarith
    linarith
  refine (Finset.sum_le_sum (fun k hk => ?_)).trans hgeom
  have hk1 := (Finset.mem_Icc.mp hk).1
  rw [Finset.sum_congr rfl (fun P hP => by rw [(mem_monicIrredFinsetK_iff.mp hP).2.2]), Finset.sum_const, nsmul_eq_mul]
  have hIq : (Iq K k : ℝ) ≤ (qK K : ℝ) ^ k := by
    have hup : (k : ℝ) * (Iq K k : ℝ) ≤ (qK K : ℝ) ^ k := by exact_mod_cast Iq_upper_bound (K := K) hk1
    have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    nlinarith [show (0 : ℝ) ≤ (Iq K k : ℝ) by positivity]
  have h2k : (qK K : ℝ) ^ (-(2 * (k : ℤ))) = ((qK K : ℝ) ^ k)⁻¹ * ((qK K : ℝ) ^ k)⁻¹ := by
    rw [show -(2 * (k : ℤ)) = -(k : ℤ) + -(k : ℤ) by ring, zpow_add₀ hqpos.ne', zpow_neg, zpow_natCast]
  rw [h2k]
  calc (Iq K k : ℝ) * (3 * (((qK K : ℝ) ^ k)⁻¹ * ((qK K : ℝ) ^ k)⁻¹))
      ≤ (qK K : ℝ) ^ k * (3 * (((qK K : ℝ) ^ k)⁻¹ * ((qK K : ℝ) ^ k)⁻¹)) :=
        mul_le_mul_of_nonneg_right hIq (by positivity)
    _ = 3 * ((qK K : ℝ) ^ k)⁻¹ := by field_simp [hqpos.ne']
    _ ≤ 3 * ((2 : ℝ)⁻¹) ^ k := by
        rw [inv_pow]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hqge2 k)) (by norm_num)

/-! ## Section 2: Composite-Modulus 1D Selberg & AP Density Bounds (`IsCoprime Q C`) -/

/-- One-dimensional Selberg upper bound for all sifted rows of a monic progression. -/
theorem selberg1_ap_sifted_card_le_composite {N z : ℕ} (hzN : 2 * z ≤ N)
    {Q : K[X]} (hQm : Q.Monic) (C : K[X]) :
    letI : Fintype (Polynomial.degreeLT K N) := fintypeDegreeLTK K N
    (((Finset.univ : Finset (Polynomial.degreeLT K N)).filter
        (fun t => ∀ P ∈ sieve1PrimesK K z Q, ¬ P ∣ Q * t.1 + C)).card : ℝ) ≤
      2 * fBadModK (K := K) Q * (qK K : ℝ) ^ N / ((z + 1 : ℕ) : ℝ) := by
  let _ : Fintype (Polynomial.degreeLT K N) := fintypeDegreeLTK K N
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  set U := sieve1SupportsK K z Q
  set J₁ := ∑ E ∈ U, (selberg1HK (K := K) E)⁻¹
  obtain ⟨hJpos, lam, hlam0, hquad⟩ := selberg1_optimal_form_K (K := K) z Q
  set Tgood := (Finset.univ : Finset (Polynomial.degreeLT K N)).filter
    (fun t => ∀ P ∈ sieve1PrimesK K z Q, ¬ P ∣ Q * t.1 + C)
  have hpt_ge : ∀ t ∈ Tgood, (1 : ℝ) ≤
      (∑ S ∈ U, if (∏ P ∈ S, P) ∣ Q * t.1 + C then lam S else 0) ^ 2 := fun t ht => by
    have hsift := (Finset.mem_filter.mp ht).2
    have honly : ∀ S ∈ U, ((∏ P ∈ S, P) ∣ Q * t.1 + C) → S = ∅ := by
      intro S hS hdvd; by_contra hne
      obtain ⟨P, hPS⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      exact hsift P ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) hPS)
        (dvd_trans (Finset.dvd_prod_of_mem id hPS) hdvd)
    have hsum1 : (∑ S ∈ U, if (∏ P ∈ S, P) ∣ Q * t.1 + C then lam S else 0) = 1 := by
      rw [Finset.sum_eq_single ∅]
      · simp [hlam0]
      · intro S hS hne; rw [ite_eq_right (fun hd => hne (honly S hS hd))]
      · intro hnot; exact absurd (by simp [U, sieve1SupportsK]) hnot
    rw [hsum1]; norm_num
  have hU_mem : ∀ S ∈ U, ∀ P ∈ S, P.Monic ∧ Prime P ∧ ¬ (P ∣ Q) := fun S hS P hP => by
    have hf := Finset.mem_filter.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) hP)
    have hs := mem_smoothPrimesK_iff.mp hf.1
    exact ⟨hs.1, UniqueFactorizationMonoid.irreducible_iff_prime.mp hs.2.1, hf.2⟩
  have hcard_le : (Tgood.card : ℝ) ≤ (qK K : ℝ) ^ N * J₁⁻¹ := by
    calc (Tgood.card : ℝ) = ∑ _t ∈ Tgood, (1 : ℝ) := by simp
      _ ≤ ∑ t : Polynomial.degreeLT K N, (∑ S ∈ U, if (∏ P ∈ S, P) ∣ Q * t.1 + C then lam S else 0) ^ 2 :=
          (Finset.sum_le_sum hpt_ge).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _))
      _ = ∑ S₁ ∈ U, ∑ S₂ ∈ U, lam S₁ * lam S₂ *
            (((Finset.univ : Finset (Polynomial.degreeLT K N)).filter
              (fun t => (∏ P ∈ S₁ ∪ S₂, P) ∣ Q * t.1 + C)).card : ℝ) := by
          have hsq : ∀ t : Polynomial.degreeLT K N,
              (∑ S ∈ U, if (∏ P ∈ S, P) ∣ Q * t.1 + C then lam S else 0) ^ 2 =
              ∑ S₁ ∈ U, ∑ S₂ ∈ U, if (∏ P ∈ S₁ ∪ S₂, P) ∣ Q * t.1 + C then lam S₁ * lam S₂ else 0 := fun t => by
            rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl (fun S₁ hS₁ => ?_); rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun S₂ hS₂ => ?_)
            have hiff : ((∏ P ∈ S₁, P) ∣ Q * t.1 + C ∧ (∏ P ∈ S₂, P) ∣ Q * t.1 + C) ↔
                (∏ P ∈ S₁ ∪ S₂, P) ∣ Q * t.1 + C := by
              rw [prod_monic_primes_dvd_iff_K (fun P h => (hU_mem S₁ hS₁ P h).1) (fun P h => (hU_mem S₁ hS₁ P h).2.1),
                prod_monic_primes_dvd_iff_K (fun P h => (hU_mem S₂ hS₂ P h).1) (fun P h => (hU_mem S₂ hS₂ P h).2.1),
                prod_monic_primes_dvd_iff_K (fun P h => (Finset.mem_union.mp h).elim (fun h1 => (hU_mem S₁ hS₁ P h1).1) (fun h2 => (hU_mem S₂ hS₂ P h2).1))
                  (fun P h => (Finset.mem_union.mp h).elim (fun h1 => (hU_mem S₁ hS₁ P h1).2.1) (fun h2 => (hU_mem S₂ hS₂ P h2).2.1))]
              exact ⟨fun ⟨h1, h2⟩ P hP => (Finset.mem_union.mp hP).elim (h1 P) (h2 P),
                fun h => ⟨fun P hP => h P (Finset.mem_union_left _ hP), fun P hP => h P (Finset.mem_union_right _ hP)⟩⟩
            by_cases h1 : (∏ P ∈ S₁, P) ∣ Q * t.1 + C
            · by_cases h2 : (∏ P ∈ S₂, P) ∣ Q * t.1 + C
              · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (hiff.mp ⟨h1, h2⟩)]
              · rw [ite_eq_left h1, ite_eq_right h2, mul_zero, ite_eq_right (fun hu => h2 (hiff.mpr hu).2)]
            · rw [ite_eq_right h1, zero_mul, ite_eq_right (fun hu => h1 (hiff.mpr hu).1)]
          simp_rw [hsq]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun S₁ _ => ?_)
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun S₂ _ => by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm])
      _ = (qK K : ℝ) ^ N * ∑ S₁ ∈ U, ∑ S₂ ∈ U, lam S₁ * lam S₂ * selberg1GK (K := K) (S₁ ∪ S₂) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun S₁ hS₁ => ?_)
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun S₂ hS₂ => ?_)
          have hunion : ∀ P ∈ S₁ ∪ S₂, P.Monic ∧ Prime P ∧ ¬ (P ∣ Q) := fun P hP =>
            (Finset.mem_union.mp hP).elim (hU_mem S₁ hS₁ P) (hU_mem S₂ hS₂ P)
          have hDmon : (∏ P ∈ S₁ ∪ S₂, P).Monic := Polynomial.monic_prod_of_monic _ _ (fun P h => (hunion P h).1)
          have hDdeg : (∏ P ∈ S₁ ∪ S₂, P).natDegree = ∑ P ∈ S₁ ∪ S₂, P.natDegree :=
            Polynomial.natDegree_prod_of_monic _ _ (fun P h => (hunion P h).1)
          have hDle : (∏ P ∈ S₁ ∪ S₂, P).natDegree ≤ N := by
            rw [hDdeg]; have h1 := (Finset.mem_filter.mp hS₁).2; have h2 := (Finset.mem_filter.mp hS₂).2
            have hui := Finset.sum_union_inter (s₁ := S₁) (s₂ := S₂) (f := Polynomial.natDegree); omega
          have hcop : IsCoprime Q (∏ P ∈ S₁ ∪ S₂, P) := IsCoprime.prod_right (fun P hP =>
            ((hunion P hP).2.1.irreducible.coprime_iff_not_dvd.mpr (hunion P hP).2.2).symm)
          rw [card_degreeLTK_ap_dvd hDmon hcop hDle]; push_cast; unfold selberg1GK
          rw [Finset.prod_div_distrib, Finset.prod_const_one, Finset.prod_pow_eq_pow_sum, ← hDdeg]
          have hqpow : (qK K : ℝ) ^ N = (qK K : ℝ) ^ (N - (∏ P ∈ S₁ ∪ S₂, P).natDegree) *
              (qK K : ℝ) ^ (∏ P ∈ S₁ ∪ S₂, P).natDegree := by rw [← pow_add, Nat.sub_add_cancel hDle]
          rw [hqpow]; field_simp [hqpos.ne']
      _ = (qK K : ℝ) ^ N * J₁⁻¹ := by rw [hquad]
  have hJlo : ((z + 1 : ℕ) : ℝ) / (2 * fBadModK (K := K) Q) ≤ J₁ :=
    selberg1_J_lower_bound_K (K := K) z hQm.ne_zero
  have hFpos : (0 : ℝ) < 2 * fBadModK (K := K) Q := mul_pos (by norm_num) (fBadModK_pos Q)
  have hJinv : J₁⁻¹ ≤ (2 * fBadModK (K := K) Q) / ((z + 1 : ℕ) : ℝ) := by
    rw [inv_le_iff_one_le_mul₀ hJpos, div_mul_eq_mul_div, one_le_div (by positivity : (0 : ℝ) < ((z + 1 : ℕ) : ℝ))]
    rw [div_le_iff₀ hFpos] at hJlo; linarith
  calc (Tgood.card : ℝ) ≤ (qK K : ℝ) ^ N * J₁⁻¹ := hcard_le
    _ ≤ (qK K : ℝ) ^ N * ((2 * fBadModK (K := K) Q) / ((z + 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hJinv (by positivity)
    _ = 2 * fBadModK (K := K) Q * (qK K : ℝ) ^ N / ((z + 1 : ℕ) : ℝ) := by ring

/-- Composite-modulus 1D Selberg sieve (Brun–Titchmarsh in APs mod any monic `Q`). -/
theorem selberg1_ap_irred_card_le_composite {N z : ℕ} (hzN : 2 * z ≤ N)
    {Q : K[X]} (hQm : Q.Monic) (C : K[X]) :
    letI : Fintype (Polynomial.degreeLT K N) := fintypeDegreeLTK K N
    (((Finset.univ : Finset (Polynomial.degreeLT K N)).filter
        (fun t => Irreducible (Q * t.1 + C) ∧ z < (Q * t.1 + C).natDegree)).card : ℝ) ≤
      2 * fBadModK (K := K) Q * (qK K : ℝ) ^ N / ((z + 1 : ℕ) : ℝ) := by
  let _ := fintypeDegreeLTK K N
  refine le_trans ?_ (selberg1_ap_sifted_card_le_composite hzN hQm C)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro t ht
  obtain ⟨hIrr, hdeg⟩ := (Finset.mem_filter.mp ht).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun P hP hdvd => ?_⟩
  obtain ⟨_, hi, hle⟩ := mem_smoothPrimesK_iff.mp (Finset.mem_filter.mp hP).1
  have hPD : P.natDegree = (Q*t.1+C).natDegree := by
    rcases hIrr.dvd_iff.mp hdvd with hu | ⟨u, hu⟩
    · exact (hi.not_isUnit hu).elim
    · have he := congrArg Polynomial.natDegree hu
      rw [Polynomial.natDegree_mul hIrr.ne_zero u.ne_zero,
        Polynomial.natDegree_eq_zero_of_isUnit u.isUnit, add_zero] at he
      exact he.symm
  omega

/-- Composite-modulus prime-band union bound (`IsCoprime Q C`, arbitrary monic `Q`). -/
theorem density_apModQ_prime_band_le_coprime {m aBand bBand : ℕ} (ha : 1 ≤ aBand) (hb : bBand ≤ m)
    {Q C : K[X]} (hcop : IsCoprime Q C) :
    letI : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
    (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
        (fun a => ∃ P ∈ irredSuppK (Q * a.1 + C), aBand ≤ P.natDegree ∧ P.natDegree ≤ bBand)).card : ℝ) /
      (qK K : ℝ) ^ m ≤
      ((bBand + 1 - aBand : ℕ) : ℝ) / (aBand : ℝ) := by
  let _ : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  set BadA := (Finset.univ : Finset (Polynomial.degreeLT K m)).filter
    (fun a => ∃ P ∈ irredSuppK (Q * a.1 + C), aBand ≤ P.natDegree ∧ P.natDegree ≤ bBand)
  set Primes := (Finset.Icc aBand bBand).biUnion (fun k => (monicIrredFinsetK K k).filter (fun P => ¬ (P ∣ Q)))
  have hcov : BadA ⊆ Primes.biUnion (fun P =>
      (Finset.univ : Finset (Polynomial.degreeLT K m)).filter (fun a => P ∣ Q * a.1 + C)) := by
    intro a ha'
    obtain ⟨P, hPmem, hPa, hPb⟩ := (Finset.mem_filter.mp ha').2
    have hQaC0 : Q * a.1 + C ≠ 0 := by intro h0; rw [h0] at hPmem; simp [irredSuppK] at hPmem
    obtain ⟨hPm, hPirr, hPdvd⟩ := (mem_irredSuppK_iff hQaC0).mp hPmem
    have hPndQ : ¬ (P ∣ Q) := fun hPQ =>
      hPirr.not_isUnit (hcop.isUnit_of_dvd' hPQ ((dvd_add_right (dvd_mul_of_dvd_left hPQ a.1)).mp hPdvd))
    exact Finset.mem_biUnion.mpr ⟨P, Finset.mem_biUnion.mpr ⟨P.natDegree, Finset.mem_Icc.mpr ⟨hPa, hPb⟩,
      Finset.mem_filter.mpr ⟨mem_monicIrredFinsetK_iff.mpr ⟨hPm, hPirr, rfl⟩, hPndQ⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ a, hPdvd⟩⟩
  have hcard_P : ∀ P ∈ Primes,
      (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter (fun a => P ∣ Q * a.1 + C)).card : ℝ) /
        (qK K : ℝ) ^ m = (qK K : ℝ) ^ (-(P.natDegree : ℤ)) := fun P hP => by
    obtain ⟨k, hk, hPf⟩ := Finset.mem_biUnion.mp hP; obtain ⟨hPmk, hPndQ⟩ := Finset.mem_filter.mp hPf
    obtain ⟨hPm, hPirr, _⟩ := mem_monicIrredFinsetK_iff.mp hPmk
    have hcopQP : IsCoprime Q P := (hPirr.coprime_iff_not_dvd.mpr hPndQ).symm
    have hPle : P.natDegree ≤ m := by have := (Finset.mem_Icc.mp hk).2; omega
    rw [card_degreeLTK_ap_dvd hPm hcopQP hPle]; push_cast
    rw [zpow_neg, zpow_natCast, show (qK K : ℝ) ^ m = (qK K : ℝ) ^ (m - P.natDegree) * (qK K : ℝ) ^ P.natDegree by rw [← pow_add, Nat.sub_add_cancel hPle]]
    field_simp [hqpos.ne']
  calc (BadA.card : ℝ) / (qK K : ℝ) ^ m
      ≤ (∑ P ∈ Primes, (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter (fun a => P ∣ Q * a.1 + C)).card : ℝ)) / (qK K : ℝ) ^ m :=
          div_le_div_of_nonneg_right (by exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le) (by positivity)
    _ = ∑ P ∈ Primes, (qK K : ℝ) ^ (-(P.natDegree : ℤ)) := by rw [Finset.sum_div]; exact Finset.sum_congr rfl hcard_P
    _ = ∑ k ∈ Finset.Icc aBand bBand, ∑ P ∈ (monicIrredFinsetK K k).filter (fun P => ¬ (P ∣ Q)), (qK K : ℝ) ^ (-(P.natDegree : ℤ)) :=
          Finset.sum_biUnion (fun _ _ _ _ hne => by
            rw [Function.onFun, Finset.disjoint_left]; intro P h1 h2
            exact hne ((mem_monicIrredFinsetK_iff.mp (Finset.mem_filter.mp h1).1).2.2.symm.trans
              (mem_monicIrredFinsetK_iff.mp (Finset.mem_filter.mp h2).1).2.2))
    _ ≤ ∑ k ∈ Finset.Icc aBand bBand, (1 : ℝ) / (aBand : ℝ) := Finset.sum_le_sum (fun k hk => by
          have hka := (Finset.mem_Icc.mp hk).1
          have hterm : (∑ P ∈ (monicIrredFinsetK K k).filter (fun P => ¬ (P ∣ Q)), (qK K : ℝ) ^ (-(P.natDegree : ℤ))) ≤
              (Iq K k : ℝ) * (qK K : ℝ) ^ (-(k : ℤ)) := by
            rw [Finset.sum_congr rfl (fun P hP => by rw [(mem_monicIrredFinsetK_iff.mp (Finset.mem_filter.mp hP).1).2.2]),
              Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) (by positivity)
          have hup : (k : ℝ) * (Iq K k : ℝ) ≤ (qK K : ℝ) ^ k := by exact_mod_cast Iq_upper_bound (K := K) (by omega : 1 ≤ k)
          have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
          have hapos : (0 : ℝ) < (aBand : ℝ) := by exact_mod_cast (by omega : 0 < aBand)
          refine hterm.trans ?_; rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
          calc (Iq K k : ℝ) ≤ (qK K : ℝ) ^ k / (k : ℝ) := (le_div_iff₀ hkpos).mpr (by linarith)
            _ ≤ (qK K : ℝ) ^ k / (aBand : ℝ) := div_le_div_of_nonneg_left (by positivity) hapos (by exact_mod_cast hka)
            _ = 1 / (aBand : ℝ) * (qK K : ℝ) ^ k := by ring)
    _ = ((bBand + 1 - aBand : ℕ) : ℝ) / (aBand : ℝ) := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; ring

/-- Composite-modulus 1D Selberg high-prime AP density bound (`IsCoprime Q C`, arbitrary monic `Q`). -/
theorem density_apModQ_high_prime_le_coprime {m d_max : ℕ} (hm : 2 ≤ m) (hd : 2 * (d_max - m) ≤ m)
    {Q C : K[X]} (hQm : Q.Monic) (hcop : IsCoprime Q C) :
    letI : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
    (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
        (fun a => Q * a.1 + C ≠ 0 ∧ (Q * a.1 + C).natDegree ≤ d_max ∧
          ∃ P ∈ irredSuppK (Q * a.1 + C), m < P.natDegree)).card : ℝ) /
      (qK K : ℝ) ^ m ≤
      8 * fBadModK (K := K) Q * ((d_max - m : ℕ) : ℝ) / (m : ℝ) := by
  let _ : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  set BadA := (Finset.univ : Finset (Polynomial.degreeLT K m)).filter
    (fun a => Q * a.1 + C ≠ 0 ∧ (Q * a.1 + C).natDegree ≤ d_max ∧
      ∃ P ∈ irredSuppK (Q * a.1 + C), m < P.natDegree)
  by_cases hdm : d_max ≤ m
  · have hemp : BadA = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro a ha
      obtain ⟨hne, hle, P, hPm, hPgt⟩ := (Finset.mem_filter.mp ha).2
      have hPd := Polynomial.natDegree_le_of_dvd ((mem_irredSuppK_iff hne).mp hPm).2.2 hne
      omega
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
    have := fBadModK_pos (K := K) Q; positivity
  · push Not at hdm
    set Kdiff := d_max - m
    set CofSet : Finset K[X] := (Finset.range Kdiff).biUnion (fun u =>
      letI : Fintype (MonicDegK K u) := fintypeMonicDegK K u
      ((Finset.univ : Finset (MonicDegK K u)).image Subtype.val).filter (fun A => IsCoprime Q A))
    have hcov : BadA ⊆ CofSet.biUnion (fun A =>
        (Finset.univ : Finset (Polynomial.degreeLT K m)).filter
          (fun a => A ∣ Q * a.1 + C ∧ Irreducible ((Q * a.1 + C) /ₘ A) ∧ m < ((Q * a.1 + C) /ₘ A).natDegree)) := by
      intro a ha
      obtain ⟨hne, hle, P, hPm, hPgt⟩ := (Finset.mem_filter.mp ha).2
      obtain ⟨hPmon, hPirr, hPdvd⟩ := (mem_irredSuppK_iff hne).mp hPm
      set B := (Q * a.1 + C) /ₘ P
      have hPB : P * B = Q * a.1 + C := by
        have h := Polynomial.modByMonic_add_div (Q * a.1 + C) P
        rwa [(Polynomial.modByMonic_eq_zero_iff_dvd hPmon).mpr hPdvd, zero_add] at h
      have hBne : B ≠ 0 := fun h0 => hne (by rw [← hPB, h0, mul_zero])
      set c := B.leadingCoeff
      have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hBne
      set A := Polynomial.C c⁻¹ * B
      have hAm : A.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀ hc]
      have hAdeg : A.natDegree < Kdiff := by
        have hsum := congrArg Polynomial.natDegree hPB
        rw [Polynomial.natDegree_mul hPmon.ne_zero hBne] at hsum
        rw [Polynomial.natDegree_C_mul (inv_ne_zero hc)]; omega
      have hAdvd_eq : A * (Polynomial.C c * P) = Q * a.1 + C := by
        rw [← hPB]; dsimp only [A]
        calc Polynomial.C c⁻¹ * B * (Polynomial.C c * P)
            = (Polynomial.C c⁻¹ * Polynomial.C c) * (P * B) := by ring
          _ = P * B := by rw [← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
      have hAdvd : A ∣ Q * a.1 + C := ⟨Polynomial.C c * P, hAdvd_eq.symm⟩
      have hcopQA : IsCoprime Q A := by
        obtain ⟨u0, v0, huv0⟩ := hcop; obtain ⟨t0, ht0⟩ := hAdvd
        exact ⟨u0 - v0 * a.1, v0 * t0, by linear_combination huv0 - v0 * ht0⟩
      have hquo : (Q * a.1 + C) /ₘ A = Polynomial.C c * P := by
        have h := Polynomial.modByMonic_add_div (Q * a.1 + C) A
        rw [(Polynomial.modByMonic_eq_zero_iff_dvd hAm).mpr hAdvd, zero_add] at h
        exact mul_left_cancel₀ hAm.ne_zero (h.trans hAdvd_eq.symm)
      have hqIrr : Irreducible ((Q * a.1 + C) /ₘ A) := by
        rw [hquo]
        have huC : IsUnit (Polynomial.C c) := Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
        exact (Associated.irreducible_iff (⟨huC.unit, by rw [IsUnit.unit_spec, mul_comm]⟩ : Associated P (Polynomial.C c * P))).mp hPirr
      have hqdeg : m < ((Q * a.1 + C) /ₘ A).natDegree := by
        rw [hquo, Polynomial.natDegree_C_mul hc]; exact hPgt
      let _ : Fintype (MonicDegK K A.natDegree) := fintypeMonicDegK K A.natDegree
      exact Finset.mem_biUnion.mpr ⟨A, Finset.mem_biUnion.mpr ⟨A.natDegree, Finset.mem_range.mpr hAdeg,
        Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨⟨A, hAm, rfl⟩, Finset.mem_univ _, rfl⟩, hcopQA⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ a, hAdvd, hqIrr, hqdeg⟩⟩
    have hper_A : ∀ u < Kdiff, ∀ A : K[X], A.Monic → A.natDegree = u → IsCoprime Q A →
        (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
            (fun a => A ∣ Q * a.1 + C ∧ Irreducible ((Q * a.1 + C) /ₘ A) ∧
              m < ((Q * a.1 + C) /ₘ A).natDegree)).card : ℝ) ≤
          8 * fBadModK (K := K) Q * (qK K : ℝ) ^ (m - u) / (m : ℝ) := fun u hu A hAm hAu hcopQA => by
      have hu_le : u ≤ m := by omega
      have ⟨u0, v0, huv0⟩ := hcopQA
      set r₀ : K[X] := (-(u0 * C)) %ₘ A
      have hr₀_mem : r₀ ∈ Polynomial.degreeLT K u := hAu ▸ modByMonic_mem_degreeLTK_33a hAm _
      have hr₀_sol : A ∣ Q * r₀ + C := by
        have h1 : A ∣ r₀ - (-(u0 * C)) := ⟨-(-(u0 * C) /ₘ A), by linear_combination Polynomial.modByMonic_add_div (-(u0 * C)) A⟩
        have h2 : A ∣ u0 * Q - 1 := ⟨-v0, by linear_combination huv0⟩
        rw [show Q * r₀ + C = Q * (r₀ - (-(u0 * C))) - (u0 * Q - 1) * C by ring]
        exact dvd_sub (dvd_mul_of_dvd_right h1 Q) (dvd_mul_of_dvd_left h2 C)
      set C' : K[X] := (Q * r₀ + C) /ₘ A
      have hAC' : A * C' = Q * r₀ + C := by
        have h := Polynomial.modByMonic_add_div (Q * r₀ + C) A
        rwa [(Polynomial.modByMonic_eq_zero_iff_dvd hAm).mpr hr₀_sol, zero_add] at h
      let _ : Fintype (Polynomial.degreeLT K (m - u)) := fintypeDegreeLTK K (m - u)
      set z := (m - u) / 2
      have hrem : ∀ a : Polynomial.degreeLT K m, A ∣ Q * a.1 + C → a.1 %ₘ A = r₀ := fun a hAd => by
        have hd_ar : A ∣ a.1 - r₀ := hcopQA.symm.dvd_of_dvd_mul_left (by
          rw [show Q * (a.1 - r₀) = (Q * a.1 + C) - (Q * r₀ + C) by ring]; exact dvd_sub hAd hr₀_sol)
        have hsub : A ∣ a.1 %ₘ A - r₀ := by
          rw [show a.1 %ₘ A - r₀ = (a.1 %ₘ A - a.1) + (a.1 - r₀) by ring]
          exact dvd_add ⟨-(a.1 /ₘ A), by linear_combination Polynomial.modByMonic_add_div a.1 A⟩ hd_ar
        have hmem_sub : a.1 %ₘ A - r₀ ∈ Polynomial.degreeLT K A.natDegree :=
          sub_mem (modByMonic_mem_degreeLTK_33a hAm a.1) (hAu.symm ▸ hr₀_mem)
        by_contra hne
        have hlt := natDegree_lt_of_mem_degreeLTK hmem_sub (sub_ne_zero.mpr hne)
        have hle := Polynomial.natDegree_le_of_dvd hsub (sub_ne_zero.mpr hne)
        omega
      have hinj : ((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
          (fun a => A ∣ Q * a.1 + C ∧ Irreducible ((Q * a.1 + C) /ₘ A) ∧
            m < ((Q * a.1 + C) /ₘ A).natDegree)).card ≤
          ((Finset.univ : Finset (Polynomial.degreeLT K (m - u))).filter
            (fun t => Irreducible (Q * t.1 + C') ∧ z < (Q * t.1 + C').natDegree)).card := by
        refine Finset.card_le_card_of_injOn (fun a => ⟨a.1 /ₘ A, hAu ▸ divByMonic_mem_degreeLTK_33a hAm a.2⟩) ?_ ?_
        · intro a ha
          obtain ⟨hAd, hIrr, hdeg⟩ := (Finset.mem_filter.mp ha).2
          have hquo_eq : (Q * a.1 + C) /ₘ A = Q * (a.1 /ₘ A) + C' := by
            have h1 := Polynomial.modByMonic_add_div (Q * a.1 + C) A
            rw [(Polynomial.modByMonic_eq_zero_iff_dvd hAm).mpr hAd, zero_add] at h1
            have hsplit := Polynomial.modByMonic_add_div a.1 A; rw [hrem a hAd] at hsplit
            exact mul_left_cancel₀ hAm.ne_zero (h1.trans (by
              calc Q * a.1 + C = Q * (r₀ + A * (a.1 /ₘ A)) + C := by rw [hsplit]
                _ = A * C' + A * (Q * (a.1 /ₘ A)) := by rw [hAC']; ring
                _ = _ := by ring))
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hquo_eq ▸ hIrr, by rw [← hquo_eq]; dsimp only [z]; omega⟩)
        · intro a₁ ha₁ a₂ ha₂ heq
          have hdiv_eq : a₁.1 /ₘ A = a₂.1 /ₘ A := congrArg Subtype.val heq
          exact Subtype.ext (by rw [← Polynomial.modByMonic_add_div a₁.1 A, ← Polynomial.modByMonic_add_div a₂.1 A,
            hrem a₁ (Finset.mem_filter.mp ha₁).2.1, hrem a₂ (Finset.mem_filter.mp ha₂).2.1, hdiv_eq])
      have hsel := selberg1_ap_irred_card_le_composite (K := K) (N := m - u) (z := z) (by dsimp only [z]; omega) hQm C'
      have hz_ge : (m : ℝ) ≤ 4 * ((z + 1 : ℕ) : ℝ) := by
        have : m ≤ 4 * (z + 1) := by dsimp only [z]; omega
        exact_mod_cast this
      have hFpos := fBadModK_pos (K := K) Q
      calc (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter _).card : ℝ)
          ≤ 2 * fBadModK (K := K) Q * (qK K : ℝ) ^ (m - u) / ((z + 1 : ℕ) : ℝ) := (Nat.cast_le.mpr hinj).trans hsel
        _ ≤ 8 * fBadModK (K := K) Q * (qK K : ℝ) ^ (m - u) / (m : ℝ) := by
            rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < ((z + 1 : ℕ) : ℝ)) hmpos]
            have hnn : 0 ≤ fBadModK (K := K) Q * (qK K : ℝ) ^ (m - u) := by positivity
            nlinarith
    have hnat : BadA.card ≤ ∑ A ∈ CofSet,
        ((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
          (fun a => A ∣ Q * a.1 + C ∧ Irreducible ((Q * a.1 + C) /ₘ A) ∧ m < ((Q * a.1 + C) /ₘ A).natDegree)).card :=
      (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    have hdisj : (Finset.range Kdiff : Set ℕ).PairwiseDisjoint (fun u =>
        letI : Fintype (MonicDegK K u) := fintypeMonicDegK K u
        ((Finset.univ : Finset (MonicDegK K u)).image Subtype.val).filter (fun A => IsCoprime Q A)) := by
      intro u₁ _ u₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro A h1 h2
      obtain ⟨M₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h1).1
      obtain ⟨M₂, _, h2'⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h2).1
      exact hne (M₁.2.2.symm.trans ((congrArg Polynomial.natDegree h2').symm.trans M₂.2.2))
    have hFpos := fBadModK_pos (K := K) Q
    calc (BadA.card : ℝ) / (qK K : ℝ) ^ m
        ≤ (∑ A ∈ CofSet, (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter _).card : ℝ)) / (qK K : ℝ) ^ m :=
          div_le_div_of_nonneg_right (by exact_mod_cast hnat) (by positivity)
      _ = (∑ u ∈ Finset.range Kdiff,
            ∑ A ∈ (letI : Fintype (MonicDegK K u) := fintypeMonicDegK K u
              ((Finset.univ : Finset (MonicDegK K u)).image Subtype.val).filter (fun A => IsCoprime Q A)),
              (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter _).card : ℝ)) / (qK K : ℝ) ^ m := by
          rw [Finset.sum_biUnion hdisj]
      _ ≤ (∑ u ∈ Finset.range Kdiff, 8 * fBadModK (K := K) Q * (qK K : ℝ) ^ m / (m : ℝ)) / (qK K : ℝ) ^ m := by
          refine div_le_div_of_nonneg_right (Finset.sum_le_sum (fun u hu => ?_)) (by positivity)
          have hult : u < Kdiff := Finset.mem_range.mp hu
          let _ : Fintype (MonicDegK K u) := fintypeMonicDegK K u
          set Su := ((Finset.univ : Finset (MonicDegK K u)).image Subtype.val).filter (fun A => IsCoprime Q A)
          have hSucard : (Su.card : ℝ) ≤ (qK K : ℝ) ^ u := by
            have h1 : Su.card ≤ ((Finset.univ : Finset (MonicDegK K u)).image Subtype.val).card :=
              Finset.card_le_card (Finset.filter_subset _ _)
            have h2 : ((Finset.univ : Finset (MonicDegK K u)).image Subtype.val).card = qK K ^ u := by
              rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ, card_monicDegK]
            exact_mod_cast h1.trans_eq h2
          calc ∑ A ∈ Su, (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter _).card : ℝ)
              ≤ ∑ _A ∈ Su, 8 * fBadModK (K := K) Q * (qK K : ℝ) ^ (m - u) / (m : ℝ) := Finset.sum_le_sum (fun A hA => by
                obtain ⟨M, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hA).1
                exact hper_A u hult M.1 M.2.1 M.2.2 (Finset.mem_filter.mp hA).2)
            _ = (Su.card : ℝ) * (8 * fBadModK (K := K) Q * (qK K : ℝ) ^ (m - u) / (m : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (qK K : ℝ) ^ u * (8 * fBadModK (K := K) Q * (qK K : ℝ) ^ (m - u) / (m : ℝ)) :=
                mul_le_mul_of_nonneg_right hSucard (by positivity)
            _ = 8 * fBadModK (K := K) Q * (qK K : ℝ) ^ m / (m : ℝ) := by
                have hpow : (qK K : ℝ) ^ u * (qK K : ℝ) ^ (m - u) = (qK K : ℝ) ^ m := by
                  rw [← pow_add, Nat.add_sub_of_le (by omega)]
                calc (qK K : ℝ) ^ u * (8 * fBadModK (K := K) Q * (qK K : ℝ) ^ (m - u) / (m : ℝ))
                    = 8 * fBadModK (K := K) Q * ((qK K : ℝ) ^ u * (qK K : ℝ) ^ (m - u)) / (m : ℝ) := by ring
                  _ = _ := by rw [hpow]
      _ = 8 * fBadModK (K := K) Q * ((d_max - m : ℕ) : ℝ) / (m : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          dsimp only [Kdiff]; field_simp [hqpos.ne']

/-- Combined composite-modulus AP top-band density bound over `[aTop, d_max]`. -/
theorem density_apModQ_topBand_le_coprime {m aTop d_max : ℕ} (hm : 2 ≤ m)
    (ha : 1 ≤ aTop) (_ham : aTop ≤ m) (hd : 2 * (d_max - m) ≤ m)
    {Q C : K[X]} (hQm : Q.Monic) (hcop : IsCoprime Q C) :
    letI : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
    (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
        (fun a => Q * a.1 + C ≠ 0 ∧ (Q * a.1 + C).natDegree ≤ d_max ∧
          ∃ P ∈ irredSuppK (Q * a.1 + C), aTop ≤ P.natDegree ∧ P.natDegree ≤ d_max)).card : ℝ) /
      (qK K : ℝ) ^ m ≤
      ((m + 1 - aTop : ℕ) : ℝ) / (aTop : ℝ) + 8 * fBadModK (K := K) Q * ((d_max - m : ℕ) : ℝ) / (m : ℝ) := by
  let _ : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  set S := (Finset.univ : Finset (Polynomial.degreeLT K m)).filter
    (fun a => Q * a.1 + C ≠ 0 ∧ (Q * a.1 + C).natDegree ≤ d_max ∧
      ∃ P ∈ irredSuppK (Q * a.1 + C), aTop ≤ P.natDegree ∧ P.natDegree ≤ d_max)
  set S1 := (Finset.univ : Finset (Polynomial.degreeLT K m)).filter
    (fun a => ∃ P ∈ irredSuppK (Q * a.1 + C), aTop ≤ P.natDegree ∧ P.natDegree ≤ m)
  set S2 := (Finset.univ : Finset (Polynomial.degreeLT K m)).filter
    (fun a => Q * a.1 + C ≠ 0 ∧ (Q * a.1 + C).natDegree ≤ d_max ∧
      ∃ P ∈ irredSuppK (Q * a.1 + C), m < P.natDegree)
  have hsub : S ⊆ S1 ∪ S2 := by
    intro a ha'; obtain ⟨hne, hle, P, hPm, hPa, _⟩ := (Finset.mem_filter.mp ha').2
    by_cases hPm_le : P.natDegree ≤ m
    · exact Finset.mem_union_left S2 (Finset.mem_filter.mpr ⟨Finset.mem_univ a, P, hPm, hPa, hPm_le⟩)
    · exact Finset.mem_union_right S1 (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hne, hle, P, hPm, by omega⟩)
  have hcard : (S.card : ℝ) ≤ (S1.card : ℝ) + (S2.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le S1 S2)
  have h1 := density_apModQ_prime_band_le_coprime (m := m) ha le_rfl hcop
  have h2 := density_apModQ_high_prime_le_coprime (m := m) (d_max := d_max) hm hd hQm hcop
  calc (S.card : ℝ) / (qK K : ℝ) ^ m
      ≤ ((S1.card : ℝ) + (S2.card : ℝ)) / (qK K : ℝ) ^ m := div_le_div_of_nonneg_right hcard (by positivity)
    _ = (S1.card : ℝ) / (qK K : ℝ) ^ m + (S2.card : ℝ) / (qK K : ℝ) ^ m := add_div _ _ _
    _ ≤ _ := add_le_add h1 h2

omit [Fintype K] [CharP K 2] in
private theorem exists_mid_subset_deg_36b {S : Finset K[X]} {D₀ j₀ : ℕ}
    (hgt : D₀ < ∑ P ∈ S, P.natDegree) (hle : ∀ P ∈ S, P.natDegree ≤ j₀) :
    ∃ T ⊆ S, D₀ < (∑ P ∈ T, P.natDegree) ∧ (∑ P ∈ T, P.natDegree) ≤ D₀ + j₀ := by
  induction S using Finset.induction_on with
  | empty => simp at hgt
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at hgt
    by_cases hs : D₀ < ∑ P ∈ s, P.natDegree
    · obtain ⟨T, hTs, h1, h2⟩ := ih hs (fun P hP => hle P (Finset.mem_insert_of_mem hP))
      exact ⟨T, hTs.trans (Finset.subset_insert a s), h1, h2⟩
    · refine ⟨insert a s, Subset.rfl, by rw [Finset.sum_insert ha]; exact hgt, ?_⟩
      rw [Finset.sum_insert ha]; have := hle a (Finset.mem_insert_self a s); omega

/-- Composite-modulus AP `j₀`-smooth Rankin tail bound (`IsCoprime Q C`). -/
theorem density_apModQ_j0_smooth_tail_le_coprime {m j₀ D₀ : ℕ} (hDm : D₀ + j₀ ≤ m)
    {α : ℝ} (hα0 : 0 < α) {Q C : K[X]} (hcop : IsCoprime Q C) :
    letI : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
    (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
        (fun a => Q * a.1 + C ≠ 0 ∧ D₀ < (j0SmoothSqfK j₀ (Q * a.1 + C)).natDegree)).card : ℝ) /
      (qK K : ℝ) ^ m ≤
      (qK K : ℝ) ^ (-α * (D₀ : ℝ)) * Real.exp ((j₀ : ℝ) * (qK K : ℝ) ^ (α * (j₀ : ℝ))) := by
  let _ : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by linarith [qK_cast_ge_two (K := K)]
  set U := (smoothPrimesK K j₀).filter (fun P => ¬ (P ∣ Q))
  have hUpr : ∀ P ∈ U, Prime P := fun _ hP =>
    UniqueFactorizationMonoid.irreducible_iff_prime.mp (mem_smoothPrimesK_iff.mp (Finset.mem_filter.mp hP).1).2.1
  have hUmon : ∀ P ∈ U, P.Monic := fun _ hP => (mem_smoothPrimesK_iff.mp (Finset.mem_filter.mp hP).1).1
  set BadA := (Finset.univ : Finset (Polynomial.degreeLT K m)).filter
    (fun a => Q * a.1 + C ≠ 0 ∧ D₀ < (j0SmoothSqfK j₀ (Q * a.1 + C)).natDegree)
  set GoodS := U.powerset.filter (fun S => D₀ < (∑ P ∈ S, P.natDegree) ∧ (∑ P ∈ S, P.natDegree) ≤ m)
  have hcover : BadA ⊆ GoodS.biUnion (fun S =>
      (Finset.univ : Finset (Polynomial.degreeLT K m)).filter (fun a => (∏ P ∈ S, P) ∣ Q * a.1 + C)) := by
    intro a ha; obtain ⟨hne, hgt⟩ := (Finset.mem_filter.mp ha).2
    set Sfull := (irredSuppK (sqfreePartK (Q * a.1 + C))).filter (fun P => P.natDegree ≤ j₀)
    have hSf_mon : ∀ P ∈ Sfull, P.Monic := fun _ hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1
    have hSf_deg : (j0SmoothSqfK j₀ (Q * a.1 + C)).natDegree = ∑ P ∈ Sfull, P.natDegree :=
      Polynomial.natDegree_prod_of_monic Sfull _ hSf_mon
    rw [hSf_deg] at hgt
    obtain ⟨T, hTS, hTgt, hTle⟩ := exists_mid_subset_deg_36b hgt (fun _ hP => (Finset.mem_filter.mp hP).2)
    have hTU : T ⊆ U := fun P hP => by
      have hm := Finset.mem_filter.mp (hTS hP)
      have hPsf := (mem_irredSuppK_sqfreePartK.mp hm.1).1
      obtain ⟨hPm, hPirr, hPdvd⟩ := (mem_irredSuppK_iff hne).mp hPsf
      have hPndQ : ¬ (P ∣ Q) := fun hPQ =>
        hPirr.not_isUnit (hcop.isUnit_of_dvd' hPQ ((dvd_add_right (dvd_mul_of_dvd_left hPQ a.1)).mp hPdvd))
      exact Finset.mem_filter.mpr ⟨mem_smoothPrimesK_iff.mpr ⟨hPm, hPirr, hm.2⟩, hPndQ⟩
    have hTdvd : (∏ P ∈ T, P) ∣ Q * a.1 + C := by
      rw [prod_monic_primes_dvd_iff_K (fun P hP => hUmon P (hTU hP)) (fun P hP => hUpr P (hTU hP))]
      intro P hP
      have hPsf := (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp (hTS hP)).1).1
      exact ((mem_irredSuppK_iff hne).mp hPsf).2.2
    exact Finset.mem_biUnion.mpr ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hTU, hTgt, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ a, hTdvd⟩⟩
  have hcard_le : (BadA.card : ℝ) / (qK K : ℝ) ^ m ≤
      ∑ S ∈ GoodS, (qK K : ℝ) ^ (-((∑ P ∈ S, P.natDegree : ℕ) : ℝ)) := by
    have h1R : (BadA.card : ℝ) ≤ ∑ S ∈ GoodS,
        (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter (fun a => (∏ P ∈ S, P) ∣ Q * a.1 + C)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (qK K : ℝ) ^ m)]
    refine h1R.trans ?_; rw [Finset.sum_mul]; refine Finset.sum_le_sum (fun S hS => ?_)
    have hSU := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1; have hle_m := (Finset.mem_filter.mp hS).2.2
    have hDdeg : (∏ P ∈ S, P).natDegree = ∑ P ∈ S, P.natDegree := Polynomial.natDegree_prod_of_monic S _ (fun P hP => hUmon P (hSU hP))
    have hcopS : IsCoprime Q (∏ P ∈ S, P) := IsCoprime.prod_right (fun P hP =>
      ((hUpr P (hSU hP)).irreducible.coprime_iff_not_dvd.mpr (Finset.mem_filter.mp (hSU hP)).2).symm)
    rw [card_degreeLTK_ap_dvd (Polynomial.monic_prod_of_monic S _ (fun P hP => hUmon P (hSU hP))) hcopS (hDdeg ▸ hle_m)]; push_cast
    rw [hDdeg, ← Real.rpow_natCast (qK K : ℝ) m, ← Real.rpow_add hqpos, ← Real.rpow_natCast (qK K : ℝ)]
    exact le_of_eq (congrArg _ (by rw [Nat.cast_sub hle_m, Nat.cast_sum]; ring))
  have hrankin : (∑ S ∈ GoodS, (qK K : ℝ) ^ (-((∑ P ∈ S, P.natDegree : ℕ) : ℝ))) ≤
      (qK K : ℝ) ^ (-α * (D₀ : ℝ)) * ∑ S ∈ U.powerset, ∏ P ∈ S, (qK K : ℝ) ^ ((α - 1) * (P.natDegree : ℝ)) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum (fun S hS => ?_)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity))
    have hprod : (∏ P ∈ S, (qK K : ℝ) ^ ((α - 1) * (P.natDegree : ℝ))) = (qK K : ℝ) ^ ((α - 1) * ((∑ P ∈ S, P.natDegree : ℕ) : ℝ)) := by
      rw [Nat.cast_sum, Finset.mul_sum]; simp_rw [Real.rpow_def_of_pos hqpos]; rw [← Real.exp_sum, ← Finset.mul_sum]
    rw [hprod, ← Real.rpow_add hqpos]
    have hgtR : (D₀ : ℝ) ≤ ((∑ P ∈ S, P.natDegree : ℕ) : ℝ) := by exact_mod_cast le_of_lt (Finset.mem_filter.mp hS).2.1
    exact Real.rpow_le_rpow_of_exponent_le hqge1 (by nlinarith)
  have heuler : (∑ S ∈ U.powerset, ∏ P ∈ S, (qK K : ℝ) ^ ((α - 1) * (P.natDegree : ℝ))) ≤
      Real.exp ((j₀ : ℝ) * (qK K : ℝ) ^ (α * (j₀ : ℝ))) := by
    rw [← Finset.prod_one_add U]
    have hpart : smoothPrimesK K j₀ = (Finset.Icc 1 j₀).biUnion (fun k => monicIrredFinsetK K k) := by
      ext P; simp only [mem_smoothPrimesK_iff, Finset.mem_biUnion, Finset.mem_Icc, mem_monicIrredFinsetK_iff]
      exact ⟨fun ⟨hm, hIrr, hle⟩ => ⟨P.natDegree, ⟨Irreducible.natDegree_pos hIrr, hle⟩, hm, hIrr, rfl⟩,
        fun ⟨_, ⟨_, hkj⟩, hm, hIrr, hdeg⟩ => ⟨hm, hIrr, hdeg ▸ hkj⟩⟩
    calc ∏ P ∈ U, (1 + (qK K : ℝ) ^ ((α - 1) * (P.natDegree : ℝ)))
        ≤ Real.exp (∑ P ∈ U, (qK K : ℝ) ^ ((α - 1) * (P.natDegree : ℝ))) := by
          rw [Real.exp_sum]; exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun P _ => by linarith [Real.add_one_le_exp ((qK K : ℝ) ^ ((α - 1) * (P.natDegree : ℝ)))])
      _ ≤ Real.exp (∑ P ∈ smoothPrimesK K j₀, (qK K : ℝ) ^ ((α - 1) * (P.natDegree : ℝ))) :=
          Real.exp_le_exp.mpr (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity))
      _ ≤ Real.exp ((j₀ : ℝ) * (qK K : ℝ) ^ (α * (j₀ : ℝ))) := by
          refine Real.exp_le_exp.mpr ?_; rw [hpart, Finset.sum_biUnion (fun _ _ _ _ hij => by
            rw [Function.onFun, Finset.disjoint_left]; intro P hi hj
            exact hij ((mem_monicIrredFinsetK_iff.mp hi).2.2.symm.trans (mem_monicIrredFinsetK_iff.mp hj).2.2))]
          calc ∑ k ∈ Finset.Icc 1 j₀, ∑ P ∈ monicIrredFinsetK K k, (qK K : ℝ) ^ ((α - 1) * (P.natDegree : ℝ))
              ≤ ∑ _k ∈ Finset.Icc 1 j₀, (qK K : ℝ) ^ (α * (j₀ : ℝ)) := Finset.sum_le_sum (fun k hk => by
                have hk1 := (Finset.mem_Icc.mp hk).1; have hkj := (Finset.mem_Icc.mp hk).2
                rw [Finset.sum_congr rfl (fun P hP => by rw [(mem_monicIrredFinsetK_iff.mp hP).2.2]), Finset.sum_const, nsmul_eq_mul]
                have hIq : (Iq K k : ℝ) ≤ (qK K : ℝ) ^ (k : ℝ) := by
                  have hup : (k : ℝ) * (Iq K k : ℝ) ≤ (qK K : ℝ) ^ k := by exact_mod_cast Iq_upper_bound (K := K) hk1
                  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
                  rw [Real.rpow_natCast]; nlinarith [show (0 : ℝ) ≤ (Iq K k : ℝ) by positivity]
                calc (Iq K k : ℝ) * (qK K : ℝ) ^ ((α - 1) * (k : ℝ))
                    ≤ (qK K : ℝ) ^ (k : ℝ) * (qK K : ℝ) ^ ((α - 1) * (k : ℝ)) := mul_le_mul_of_nonneg_right hIq (by positivity)
                  _ = (qK K : ℝ) ^ (α * (k : ℝ)) := by rw [← Real.rpow_add hqpos]; congr 1; ring
                  _ ≤ (qK K : ℝ) ^ (α * (j₀ : ℝ)) := Real.rpow_le_rpow_of_exponent_le hqge1 (mul_le_mul_of_nonneg_left (by exact_mod_cast hkj) hα0.le))
            _ = (j₀ : ℝ) * (qK K : ℝ) ^ (α * (j₀ : ℝ)) := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
  exact hcard_le.trans (hrankin.trans (mul_le_mul_of_nonneg_left heuler (by positivity)))

omit [Fintype K] [CharP K 2] in
private theorem sqfullPartK_eq_sq_mul_cube_36b (M : K[X]) :
    ∃ A B : K[X], A.Monic ∧ B.Monic ∧ sqfullPartK M = A ^ 2 * B ^ 3 := by
  set S := (irredSuppK M).filter (fun P => 2 ≤ multK M P)
  set B := ∏ P ∈ S.filter (fun P => Odd (multK M P)), P
  set A := ∏ P ∈ S, P ^ ((if Odd (multK M P) then multK M P - 3 else multK M P) / 2)
  have hSmon : ∀ P ∈ S, P.Monic := fun P hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1
  refine ⟨A, B, Polynomial.monic_prod_of_monic _ _ (fun P hP => (hSmon P hP).pow _),
    Polynomial.monic_prod_of_monic _ _ (fun P hP => hSmon P (Finset.mem_filter.mp hP).1), ?_⟩
  unfold sqfullPartK
  have hB3 : B ^ 3 = ∏ P ∈ S, P ^ (if Odd (multK M P) then 3 else 0) := by
    dsimp only [B]; rw [← Finset.prod_pow, ← Finset.prod_filter_mul_prod_filter_not S (fun P => Odd (multK M P))]
    have h1 : (∏ P ∈ S.filter (fun P => Odd (multK M P)), P ^ (if Odd (multK M P) then 3 else 0)) =
        ∏ P ∈ S.filter (fun P => Odd (multK M P)), P ^ 3 :=
      Finset.prod_congr rfl (fun P hP => by rw [ite_eq_left (Finset.mem_filter.mp hP).2])
    have h2 : (∏ P ∈ S.filter (fun P => ¬ Odd (multK M P)), P ^ (if Odd (multK M P) then 3 else 0)) = 1 :=
      Finset.prod_eq_one (fun P hP => by rw [ite_eq_right (Finset.mem_filter.mp hP).2, pow_zero])
    rw [h1, h2, mul_one]
  rw [hB3]; dsimp only [A]; rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun P hP => ?_)
  have hge2 : 2 ≤ multK M P := (Finset.mem_filter.mp hP).2
  rw [← pow_mul, ← pow_add]; congr 1
  by_cases hodd : Odd (multK M P)
  · rw [ite_eq_left hodd, ite_eq_left hodd]; rcases hodd with ⟨k, hk⟩; omega
  · rw [ite_eq_right hodd, ite_eq_right hodd]; rcases Nat.not_odd_iff_even.mp hodd with ⟨k, hk⟩; omega

omit [Fintype K] [CharP K 2] in
private theorem sqfullPartK_dvd_self_36b {F : K[X]} (hF : F ≠ 0) : sqfullPartK F ∣ F := by
  set c := F.leadingCoeff; have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hF
  have hM : (Polynomial.C c⁻¹ * F).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀ hc]
  have h2 : sqfullPartK F ∣ Polynomial.C c⁻¹ * F := by
    rw [← sqfullPartK_C_mul (inv_ne_zero hc)]
    exact ⟨sqfreePartK (Polynomial.C c⁻¹ * F), (monic_eq_sqfreePartK_mul_sqfullPartK hM).trans (mul_comm _ _)⟩
  obtain ⟨t, ht⟩ := h2
  exact ⟨Polynomial.C c * t, by
    calc F = Polynomial.C c * (Polynomial.C c⁻¹ * F) := by
          rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
      _ = sqfullPartK F * (Polynomial.C c * t) := by rw [ht]; ring⟩

set_option maxHeartbeats 800000 in
/-- Composite-modulus AP squarefull tail bound (`IsCoprime Q C`). -/
theorem density_apModQ_sqfull_tail_le_coprime {m d_max hstar : ℕ}
    {Q C : K[X]} (hcop : IsCoprime Q C) :
    letI : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
    (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
        (fun a => Q * a.1 + C ≠ 0 ∧ (Q * a.1 + C).natDegree ≤ d_max ∧
          hstar < (sqfullPartK (Q * a.1 + C)).natDegree)).card : ℝ) /
      (qK K : ℝ) ^ m ≤
      (1 - (qK K : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2 *
        ((qK K : ℝ) ^ (-(hstar : ℝ) / 2) + (qK K : ℝ) ^ ((d_max : ℝ) / 2 - (m : ℝ))) := by
  let _ : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqgt1 : (1 : ℝ) < (qK K : ℝ) := lt_of_lt_of_le (by norm_num) (qK_cast_ge_two (K := K))
  set r : ℝ := (qK K : ℝ) ^ (-(1 / 2 : ℝ))
  have hrpos : 0 < r := Real.rpow_pos_of_pos hqpos _
  have hrlt1 : r < 1 := by
    dsimp only [r]; rw [Real.rpow_neg hqpos.le]; exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hqgt1 (by norm_num))
  set Cs : ℝ := (1 - r)⁻¹
  have hCs_pos : 0 < Cs := inv_pos.mpr (by linarith)
  set BadA := (Finset.univ : Finset (Polynomial.degreeLT K m)).filter
    (fun a => Q * a.1 + C ≠ 0 ∧ (Q * a.1 + C).natDegree ≤ d_max ∧
      hstar < (sqfullPartK (Q * a.1 + C)).natDegree)
  set Degs : Finset (ℕ × ℕ) := (Finset.range (d_max + 1) ×ˢ Finset.range (d_max + 1)).filter
    (fun p => hstar < 2 * p.1 + 3 * p.2 ∧ 2 * p.1 + 3 * p.2 ≤ d_max)
  have hcount_pair : ∀ p : ℕ × ℕ, p ∈ Degs →
      (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
          (fun a => ∃ A : MonicDegK K p.1, ∃ B : MonicDegK K p.2,
            IsCoprime Q (A.1 ^ 2 * B.1 ^ 3) ∧ A.1 ^ 2 * B.1 ^ 3 ∣ Q * a.1 + C)).card : ℝ) /
        (qK K : ℝ) ^ m ≤
        if 2 * p.1 + 3 * p.2 ≤ m then (qK K : ℝ) ^ (-(p.1 : ℝ) - 2 * (p.2 : ℝ))
        else (qK K : ℝ) ^ ((p.1 : ℝ) + (p.2 : ℝ) - (m : ℝ)) := fun p _ => by
    set Ap := (Finset.univ : Finset (Polynomial.degreeLT K m)).filter
      (fun a => ∃ A : MonicDegK K p.1, ∃ B : MonicDegK K p.2,
        IsCoprime Q (A.1 ^ 2 * B.1 ^ 3) ∧ A.1 ^ 2 * B.1 ^ 3 ∣ Q * a.1 + C)
    let _ : Fintype (MonicDegK K p.1) := fintypeMonicDegK K p.1
    let _ : Fintype (MonicDegK K p.2) := fintypeMonicDegK K p.2
    change (Ap.card : ℝ) / (qK K : ℝ) ^ m ≤ _
    set Pairs := (Finset.univ : Finset (MonicDegK K p.1 × MonicDegK K p.2)).filter
      (fun ab => IsCoprime Q (ab.1.1 ^ 2 * ab.2.1 ^ 3))
    have hcovp : Ap ⊆ Pairs.biUnion (fun ab => (Finset.univ : Finset (Polynomial.degreeLT K m)).filter
          (fun a => ab.1.1 ^ 2 * ab.2.1 ^ 3 ∣ Q * a.1 + C)) := by
      intro a ha
      have hha : ∃ A : MonicDegK K p.1, ∃ B : MonicDegK K p.2,
          IsCoprime Q (A.1 ^ 2 * B.1 ^ 3) ∧ A.1 ^ 2 * B.1 ^ 3 ∣ Q * a.1 + C := by
        simp only [Ap, Finset.mem_filter, Finset.mem_univ, true_and] at ha; exact ha
      obtain ⟨A, B, hcopAB, hdvd⟩ := hha
      exact Finset.mem_biUnion.mpr ⟨(A, B), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcopAB⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ a, hdvd⟩⟩
    have hcard_p : (Pairs.card : ℝ) ≤ (qK K : ℝ) ^ (p.1 + p.2) := by
      have h1 : Pairs.card ≤ Fintype.card (MonicDegK K p.1 × MonicDegK K p.2) :=
        Finset.card_le_card (Finset.filter_subset _ _)
      rw [Fintype.card_prod, card_monicDegK, card_monicDegK, ← pow_add] at h1
      exact_mod_cast h1
    have hDdeg : ∀ ab : MonicDegK K p.1 × MonicDegK K p.2,
        (ab.1.1 ^ 2 * ab.2.1 ^ 3).Monic ∧ (ab.1.1 ^ 2 * ab.2.1 ^ 3).natDegree = 2 * p.1 + 3 * p.2 := fun ab =>
      ⟨(ab.1.2.1.pow 2).mul (ab.2.2.1.pow 3), by
        rw [Polynomial.natDegree_mul (ab.1.2.1.pow 2).ne_zero (ab.2.2.1.pow 3).ne_zero,
          ab.1.2.1.natDegree_pow 2, ab.2.2.1.natDegree_pow 3, ab.1.2.2, ab.2.2.2]⟩
    have hR_p : (Ap.card : ℝ) ≤
        ∑ ab ∈ Pairs, (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
          (fun a => ab.1.1 ^ 2 * ab.2.1 ^ 3 ∣ Q * a.1 + C)).card : ℝ) :=
      (Nat.cast_le.mpr ((Finset.card_le_card hcovp).trans Finset.card_biUnion_le)).trans_eq (Nat.cast_sum _ _)
    split_ifs with hle_m
    · calc (Ap.card : ℝ) / (qK K : ℝ) ^ m
          ≤ (∑ ab ∈ Pairs, (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
              (fun a => ab.1.1 ^ 2 * ab.2.1 ^ 3 ∣ Q * a.1 + C)).card : ℝ)) / (qK K : ℝ) ^ m :=
            div_le_div_of_nonneg_right hR_p (by positivity)
        _ = (Pairs.card : ℝ) * (qK K : ℝ) ^ (m - (2 * p.1 + 3 * p.2)) / (qK K : ℝ) ^ m := by
            congr 1
            rw [Finset.sum_congr rfl (fun ab hab => by
              have h1 := hDdeg ab
              rw [card_degreeLTK_ap_dvd h1.1 (Finset.mem_filter.mp hab).2 (h1.2 ▸ hle_m), h1.2, Nat.cast_pow]),
              Finset.sum_const, nsmul_eq_mul]
        _ ≤ (qK K : ℝ) ^ (p.1 + p.2) * (qK K : ℝ) ^ (m - (2 * p.1 + 3 * p.2)) / (qK K : ℝ) ^ m :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcard_p (by positivity)) (by positivity)
        _ = (qK K : ℝ) ^ (-(p.1 : ℝ) - 2 * (p.2 : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add hqpos, ← Real.rpow_sub hqpos]
            congr 1; rw [Nat.cast_sub hle_m]; push_cast; ring
    · push Not at hle_m
      calc (Ap.card : ℝ) / (qK K : ℝ) ^ m
          ≤ (∑ ab ∈ Pairs, (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
              (fun a => ab.1.1 ^ 2 * ab.2.1 ^ 3 ∣ Q * a.1 + C)).card : ℝ)) / (qK K : ℝ) ^ m :=
            div_le_div_of_nonneg_right hR_p (by positivity)
        _ ≤ (Pairs.card : ℝ) / (qK K : ℝ) ^ m := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            calc _ ≤ ∑ _ab ∈ Pairs, (1 : ℝ) := Finset.sum_le_sum (fun ab hab => by
                  have h1 := hDdeg ab
                  exact_mod_cast card_degreeLTK_ap_dvd_le_one (N := m) h1.1 (Finset.mem_filter.mp hab).2 (by omega))
              _ = (Pairs.card : ℝ) := by simp
        _ ≤ (qK K : ℝ) ^ (p.1 + p.2) / (qK K : ℝ) ^ m := div_le_div_of_nonneg_right hcard_p (by positivity)
        _ = (qK K : ℝ) ^ ((p.1 : ℝ) + (p.2 : ℝ) - (m : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_sub hqpos]; congr 1; push_cast; ring
  have hcov_all : BadA ⊆ Degs.biUnion (fun p =>
      (Finset.univ : Finset (Polynomial.degreeLT K m)).filter
        (fun a => ∃ A : MonicDegK K p.1, ∃ B : MonicDegK K p.2,
          IsCoprime Q (A.1 ^ 2 * B.1 ^ 3) ∧ A.1 ^ 2 * B.1 ^ 3 ∣ Q * a.1 + C)) := by
    intro a ha; obtain ⟨hne, hle, hgt⟩ := (Finset.mem_filter.mp ha).2
    obtain ⟨A, B, hAm, hBm, hfac⟩ := sqfullPartK_eq_sq_mul_cube_36b (Q * a.1 + C)
    have hdvd : A ^ 2 * B ^ 3 ∣ Q * a.1 + C := hfac ▸ sqfullPartK_dvd_self_36b hne
    have hdeg_eq : (sqfullPartK (Q * a.1 + C)).natDegree = 2 * A.natDegree + 3 * B.natDegree := by
      rw [hfac, Polynomial.natDegree_mul (hAm.pow 2).ne_zero (hBm.pow 3).ne_zero, hAm.natDegree_pow 2, hBm.natDegree_pow 3]
    have hdeg_le : 2 * A.natDegree + 3 * B.natDegree ≤ d_max :=
      (hdeg_eq ▸ Polynomial.natDegree_le_of_dvd (sqfullPartK_dvd_self_36b hne) hne).trans hle
    have hcopH : IsCoprime Q (A ^ 2 * B ^ 3) := by
      obtain ⟨u0, v0, huv0⟩ := hcop; obtain ⟨t0, ht0⟩ := hdvd
      exact ⟨u0 - v0 * a.1, v0 * t0, by linear_combination huv0 - v0 * ht0⟩
    exact Finset.mem_biUnion.mpr ⟨(A.natDegree, B.natDegree),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩,
        by omega, hdeg_le⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ a, ⟨A, hAm, rfl⟩, ⟨B, hBm, rfl⟩, hcopH, hdvd⟩⟩
  have hsum_le : (BadA.card : ℝ) / (qK K : ℝ) ^ m ≤
      (∑ p ∈ Degs.filter (fun p => 2 * p.1 + 3 * p.2 ≤ m), (qK K : ℝ) ^ (-(p.1 : ℝ) - 2 * (p.2 : ℝ))) +
      (∑ p ∈ Degs.filter (fun p => ¬ (2 * p.1 + 3 * p.2 ≤ m)), (qK K : ℝ) ^ ((p.1 : ℝ) + (p.2 : ℝ) - (m : ℝ))) := by
    have h1 : (BadA.card : ℝ) / (qK K : ℝ) ^ m ≤
        ∑ p ∈ Degs, if 2 * p.1 + 3 * p.2 ≤ m then (qK K : ℝ) ^ (-(p.1 : ℝ) - 2 * (p.2 : ℝ))
          else (qK K : ℝ) ^ ((p.1 : ℝ) + (p.2 : ℝ) - (m : ℝ)) := by
      calc _ ≤ (∑ p ∈ Degs, (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter _).card : ℝ)) / (qK K : ℝ) ^ m :=
            div_le_div_of_nonneg_right (by exact_mod_cast (Finset.card_le_card hcov_all).trans Finset.card_biUnion_le) (by positivity)
        _ = ∑ p ∈ Degs, (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter _).card : ℝ) / (qK K : ℝ) ^ m := Finset.sum_div _ _ _
        _ ≤ _ := Finset.sum_le_sum hcount_pair
    refine h1.trans (le_of_eq ?_)
    rw [← Finset.sum_filter_add_sum_filter_not Degs (fun p => 2 * p.1 + 3 * p.2 ≤ m)]
    congr 1
    · exact Finset.sum_congr rfl (fun p hp => ite_eq_left (Finset.mem_filter.mp hp).2)
    · exact Finset.sum_congr rfl (fun p hp => ite_eq_right (Finset.mem_filter.mp hp).2)
  have hgeom_sum : ∀ N : ℕ, (∑ k ∈ Finset.range N, r ^ k) ≤ Cs := fun N => by
    rw [geom_sum_eq (ne_of_lt hrlt1)]
    have hrew : (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) := by rw [div_eq_div_iff (by linarith) (by linarith)]; ring
    rw [hrew]; dsimp only [Cs]; rw [div_eq_mul_inv]
    have hnn : 0 ≤ r ^ N := pow_nonneg hrpos.le N
    nlinarith
  have hlo : (∑ p ∈ Degs.filter (fun p => 2 * p.1 + 3 * p.2 ≤ m), (qK K : ℝ) ^ (-(p.1 : ℝ) - 2 * (p.2 : ℝ))) ≤
      Cs ^ 2 * (qK K : ℝ) ^ (-(hstar : ℝ) / 2) := by
    let ψ : ℕ × ℕ → ℕ × ℕ := fun p => (2 * p.1 + 3 * p.2 - (hstar + 1), p.2)
    set S_lo := Degs.filter (fun p => 2 * p.1 + 3 * p.2 ≤ m)
    have hterm : ∀ p ∈ S_lo,
        (qK K : ℝ) ^ (-(p.1 : ℝ) - 2 * (p.2 : ℝ)) ≤ (qK K : ℝ) ^ (-(hstar : ℝ) / 2) * (r ^ (ψ p).1 * r ^ (ψ p).2) := fun p hp => by
      have hgt : hstar < 2 * p.1 + 3 * p.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
      have hrp : r ^ (ψ p).1 * r ^ (ψ p).2 =
          (qK K : ℝ) ^ (-((2 * p.1 + 3 * p.2 - (hstar + 1) : ℕ) : ℝ) / 2 - (p.2 : ℝ) / 2) := by
        dsimp only [r, ψ]; rw [← Real.rpow_natCast ((qK K : ℝ) ^ _), ← Real.rpow_natCast ((qK K : ℝ) ^ _),
          ← Real.rpow_mul hqpos.le, ← Real.rpow_mul hqpos.le, ← Real.rpow_add hqpos]; congr 1; ring
      rw [hrp, ← Real.rpow_add hqpos]
      refine Real.rpow_le_rpow_of_exponent_le hqgt1.le ?_
      rw [Nat.cast_sub (by omega : hstar + 1 ≤ 2 * p.1 + 3 * p.2)]; push_cast; linarith
    have hinj : Set.InjOn ψ (S_lo : Set (ℕ × ℕ)) := fun p₁ hp₁ p₂ hp₂ heq => by
      have h1 : hstar < 2 * p₁.1 + 3 * p₁.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2.1
      have h2 : hstar < 2 * p₂.1 + 3 * p₂.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2.1
      have hf1 : (ψ p₁).1 = (ψ p₂).1 := congrArg Prod.fst heq
      have hf2 : (ψ p₁).2 = (ψ p₂).2 := congrArg Prod.snd heq
      dsimp only [ψ] at hf1 hf2
      exact Prod.ext (by omega) hf2
    have hsub_im : S_lo.image ψ ⊆ Finset.range (d_max + 1) ×ˢ Finset.range (d_max + 1) := fun kb hkb => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hkb
      have hle : 2 * p.1 + 3 * p.2 ≤ d_max := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2
      dsimp only [ψ]; exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
    have hsum_im : (∑ p ∈ S_lo, (qK K : ℝ) ^ (-(hstar : ℝ) / 2) * (r ^ (ψ p).1 * r ^ (ψ p).2)) =
        ∑ kb ∈ S_lo.image ψ, (qK K : ℝ) ^ (-(hstar : ℝ) / 2) * (r ^ kb.1 * r ^ kb.2) :=
      (Finset.sum_image (f := fun kb : ℕ × ℕ => (qK K : ℝ) ^ (-(hstar : ℝ) / 2) * (r ^ kb.1 * r ^ kb.2)) hinj).symm
    calc _ ≤ ∑ p ∈ S_lo, (qK K : ℝ) ^ (-(hstar : ℝ) / 2) * (r ^ (ψ p).1 * r ^ (ψ p).2) :=
          Finset.sum_le_sum hterm
      _ = ∑ kb ∈ S_lo.image ψ, (qK K : ℝ) ^ (-(hstar : ℝ) / 2) * (r ^ kb.1 * r ^ kb.2) := hsum_im
      _ ≤ ∑ kb ∈ Finset.range (d_max + 1) ×ˢ Finset.range (d_max + 1),
            (qK K : ℝ) ^ (-(hstar : ℝ) / 2) * (r ^ kb.1 * r ^ kb.2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_im (fun _ _ _ => by positivity)
      _ = (qK K : ℝ) ^ (-(hstar : ℝ) / 2) * ((∑ a ∈ Finset.range (d_max + 1), r ^ a) * (∑ b ∈ Finset.range (d_max + 1), r ^ b)) := by
          rw [← Finset.mul_sum, Finset.sum_product, Finset.sum_mul]
          congr 1; refine Finset.sum_congr rfl (fun a _ => ?_); dsimp only; rw [← Finset.mul_sum]
      _ ≤ (qK K : ℝ) ^ (-(hstar : ℝ) / 2) * (Cs * Cs) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hgeom_sum _) (hgeom_sum _) (Finset.sum_nonneg (fun _ _ => by positivity)) hCs_pos.le) (by positivity)
      _ = Cs ^ 2 * (qK K : ℝ) ^ (-(hstar : ℝ) / 2) := by ring
  have hhi : (∑ p ∈ Degs.filter (fun p => ¬ (2 * p.1 + 3 * p.2 ≤ m)), (qK K : ℝ) ^ ((p.1 : ℝ) + (p.2 : ℝ) - (m : ℝ))) ≤
      Cs ^ 2 * (qK K : ℝ) ^ ((d_max : ℝ) / 2 - (m : ℝ)) := by
    have hterm : ∀ p ∈ Degs.filter (fun p => ¬ (2 * p.1 + 3 * p.2 ≤ m)),
        (qK K : ℝ) ^ ((p.1 : ℝ) + (p.2 : ℝ) - (m : ℝ)) ≤
          (qK K : ℝ) ^ ((d_max : ℝ) / 2 - (m : ℝ)) * (r ^ (d_max - (2 * p.1 + 3 * p.2)) * r ^ p.2) := fun p hp => by
      have hle : 2 * p.1 + 3 * p.2 ≤ d_max := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2
      have hrp : r ^ (d_max - (2 * p.1 + 3 * p.2)) * r ^ p.2 =
          (qK K : ℝ) ^ (-((d_max - (2 * p.1 + 3 * p.2) : ℕ) : ℝ) / 2 - (p.2 : ℝ) / 2) := by
        dsimp only [r]; rw [← Real.rpow_natCast ((qK K : ℝ) ^ _), ← Real.rpow_natCast ((qK K : ℝ) ^ _),
          ← Real.rpow_mul hqpos.le, ← Real.rpow_mul hqpos.le, ← Real.rpow_add hqpos]; congr 1; ring
      rw [hrp, ← Real.rpow_add hqpos]
      refine Real.rpow_le_rpow_of_exponent_le hqgt1.le ?_
      rw [Nat.cast_sub hle]; push_cast; linarith
    let φ : ℕ × ℕ → ℕ × ℕ := fun p => (d_max - (2 * p.1 + 3 * p.2), p.2)
    set S_hi := Degs.filter (fun p => ¬ (2 * p.1 + 3 * p.2 ≤ m))
    have hinj : Set.InjOn φ (S_hi : Set (ℕ × ℕ)) := fun p₁ hp₁ p₂ hp₂ heq => by
      have h1 : 2 * p₁.1 + 3 * p₁.2 ≤ d_max := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2.2
      have h2 : 2 * p₂.1 + 3 * p₂.2 ≤ d_max := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2.2
      have hf1 : (φ p₁).1 = (φ p₂).1 := congrArg Prod.fst heq
      have hf2 : (φ p₁).2 = (φ p₂).2 := congrArg Prod.snd heq
      dsimp only [φ] at hf1 hf2
      exact Prod.ext (by omega) hf2
    have hsub_im : S_hi.image φ ⊆ Finset.range (d_max + 1) ×ˢ Finset.range (d_max + 1) := fun kb hkb => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hkb
      have hle : 2 * p.1 + 3 * p.2 ≤ d_max := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2
      dsimp only [φ]; exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
    have hsum_im : (∑ p ∈ S_hi, (qK K : ℝ) ^ ((d_max : ℝ) / 2 - (m : ℝ)) * (r ^ (φ p).1 * r ^ (φ p).2)) =
        ∑ kb ∈ S_hi.image φ, (qK K : ℝ) ^ ((d_max : ℝ) / 2 - (m : ℝ)) * (r ^ kb.1 * r ^ kb.2) :=
      (Finset.sum_image (f := fun kb : ℕ × ℕ => (qK K : ℝ) ^ ((d_max : ℝ) / 2 - (m : ℝ)) * (r ^ kb.1 * r ^ kb.2)) hinj).symm
    calc _ ≤ ∑ p ∈ S_hi, (qK K : ℝ) ^ ((d_max : ℝ) / 2 - (m : ℝ)) * (r ^ (φ p).1 * r ^ (φ p).2) :=
          Finset.sum_le_sum hterm
      _ = ∑ kb ∈ S_hi.image φ, (qK K : ℝ) ^ ((d_max : ℝ) / 2 - (m : ℝ)) * (r ^ kb.1 * r ^ kb.2) := hsum_im
      _ ≤ ∑ kb ∈ Finset.range (d_max + 1) ×ˢ Finset.range (d_max + 1),
            (qK K : ℝ) ^ ((d_max : ℝ) / 2 - (m : ℝ)) * (r ^ kb.1 * r ^ kb.2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_im (fun _ _ _ => by positivity)
      _ = (qK K : ℝ) ^ ((d_max : ℝ) / 2 - (m : ℝ)) * ((∑ a ∈ Finset.range (d_max + 1), r ^ a) * (∑ b ∈ Finset.range (d_max + 1), r ^ b)) := by
          rw [← Finset.mul_sum, Finset.sum_product, Finset.sum_mul]
          congr 1; refine Finset.sum_congr rfl (fun a _ => ?_); dsimp only; rw [← Finset.mul_sum]
      _ ≤ (qK K : ℝ) ^ ((d_max : ℝ) / 2 - (m : ℝ)) * (Cs * Cs) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hgeom_sum _) (hgeom_sum _) (Finset.sum_nonneg (fun _ _ => by positivity)) hCs_pos.le) (by positivity)
      _ = Cs ^ 2 * (qK K : ℝ) ^ ((d_max : ℝ) / 2 - (m : ℝ)) := by ring
  exact hsum_le.trans ((add_le_add hlo hhi).trans (le_of_eq (by ring)))

omit [Fintype K] [CharP K 2] in
private theorem exists_mid_subset_weighted_36b {S : Finset K[X]} {D₀ j₁ : ℕ} (w : K[X] → ℕ)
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
      rw [Finset.sum_insert ha]; have := hle a (Finset.mem_insert_self a s); omega

omit [Fintype K] [CharP K 2] in
private theorem card_irredSuppK_le_natDegree_36b {G : K[X]} (hG : G ≠ 0) :
    (irredSuppK G).card ≤ G.natDegree := by
  set c := G.leadingCoeff; have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hG
  set Gm := Polynomial.C c⁻¹ * G
  have hGm : Gm.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀ hc]
  have hsupp : irredSuppK Gm = irredSuppK G := irredSuppK_C_mul (inv_ne_zero hc) G
  have hdeg : Gm.natDegree = G.natDegree := Polynomial.natDegree_C_mul (inv_ne_zero hc)
  rw [← hsupp, ← hdeg]
  have hfac : Gm = ∏ P ∈ irredSuppK Gm, P ^ multK Gm P := monic_eq_prod_irredSuppK hGm
  have hd_eq : Gm.natDegree = ∑ P ∈ irredSuppK Gm, multK Gm P * P.natDegree := by
    conv_lhs => rw [hfac]
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun P hP => (monic_of_mem_irredSuppK hP).pow _)]
    exact Finset.sum_congr rfl (fun P hP => (monic_of_mem_irredSuppK hP).natDegree_pow _)
  rw [hd_eq]
  calc (irredSuppK Gm).card = ∑ _P ∈ irredSuppK Gm, 1 := by simp
    _ ≤ ∑ P ∈ irredSuppK Gm, multK Gm P * P.natDegree := Finset.sum_le_sum (fun P hP => by
        have h1 := multK_pos_of_mem_irredSuppK hP
        have h2 := Irreducible.natDegree_pos (irreducible_of_mem_irredSuppK hP)
        exact Nat.mul_pos h1 h2)

set_option maxHeartbeats 1600000 in
/-- Composite-modulus probabilistic `E_gcd` Rankin bound (`IsCoprime Q C`, arbitrary monic `Q`). -/
theorem density_apModQ_gcd_with_fixed_G_le_coprime {m j₁ D_gcd : ℕ} (_hj1 : 1 ≤ j₁) (hDm : D_gcd + j₁ ≤ m)
    {α : ℝ} (hα0 : 0 < α) (hαhalf : α ≤ 1 / 2)
    {Q C G : K[X]} (hcop : IsCoprime Q C) (hG0 : G ≠ 0) :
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
  have hCase1 : (Bad1.card : ℝ) / (qK K : ℝ) ^ m ≤ (G.natDegree : ℝ) * (qK K : ℝ) ^ (-(j₁ : ℤ)) := by
    set PG := (irredSuppK G).filter (fun P => ¬ (P ∣ Q))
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
      have hPndQ : ¬ (P ∣ Q) := fun hPQ =>
        hPpr.irreducible.not_isUnit (hcop.isUnit_of_dvd' hPQ ((dvd_add_right (dvd_mul_of_dvd_left hPQ a.1)).mp (dvd_trans hPdvd_g hg_L)))
      have hPG : P ∈ PG := Finset.mem_filter.mpr
        ⟨(mem_irredSuppK_iff hG0).mpr ⟨hPm, hPpr.irreducible, dvd_trans hPdvd_g hg_R⟩, hPndQ⟩
      have hPdeg_pos : 0 < P.natDegree := Irreducible.natDegree_pos hPpr.irreducible
      have he_le : j₁ / P.natDegree + 1 ≤ multK g P := by
        have hlt := (Nat.div_lt_iff_lt_mul hPdeg_pos).mpr hgt; omega
      exact Finset.mem_biUnion.mpr ⟨P, hPG, Finset.mem_filter.mpr ⟨Finset.mem_univ a,
        dvd_trans ((pow_dvd_iff_multK_le hPm hPpr hgm.ne_zero _).mpr he_le) hg_L⟩⟩
    have hperP : ∀ P ∈ PG,
        (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter (fun a => P ^ (j₁ / P.natDegree + 1) ∣ Q * a.1 + C)).card : ℝ) /
          (qK K : ℝ) ^ m ≤ (qK K : ℝ) ^ (-(j₁ : ℤ)) := fun P hP => by
      obtain ⟨hPG, hPndQ⟩ := Finset.mem_filter.mp hP
      have hPm := monic_of_mem_irredSuppK hPG; have hPpr := prime_of_mem_irredSuppK hPG
      set e₀ := j₁ / P.natDegree + 1
      have hDmon : (P ^ e₀).Monic := hPm.pow e₀
      have hj1_lt_D : j₁ < (P ^ e₀).natDegree := by
        rw [hPm.natDegree_pow e₀]; dsimp only [e₀]
        have := Nat.div_add_mod j₁ P.natDegree; have := Nat.mod_lt j₁ (Irreducible.natDegree_pos hPpr.irreducible); nlinarith
      have hcopP : IsCoprime Q (P ^ e₀) := (hPpr.irreducible.coprime_iff_not_dvd.mpr hPndQ).symm.pow_right
      by_cases hDm_le : (P ^ e₀).natDegree ≤ m
      · rw [card_degreeLTK_ap_dvd hDmon hcopP hDm_le]; push_cast
        rw [show (qK K : ℝ) ^ (m - (P ^ e₀).natDegree) / (qK K : ℝ) ^ m = ((qK K : ℝ) ^ (P ^ e₀).natDegree)⁻¹ by
            rw [show (qK K : ℝ) ^ m = (qK K : ℝ) ^ (m - (P ^ e₀).natDegree) * (qK K : ℝ) ^ (P ^ e₀).natDegree by rw [← pow_add, Nat.sub_add_cancel hDm_le]]; field_simp [hqpos.ne'],
          zpow_neg, zpow_natCast]
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (le_of_lt hj1_lt_D))
      · calc _ ≤ 1 / (qK K : ℝ) ^ m := div_le_div_of_nonneg_right (by exact_mod_cast card_degreeLTK_ap_dvd_le_one (N := m) hDmon hcopP (by omega)) (by positivity)
          _ ≤ (qK K : ℝ) ^ (-(j₁ : ℤ)) := by rw [one_div, zpow_neg, zpow_natCast]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (by omega))
    calc (Bad1.card : ℝ) / (qK K : ℝ) ^ m
        ≤ (∑ P ∈ PG, (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter _).card : ℝ)) / (qK K : ℝ) ^ m :=
          div_le_div_of_nonneg_right (by exact_mod_cast (Finset.card_le_card hcov1).trans Finset.card_biUnion_le) (by positivity)
      _ ≤ (PG.card : ℝ) * (qK K : ℝ) ^ (-(j₁ : ℤ)) := by
          rw [Finset.sum_div]; exact (Finset.sum_le_sum hperP).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      _ ≤ (G.natDegree : ℝ) * (qK K : ℝ) ^ (-(j₁ : ℤ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans (card_irredSuppK_le_natDegree_36b hG0)) (by positivity)
  have hCase2 : (Bad2.card : ℝ) / (qK K : ℝ) ^ m ≤
      (qK K : ℝ) ^ (-α * (D_gcd : ℝ)) * Real.exp (4 * (j₁ : ℝ) * (qK K : ℝ) ^ (α * (j₁ : ℝ))) := by
    set U := (smoothPrimesK K j₁).filter (fun P => ¬ (P ∣ Q))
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
        ((hUpr P.1 P.2).irreducible.coprime_iff_not_dvd.mpr (Finset.mem_filter.mp P.2).2).symm.pow_right)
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
      obtain ⟨T, hTg, hTgt, hTle⟩ := exists_mid_subset_weighted_36b (fun P => multK g P * P.natDegree) hgt hall_le
      have hTU : T ⊆ U := fun P hP => by
        have hPg := hTg hP
        have hPm := monic_of_mem_irredSuppK hPg
        have hPirr := irreducible_of_mem_irredSuppK hPg
        have hpos := multK_pos_of_mem_irredSuppK hPg
        have hleP := hall_le P hPg
        have hPdeg_le : P.natDegree ≤ j₁ := le_trans (Nat.le_mul_of_pos_left _ hpos) hleP
        have hPndQ : ¬ (P ∣ Q) := fun hPQ =>
          hPirr.not_isUnit (hcop.isUnit_of_dvd' hPQ ((dvd_add_right (dvd_mul_of_dvd_left hPQ a.1)).mp
            (dvd_trans ((mem_irredSuppK_iff hgm.ne_zero).mp hPg).2.2 hg_L)))
        exact Finset.mem_filter.mpr ⟨mem_smoothPrimesK_iff.mpr ⟨hPm, hPirr, hPdeg_le⟩, hPndQ⟩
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

/-- Composite-modulus cross-gcd bound on `degreeLT K m` (`IsCoprime Q₁ D₁`). -/
theorem density_apModQ_cross_gcd_le_coprime {m j₁ D_gcd : ℕ} (hj1 : 1 ≤ j₁) (hDm : D_gcd + j₁ ≤ m)
    {α : ℝ} (hα0 : 0 < α) (hαhalf : α ≤ 1 / 2)
    {Q₁ Q₂ D₁ D₂ : K[X]} (hcop1 : IsCoprime Q₁ D₁) (hGD0 : Q₂ * D₁ + Q₁ * D₂ ≠ 0) :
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
    by_cases h1ne : Q₁ * a.1 + D₁ = 0
    · have hQ2_eq : Q₁ * (Q₂ * a.1 + D₂) = Q₂ * D₁ + Q₁ * D₂ := by
        have h1 : Q₁ * a.1 = D₁ := CharTwo.add_eq_zero.mp h1ne
        calc Q₁ * (Q₂ * a.1 + D₂) = Q₂ * (Q₁ * a.1) + Q₁ * D₂ := by ring
          _ = Q₂ * D₁ + Q₁ * D₂ := by rw [h1]
      have hd1 : monicGcdK (Q₁ * a.1 + D₁) (Q₂ * a.1 + D₂) ∣ Q₂ * a.1 + D₂ :=
        monicGcdK_dvd_right (Or.inr (fun h2 => hGD0 (by rw [← hQ2_eq, h2, mul_zero])))
      have hdg := dvd_monicGcdK (Or.inr hGD0) (h1ne ▸ dvd_zero _)
        (dvd_trans hd1 ⟨Q₁, by rw [← hQ2_eq]; ring⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, lt_of_lt_of_le (Finset.mem_filter.mp ha).2
        (Polynomial.natDegree_le_of_dvd hdg (monicGcdK_monic _ _).ne_zero)⟩
    · have hdg := dvd_monicGcdK (Or.inr hGD0) (monicGcdK_dvd_left (Or.inl h1ne))
        (dvd_crossDet_of_dvd_both (monicGcdK_dvd_left (Or.inl h1ne)) (monicGcdK_dvd_right (Or.inl h1ne)))
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, lt_of_lt_of_le (Finset.mem_filter.mp ha).2
        (Polynomial.natDegree_le_of_dvd hdg (monicGcdK_monic _ _).ne_zero)⟩
  exact (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)).trans
    (density_apModQ_gcd_with_fixed_G_le_coprime hj1 hDm hα0 hαhalf hcop1 hGD0)

end GeneralChar2Field

end SuperPolyChar2.Part36b1a
