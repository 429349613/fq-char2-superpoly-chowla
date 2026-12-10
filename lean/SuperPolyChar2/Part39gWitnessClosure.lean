import SuperPolyChar2.Part39aWitnessVariance
import SuperPolyChar2.Part39bWitnessCRT
import SuperPolyChar2.Part39cWitnessFibre
import SuperPolyChar2.Part39fWitnessTuples

/-! # The finite witness estimate for the full-space Möbius correlation -/

namespace SuperPolyChar2.Part39g

open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A Char2Chowla.Part27b2D Char2Chowla.Part29c1
open SuperPolyChar2.Part32a SuperPolyChar2.Part32d
open SuperPolyChar2.Part39a SuperPolyChar2.Part39b SuperPolyChar2.Part39c
open SuperPolyChar2.Part39f
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable local instance (L : Type*) [Field L] [Fintype L] (n : ℕ) :
    Fintype (degreeLT L n) := fintypeDegreeLTK L n

/-- The three errors in the single-axis estimate, before multiplying by the witness bound. -/
noncomputable def axisError (K : Type*) [Fintype K] (k m H J D a : ℕ) : ℝ :=
  vdcPowConst (4*k) 1 (2*k) / (m : ℝ)^a +
    k * (12*(qK K : ℝ)^(-(H : ℝ)/2) +
      (qK K : ℝ)^(-(D : ℝ)/(J : ℝ))*Real.exp ((J : ℝ)*(qK K : ℝ)))

/-- Pairwise transversality of the axes at the markers suffices to pass from
the local good-fibre estimate to a full-space correlation bound. -/
theorem fullSpaceCorrK_witness_bound {ι : Type*} [Fintype ι] [Nontrivial ι]
    {k n r d m H J D W y a e Hmax T : ℕ} (b : FibreBudget K k n r d m H J D W y a e)
    (π : ι → K[X]) (hπm : ∀ j, (π j).Monic) (hπi : ∀ j, Irreducible (π j))
    (hπd : ∀ j, (π j).natDegree = r)
    (h : Fin k → K[X]) (hinj : Function.Injective h) (hh : ∀ i, (h i).natDegree ≤ Hmax)
    (hhlt : ∀ i, (h i).natDegree < n) (hH : Hmax < r) (hJ : r + Hmax ≤ J)
    (tuples : Finset (Fin k → K[X])) (htup : tuples.Nonempty)
    (hmon : ∀ P ∈ tuples, ∀ i, (P i).Monic)
    (hirr : ∀ P ∈ tuples, ∀ i, Irreducible (P i))
    (hrange : ∀ P ∈ tuples, ∀ i, W < (P i).natDegree ∧ (P i).natDegree < y)
    (hcop : ∀ P ∈ tuples, Pairwise fun i j => IsCoprime (P i) (P j))
    (hunit : ∀ j l, j ≠ l → ∀ P ∈ tuples, ∀ i, IsCoprime (P i) (axisDet (π j) (π l)))
    (hT : ∀ P ∈ tuples, (∏ i, P i).natDegree = T) (hm : T ≤ m)
    (M : ℝ) (hM : 0 ≤ M)
    (hw : ∀ j (F : MonicDegK K n), |witnessCount tuples (π j) h F.1| ≤ M) :
    |fullSpaceCorrK K h n| ≤
      M / ((tuples.card : ℝ) / (qK K : ℝ)^T) *
        (axisError K k m H J D a + 1 / Real.sqrt (Fintype.card ι : ℝ)) := by
  classical
  let u : ℝ := (tuples.card : ℝ) / (qK K : ℝ)^T
  have hu : 0 < u := div_pos (by exact_mod_cast Finset.card_pos.mpr htup)
    (pow_pos (qK_cast_pos (K := K)) _)
  let f := corrIntegrandK h n
  let Y := fun j (x : degreeLT K n) => witnessCount tuples (π j) h (monicOfDegLT n x).1
  have hdeg (j : ι) : (π j).natDegree + 2*m ≤ n+1 := by
    rw [hπd]; have := b.odd; have := b.split; omega
  have hmean (j : ι) : wAvg (Y j) = u := by
    obtain ⟨l, hlj⟩ := exists_ne j
    exact witnessCount_mean tuples (π j) (π l) h hmon hcop (hunit j l (Ne.symm hlj))
      hT hm (hdeg l)
  have hmix (j l : ι) (hjl : j ≠ l) : wAvg (fun x => Y j x * Y l x) = u^2 :=
    witnessCount_mixed_mean tuples (π j) (π l) h hmon hcop (hunit l j (Ne.symm hjl))
      hT hm (hdeg j) (hdeg l)
  have hN : (0 : ℝ) < Fintype.card (degreeLT K n) := by exact_mod_cast Fintype.card_pos
  have hdiag (j : ι) : wAvg (fun x => Y j x ^ 2) ≤ M^2 := by
    rw [wAvg, div_le_iff₀ hN]
    calc
      _ ≤ ∑ _x : degreeLT K n, M^2 := Finset.sum_le_sum fun x _ => by
        have hz : |Y j x| ≤ M := hw j (monicOfDegLT n x)
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (Y j x)) hz 2
      _ = _ := by simp [nsmul_eq_mul, mul_comm]
  have hweighted (j : ι) : |wAvg (fun x => Y j x * f x)| ≤ M * axisError K k m H J D a := by
    exact weighted_corr_witnessCount_le b (π j) (hπm j) (hπi j) (hπd j) h hinj hh hhlt hH hJ
      tuples M hM (fun P hP i => ⟨hmon P hP i, hirr P hP i, hrange P hP i⟩) (hw j)
  have hbound := abs_mean_le_of_witness_moments Y f hu hmean hmix hdiag
    (abs_corrIntegrandK_le_one h n) hweighted
  rw [fullSpaceCorrK_eq_avg_degLT]
  change |wAvg f| ≤ M/u * _
  refine hbound.trans_eq ?_
  rw [Real.sqrt_div (sq_nonneg M), Real.sqrt_sq hM,
    Real.sqrt_mul (by exact_mod_cast (Nat.zero_le (Fintype.card ι))), Real.sqrt_sq hu.le]
  ring

/-- Use every prime of degree `r` as an axis and one distinct marker degree for
each shift. All remaining hypotheses concern the integer budgets and the shifts. -/
theorem fullSpaceCorrK_prime_witness_bound
    {k n r d m H J D W y a e Hmax : ℕ} (b : FibreBudget K k n r d m H J D W y a e)
    (h : Fin k → K[X]) (hinj : Function.Injective h) (hh : ∀ i, (h i).natDegree ≤ Hmax)
    (hhlt : ∀ i, (h i).natDegree < n) (hH : Hmax < r) (hJ : r + Hmax ≤ J)
    (t : Fin k → ℕ) (ht : Function.Injective t) (hsep : ∀ i, 2*r < t i)
    (hrange : ∀ i, W < t i ∧ t i < y) (hsize : ∑ i, t i ≤ m)
    (haxes : 1 < Iq K r) :
    |fullSpaceCorrK K h n| ≤ (n : ℝ)^k * (2*n : ℝ)^k *
      (axisError K k m H J D a + 1 / Real.sqrt (Iq K r : ℝ)) := by
  classical
  let Ax := ↥(monicIrredFinsetK K r)
  have hcard : Fintype.card Ax = Iq K r := Fintype.card_coe _
  let _ : Nontrivial Ax := Fintype.one_lt_card_iff_nontrivial.mp (hcard ▸ haxes)
  have hp (j : Ax) := mem_monicIrredFinsetK_iff.mp j.2
  have htup := primeTuple_density_lb (K := K) (t := t) (n := n)
    (fun i => by have := hsep i; omega)
    (fun i => by have := (hrange i).2; have := b.y_hi; have := b.split; omega)
  have hpositive : 0 < (primeTuples K t).card := by
    by_contra! hz
    rw [Nat.le_zero.mp hz, Nat.mul_zero] at htup
    exact (not_le_of_gt (Nat.pow_pos qK_pos)) htup
  have hw (j : Ax) (F : MonicDegK K n) :
      |witnessCount (primeTuples K t) j.1 h F.1| ≤ (n : ℝ)^k := by
    have hD (i : Fin k) : (axisD j.1 (F.1 + h i)).Monic ∧
        (axisD j.1 (F.1 + h i)).natDegree = d := by
      obtain ⟨hm, hd⟩ := monic_add_shift_of_lt F.2.1 F.2.2 (hhlt i)
      have hprod : (j.1 * (F.1 + h i)).natDegree = 2*d + 1 := by
        rw [Polynomial.natDegree_mul (hp j).1.ne_zero hm.ne_zero, hd, (hp j).2.2]
        have := b.odd
        omega
      have dz := axisD_monic_and_deg_of_odd_prod (hp j).1 hm hprod
      exact ⟨dz.1, dz.2.1⟩
    exact abs_conductorWeight_le (d := n) (fun i => (hD i).1)
      (fun i => by rw [(hD i).2]; have := b.split; omega)
  have he := fullSpaceCorrK_witness_bound b (fun j : Ax => j.1) (fun j => (hp j).1)
    (fun j => (hp j).2.1) (fun j => (hp j).2.2) h hinj hh hhlt hH hJ (primeTuples K t)
    (Finset.card_pos.mp hpositive) (fun p hP i => (primeTuple_spec hP i).1)
    (fun p hP i => (primeTuple_spec hP i).2.1)
    (fun p hP i => (primeTuple_spec hP i).2.2.symm ▸ hrange i)
    (fun _ hP => primeTuple_coprime ht hP)
    (fun j l hne _ hP i => primeTuple_axis_unit hsep hP j.2 l.2 (fun eq => hne (Subtype.ext eq)) i)
    (fun _ hP => primeTuple_degree hP) hsize _ (by positivity) hw
  rw [hcard] at he
  have hcR : 0 < ((primeTuples K t).card : ℝ) := by exact_mod_cast hpositive
  have htR : (qK K : ℝ)^(∑ i, t i) ≤ (2*n : ℝ)^k * ((primeTuples K t).card : ℝ) := by
    exact_mod_cast htup
  refine he.trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · rw [div_div_eq_mul_div, div_le_iff₀ hcR, mul_assoc]
    exact mul_le_mul_of_nonneg_left htR (by positivity)
  · dsimp [axisError, vdcPowConst, vdcTailConst, vdcWalshConst]
    positivity

private theorem four_mul_add_two_le_pow {s : ℕ} (hs : 5 ≤ s) : 4*s+2 ≤ 2^s := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ s _ ih => rw [pow_succ]; omega

/-- The diagonal contribution of the axis count decays exponentially in the axis degree. -/
theorem iq_sqrt_error {r : ℕ} (hr : 10 ≤ r) (hq : 2 ≤ qK K) :
    1 < Iq K r ∧ 1 / Real.sqrt (Iq K r : ℝ) ≤
      Real.exp (-(Real.log 2 / 8) * r) := by
  have hl : 2*r ≤ 2^(r/2) := by
    have hh := four_mul_add_two_le_pow (s := r/2) (by omega)
    omega
  have hpow : (2*r) * 2^(r/2) ≤ 2^r := by
    calc _ ≤ 2^(r/2) * 2^(r/2) := Nat.mul_le_mul_right _ hl
         _ = 2^(r/2+r/2) := (pow_add ..).symm
         _ ≤ 2^r := Nat.pow_le_pow_right (by decide) (by omega)
  have hI : 2^(r/2) ≤ Iq K r := by
    have h := hpow.trans ((Nat.pow_le_pow_left hq r).trans (Iq_lower_bound (K := K) (by omega)))
    rw [← Nat.mul_assoc] at h
    exact Nat.le_of_mul_le_mul_left h (by omega)
  have htwo : 2^1 ≤ 2^(r/2) := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨by omega, ?_⟩
  have hs : (2 : ℝ)^(r/4) ≤ Real.sqrt (Iq K r : ℝ) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    have hn : (2^(r/4) : ℕ)^2 ≤ Iq K r := by
      rw [← pow_mul]
      exact (Nat.pow_le_pow_right (by decide) (by omega)).trans hI
    exact_mod_cast hn
  have hr' : (r : ℝ) ≤ 8 * ((r/4 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : r ≤ 8*(r/4))
  have he : Real.exp ((Real.log 2 / 8) * r) ≤ Real.sqrt (Iq K r : ℝ) := by
    refine le_trans ?_ hs
    rw [← Real.exp_log (by norm_num : (0:ℝ) < 2), ← Real.exp_nat_mul]
    simp only [Real.log_exp]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left hr' (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))]
  rw [neg_mul, Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (Real.exp_pos _) he

end SuperPolyChar2.Part39g
