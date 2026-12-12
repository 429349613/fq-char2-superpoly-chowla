import SuperPolyChar2.Part62Base
import SuperPolyChar2.Part59Exceptions
import SuperPolyChar2.Part54CStripDivisorOverhead
import SuperPolyChar2.Part54CBinaryFourier
import SuperPolyChar2.Part54CStripHasseCRT
import SuperPolyChar2.Part54CStripRectangleSupport

/-! # Complete inverse sums over binary polynomial residue rings

The squarefree part is treated by the binary Hasse bound. The remaining
factor is bounded by its cardinality, before the two estimates are
combined in the original degree normalization.
-/

namespace SuperPolyChar2.Part62

open Polynomial Finset Filter UniqueFactorizationMonoid
open Part53GaussShell Part56KloostermanCRT Part54CBinaryFourier
open Part53FiniteGaussBinary (phase)
open Char2Chowla.Part27a1 Char2Chowla.Part27a3A Char2Chowla.Part27b1A
open Char2Chowla.Part27b2A
open scoped Classical Topology
noncomputable section

private theorem inv_parts_coprime (M : Pol) :
    IsCoprime (sqfreePartK M) (sqfullPartK M) := by
  unfold sqfreePartK sqfullPartK
  refine IsCoprime.prod_left (fun P hP => IsCoprime.prod_right (fun R hR => ?_))
  obtain ⟨hp, ep⟩ := mem_filter.mp hP
  obtain ⟨hr, er⟩ := mem_filter.mp hR
  apply IsCoprime.pow_right
  apply (irreducible_of_mem_irredSuppK hp).coprime_iff_not_dvd.mpr
  intro hd
  have e := monic_prime_dvd_prime_eq (monic_of_mem_irredSuppK hp)
    (monic_of_mem_irredSuppK hr) (prime_of_mem_irredSuppK hp) (prime_of_mem_irredSuppK hr) hd
  rw [e] at ep
  omega

private theorem inv_trivial {M : Pol} (hm : M.Monic)
    [Fintype (AdjoinRoot M)] [Fintype (AdjoinRoot M)ˣ] (a b : AdjoinRoot M) :
    |complete phase a b| ≤ (2:ℝ)^M.natDegree := by
  have sign (x : AdjoinRoot M) : |phase x| = 1 := by
    obtain ⟨w,rfl⟩ := AdjoinRoot.mk_surjective x
    rw [Part53FiniteGaussBinary.phase_mk hm]
    unfold Part42c.primeSign Char2Chowla.Part25d1.walshSign
    split <;> norm_num
  have card : Fintype.card (AdjoinRoot M)ˣ ≤ 2^M.natDegree :=
    (Fintype.card_le_of_injective _ Units.val_injective).trans
      (Part54CStripRectangleSupport.card_residue hm).le
  unfold complete
  refine (abs_sum_le_sum_abs ..).trans ?_
  simp only [sign, sum_const, card_univ, nsmul_eq_mul, mul_one]
  exact_mod_cast card

private theorem inv_scaled_gcd {A B s t : Pol} (ha : A.Monic) (hb : B.Monic)
    (bez : s*A+t*B=1) (a b : Pol) :
    (gcd A (gcd (t*a) (t*b))).natDegree ≤ (gcd b (A*B)).natDegree := by
  apply natDegree_le_of_dvd _ (gcd_ne_zero_of_right (ha.mul hb).ne_zero)
  have hcop : IsCoprime A t := ⟨s,B,by rw [mul_comm B]; exact bez⟩
  have hd := gcd_dvd_left A (gcd (t*a) (t*b))
  exact dvd_gcd ((hcop.of_isCoprime_of_dvd_left hd).dvd_of_dvd_mul_left
    ((gcd_dvd_right _ _).trans (gcd_dvd_right _ _))) (hd.trans (dvd_mul_right _ _))

private theorem inv_product_numeric (w a b d e : ℕ) (h : d ≤ e) :
    w * 2 + a + d + b * 2 ≤ 2*w + (a+b) + b + e := by omega

private theorem inv_product_sq {A B : Pol} (ha : A.Monic) (hb : B.Monic)
    (hs : Squarefree A) (hc : IsCoprime A B) [Fintype (AdjoinRoot (A*B))ˣ] (a b : Pol) :
    |complete phase (AdjoinRoot.mk (A*B) a) (AdjoinRoot.mk (A*B) b)| ^ 2 ≤
      (2:ℝ)^(2*(normalizedFactors A).card + (A*B).natDegree + B.natDegree +
        (gcd b (A*B)).natDegree) := by
  let _ : Fintype (AdjoinRoot A) := Part46l4.residueFintype ha
  let _ : Fintype (AdjoinRoot B) := Part46l4.residueFintype hb
  let _ : Fintype (AdjoinRoot A)ˣ := Fintype.ofFinite _
  let _ : Fintype (AdjoinRoot B)ˣ := Fintype.ofFinite _
  obtain ⟨s,t,bez⟩ := hc
  let cop : IsCoprime A B := ⟨s,t,bez⟩
  have hA := Part54CStripHasseCRT.squarefree_bound_gcd ha hs (t*a) (t*b)
  have nd := (squarefree_iff_nodup_normalizedFactors ha.ne_zero).mp hs
  rw [Multiset.toFinset_card_of_nodup nd] at hA
  have hB := inv_trivial hb (AdjoinRoot.mk B (s*a)) (AdjoinRoot.mk B (s*b))
  rw [binary_complete_crt ha hb cop bez, crt_mk, crt_mk, abs_mul]
  simp only [← map_mul]
  apply (pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (mul_le_mul hA hB (abs_nonneg _) (by positivity)) 2).trans
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add, ha.natDegree_mul hb]
  apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
  exact inv_product_numeric _ _ _ _ _ (inv_scaled_gcd ha hb bez a b)

/-- Squared complete bound. Repeated prime powers cost their full degrees
in the exponent in addition to the square-root contribution. -/
theorem inverse_complete_sq {M : Pol} (hm : M.Monic)
    [Fintype (AdjoinRoot M)ˣ] (a C : Pol) :
    |complete phaseR (AdjoinRoot.mk M a) (AdjoinRoot.mk M C)| ^ 2 ≤
      (2:ℝ)^(2*(normalizedFactors (sqfreePartK M)).card + M.natDegree +
        Part59.rho M + (gcd C M).natDegree) := by
  have H (L : Pol) (e : L = sqfreePartK M * sqfullPartK M)
      [Fintype (AdjoinRoot L)ˣ] :
      |complete phaseR (AdjoinRoot.mk L a) (AdjoinRoot.mk L C)| ^ 2 ≤
        (2:ℝ)^(2*(normalizedFactors (sqfreePartK M)).card + L.natDegree +
          Part59.rho M + (gcd C L).natDegree) := by
    subst L
    exact inv_product_sq (sqfreePartK_monic M) (sqfullPartK_monic M)
      (sqfreePartK_squarefree M) (inv_parts_coprime M) a C
  exact H M (monic_eq_sqfreePartK_mul_sqfullPartK hm)

private theorem inv_prime_count {E : Type*} [Field E] [Fintype E] (M : E[X]) :
    100*(normalizedFactors (sqfreePartK M)).card ≤
      (sqfreePartK M).natDegree + 100*(Part36b1b.monicDegLeFinsetK E 100).card := by
  have hω := Part54CStripDivisorOverhead.omega_shifted_bound (sqfreePartK_monic M)
    (sqfreePartK_squarefree M) 100
  have nd := (squarefree_iff_nodup_normalizedFactors (sqfreePartK_monic M).ne_zero).mp
    (sqfreePartK_squarefree M)
  rwa [Multiset.toFinset_card_of_nodup nd] at hω

private theorem inv_budget_numeric {c d r e w z n u : ℕ} (hn : 1000*(c+1) ≤ n)
    (hlo : 48*n ≤ 100*d) (hhi : 100*d ≤ 52*n) (hr : 20*r ≤ n)
    (he : 100*e ≤ n) (hu : u ≤ 52*n/100) (hw : 100*w ≤ z+100*c) (hz : z ≤ d) :
    (u-d)*2 + (2*w+d+r+e) ≤ (n/3)*2 := by omega

/-- The product of the complete bound and the possible long-box
multiplicity still fits in the prescribed degree budget. -/
theorem inverse_complete_budget :
    ∀ᶠ n : ℕ in atTop, ∀ (M C : Pol) (u : ℕ), M.Monic →
      48*n ≤ 100*M.natDegree → 100*M.natDegree ≤ 52*n →
      20*Part59.rho M ≤ n → 100*(gcd C M).natDegree ≤ n → u ≤ 52*n/100 →
      ∀ [Fintype (AdjoinRoot M)ˣ] (k : AdjoinRoot M),
        (2:ℝ)^(u-M.natDegree) *
          |complete phaseR k (AdjoinRoot.mk M C)| ≤ (2:ℝ)^(n/3) := by
  filter_upwards [eventually_ge_atTop
    (1000*((Part36b1b.monicDegLeFinsetK K 100).card+1))] with n hn
  intro M C u hm hlo hhi hr hg hu ft k
  obtain ⟨a,rfl⟩ := AdjoinRoot.mk_surjective k
  have hω := inv_prime_count M
  have hdec : (fun a b : K => Classical.propDecidable (a = b)) = ZMod.decidableEq 2 :=
    Subsingleton.elim _ _
  rw [hdec] at hω
  have hdeg : (sqfreePartK M).natDegree ≤ M.natDegree :=
    natDegree_le_of_dvd ⟨_,monic_eq_sqfreePartK_mul_sqfullPartK hm⟩ hm.ne_zero
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
  rw [mul_pow, ← pow_mul, ← pow_mul]
  refine (mul_le_mul_of_nonneg_left (inverse_complete_sq hm a C) (by positivity)).trans ?_
  rw [← pow_add]
  apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
  exact inv_budget_numeric hn hlo hhi hr hg hu hω hdeg

end
end SuperPolyChar2.Part62
