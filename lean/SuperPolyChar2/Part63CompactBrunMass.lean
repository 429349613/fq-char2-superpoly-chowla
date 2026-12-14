import SuperPolyChar2.Part63CompactCRTBrun
import Mathlib.Data.Nat.Choose.Sum

/-! The nonnegative fifth branch of the moving thin seam. Both outer
polynomials are averaged on actual monic layers; the local model is
invoked only after truncation to the CRT budget. -/
namespace SuperPolyChar2.Part63
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical
attribute [local instance] fintypeMonicDegK
noncomputable section
variable {K : Type*} [Field K] [Fintype K]

omit [Fintype K] in
/-- The tag test really is a test on the cofactor, including repeated
occurrences of a tagged prime in D. -/
theorem compactBrunWeight_cofactor (I : Finset K[X]) (R : ℕ) {D A : K[X]} (hD : D ≠ 0) :
    compactBrunWeight I R D (D*A) = compactBrunWeight I R 1 A := by
  simp only [compactBrunWeight, mul_dvd_mul_iff_left hD, one_mul]

private theorem compactBrunWeight_choose {I : Finset K[X]} {z : ℕ}
    (hI : I ⊆ smoothPrimesK K z) (A : K[X]) (R : ℕ) :
    compactBrunWeight I R 1 A =
      ∑ j ∈ range (R+1), (-1:ℝ)^j * ((I.filter (· ∣ A)).card.choose j : ℝ) := by
  let s := I.filter (· ∣ A)
  let W := I.powerset.filter (fun S => S.card ≤ R ∧ 1 * (∏ p ∈ S, p) ∣ A)
  have hmap (S : Finset K[X]) (hS : S ∈ W) : S.card ∈ range (R+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hS).2.1)
  unfold compactBrunWeight
  rw [← sum_filter]
  change (∑ S ∈ W, (-1:ℝ)^S.card) = _
  rw [← sum_fiberwise_of_maps_to hmap]
  apply sum_congr rfl
  intro j hj
  have he : W.filter (fun S => S.card = j) = s.powersetCard j := by
    ext S
    simp only [W, mem_filter, mem_powerset, mem_powersetCard, one_mul]
    constructor
    · rintro ⟨⟨hi,_,hd⟩,hc⟩
      exact ⟨fun p hp => mem_filter.mpr ⟨hi hp, (dvd_prod_of_mem (fun p => p) hp).trans hd⟩,hc⟩
    · rintro ⟨hs,hc⟩
      have hit (p) (hp : p ∈ S) := mem_smoothPrimesK_iff.mp (hI (mem_filter.mp (hs hp)).1)
      have hd := (prod_monic_primes_dvd_iff_K (fun p hp => (hit p hp).1)
        (fun p hp => (hit p hp).2.1.prime) A).mpr (fun _ hp => (mem_filter.mp (hs hp)).2)
      exact ⟨⟨fun _ hp => (mem_filter.mp (hs hp)).1,
        hc ▸ Nat.le_of_lt_succ (mem_range.mp hj),hd⟩,hc⟩
  rw [he]
  calc
    _ = ∑ _S ∈ s.powersetCard j, (-1:ℝ)^j := by
      apply sum_congr rfl
      intro S hS
      rw [(mem_powersetCard.mp hS).2]
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_powersetCard,mul_comm]

/-- Even Bonferroni truncation is integer-valued and nonnegative. -/
theorem compactBrunWeight_nat {I : Finset K[X]} {z : ℕ} (hI : I ⊆ smoothPrimesK K z)
    (k : ℕ) (A : K[X]) :
    ∃ a : ℕ, compactBrunWeight I (2*k) 1 A = (a:ℝ) := by
  rw [compactBrunWeight_choose hI]
  cases (I.filter (· ∣ A)).card with
  | zero =>
    refine ⟨1, ?_⟩
    rw [sum_range_succ']
    simp
  | succ v =>
    refine ⟨v.choose (2*k), ?_⟩
    have he : ∑ j ∈ range (2*k+1), (-1:ℝ)^j * ((v+1).choose j : ℝ) =
        (-1:ℝ)^(2*k) * (v.choose (2*k):ℝ) := by
      exact_mod_cast Int.alternating_sum_range_choose_eq_choose (n := v) (m := 2*k)
    rw [he,pow_mul]
    norm_num

theorem compactBrunWeight_nonneg {I : Finset K[X]} {z : ℕ} (hI : I ⊆ smoothPrimesK K z)
    (u : ℕ) {D : K[X]} (hD : D.Monic) (F : K[X]) :
    0 ≤ compactBrunWeight I (24*u) D F := by
  by_cases hdiv : D ∣ F
  · obtain ⟨A,rfl⟩ := hdiv
    rw [compactBrunWeight_cofactor I _ hD.ne_zero, show 24*u = 2*(12*u) by omega]
    obtain ⟨a,ha⟩ := compactBrunWeight_nat hI (12*u) A
    rw [ha]
    positivity
  · have hzero (S : Finset K[X]) : ¬ D * (∏ p ∈ S, p) ∣ F :=
      fun hd => hdiv ((dvd_mul_right _ _).trans hd)
    simp [compactBrunWeight, hzero]

/-- New simplification: take D=M=1 and h=0 in the two-sided formula.
This special shift is used only to upper-bound the mass of one outer
weight by its second moment, not for the 1+1 statement. -/
theorem compactBrun_outer_average [CharP K 2] {I : Finset K[X]} {z i u : ℕ}
    (hI : I ⊆ smoothPrimesK K z) (hi : 1 ≤ i) (ht : i ≤ 2^u)
    (hz : z ≤ i) (hb : 2*((24*u)*z) ≤ i) :
    (∑ F : MonicDegK K i, compactBrunWeight I (24*u) 1 F.val) ≤
      (qK K : ℝ)^i * ((∏ p ∈ I, (1 - compactBrunNorm p)) +
        2 * Real.exp 33 / (i:ℝ)^63) := by
  have ha := compactBrun_actual_tail (D := (1:K[X])) (M := 1) (h := 0) I
    monic_one monic_one isCoprime_one_left (by rw [one_mul]; exact isCoprime_one_left) hi ht hz hI (by simpa using hb)
  have he : compactCRTLayer i (1:K[X]) 1 0 = univ := by ext; simp
  simp only [he, card_univ, card_monicDegK, Nat.cast_pow, add_zero, mul_zero,
    dvd_zero, ite_true, one_mul] at ha
  calc
    _ ≤ ∑ F : MonicDegK K i,
        compactBrunWeight I (24*u) 1 F.val * compactBrunWeight I (24*u) 1 F.val := by
      apply sum_le_sum
      intro F _
      obtain ⟨a,h⟩ := compactBrunWeight_nat hI (12*u) F.val
      rw [show 24*u = 2*(12*u) by omega, h]
      exact_mod_cast Nat.le_mul_self a
    _ ≤ _ := by
      rw [mul_add, add_comm]
      exact (sub_le_iff_le_add.mp (le_trans (le_abs_self _) ha))

/-- The actual sieve band, not all primes through z. -/
def compactBrunBand (K : Type*) [Field K] [Fintype K] (y z : ℕ) : Finset K[X] :=
  (Icc y z).biUnion (monicIrredFinsetK K)

theorem mem_compactBrunBand {y z : ℕ} {p : K[X]} :
    p ∈ compactBrunBand K y z ↔ p.Monic ∧ Irreducible p ∧ y ≤ p.natDegree ∧ p.natDegree ≤ z := by
  constructor
  · intro h
    obtain ⟨d,hd,hp⟩ := mem_biUnion.mp h
    obtain ⟨hm,hir,he⟩ := mem_monicIrredFinsetK_iff.mp hp
    exact ⟨hm,hir, he.symm ▸ (mem_Icc.mp hd)⟩
  · rintro ⟨hm,hi,hd⟩
    exact mem_biUnion.mpr ⟨_,mem_Icc.mpr hd,mem_monicIrredFinsetK_iff.mpr ⟨hm,hi,rfl⟩⟩

theorem compactBrunBand_subset (y z : ℕ) : compactBrunBand K y z ⊆ smoothPrimesK K z := by
  intro p hp
  obtain ⟨hm,hi,_,hd⟩ := mem_compactBrunBand.mp hp
  exact mem_smoothPrimesK_iff.mpr ⟨hm,hi,hd⟩

theorem compactBrunBand_lower [CharP K 2] {y z : ℕ} (hy : 1 ≤ y) (hz : y ≤ z) :
    Real.log (((z+1:ℕ):ℝ) / y) - 4 ≤ ∑ p ∈ compactBrunBand K y z, compactBrunNorm p := by
  apply (Part32c.sum_Iq_div_qpow_ge (K := K) hy hz).trans
  unfold compactBrunBand
  rw [sum_biUnion (fun _ _ _ _ hne => by
    rw [Function.onFun, disjoint_left]
    intro p h₁ h₂
    exact hne ((mem_monicIrredFinsetK_iff.mp h₁).2.2.symm.trans
      (mem_monicIrredFinsetK_iff.mp h₂).2.2))]
  apply sum_le_sum
  intro d _
  have he (p : K[X]) (hp : p ∈ monicIrredFinsetK K d) :
      compactBrunNorm p = 1 / (qK K : ℝ)^d := by
    rw [compactBrunNorm, (mem_monicIrredFinsetK_iff.mp hp).2.2]
  rw [sum_congr rfl he, sum_const, nsmul_eq_mul, Iq, ← mul_div_assoc, mul_one]

/-- Exceptional primes of the moving product D M h cost only its degree
times q^(-y), even if their multiplicities or their locations vary. -/
theorem compactBrun_exception_mass [CharP K 2] {y z : ℕ} (hy : 1 ≤ y)
    {W : K[X]} (hw : W ≠ 0) :
    (∑ p ∈ compactBrunBand K y z, if p ∣ W then compactBrunNorm p else 0) ≤
      (W.natDegree : ℝ) / (qK K : ℝ)^y := by
  let S := (compactBrunBand K y z).filter (· ∣ W)
  have hit (p) (hp : p ∈ S) := mem_compactBrunBand.mp (mem_filter.mp hp).1
  have hm (p) (hp : p ∈ S) := (hit p hp).1
  have hp (p) (h : p ∈ S) := (hit p h).2.1.prime
  have hd := (prod_monic_primes_dvd_iff_K hm hp W).mpr (fun _ h => (mem_filter.mp h).2)
  have hc : S.card ≤ W.natDegree := by
    have hdeg := natDegree_le_of_dvd hd hw
    rw [natDegree_prod_of_monic S (fun p => p) hm] at hdeg
    calc
      S.card = ∑ _p ∈ S, (1:ℕ) := by simp
      _ ≤ ∑ p ∈ S, p.natDegree := sum_le_sum (fun p h => hy.trans (hit p h).2.2.1)
      _ ≤ _ := hdeg
  have hq : (1:ℝ) ≤ qK K := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  rw [← sum_filter]
  calc
    (∑ p ∈ S, compactBrunNorm p) ≤ ∑ _p ∈ S, 1 / (qK K : ℝ)^y := by
      apply sum_le_sum
      intro p h
      exact one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ hq (hit p h).2.2.1)
    _ = (S.card:ℝ) / (qK K : ℝ)^y := by rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)

private theorem compactBrun_euler_le [CharP K 2] {y z : ℕ} (hy : 1 ≤ y)
    (a : K[X] → ℝ) (ha : ∀ p ∈ compactBrunBand K y z, a p ≤ 2) :
    ∏ p ∈ compactBrunBand K y z, (1 - a p * compactBrunNorm p) ≤
      Real.exp (-(∑ p ∈ compactBrunBand K y z, a p * compactBrunNorm p)) := by
  rw [← sum_neg_distrib, Real.exp_sum]
  apply prod_le_prod₀
  · intro p hp
    have hd := hy.trans (mem_compactBrunBand.mp hp).2.2.1
    have hq2 : (2:ℝ) ≤ qK K := by exact_mod_cast two_le_qK (K := K)
    have hden : (2:ℝ) ≤ (qK K : ℝ)^p.natDegree := by
      calc
        _ ≤ (qK K : ℝ)^1 := by simpa using hq2
        _ ≤ _ := pow_le_pow_right₀ (by linarith only [hq2]) hd
    rw [sub_nonneg, compactBrunNorm, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity), one_mul]
    exact (ha p hp).trans hden
  · intro p _
    linarith only [Real.add_one_le_exp (-(a p * compactBrunNorm p))]

theorem compactBrun_outer_product [CharP K 2] {y z : ℕ} (hy : 1 ≤ y) (hz : y ≤ z) :
    ∏ p ∈ compactBrunBand K y z, (1 - compactBrunNorm p) ≤
      Real.exp 4 * ((y:ℝ) / ((z+1:ℕ):ℝ)) := by
  have lo := compactBrunBand_lower (K := K) hy hz
  have he := compactBrun_euler_le (K := K) (z := z) hy (fun _ => 1) (by intros; norm_num)
  simp only [one_mul] at he
  apply he.trans
  have hy' : (0:ℝ) < y := by exact_mod_cast hy
  calc
    _ ≤ Real.exp (4 - Real.log (((z+1:ℕ):ℝ) / y)) := Real.exp_le_exp.mpr (by linarith only [lo])
    _ = _ := by rw [Real.exp_sub, Real.exp_log (by positivity), div_eq_mul_inv, inv_div]

theorem compactBrun_inner_product [CharP K 2] {y z : ℕ} (hy : 1 ≤ y) (hz : y ≤ z)
    {W : K[X]} (hw : W ≠ 0) (hsize : W.natDegree ≤ qK K ^ y) :
    ∏ p ∈ compactBrunBand K y z, (1 - (if p ∣ W then 1 else 2) * compactBrunNorm p) ≤
      Real.exp 9 * ((y:ℝ) / ((z+1:ℕ):ℝ))^2 := by
  let a := fun p => if p ∣ W then (1:ℝ) else 2
  have lo := compactBrunBand_lower (K := K) hy hz
  have hq : (0:ℝ) < qK K := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  have hd := (compactBrun_exception_mass (z := z) hy hw).trans
    ((div_le_one (by positivity)).mpr (show (W.natDegree : ℝ) ≤ (qK K : ℝ)^y by exact_mod_cast hsize))
  have he := compactBrun_euler_le (z := z) hy a (by intro p _; dsimp [a]; split <;> norm_num)
  have hs (p) (_ : p ∈ compactBrunBand K y z) :
      a p * compactBrunNorm p =
        2 * compactBrunNorm p - (if p ∣ W then compactBrunNorm p else 0) := by
    dsimp [a]
    split <;> ring
  apply he.trans
  rw [sum_congr rfl hs, sum_sub_distrib, ← mul_sum]
  have hy' : (0:ℝ) < y := by exact_mod_cast hy
  calc
    _ ≤ Real.exp (9 - 2 * Real.log (((z+1:ℕ):ℝ) / y)) :=
      Real.exp_le_exp.mpr (by linarith only [lo,hd])
    _ = _ := by
      rw [Real.exp_sub, show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,
        Real.exp_nat_mul, Real.exp_log (by positivity), div_eq_mul_inv, ← inv_pow, inv_div]

/-- The one-row envelope and the two-row envelope. -/
def compactBrunOuterFactor (y z i : ℕ) : ℝ :=
  Real.exp 4 * ((y:ℝ) / ((z+1:ℕ):ℝ)) + 2 * Real.exp 33 / (i:ℝ)^63

def compactBrunInnerFactor (y z n : ℕ) : ℝ :=
  Real.exp 9 * ((y:ℝ) / ((z+1:ℕ):ℝ))^2 + 2 * Real.exp 33 / (n:ℝ)^63

/-- Actual inner sum: retain both Möbius signs and the true moving unit gate. -/
def compactBrunFifthInner (n u y z : ℕ) (D M h : K[X]) : ℝ :=
  ∑ F ∈ compactCRTLayer n D M h,
    (if IsCoprime h F.val then
        (muK (F.val /ₘ D) : ℝ) * (muK ((F.val+h) /ₘ M) : ℝ)
      else 0) *
    (compactBrunWeight (compactBrunBand K y z) (24*u) D F.val *
      compactBrunWeight (compactBrunBand K y z) (24*u) M (F.val+h))

/-- The fifth term from telescoping in the order D, M, F/D, (F+h)/M. -/
def compactBrunFifth (n i j u y z : ℕ) (h : K[X]) : ℝ :=
  ∑ D : MonicDegK K i, ∑ M : MonicDegK K j,
    if IsCoprime D.val M.val ∧ IsCoprime (D.val*M.val) h then
      (compactBrunWeight (compactBrunBand K y z) (24*u) 1 D.val *
        compactBrunWeight (compactBrunBand K y z) (24*u) 1 M.val) *
      compactBrunFifthInner n u y z D.val M.val h
    else 0

theorem compactBrunFifthInner_le [CharP K 2] {D M h : K[X]} {n u y z : ℕ}
    (hD : D.Monic) (hM : M.Monic) (hc : IsCoprime D M) (hu : IsCoprime (D*M) h)
    (hh : h ≠ 0) (hd : h.natDegree ≤ n) (hsize : 2*n ≤ qK K ^ y)
    (hn : 1 ≤ n) (ht : n ≤ 2^u) (hy : 1 ≤ y) (hz : y ≤ z) (hzn : z ≤ n)
    (budget : D.natDegree + M.natDegree + 2*((24*u)*z) ≤ n) :
    |compactBrunFifthInner n u y z D M h| ≤
      (qK K:ℝ)^(n - (D.natDegree + M.natDegree)) * compactBrunInnerFactor y z n := by
  let I := compactBrunBand K y z
  have hi : I ⊆ smoothPrimesK K z := compactBrunBand_subset y z
  have hw := mul_ne_zero (mul_ne_zero hD.ne_zero hM.ne_zero) hh
  have hdw : (D*M*h).natDegree ≤ qK K ^ y := by
    rw [natDegree_mul (mul_ne_zero hD.ne_zero hM.ne_zero) hh, natDegree_mul hD.ne_zero hM.ne_zero]
    omega
  have hem := compactBrun_inner_product hy hz hw hdw
  have hm := compactBrun_actual_tail I hD hM hc hu hn ht hzn hi budget
  rw [card_compactCRTLayer_coprime h hD hM hc (by omega), Nat.cast_pow] at hm
  unfold compactBrunFifthInner
  calc
    _ ≤ ∑ F ∈ compactCRTLayer n D M h,
        compactBrunWeight I (24*u) D F.val * compactBrunWeight I (24*u) M (F.val+h) := by
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro F _
      have hfac := mul_nonneg (compactBrunWeight_nonneg hi u hD F.val)
        (compactBrunWeight_nonneg hi u hM (F.val+h))
      rw [abs_mul,abs_of_nonneg hfac]
      apply mul_le_of_le_one_left hfac
      split
      · rw [abs_mul]
        have hf (A : K[X]) : |(muK A : ℝ)| ≤ 1 := by exact_mod_cast abs_muK_le_one A
        exact (mul_le_of_le_one_left (abs_nonneg _) (hf _)).trans (hf _)
      · simp
    _ ≤ _ := by
      rw [compactBrunInnerFactor,mul_add,add_comm]
      exact (sub_le_iff_le_add.mp (le_trans (le_abs_self _) hm)).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hem (by positivity)))

theorem compactBrun_outer_le [CharP K 2] {y z i u : ℕ}
    (hy : 1 ≤ y) (hz : y ≤ z) (hi : z ≤ i) (ht : i ≤ 2^u)
    (hb : 2*((24*u)*z) ≤ i) :
    (∑ F : MonicDegK K i, compactBrunWeight (compactBrunBand K y z) (24*u) 1 F.val) ≤
      (qK K : ℝ)^i * compactBrunOuterFactor y z i :=
  (compactBrun_outer_average (compactBrunBand_subset y z) (hy.trans (hz.trans hi)) ht hi hb).trans
    (mul_le_mul_of_nonneg_left
      (add_le_add (compactBrun_outer_product hy hz) le_rfl) (by positivity))

set_option maxHeartbeats 800000 in
/-- Arithmetic fifth-branch estimate with explicit degree budgets. The
two signed Möbius cofactors, the moving shift and all repeated prime
factors of the outer divisors are allowed. Only the four earlier branches
are to be reindexed into the long-axis estimate. -/
theorem compactBrunFifth_le [CharP K 2] {h : K[X]} {n i j u y z : ℕ}
    (hh : h ≠ 0) (hd : h.natDegree ≤ n) (hsize : 2*n ≤ qK K ^ y)
    (ht : n ≤ 2^u) (hy : 1 ≤ y) (hz : y ≤ z) (hi : z ≤ i) (hj : z ≤ j)
    (hbi : 2*((24*u)*z) ≤ i) (hbj : 2*((24*u)*z) ≤ j)
    (budget : i+j+2*((24*u)*z) ≤ n) :
    |compactBrunFifth n i j u y z h| ≤
      (qK K:ℝ)^n * (compactBrunOuterFactor y z i * compactBrunOuterFactor y z j *
        compactBrunInnerFactor y z n) := by
  let w := compactBrunWeight (compactBrunBand K y z) (24*u) 1
  have hp (F : K[X]) : 0 ≤ w F := compactBrunWeight_nonneg (compactBrunBand_subset y z) u monic_one F
  have hi' : i ≤ 2^u := by omega
  have hj' : j ≤ 2^u := by omega
  have hs : 0 ≤ compactBrunInnerFactor y z n := by unfold compactBrunInnerFactor; positivity
  let B := (qK K:ℝ)^(n - (i+j)) * compactBrunInnerFactor y z n
  have hb : 0 ≤ B := mul_nonneg (by positivity) hs
  unfold compactBrunFifth
  calc
    _ ≤ ∑ D : MonicDegK K i, ∑ M : MonicDegK K j, (w D.val * w M.val) * B := by
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro D _
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro M _
      have hw := mul_nonneg (hp D.val) (hp M.val)
      split
      · rename_i hcop
        rw [abs_mul,abs_of_nonneg hw]
        apply mul_le_mul_of_nonneg_left _ hw
        have hiD := D.property.2
        have hjM := M.property.2
        have hf := compactBrunFifthInner_le D.property.1 M.property.1 hcop.1 hcop.2 hh hd
          hsize (by omega) ht hy hz (by omega) (by omega)
        rw [hiD,hjM] at hf
        exact hf
      · rw [abs_zero]
        exact mul_nonneg hw hb
    _ = ((∑ D : MonicDegK K i, w D.val) * (∑ M : MonicDegK K j, w M.val)) * B := by
      rw [sum_mul_sum]
      simp only [sum_mul]
    _ ≤ (((qK K:ℝ)^i * compactBrunOuterFactor y z i) *
        ((qK K:ℝ)^j * compactBrunOuterFactor y z j)) * B := by
      apply mul_le_mul_of_nonneg_right _ hb
      exact mul_le_mul (compactBrun_outer_le hy hz hi hi' hbi) (compactBrun_outer_le hy hz hj hj' hbj)
        (sum_nonneg (fun _ _ => hp _)) (by unfold compactBrunOuterFactor; positivity)
    _ = _ := by
      dsimp [B]
      have he : (qK K:ℝ)^n = (qK K:ℝ)^i * (qK K:ℝ)^j * (qK K:ℝ)^(n - (i+j)) := by
        rw [← pow_add, ← pow_add, Nat.add_sub_of_le (show i+j ≤ n by omega)]
      have shuffle (a b c X Y Z : ℝ) : a*X*(b*Y)*(c*Z) = a*b*c*(X*Y*Z) := by ring
      rw [he]
      exact shuffle _ _ _ _ _ _

/-- At the S68 parameters no implicit field-dependent constant is needed
for the fifth branch. The bounds below are intentionally non-optimal. -/
def compactBrunFifthConstant : ℝ :=
  (30 * Real.exp 4 + 20 * Real.exp 33)^2 * (900 * Real.exp 9 + 2 * Real.exp 33)

private theorem compactBrun_ratio {n u : ℕ} (hn : 1 ≤ n) (hu : 1 ≤ u) :
    ((30*u^4:ℕ):ℝ) / ((n/u^3+1:ℕ):ℝ) ≤ 30 * (u:ℝ)^7 / n := by
  have hd : (n:ℝ) ≤ (u:ℝ)^3 * ((n/u^3+1:ℕ):ℝ) := by
    exact_mod_cast (Nat.lt_mul_div_succ n (by positivity : 0 < u^3)).le
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [div_le_div_iff₀ (by positivity) hn']
  calc
    _ ≤ ((30*u^4:ℕ):ℝ) * ((u:ℝ)^3 * ((n/u^3+1:ℕ):ℝ)) :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    _ = _ := by push_cast; ring

set_option maxRecDepth 4000 in
private theorem compactBrun_outer_rate {n i u : ℕ} (hn : 1 ≤ n) (hu : 1 ≤ u) (hi : n ≤ 10*i) :
    compactBrunOuterFactor (30*u^4) (n/u^3) i ≤
      (30 * Real.exp 4 + 20 * Real.exp 33) * (u:ℝ)^7 / n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hi' : (1:ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
  have hu' : (1:ℝ) ≤ u := by exact_mod_cast hu
  have hl : (n:ℝ) ≤ 10*(i:ℝ)^63 := by
    calc
      _ ≤ 10*(i:ℝ) := by exact_mod_cast hi
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact le_self_pow₀ hi' (by decide)
  have he : 2 * Real.exp 33 / (i:ℝ)^63 ≤ 20 * Real.exp 33 * (u:ℝ)^7 / n := by
    apply (div_le_div_iff₀ (by positivity) hn').mpr
    have hle : (n:ℝ) ≤ (u:ℝ)^7 * (10*(i:ℝ)^63) :=
      hl.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hu'))
    calc
      _ ≤ 2 * Real.exp 33 * ((u:ℝ)^7 * (10*(i:ℝ)^63)) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
      _ = _ := by ring
  exact (add_le_add (mul_le_mul_of_nonneg_left (compactBrun_ratio hn hu) (Real.exp_pos 4).le) he).trans
    (le_of_eq (by ring))

set_option maxRecDepth 4000 in
private theorem compactBrun_inner_rate {n u : ℕ} (hn : 1 ≤ n) (hu : 1 ≤ u) :
    compactBrunInnerFactor (30*u^4) (n/u^3) n ≤
      (900 * Real.exp 9 + 2 * Real.exp 33) * (u:ℝ)^14 / (n:ℝ)^2 := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hu' : (1:ℝ) ≤ u := by exact_mod_cast hu
  have he : 2 * Real.exp 33 / (n:ℝ)^63 ≤ 2 * Real.exp 33 * (u:ℝ)^14 / (n:ℝ)^2 :=
    div_le_div₀ (by positivity) (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hu'))
      (by positivity) (pow_le_pow_right₀ hn' (by decide))
  exact (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (compactBrun_ratio hn hu) 2) (Real.exp_pos 9).le) he).trans (le_of_eq (by ring))

set_option maxHeartbeats 900000 in
/-- Per-cell q^n·O(u^28/n^4) for the signed fifth term, without a
discrepancy or cancellation hypothesis. The stated integer budgets are the
exact finite ranges where the sieve products fit inside their layers. -/
theorem compactBrunFifth_rate [CharP K 2] {h : K[X]} {n i j u : ℕ}
    (hh : h ≠ 0) (hd : h.natDegree ≤ n)
    (hn : 1 ≤ n) (hu : 1 ≤ u) (ht : n ≤ 2^u)
    (hi : n ≤ 10*i) (hj : n ≤ 10*j)
    (hz : 30*u^4 ≤ n/u^3)
    (hbi : 2*((24*u)*(n/u^3)) ≤ i) (hbj : 2*((24*u)*(n/u^3)) ≤ j)
    (budget : i+j+2*((24*u)*(n/u^3)) ≤ n) :
    |compactBrunFifth n i j u (30*u^4) (n/u^3) h| ≤
      ((qK K:ℝ)^n * compactBrunFifthConstant) * (u:ℝ)^28 / (n:ℝ)^4 := by
  have hy : 1 ≤ 30*u^4 := by have : 1 ≤ u^4 := one_le_pow₀ hu; omega
  have hs : 2*n ≤ qK K ^ (30*u^4) := by
    have hu4 : u ≤ u^4 := le_self_pow₀ hu (by decide)
    calc
      2*n ≤ 2*2^u := by omega
      _ = 2^(u+1) := (pow_succ' _ _).symm
      _ ≤ 2^(30*u^4) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := Nat.pow_le_pow_left two_le_qK _
  have hz' : n/u^3 ≤ 2*((24*u)*(n/u^3)) := by
    have hh' := Nat.mul_le_mul_right (n/u^3) (show 1 ≤ 24*u by omega)
    rw [one_mul] at hh'
    omega
  apply (compactBrunFifth_le hh hd hs ht hy hz (hz'.trans hbi) (hz'.trans hbj)
    hbi hbj budget).trans
  have hp (k : ℕ) : 0 ≤ compactBrunOuterFactor (30*u^4) (n/u^3) k := by
    unfold compactBrunOuterFactor
    positivity
  have ha := mul_le_mul (compactBrun_outer_rate hn hu hi) (compactBrun_outer_rate hn hu hj)
    (hp j) (by positivity)
  have hb := mul_le_mul ha (compactBrun_inner_rate hn hu)
    (by unfold compactBrunInnerFactor; positivity) (by positivity)
  apply (mul_le_mul_of_nonneg_left hb (show (0:ℝ) ≤ (qK K:ℝ)^n by positivity)).trans
  unfold compactBrunFifthConstant
  exact le_of_eq (by ring)

private theorem compactBrun_tag_budget {n u d : ℕ} (hu : 1 ≤ u)
    (hd : 48*n ≤ u^2*d) : 2*((24*u)*(n/u^3)) ≤ d := by
  apply (Nat.mul_le_mul_left_iff (show 0 < u^2 by positivity)).mp
  calc
    _ = 48*(u^3*(n/u^3)) := by ring
    _ ≤ 48*n := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
    _ ≤ _ := hd

/-- Sum on the full thin seam. It suffices that u≥22, 30u^7≤n and
48n ≤ u²·(n-i-j). Only this fifth-branch bound is asserted. -/
theorem compactBrunFifth_seam [CharP K 2] {h : K[X]} {n u : ℕ}
    (hh : h ≠ 0) (hd : h.natDegree ≤ n)
    (hn : 1 ≤ n) (hu : 22 ≤ u) (ht : n ≤ 2^u) (hy : 30*u^7 ≤ n)
    (S : Finset (ℕ × ℕ))
    (hs : ∀ p ∈ S, n ≤ 10*p.1 ∧ n ≤ 10*p.2 ∧ p.1+p.2 ≤ n ∧
      p.1 ≤ p.2 + 6*u^4 ∧ p.2 ≤ p.1 + 6*u^4 ∧ 48*n ≤ u^2*(n-p.1-p.2)) :
    (∑ p ∈ S, |compactBrunFifth n p.1 p.2 u (30*u^4) (n/u^3) h|) ≤
      26 * ((qK K:ℝ)^n * compactBrunFifthConstant) * (u:ℝ)^32 / (n:ℝ)^3 := by
  have hu' : 1 ≤ u := by omega
  have hz : 30*u^4 ≤ n/u^3 := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < u^3)).mpr
    rw [mul_assoc, ← pow_add]
    exact hy
  have hm (d : ℕ) (hl : n ≤ 10*d) : 2*((24*u)*(n/u^3)) ≤ d := by
    apply compactBrun_tag_budget hu'
    have h22 : 480 ≤ u^2 :=
      le_trans (show 480 ≤ 22^2 by decide) (Nat.pow_le_pow_left hu 2)
    calc
      _ ≤ 480*d := by omega
      _ ≤ _ := Nat.mul_le_mul_right d h22
  have hS (p : ℕ × ℕ) (hp : p ∈ S) :
      p.1 ≤ n ∧ p.1 ≤ p.2 + 6*u^4 ∧ p.2 ≤ p.1 + 6*u^4 := by
    obtain ⟨_,_,hij,h₁,h₂,_⟩ := hs p hp
    exact ⟨by omega,h₁,h₂⟩
  refine compactBrun_seam_sum S hn hu' hS
    (fun p => compactBrunFifth n p.1 p.2 u (30*u^4) (n/u^3) h)
    (by unfold compactBrunFifthConstant; positivity) ?_
  intro p hp
  obtain ⟨hi,hj,hij,_,_,hc⟩ := hs p hp
  have hb := compactBrun_tag_budget hu' hc
  exact compactBrunFifth_rate hh hd hn hu' ht hi hj hz (hm _ hi) (hm _ hj) (by omega)

/-- The extra outer coprimality tests in the computed sum are automatic
under the original unit gate. The weight is exactly the four actual
cofactor weights with no dropped Möbius sign or squarefull row. -/
theorem compactBrunFifth_as_cofactor_sum (n i j u y z : ℕ) (h : K[X]) :
    let U := compactBrunWeight (compactBrunBand K y z) (24*u) 1
    compactBrunFifth n i j u y z h =
      ∑ D : MonicDegK K i, ∑ M : MonicDegK K j,
        ∑ F ∈ compactCRTLayer n D.val M.val h,
          if IsCoprime h F.val then
            (muK (F.val /ₘ D.val) : ℝ) * (muK ((F.val+h) /ₘ M.val) : ℝ) *
              (U D.val * U M.val * U (F.val /ₘ D.val) * U ((F.val+h) /ₘ M.val))
          else 0 := by
  intro U
  unfold compactBrunFifth
  apply sum_congr rfl
  intro D _
  apply sum_congr rfl
  intro M _
  have gate (F : MonicDegK K n) (hF : F ∈ compactCRTLayer n D.val M.val h)
      (hg : IsCoprime h F.val) :
      IsCoprime D.val M.val ∧ IsCoprime (D.val*M.val) h := by
    obtain ⟨hd,hm⟩ := mem_compactCRTLayer.mp hF
    obtain ⟨a,b,he⟩ := hg
    have hx : IsCoprime F.val (F.val+h) := ⟨b-a,a,by linear_combination he⟩
    have hy : IsCoprime (F.val+h) h := ⟨b,a-b,by linear_combination he⟩
    have hf : IsCoprime h F.val := ⟨a,b,he⟩
    exact ⟨(hx.of_isCoprime_of_dvd_left hd).of_isCoprime_of_dvd_right hm,
      (hf.symm.of_isCoprime_of_dvd_left hd).mul_left (hy.of_isCoprime_of_dvd_left hm)⟩
  have w (A V : K[X]) (hm : A.Monic) (hd : A ∣ V) :
      compactBrunWeight (compactBrunBand K y z) (24*u) A V = U (V /ₘ A) := by
    obtain ⟨L,rfl⟩ := hd
    rw [compactBrunWeight_cofactor _ _ hm.ne_zero, mul_divByMonic_cancel_left _ hm]
  split
  · unfold compactBrunFifthInner
    rw [mul_sum]
    apply sum_congr rfl
    intro F hF
    obtain ⟨hd,hm⟩ := mem_compactCRTLayer.mp hF
    rw [w D.val F.val D.property.1 hd, w M.val (F.val+h) M.property.1 hm]
    by_cases hg : IsCoprime h F.val
    · simp only [ite_eq_left hg, U]
      ring
    · simp [hg]
  · rename_i hno
    symm
    apply sum_eq_zero
    intro F hF
    exact ite_eq_right (fun hg => hno (gate F hF hg))

/-- Normalized finite thin-seam bound in the convention of (C). -/
theorem compactBrunFifth_normalized_seam [CharP K 2] {h : K[X]} {n u : ℕ}
    (hh : h ≠ 0) (hd : h.natDegree ≤ n)
    (hn : 1 ≤ n) (hu : 22 ≤ u) (ht : n ≤ 2^u) (hy : 30*u^7 ≤ n)
    (S : Finset (ℕ × ℕ))
    (hs : ∀ p ∈ S, n ≤ 10*p.1 ∧ n ≤ 10*p.2 ∧ p.1+p.2 ≤ n ∧
      p.1 ≤ p.2 + 6*u^4 ∧ p.2 ≤ p.1 + 6*u^4 ∧ 48*n ≤ u^2*(n-p.1-p.2)) :
    (∑ p ∈ S, |compactBrunFifth n p.1 p.2 u (30*u^4) (n/u^3) h / (qK K:ℝ)^n|) ≤
      26 * compactBrunFifthConstant * (u:ℝ)^32 / (n:ℝ)^3 := by
  have hq : (0:ℝ) < qK K := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  have hqn := pow_pos hq n
  simp only [abs_div, abs_of_pos hqn, ← sum_div]
  apply (div_le_iff₀ hqn).mpr
  exact (compactBrunFifth_seam hh hd hn hu ht hy S hs).trans (le_of_eq (by ring))

end
end SuperPolyChar2.Part63
