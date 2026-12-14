import Char2Chowla.Part27a1FrobSplitAndMobiusFq
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Finite, moving-target Euler comparisons. A hit means that the prime divides
the target. The two forbidden classes then coincide. The complement of any
selected set costs at most a factor 9, uniformly in the target and in the
finite field of characteristic two. No infinite product is used.
-/

namespace SuperPolyChar2.Part63.EulerRelative

open Finset Polynomial Char2Chowla.Part27a1
open scoped Classical
noncomputable section

/-- The raw probability of avoiding both forbidden classes. -/
def survive (Q : ℝ) (hit : Prop) : ℝ :=
  1 - (if hit then 1 else 2) / Q

/-- The local factor relative to two independent one-class sieves. -/
def sigma (Q : ℝ) (hit : Prop) : ℝ :=
  if hit then Q / (Q - 1) else 1 - 1 / (Q - 1) ^ 2

/-- The unique forbidden case for a nontrivial finite residue field
is a miss at norm two. -/
def allowed (Q : ℝ) (hit : Prop) : Prop :=
  2 ≤ Q ∧ (Q = 2 → hit)

/-- Actual counting in a residue field, for arbitrary forbidden classes. -/
theorem survive_count {k : Type*} [Field k] [Fintype k] (a b : k) :
    ((univ \ ({a, b} : Finset k)).card : ℝ) / Fintype.card k =
      survive (Fintype.card k) (a = b) := by
  have hc := Fintype.one_lt_card (α := k)
  have hpos : (0 : ℝ) < Fintype.card k := by exact_mod_cast (Fintype.card_pos (α := k))
  rw [card_sdiff_of_subset (subset_univ _), card_univ]
  by_cases hab : a = b
  · rw [hab, pair_eq_singleton, card_singleton, Nat.cast_sub (by omega)]
    simp only [Nat.cast_one, survive, ite_true]
    field_simp
  · rw [card_pair hab, Nat.cast_sub (by omega)]
    simp only [Nat.cast_ofNat, survive, ite_eq_right hab]
    field_simp

theorem survive_eq {Q : ℝ} (hQ : 2 ≤ Q) (hit : Prop) :
    survive Q hit = (1 - 1 / Q) ^ 2 * sigma Q hit := by
  have h : 0 < Q := by linarith
  have h' : 0 < Q - 1 := by linarith
  unfold survive sigma
  split <;> field_simp
  ring

theorem survive_pos_iff {Q : ℝ} (hQ : 2 ≤ Q) (hit : Prop) :
    0 < survive Q hit ↔ allowed Q hit := by
  have h : 0 < Q := by linarith
  rw [survive, sub_pos, div_lt_iff₀ h, one_mul]
  by_cases hh : hit
  · rw [ite_eq_left hh]
    exact iff_of_true (by linarith) ⟨hQ, fun _ => hh⟩
  · rw [ite_eq_right hh]
    exact ⟨fun hlt => ⟨hQ, fun heq => (hlt.ne' heq).elim⟩,
      fun ha => lt_of_le_of_ne hQ (fun heq => hh (ha.2 heq.symm))⟩

theorem sigma_pos {Q : ℝ} {hit : Prop} (ha : allowed Q hit) : 0 < sigma Q hit := by
  have h := (survive_pos_iff ha.1 hit).mpr ha
  rw [survive_eq ha.1] at h
  exact pos_of_mul_pos_right h (sq_nonneg _)

/-- The worst possible local deficit: norm two makes no contribution. -/
def loss (Q : ℝ) : ℝ := if 2 < Q then 1 / (Q - 1) ^ 2 else 0

theorem loss_nonneg (Q : ℝ) : 0 ≤ loss Q := by
  unfold loss
  split <;> positivity

theorem loss_lt_one (Q : ℝ) : loss Q < 1 := by
  unfold loss
  split
  · rename_i hQ
    have hp : 0 < Q - 1 := by linarith
    exact (div_lt_one (sq_pos_of_pos hp)).mpr (by nlinarith [sq_nonneg (Q - 2)])
  · norm_num

theorem one_sub_loss_le {Q : ℝ} {hit : Prop} (ha : allowed Q hit) :
    1 - loss Q ≤ sigma Q hit := by
  have hQ := ha.1
  by_cases hh : hit
  · rw [sigma, ite_eq_left hh]
    exact le_trans (sub_le_self _ (loss_nonneg Q))
      ((le_div_iff₀ (show 0 < Q - 1 by linarith)).mpr (by linarith))
  · have hgt : 2 < Q := lt_of_le_of_ne hQ (fun h => hh (ha.2 h.symm))
    rw [loss, ite_eq_left hgt, sigma, ite_eq_right hh]

section Finite

variable {ι : Type*} {Q : ι → ℝ} {H : ι → Prop} {s t : Finset ι}

theorem prod_survive (ha : ∀ p ∈ s, allowed (Q p) (H p)) :
    (∏ p ∈ s, survive (Q p) (H p)) =
      (∏ p ∈ s, (1 - 1 / Q p) ^ 2) * ∏ p ∈ s, sigma (Q p) (H p) := by
  rw [← prod_mul_distrib]
  exact prod_congr rfl (fun p hp => survive_eq (ha p hp).1 _)

theorem prod_sigma_lower (ha : ∀ p ∈ s, allowed (Q p) (H p)) :
    1 - ∑ p ∈ s, loss (Q p) ≤ ∏ p ∈ s, sigma (Q p) (H p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hs : ∀ i ∈ s, allowed (Q i) (H i) :=
      fun i hi => ha i (mem_insert_of_mem hi)
    rw [sum_insert hp, prod_insert hp]
    calc
      _ ≤ (1 - loss (Q p)) * (1 - ∑ i ∈ s, loss (Q i)) := by
        have hsum := sum_nonneg (s := s) (fun i _ => loss_nonneg (Q i))
        nlinarith only [mul_nonneg (loss_nonneg (Q p)) hsum]
      _ ≤ (1 - loss (Q p)) * ∏ i ∈ s, sigma (Q i) (H i) :=
        mul_le_mul_of_nonneg_left (ih hs) (sub_nonneg.mpr (loss_lt_one _).le)
      _ ≤ _ := mul_le_mul_of_nonneg_right (one_sub_loss_le (ha p (mem_insert_self _ _)))
        (prod_nonneg (fun i hi => (sigma_pos (hs i hi)).le))

/-- Only a lower bound for the omitted factors is required. -/
theorem prod_sigma_le_of_complement [DecidableEq ι]
    (hst : s ⊆ t) (ha : ∀ p ∈ s, allowed (Q p) (H p))
    {c : ℝ} (hc : 0 < c) (hcomp : c ≤ ∏ p ∈ t \ s, sigma (Q p) (H p)) :
    (∏ p ∈ s, sigma (Q p) (H p)) ≤ (∏ p ∈ t, sigma (Q p) (H p)) / c := by
  rw [le_div_iff₀' hc]
  exact (mul_le_mul_of_nonneg_right hcomp
    (prod_nonneg (fun i hi => (sigma_pos (ha i hi)).le))).trans_eq (prod_sdiff hst)

theorem prod_sigma_le_of_loss [DecidableEq ι]
    (hst : s ⊆ t) (ha : ∀ p ∈ t, allowed (Q p) (H p))
    (hl : (∑ p ∈ t \ s, loss (Q p)) < 1) :
    (∏ p ∈ s, sigma (Q p) (H p)) ≤ (∏ p ∈ t, sigma (Q p) (H p)) /
      (1 - ∑ p ∈ t \ s, loss (Q p)) :=
  prod_sigma_le_of_complement hst (fun p hp => ha p (hst hp)) (sub_pos.mpr hl)
    (prod_sigma_lower (fun p hp => ha p (mem_sdiff.mp hp).1))

/-- The first-order loss of the small random relaxation is bounded without
any infinite series. The unrelaxed local survival is at least one half. -/
private theorem relax_aux {A B : ι → ℝ}
    (ha : ∀ p ∈ s, 1 / 2 ≤ A p) (hb : ∀ p ∈ s, 0 ≤ B p) :
    (1 - 2 * ∑ p ∈ s, B p) * (∏ p ∈ s, (A p + B p)) ≤ ∏ p ∈ s, A p := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have ha' : ∀ i ∈ s, 1 / 2 ≤ A i := fun i hi => ha i (mem_insert_of_mem hi)
    have hb' : ∀ i ∈ s, 0 ≤ B i := fun i hi => hb i (mem_insert_of_mem hi)
    have hap := ha p (mem_insert_self _ _)
    have hbp := hb p (mem_insert_self _ _)
    have hstep : (1 - 2 * (B p + ∑ i ∈ s, B i)) * (A p + B p) ≤
        A p * (1 - 2 * ∑ i ∈ s, B i) := by
      nlinarith only [sq_nonneg (B p), mul_nonneg hbp (sum_nonneg hb'),
        mul_nonneg hbp (sub_nonneg.mpr hap)]
    have hn : 0 ≤ ∏ i ∈ s, (A i + B i) :=
      prod_nonneg fun i hi => add_nonneg (le_trans (by norm_num) (ha' i hi)) (hb' i hi)
    rw [sum_insert hp, prod_insert hp, prod_insert hp, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hstep hn).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih ha' hb') (by linarith))

theorem prod_relax_le_two {A B : ι → ℝ}
    (ha : ∀ p ∈ s, 1 / 2 ≤ A p) (hb : ∀ p ∈ s, 0 ≤ B p)
    (hbudget : (∑ p ∈ s, B p) ≤ 1 / 4) :
    (∏ p ∈ s, (A p + B p)) ≤ 2 * ∏ p ∈ s, A p := by
  have hn : 0 ≤ ∏ i ∈ s, (A i + B i) :=
    prod_nonneg fun i hi => add_nonneg (le_trans (by norm_num) (ha i hi)) (hb i hi)
  have h := (mul_le_mul_of_nonneg_right
    (show 1 / 2 ≤ 1 - 2 * ∑ p ∈ s, B p by linarith) hn).trans (relax_aux ha hb)
  linarith only [h]

end Finite

/-! Group monic polynomials by their binary log norm. At each possible
value k there are at most 2^k monics (irreducibility is not needed).
The first two levels cost zero. -/

private def layer (k : ℕ) : ℝ :=
  if 2 ≤ k then (16 / 9) / 2 ^ k else 0

private theorem layer_sum (n : ℕ) :
    (∑ k ∈ range (n + 2), layer k) = 8 / 9 * (1 - 1 / (2 : ℝ) ^ n) := by
  induction n with
  | zero => norm_num [layer, sum_range_succ]
  | succ n ih =>
    rw [show n.succ + 2 = (n + 2) + 1 by omega, sum_range_succ, ih,
      layer, ite_eq_left (by omega : 2 ≤ n + 2), pow_add, pow_succ]
    field_simp
    ring

private theorem layer_cost (k : ℕ) : (2 : ℝ) ^ k * loss (2 ^ k) ≤ layer k := by
  by_cases hk : 2 ≤ k
  · have h : 4 ≤ (2 : ℝ) ^ k := by
      exact (by norm_num : (4 : ℝ) ≤ 2 ^ 2).trans
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk)
    rw [layer, ite_eq_left hk, loss, ite_eq_left (by linarith : (2 : ℝ) < 2 ^ k)]
    have hp : 0 < (2 : ℝ) ^ k - 1 := by linarith
    field_simp
    nlinarith only [mul_nonneg (by linarith : 0 ≤ (2 : ℝ) ^ k - 4)
      (by linarith : 0 ≤ 7 * (2 : ℝ) ^ k - 4)]
  · have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl <;> norm_num [layer, loss]

section Polynomials

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK

/-- Residue cardinality at a prime, written as a real number. -/
def size (P : K[X]) : ℝ := (qK K : ℝ) ^ P.natDegree

private theorem size_eq (P : K[X]) :
    size P = (2 : ℝ) ^ (rankK K * P.natDegree) := by
  rw [size, qK_eq_two_pow_rankK, Nat.cast_pow, Nat.cast_ofNat, pow_mul]

private theorem layer_card (S : Finset K[X]) (hm : ∀ P ∈ S, P.Monic) (k : ℕ) :
    (S.filter fun P => rankK K * P.natDegree = k).card ≤ 2 ^ k := by
  let T := S.filter fun P => rankK K * P.natDegree = k
  by_cases ht : T.Nonempty
  · obtain ⟨A, hA⟩ := ht
    have he := (mem_filter.mp hA).2
    have hsub : T ⊆ univ.image (fun Y : MonicDegK K A.natDegree => Y.val) := by
      intro P hP
      obtain ⟨hp, hdeg⟩ := mem_filter.mp hP
      have heq := Nat.eq_of_mul_eq_mul_left (one_le_rankK (K := K)) (hdeg.trans he.symm)
      exact mem_image.mpr ⟨⟨P, hm P hp, heq⟩, mem_univ _, rfl⟩
    apply (card_le_card hsub).trans
    rw [card_image_of_injective _ Subtype.val_injective, card_univ, card_monicDegK,
      qK_eq_two_pow_rankK, ← pow_mul, he]
  · exact (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp ht)).le.trans (Nat.zero_le _)

/-- A uniform finite loss bound, also applicable to an arbitrary complement. -/
theorem loss_sum_le (S : Finset K[X]) (hm : ∀ P ∈ S, P.Monic) :
    (∑ P ∈ S, loss (size P)) ≤ 8 / 9 := by
  let e := fun P : K[X] => rankK K * P.natDegree
  let n := S.sup e
  have hmap : ∀ P ∈ S, e P ∈ range (n + 2) := by
    intro P hp
    have hle : e P ≤ n := le_sup hp
    exact mem_range.mpr (by omega)
  rw [← sum_fiberwise_of_maps_to hmap]
  calc
    _ ≤ ∑ k ∈ range (n + 2), layer k := by
      apply sum_le_sum
      intro k _
      rw [sum_congr rfl (g := fun _ => loss (2 ^ k)) (fun P hp => by
        rw [size_eq, show rankK K * P.natDegree = k from (mem_filter.mp hp).2]),
        sum_const, nsmul_eq_mul]
      have hc : ((S.filter fun P => e P = k).card : ℝ) ≤ (2 : ℝ) ^ k := by
        exact_mod_cast layer_card S hm k
      exact (mul_le_mul_of_nonneg_right hc (loss_nonneg _)).trans (layer_cost k)
    _ ≤ _ := by
      rw [layer_sum]
      nlinarith only [show 0 ≤ 1 / (2 : ℝ) ^ n by positivity]

variable {S T : Finset K[X]} {h : K[X]}

/-- Derive the local norm-two gate from the actual admissibility condition;
there is no condition to check when the field has more than two elements. -/
theorem hit_at_two {P : K[X]} (hm : P.Monic) (hi : Irreducible P)
    (hadm : qK K = 2 → X * (X + 1) ∣ h) (hn : qK K ^ P.natDegree = 2) :
    P ∣ h := by
  have hd : 1 ≤ P.natDegree := hi.natDegree_pos
  have hq : qK K = 2 := by
    have he := Nat.pow_le_pow_right (qK_pos (K := K)) hd
    rw [pow_one, hn] at he
    exact le_antisymm he two_le_qK
  have heq : P.natDegree = 1 := by
    rw [hq] at hn
    by_contra hne
    have hle := Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : 2 ≤ P.natDegree)
    rw [hn] at hle
    norm_num at hle
  have hu : ({0, 1} : Finset K) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ, card_pair zero_ne_one]
    exact hq.le
  have hc : P.coeff 0 ∈ ({0, 1} : Finset K) := by rw [hu]; exact mem_univ _
  apply dvd_trans _ (hadm hq)
  rw [hm.eq_X_add_C heq]
  rcases mem_insert.mp hc with hc | hc
  · rw [hc, C_0, add_zero]
    exact dvd_mul_right _ _
  · rw [mem_singleton.mp hc, C_1]
    exact dvd_mul_left _ _

theorem allowed_of_irreducible {P : K[X]} (hp : Irreducible P)
    (hh : qK K ^ P.natDegree = 2 → P ∣ h) : allowed (size P) (P ∣ h) := by
  have hq : 2 ≤ qK K ^ P.natDegree := by
    have he := Nat.pow_le_pow_right (qK_pos (K := K)) hp.natDegree_pos
    exact two_le_qK.trans (by simpa using he)
  unfold size
  exact ⟨by exact_mod_cast hq, fun he => hh (by exact_mod_cast he)⟩

/-- The full finite singular factor is bounded below even if the target
varies and every norm-two place hits. -/
theorem prod_sigma_ge_ninth (hm : ∀ P ∈ S, P.Monic)
    (ha : ∀ P ∈ S, allowed (size P) (P ∣ h)) :
    (1 : ℝ) / 9 ≤ ∏ P ∈ S, sigma (size P) (P ∣ h) := by
  exact le_trans (by linarith only [loss_sum_le S hm]) (prod_sigma_lower ha)

theorem prod_sigma_le_nine (hst : S ⊆ T) (hm : ∀ P ∈ T, P.Monic)
    (ha : ∀ P ∈ T, allowed (size P) (P ∣ h)) :
    (∏ P ∈ S, sigma (size P) (P ∣ h)) ≤ 9 * ∏ P ∈ T, sigma (size P) (P ∣ h) := by
  have hc : (1 : ℝ) / 9 ≤ ∏ P ∈ T \ S, sigma (size P) (P ∣ h) :=
    prod_sigma_ge_ninth (fun P hp => hm P (mem_sdiff.mp hp).1)
      (fun P hp => ha P (mem_sdiff.mp hp).1)
  have hh := prod_sigma_le_of_complement hst (fun P hp => ha P (hst hp))
    (by norm_num : (0 : ℝ) < 1 / 9) hc
  exact hh.trans_eq (by ring)

/-- The selected sieve density pays just one full finite singular factor,
without a logarithmic loss from primes dividing the moving target. -/
theorem prod_survive_le_nine (hst : S ⊆ T) (hm : ∀ P ∈ T, P.Monic)
    (hi : ∀ P ∈ T, Irreducible P)
    (hh : ∀ P ∈ T, qK K ^ P.natDegree = 2 → P ∣ h) :
    (∏ P ∈ S, survive (size P) (P ∣ h)) ≤
      (∏ P ∈ S, (1 - 1 / size P) ^ 2) * (9 * ∏ P ∈ T, sigma (size P) (P ∣ h)) := by
  have ha := fun P hp => allowed_of_irreducible (hi P hp) (hh P hp)
  rw [prod_survive (fun P hp => ha P (hst hp))]
  exact mul_le_mul_of_nonneg_left (prod_sigma_le_nine hst hm ha)
    (prod_nonneg (fun _ _ => sq_nonneg _))

/-- The moving-target randomized sieve. Take B(P) equal to zero on hits
and w(P)/size(P) on misses. No loss for primes dividing the target other
than the single full singular factor. -/
theorem prod_relaxed_survive_le (hst : S ⊆ T) (hm : ∀ P ∈ T, P.Monic)
    (hi : ∀ P ∈ T, Irreducible P)
    (hadm : qK K = 2 → X * (X + 1) ∣ h)
    (hq : ∀ P ∈ S, 4 ≤ size P) {B : K[X] → ℝ}
    (hb : ∀ P ∈ S, 0 ≤ B P) (hbudget : (∑ P ∈ S, B P) ≤ 1 / 4) :
    (∏ P ∈ S, (survive (size P) (P ∣ h) + B P)) ≤
      18 * (∏ P ∈ S, (1 - 1 / size P) ^ 2) * ∏ P ∈ T, sigma (size P) (P ∣ h) := by
  have ha : ∀ P ∈ S, 1 / 2 ≤ survive (size P) (P ∣ h) := by
    intro P hp
    have hP := hq P hp
    rw [survive, le_sub_comm, div_le_iff₀ (by linarith : 0 < size P)]
    split <;> linarith
  refine (prod_relax_le_two ha hb hbudget).trans ?_
  have hh := fun P hp => hit_at_two (hm P hp) (hi P hp) hadm
  exact (mul_le_mul_of_nonneg_left (prod_survive_le_nine hst hm hi hh)
    (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)

/-- In the randomized two-class sieve, the second class is relaxed by
`a * deg P` only when it is distinct from the first. -/
def bump (h : K[X]) (a : ℝ) (P : K[X]) : ℝ :=
  if P ∣ h then 0 else a * P.natDegree / size P

omit [CharP K 2] in
theorem bump_nonneg (h P : K[X]) {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ bump h a P := by
  unfold bump size
  split <;> positivity

omit [CharP K 2] in
theorem survive_add_bump (h P : K[X]) (a : ℝ) :
    survive (size P) (P ∣ h) + bump h a P =
      1 - (if P ∣ h then 1 else 2 - a * P.natDegree) / size P := by
  by_cases hp : P ∣ h
  · simp [survive, bump, hp]
  · simp only [survive, bump, ite_eq_right hp]
    ring

/-- A subset of any degree layer costs at most `a` by the actual count
`d * Iq K d ≤ q^d`; no estimate involving the factor count of h appears. -/
theorem sum_bump_le (h : K[X]) {a : ℝ} {z : ℕ} (ha : 0 ≤ a)
    (hm : ∀ P ∈ S, P.Monic) (hi : ∀ P ∈ S, Irreducible P)
    (hz : ∀ P ∈ S, P.natDegree ≤ z) :
    (∑ P ∈ S, bump h a P) ≤ a * z := by
  have hmap : ∀ P ∈ S, P.natDegree ∈ Icc 1 z :=
    fun P hp => mem_Icc.mpr ⟨(hi P hp).natDegree_pos, hz P hp⟩
  rw [← sum_fiberwise_of_maps_to hmap]
  calc
    _ ≤ ∑ _d ∈ Icc 1 z, a := by
      apply sum_le_sum
      intro d hd
      let U := S.filter fun P => P.natDegree = d
      have hs : U ⊆ monicIrredFinsetK K d := by
        intro P hp
        obtain ⟨hP, he⟩ := mem_filter.mp hp
        exact mem_monicIrredFinsetK.mpr ⟨hm P hP, he, hi P hP⟩
      have hc : (d : ℝ) * U.card ≤ (qK K : ℝ) ^ d := by
        have hc' : U.card ≤ Iq K d := card_le_card hs
        exact_mod_cast (Nat.mul_le_mul_left d hc').trans
          (Iq_upper_bound (K := K) (mem_Icc.mp hd).1)
      have hq : 0 < (qK K : ℝ) := by exact_mod_cast (qK_pos (K := K))
      calc
        _ ≤ ∑ _P ∈ U, a * d / (qK K : ℝ) ^ d := by
          apply sum_le_sum
          intro P hp
          rw [bump, size, (mem_filter.mp hp).2]
          split
          · positivity
          · exact le_rfl
        _ = a * (d * (U.card : ℝ)) / (qK K : ℝ) ^ d := by
          rw [sum_const, nsmul_eq_mul]
          ring
        _ ≤ a := (div_le_iff₀ (pow_pos hq _)).mpr (mul_le_mul_of_nonneg_left hc ha)
    _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, mul_comm]

/-- The selected prime set is arbitrary in the range 2 ≤ deg P ≤ z.
This is the finite randomized density bound with the budget discharged. -/
theorem prod_moving_sieve_le (hst : S ⊆ T) (hm : ∀ P ∈ T, P.Monic)
    (hi : ∀ P ∈ T, Irreducible P) (hadm : qK K = 2 → X * (X + 1) ∣ h)
    {z : ℕ} (hdeg : ∀ P ∈ S, 2 ≤ P.natDegree ∧ P.natDegree ≤ z)
    {a : ℝ} (ha : 0 ≤ a) (haz : a * z ≤ 1 / 4) :
    (∏ P ∈ S, (1 - (if P ∣ h then 1 else 2 - a * P.natDegree) / size P)) ≤
      18 * (∏ P ∈ S, (1 - 1 / size P) ^ 2) * ∏ P ∈ T, sigma (size P) (P ∣ h) := by
  have hq : ∀ P ∈ S, 4 ≤ size P := by
    intro P hp
    have hb : 4 ≤ qK K ^ P.natDegree := by
      calc
        4 = 2 ^ 2 := by decide
        _ ≤ qK K ^ 2 := Nat.pow_le_pow_left two_le_qK _
        _ ≤ _ := Nat.pow_le_pow_right qK_pos (hdeg P hp).1
    unfold size
    exact_mod_cast hb
  have hsum := sum_bump_le (S := S) h ha (fun P hp => hm P (hst hp))
    (fun P hp => hi P (hst hp)) (fun P hp => (hdeg P hp).2)
  have hbound := prod_relaxed_survive_le hst hm hi hadm hq
    (fun P _ => bump_nonneg h P ha) (hsum.trans haz)
  simpa only [survive_add_bump] using hbound

end Polynomials

end
end SuperPolyChar2.Part63.EulerRelative
