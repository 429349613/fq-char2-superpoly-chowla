import SuperPolyChar2.Part63S86CollarL2Core
import SuperPolyChar2.Part48eTotientCofactors

/-! # Euler mass for the least three distinct prime factors (S86, Case 1)

A finite estimate, uniform in the degree cutoff and field size. The squarefree
support is a set of *polynomials*, not a set of degrees. Prime powers are charged
in the local Euler weights. This module concerns the smooth side of Case 1,
not the merged sieve in Case 2 or the initial arithmetic reduction to profiles. -/

namespace SuperPolyChar2.Part63.S86.ThreeSmallest

open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open SuperPolyChar2.Part33a SuperPolyChar2.Part36b1a SuperPolyChar2.Part36b1b
open SuperPolyChar2.Part46l5 SuperPolyChar2.Part47e
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K]

/-- The actual arithmetic weight, with φ counted by reduced residue classes. -/
def sieve (U : K[X]) : ℝ :=
  ((qK K:ℝ)^U.natDegree)⁻¹ * ((qK K:ℝ)^U.natDegree / (residueUnitCount U:ℝ))^2

/-- Inverse norm of a prime. -/
def z (P : K[X]) : ℝ := ((qK K:ℝ)^P.natDegree)⁻¹

/-- The contribution from one exact exponent e > 0. -/
def powerWeight (P : K[X]) (e : ℕ) : ℝ := z P ^ e * ((1 - z P)⁻¹)^2

/-- The sum over all positive exponents of one prime. -/
def v (P : K[X]) : ℝ := z P * ((1 - z P)⁻¹)^3

theorem sieve_nonneg (U : K[X]) : 0 ≤ sieve U := by
  unfold sieve
  positivity

theorem z_nonneg (P : K[X]) : 0 ≤ z P := by
  unfold z
  positivity

theorem powerWeight_nonneg (P : K[X]) (e : ℕ) : 0 ≤ powerWeight P e :=
  mul_nonneg (pow_nonneg (z_nonneg P) _) (sq_nonneg _)

variable [CharP K 2]
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK

private theorem z_le_half {P : K[X]} (hi : Irreducible P) :
    z P ≤ 1/2 := by
  have hq : 2 ≤ (qK K:ℝ) := qK_cast_ge_two (K := K)
  have h : 2 ≤ (qK K:ℝ)^P.natDegree :=
    hq.trans ((le_of_eq (pow_one _).symm).trans (pow_le_pow_right₀
      (show 1 ≤ (qK K:ℝ) by linarith) hi.natDegree_pos))
  rw [z, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) h

theorem v_nonneg {P : K[X]} (hi : Irreducible P) : 0 ≤ v P := by
  have h : 0 < 1 - z P := by linarith [z_le_half hi]
  exact mul_nonneg (z_nonneg _) (pow_nonneg (inv_nonneg.mpr h.le) _)

theorem sieve_prime_power {P : K[X]} (hm : P.Monic) (hi : Irreducible P)
    {e : ℕ} (he : 0 < e) : sieve (P^e) = powerWeight P e := by
  have hq := qK_cast_pos (K := K)
  have he' : P.natDegree ≤ e * P.natDegree := Nat.le_mul_of_pos_left _ he
  have monot := Nat.pow_le_pow_right (n:=qK K) Fintype.card_pos
    (show e * P.natDegree - P.natDegree ≤ e * P.natDegree by omega)
  have hj : 0 < 1 - z P := by linarith [z_le_half hi]
  have ht : (residueUnitCount (P^e):ℝ) =
      (qK K:ℝ)^(e * P.natDegree) * (1 - z P) := by
    rw [Part48e.totient_prime_power hm hi he, Nat.cast_sub monot, Nat.cast_pow,
      Nat.cast_pow, mul_sub, mul_one]
    congr 1
    rw [z, ← div_eq_mul_inv, eq_div_iff (pow_pos hq _).ne', ← pow_add,
      Nat.sub_add_cancel he']
  have eq (t : ℝ) (ht : 0 < t) : t / (t * (1 - z P)) = (1 - z P)⁻¹ := by
    field_simp
  rw [sieve, hm.natDegree_pow, ht, eq _ (pow_pos hq _), powerWeight]
  congr 1
  rw [z, inv_pow, ← pow_mul, mul_comm P.natDegree e]

omit [CharP K 2] in
private theorem sieve_mul {A B : K[X]} (ha : A.Monic) (hb : B.Monic)
    (hc : IsCoprime A B) : sieve (A*B) = sieve A * sieve B := by
  simp only [sieve, ha.natDegree_mul hb, pow_add, residue_unit_mul ha hb hc, Nat.cast_mul,
    mul_inv_rev, mul_div_mul_comm, mul_pow]
  ring

private theorem sieve_product (D : Finset K[X]) (e : K[X] → ℕ)
    (h : ∀ P ∈ D, P.Monic ∧ Irreducible P ∧ 0 < e P) :
    sieve (∏ P ∈ D, P ^ e P) = ∏ P ∈ D, powerWeight P (e P) := by
  induction D using Finset.induction_on with
  | empty =>
    simp only [prod_empty, sieve, natDegree_one, pow_zero]
    rw [residueUnitCount, filter_true_of_mem (fun _ _ => isCoprime_one_right), card_univ,
      card_degreeLTK, natDegree_one, pow_zero]
    norm_num
  | @insert P D hP ih =>
    obtain ⟨pm, pi, pe⟩ := h P (mem_insert_self ..)
    have old Q (hQ : Q ∈ D) := h Q (mem_insert_of_mem hQ)
    have cop : IsCoprime (P ^ e P) (∏ Q ∈ D, Q ^ e Q) :=
      IsCoprime.prod_right (fun Q hQ => IsCoprime.pow_right
        (IsCoprime.pow_left (pi.coprime_iff_not_dvd.mpr (by
          intro dv
          exact hP ((monic_prime_dvd_prime_eq pm (old Q hQ).1 pi.prime
            (old Q hQ).2.1.prime dv) ▸ hQ)))))
    have hm := monic_prod_of_monic D (fun Q => Q ^ e Q)
      (fun Q hQ => (old Q hQ).1.pow _)
    rw [prod_insert hP, prod_insert hP, sieve_mul (pm.pow _) hm cop,
      sieve_prime_power pm pi pe, ih old]

/-- Exact including arbitrary multiplicities, and also U = 1. -/
theorem sieve_factor {U : K[X]} (hm : U.Monic) :
    sieve U = ∏ P ∈ irredSuppK U, powerWeight P (multK U P) := by
  have h := sieve_product (irredSuppK U) (multK U) (fun _ hp =>
    ⟨monic_of_mem_irredSuppK hp, irreducible_of_mem_irredSuppK hp,
      multK_pos_of_mem_irredSuppK hp⟩)
  rwa [← monic_eq_prod_irredSuppK hm] at h

/-- Replacing any finite set of positive exponents by the full geometric
series costs one v. No hard upper bound on the exponents is needed. -/
theorem powerWeight_sum {P : K[X]} (hi : Irreducible P)
    (E : Finset ℕ) (he : ∀ e ∈ E, 0 < e) : (∑ e ∈ E, powerWeight P e) ≤ v P := by
  have hz := z_nonneg P
  have h1 : z P < 1 := by linarith [z_le_half hi]
  have hsum := (summable_geometric_of_lt_one hz h1).sum_le_tsum
    (insert 0 E) (fun i _ => pow_nonneg hz i)
  rw [tsum_geometric_of_lt_one hz h1, sum_insert (by
    intro h; exact (lt_irrefl 0) (he 0 h)), pow_zero] at hsum
  unfold powerWeight v
  rw [← sum_mul]
  apply (mul_le_mul_of_nonneg_right (show ∑ i ∈ E, z P ^ i ≤ (1 - z P)⁻¹ - 1 by
    linarith) (sq_nonneg ((1 - z P)⁻¹))).trans
  have h : 0 < 1 - z P := by linarith
  apply le_of_eq
  field_simp
  ring

/-- On one fixed radical, exponent vectors are injective. Extending to the
independent box is an upper bound on a nonnegative sum, not an independence
assumption. -/
theorem sieve_support_sum (A D : Finset K[X])
    (ha : ∀ U ∈ A, U.Monic ∧ irredSuppK U = D)
    (hd : ∀ P ∈ D, Irreducible P) :
    (∑ U ∈ A, sieve U) ≤ ∏ P ∈ D, v P := by
  let box (P : D) := A.image (fun U => multK U P.val)
  let vec (U : K[X]) (P : D) := multK U P.val
  have ext (U : K[X]) (hu : U ∈ A) : U = ∏ P : D, P.val ^ vec U P := by
    change U = ∏ P : D, P.val ^ multK U P.val
    rw [prod_coe_sort D (fun P => P ^ multK U P)]
    have e := monic_eq_prod_irredSuppK (ha U hu).1
    rwa [(ha U hu).2] at e
  have inj : Set.InjOn vec ↑A := by
    intro U hU V hV h
    exact (ext U hU).trans (by rw [h]; exact (ext V hV).symm)
  have mem : A.image vec ⊆ Fintype.piFinset box := by
    intro w hw
    obtain ⟨U, hU, rfl⟩ := mem_image.mp hw
    exact Fintype.mem_piFinset.mpr (fun _ => mem_image_of_mem _ hU)
  calc
    _ ≤ ∑ w ∈ Fintype.piFinset box, ∏ P : D, powerWeight P.val (w P) := by
      apply sum_le_sum_of_injOn vec inj mem
      · intro U hU
        rw [sieve_factor (ha U hU).1, (ha U hU).2]
        exact le_of_eq (prod_coe_sort D (fun P => powerWeight P (multK U P))).symm
      · intro w _ _
        exact prod_nonneg fun P _ => powerWeight_nonneg P.val (w P)
    _ = ∏ P : D, ∑ e ∈ box P, powerWeight P.val e :=
      (Finset.prod_univ_sum box (fun P e => powerWeight P.val e)).symm
    _ ≤ ∏ P : D, v P.val := by
      apply prod_le_prod₀ (fun P _ => sum_nonneg (fun e _ => powerWeight_nonneg P.val e))
      intro P _
      apply powerWeight_sum (hd P.val P.property)
      intro e he
      obtain ⟨U, hU, rfl⟩ := mem_image.mp he
      exact multK_pos_of_mem_irredSuppK (by rw [(ha U hU).2]; exact P.property)
    _ = _ := prod_coe_sort D v

/-- A secant estimate that keeps the coefficient of log(L/t) exactly 1. -/
theorem chord {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1 / 2) :
    ((1 - s)⁻¹)^3 ≤ 1 + 14 * s := by
  have p : 0 < 1 - s := by linarith
  have h : 0 ≤ s * (1 - 2 * s) * (11 - 17 * s + 7 * s^2) := by
    exact mul_nonneg (mul_nonneg hs (by linarith)) (by nlinarith [sq_nonneg s])
  rw [inv_pow, ← one_div, div_le_iff₀ (pow_pos p _)]
  linarith

/-- Uniformly for any subset of one degree, including a tied degree block. -/
theorem v_layer (D : Finset K[X]) {j : ℕ} (hj : 0 < j)
    (hd : ∀ P ∈ D, P.Monic ∧ Irreducible P ∧ P.natDegree = j) :
    (j:ℝ) * (∑ P ∈ D, v P) ≤ 1 + 14 * (1/2:ℝ)^j := by
  have hi : D ⊆ monicIrredFinsetK K j := by
    intro P hP
    exact mem_monicIrredFinsetK.mpr ⟨(hd P hP).1, (hd P hP).2.2, (hd P hP).2.1⟩
  have hc : (j:ℝ) * D.card ≤ (qK K:ℝ)^j := by
    have he : j * D.card ≤ qK K ^ j :=
      (Nat.mul_le_mul_left j (card_le_card hi)).trans (Iq_upper_bound (K := K) hj)
    exact_mod_cast he
  let s := ((qK K:ℝ)^j)⁻¹
  have hq := qK_cast_ge_two (K:=K)
  have hqj := pow_pos (qK_cast_pos (K:=K)) j
  have hs : 0 ≤ s := (inv_pos.mpr hqj).le
  have hh : s ≤ (1/2:ℝ)^j := by
    rw [one_div, inv_pow]
    exact (inv_le_inv₀ hqj (by positivity : 0 < (2:ℝ)^j)).mpr
      (pow_le_pow_left₀ (by norm_num) hq j)
  have hl : (1/2:ℝ)^j ≤ 1/2 :=
    (pow_le_pow_of_le_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num) hj).trans_eq (pow_one _)
  have h : 0 ≤ ((1 - s)⁻¹)^3 := by
    have : 0 < 1 - s := by linarith
    positivity
  have eq (P : K[X]) (hp : P ∈ D) : v P = s * ((1 - s)⁻¹)^3 := by
    simp only [v, z, (hd P hp).2.2, s]
  rw [sum_congr rfl eq, sum_const, nsmul_eq_mul, ← mul_assoc]
  apply (mul_le_mul_of_nonneg_right hc (mul_nonneg hs h)).trans
  rw [← mul_assoc, show (qK K:ℝ)^j * s = 1 from mul_inv_cancel₀ hqj.ne', one_mul]
  exact (chord hs (hh.trans hl)).trans (by linarith)

private theorem half_geo (E : Finset ℕ) (he : ∀ j ∈ E, 0 < j) :
    (∑ j ∈ E, (1/2:ℝ)^j) ≤ 1 := by
  have hz : 0 ≤ (1/2:ℝ) := by norm_num
  have h1 : (1/2:ℝ) < 1 := by norm_num
  have h := (summable_geometric_of_lt_one hz h1).sum_le_tsum
    (insert 0 E) (fun i _ => pow_nonneg hz i)
  rw [tsum_geometric_of_lt_one hz h1, sum_insert (by
    intro h; exact (lt_irrefl 0) (he 0 h)), pow_zero] at h
  linarith

theorem v_tail (D : Finset K[X]) {t L : ℕ} (ht : 0 < t) (htL : t ≤ L)
    {Y : ℝ} (hy : (L:ℝ) ≤ Y)
    (hd : ∀ P ∈ D, P.Monic ∧ Irreducible P ∧ t ≤ P.natDegree ∧ P.natDegree ≤ L) :
    (∑ P ∈ D, v P) ≤ Real.log (Y / t) + 15 := by
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  have hn : (L:ℝ) ≤ (t:ℝ) * (Y / t) := by rwa [mul_div_cancel₀ _ ht'.ne']
  have hj (j) (hj : j ∈ Ico t (L+1)) : 0 < j := ht.trans_le (mem_Ico.mp hj).1
  have hdeg (P : K[X]) (hp : P ∈ D) : P.natDegree ∈ Ico t (L+1) :=
    mem_Ico.mpr ⟨(hd P hp).2.2.1, (hd P hp).2.2.2.trans_lt (Nat.lt_succ_self _)⟩
  rw [← sum_fiberwise_of_maps_to hdeg v]
  calc
    _ ≤ ∑ j ∈ Ico t (L+1), (1/(j:ℝ) + 14 * (1/2:ℝ)^j) := by
      apply sum_le_sum
      intro j h
      have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj j h
      have lj := v_layer (D.filter (fun P => P.natDegree = j)) (hj j h)
        (fun P hP => ⟨(hd P (mem_filter.mp hP).1).1, (hd P (mem_filter.mp hP).1).2.1,
          (mem_filter.mp hP).2⟩)
      apply le_of_mul_le_mul_left _ (by linarith : 0 < (j:ℝ))
      rw [mul_add, mul_div_cancel₀ _ (by linarith : (j:ℝ) ≠ 0)]
      exact lj.trans (add_le_add le_rfl (le_mul_of_one_le_left (by positivity) hj'))
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum]
      have hh := harmonic_bound ht htL hn
      unfold harmonic at hh
      linarith [half_geo _ hj]

/-- Keeping the sharp leading coefficient is what makes three factors suffice. -/
theorem euler_tail (D : Finset K[X]) {t L : ℕ} (ht : 0 < t) (htL : t ≤ L)
    {Y : ℝ} (hy : (L:ℝ) ≤ Y)
    (hd : ∀ P ∈ D, P.Monic ∧ Irreducible P ∧ t ≤ P.natDegree ∧ P.natDegree ≤ L) :
    (∏ P ∈ D, (1 + 2 * v P)) ≤ Real.exp 30 * (Y / t)^2 := by
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  have hy' : 0 < Y := lt_of_lt_of_le (by exact_mod_cast ht.trans_le htL) hy
  calc
    _ ≤ ∏ P ∈ D, Real.exp (2 * v P) := by
      apply prod_le_prod₀
      · intro P hp
        have := v_nonneg (hd P hp).2.1
        positivity
      · intro P _
        rw [add_comm]
        exact Real.add_one_le_exp _
    _ ≤ Real.exp (30 + 2 * Real.log (Y / t)) := by
      rw [← Real.exp_sum, ← mul_sum, Real.exp_le_exp]
      linarith [v_tail D ht htL hy hd]
    _ = _ := by
      rw [Real.exp_add, two_mul, Real.exp_add, Real.exp_log (by positivity), pow_two]

/-- One choice at equal degrees. Erasure is of a prime, never its entire
degree slice. The value at the empty set is immaterial. -/
def first (S : Finset K[X]) : K[X] :=
  if h : S.Nonempty then (S.exists_min_image natDegree h).choose else 0

omit [Fintype K] [CharP K 2] in
theorem first_spec {S : Finset K[X]} (hs : S.Nonempty) :
    first S ∈ S ∧ ∀ P ∈ S, (first S).natDegree ≤ P.natDegree := by
  rw [first, dite_eq_left hs]
  exact (S.exists_min_image natDegree hs).choose_spec

/-- Pay d/Y for up to k least distinct primes. Every remaining difference
is expanded at unit costs for the two translations. -/
def budget (Y : ℝ) : ℕ → Finset K[X] → ℝ
  | 0, S => 2 ^ S.card
  | k+1, S => if S = ∅ then 1 else
      (first S).natDegree / Y * budget Y k (S.erase (first S))

omit [Fintype K] [CharP K 2] in
theorem budget_nonneg {Y : ℝ} (hy : 0 < Y) (k : ℕ) (S : Finset K[X]) :
    0 ≤ budget Y k S := by
  induction k generalizing S with
  | zero => rw [budget]; positivity
  | succ k ih =>
    rw [budget]
    split
    · exact zero_le_one
    · exact mul_nonneg (by positivity) (ih _)

def w (Y : ℝ) (P : K[X]) : ℝ := (P.natDegree:ℝ) / Y * v P

def high (D : Finset K[X]) (P : K[X]) := D.filter (fun Q => P.natDegree ≤ Q.natDegree)

def low (D : Finset K[X]) (P : K[X]) := D.filter (fun Q => Q.natDegree ≤ P.natDegree)

def mass (Y : ℝ) (k : ℕ) (D : Finset K[X]) :=
  ∑ S ∈ D.powerset, budget Y k S * ∏ P ∈ S, v P

private theorem w_nonneg {Y : ℝ} (hy : 0 < Y) {P : K[X]} (hp : Irreducible P) :
    0 ≤ w Y P := mul_nonneg (by positivity) (v_nonneg hp)

omit [CharP K 2] in
theorem mass_zero (Y : ℝ) (D : Finset K[X]) :
    mass Y 0 D = ∏ P ∈ D, (1 + 2 * v P) := by
  unfold mass
  rw [prod_one_add]
  apply sum_congr rfl
  intro S _
  rw [budget, prod_mul_distrib, prod_const]

/-- Erasing the first prime injects the corresponding fibre into the
powerset of the closed high-degree tail. The enlargement deliberately
allows a previously selected prime again, only on the upper-bound side. -/
theorem mass_step {Y : ℝ} (hy : 0 < Y) (k : ℕ) {D E : Finset K[X]}
    (hd : ∀ P ∈ D, Irreducible P) (he : E ⊆ D) :
    mass Y (k+1) E ≤ 1 + ∑ P ∈ E, w Y P * mass Y k (high D P) := by
  have h0 : (∅ : Finset K[X]) ∈ E.powerset := mem_powerset.mpr (empty_subset _)
  let B := E.powerset.erase ∅
  have hs (S) (h : S ∈ B) : S.Nonempty ∧ S ⊆ E :=
    ⟨nonempty_iff_ne_empty.mpr (mem_erase.mp h).1,
      mem_powerset.mp (mem_erase.mp h).2⟩
  have hm (S) (h : S ∈ B) : first S ∈ E := (hs S h).2 (first_spec (hs S h).1).1
  unfold mass
  rw [← add_sum_erase _ _ h0, budget, ite_eq_left rfl, prod_empty, mul_one,
    ← sum_fiberwise_of_maps_to hm]
  apply add_le_add le_rfl
  apply sum_le_sum
  intro P hp
  rw [mul_sum]
  let A := B.filter (fun S => first S = P)
  have member (S) (h : S ∈ A) : P ∈ S := by
    rw [← (mem_filter.mp h).2]
    exact (first_spec (hs S (mem_filter.mp h).1).1).1
  have inj : Set.InjOn (fun S : Finset K[X] => S.erase P) ↑A := by
    intro S hS R hR h
    exact (insert_erase (member S hS)).symm.trans
      ((congrArg (insert P) h).trans (insert_erase (member R hR)))
  have into : A.image (fun S => S.erase P) ⊆ (high D P).powerset := by
    intro R hR
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hR
    obtain ⟨a,b⟩ := mem_filter.mp hS
    apply mem_powerset.mpr
    intro Q hQ
    have hQS := mem_of_mem_erase hQ
    exact mem_filter.mpr ⟨he ((hs S a).2 hQS), b ▸ (first_spec (hs S a).1).2 Q hQS⟩
  apply sum_le_sum_of_injOn _ inj into
  · intro S h
    have hSP := member S h
    rw [budget, ite_eq_right (hs S (mem_filter.mp h).1).1.ne_empty, (mem_filter.mp h).2,
      ← mul_prod_erase _ _ hSP, w]
    exact le_of_eq (by ring)
  · intro R hR _
    exact mul_nonneg (w_nonneg hy (hd P (he hp)))
      (mul_nonneg (budget_nonneg hy _ _) (prod_nonneg fun Q hQ =>
        v_nonneg (hd Q (mem_filter.mp ((mem_powerset.mp hR) hQ)).1)))

/-- Full initial segments cost at most 8L/Y; the same estimate holds for
arbitrary subfamilies. -/
theorem w_low {Y : ℝ} (hy : 0 < Y) (D : Finset K[X]) (L : ℕ)
    (hd : ∀ P ∈ D, P.Monic ∧ Irreducible P ∧ P.natDegree ≤ L) :
    (∑ P ∈ D, w Y P) ≤ 8 * L / Y := by
  have him (P : K[X]) (hp : P ∈ D) : P.natDegree ∈ Ico 1 (L+1) :=
    mem_Ico.mpr ⟨(hd P hp).2.1.natDegree_pos, (hd P hp).2.2.trans_lt (Nat.lt_succ_self _)⟩
  rw [← sum_fiberwise_of_maps_to him]
  calc
    _ ≤ ∑ _j ∈ Ico 1 (L+1), 8 / Y := by
      apply sum_le_sum
      intro j h
      have hj := (mem_Ico.mp h).1
      have hb := v_layer (D.filter (fun P => P.natDegree = j)) hj
        (fun P hp => ⟨(hd P (mem_filter.mp hp).1).1, (hd P (mem_filter.mp hp).1).2.1,
          (mem_filter.mp hp).2⟩)
      have hh : (1/2:ℝ)^j ≤ 1/2 :=
        (pow_le_pow_of_le_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num) hj).trans_eq (pow_one _)
      have eq (P) (hp : P ∈ D.filter (fun P => P.natDegree = j)) :
          w Y P = j / Y * v P := by rw [w, (mem_filter.mp hp).2]
      rw [sum_congr rfl eq, ← mul_sum, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) hy.le
    _ = _ := by rw [sum_const, Nat.card_Ico, Nat.add_sub_cancel, nsmul_eq_mul]; ring

omit [CharP K 2] [Fintype K] in
private theorem flip_tails (D : Finset K[X]) (f g : K[X] → ℝ) :
    (∑ P ∈ D, f P * ∑ Q ∈ high D P, g Q) =
      ∑ Q ∈ D, (∑ P ∈ low D Q, f P) * g Q := by
  simp only [high, low, sum_filter, mul_sum, sum_mul, mul_ite, ite_mul, mul_zero, zero_mul]
  exact sum_comm

private theorem peel {Y : ℝ} (hy : 0 < Y) (D : Finset K[X]) (k : ℕ)
    (hd : ∀ P ∈ D, Irreducible P) (f : K[X] → ℝ) (hf : ∀ P ∈ D, 0 ≤ f P) :
    (∑ P ∈ D, f P * mass Y (k+1) (high D P)) ≤
      (∑ P ∈ D, f P) + ∑ Q ∈ D, ((∑ P ∈ low D Q, f P) * w Y Q) * mass Y k (high D Q) := by
  calc
    _ ≤ ∑ P ∈ D, f P * (1 + ∑ Q ∈ high D P, w Y Q * mass Y k (high D Q)) :=
      sum_le_sum fun P hp => mul_le_mul_of_nonneg_left
        (mass_step hy k hd (filter_subset _ D)) (hf P hp)
    _ = _ := by
      simp only [mul_add, mul_one, sum_add_distrib, mul_assoc]
      rw [flip_tails]

private theorem low_square {Y : ℝ} (hy : 0 < Y) (D : Finset K[X]) {L : ℕ}
    (hd : ∀ P ∈ D, P.Monic ∧ Irreducible P ∧ P.natDegree ≤ L)
    (E : Finset K[X]) (he : E ⊆ D) (t : ℕ) (ht : ∀ Q ∈ E, Q.natDegree ≤ t) :
    (∑ Q ∈ E, (∑ P ∈ low D Q, w Y P) * w Y Q) ≤ (8 * t / Y)^2 := by
  have h (F : Finset K[X]) (hf : F ⊆ D) (hft : ∀ Q ∈ F, Q.natDegree ≤ t) :
      (∑ Q ∈ F, w Y Q) ≤ 8 * t / Y :=
    w_low hy F t (fun P hp => ⟨(hd P (hf hp)).1, (hd P (hf hp)).2.1, hft P hp⟩)
  calc
    _ ≤ ∑ Q ∈ E, (8 * t / Y) * w Y Q := by
      apply sum_le_sum
      intro Q hQ
      exact mul_le_mul_of_nonneg_right (h _ (filter_subset _ D)
        (fun P hp => (mem_filter.mp hp).2.trans (ht Q hQ)))
        (w_nonneg hy (hd Q (he hQ)).2.1)
    _ ≤ _ := by
      rw [← mul_sum, sq]
      exact mul_le_mul_of_nonneg_left (h E he ht) (by positivity)

/-- The upper tail loses (Y/t)^2 at the third degree t. The two prefixes
exactly pay (t/Y)^2, leaving the last weighted prime sum bounded by 8. -/
theorem mass_three {Y : ℝ} (hy : 0 < Y) (D : Finset K[X]) {L : ℕ} (hl : (L:ℝ) ≤ Y)
    (hd : ∀ P ∈ D, P.Monic ∧ Irreducible P ∧ P.natDegree ≤ L) :
    mass Y 3 D ≤ 73 + 512 * Real.exp 30 := by
  let f (Q : K[X]) := (∑ P ∈ low D Q, w Y P) * w Y Q
  have hi (P) (hp : P ∈ D) := (hd P hp).2.1
  have hw (P) (hp : P ∈ D) := w_nonneg hy (hi P hp)
  have hf (Q) (hq : Q ∈ D) : 0 ≤ f Q :=
    mul_nonneg (sum_nonneg (fun P hp => hw P (mem_filter.mp hp).1)) (hw Q hq)
  have hl' : 8 * (L:ℝ) / Y ≤ 8 := (div_le_iff₀ hy).mpr (by linarith)
  have h1 := (w_low hy D L hd).trans hl'
  have h2 : (∑ Q ∈ D, f Q) ≤ 64 := by
    refine (low_square hy D hd D (Subset.refl _) L (fun Q hq => (hd Q hq).2.2)).trans ?_
    nlinarith [show 0 ≤ 8 * (L:ℝ) / Y by positivity]
  have h3 : (∑ R ∈ D, ((∑ Q ∈ low D R, f Q) * w Y R) * mass Y 0 (high D R)) ≤
      512 * Real.exp 30 := by
    calc
      _ ≤ ∑ R ∈ D, 64 * Real.exp 30 * w Y R := by
        apply sum_le_sum
        intro R hr
        have ht := (hi R hr).natDegree_pos
        have ht' : 0 < (R.natDegree:ℝ) := by exact_mod_cast ht
        have he : mass Y 0 (high D R) ≤ Real.exp 30 * (Y / R.natDegree)^2 := by
          rw [mass_zero]
          apply euler_tail _ ht (hd R hr).2.2 hl
          intro P hp
          obtain ⟨hP,hdeg⟩ := mem_filter.mp hp
          exact ⟨(hd P hP).1, hi P hP, hdeg, (hd P hP).2.2⟩
        have lo : (∑ Q ∈ low D R, f Q) ≤ (8 * R.natDegree / Y)^2 :=
          low_square hy D hd (low D R) (filter_subset _ _) R.natDegree
            (fun Q hq => (mem_filter.mp hq).2)
        have nonneg : 0 ≤ ∑ Q ∈ low D R, f Q :=
          sum_nonneg (fun Q hq => hf Q (mem_filter.mp hq).1)
        calc
          _ ≤ ((∑ Q ∈ low D R, f Q) * w Y R) * (Real.exp 30 * (Y / R.natDegree)^2) :=
            mul_le_mul_of_nonneg_left he (mul_nonneg nonneg (hw R hr))
          _ ≤ ((8 * R.natDegree / Y)^2 * w Y R) * (Real.exp 30 * (Y / R.natDegree)^2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right lo (hw R hr)) (by positivity)
          _ = _ := by field_simp; ring
      _ ≤ _ := by
        rw [← mul_sum]
        apply (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 64 * Real.exp 30)).trans
        exact le_of_eq (by ring)
  have e2 := (peel hy D 0 hi f hf).trans (add_le_add h2 h3)
  have e1 := (peel hy D 1 hi (w Y) hw).trans (add_le_add h1 e2)
  exact (mass_step hy 2 hi (Subset.refl D)).trans ((add_le_add le_rfl e1).trans (by linarith))

/-- The least-three majorant on the actual arithmetic input. No squarefree
restriction, no dependence on the number of admissible cofactors, and no
coefficient involving log Y. -/
theorem sieve_three {Y : ℝ} (hy : 0 < Y) (A : Finset K[X]) {L : ℕ} (hl : (L:ℝ) ≤ Y)
    (hm : ∀ U ∈ A, U.Monic)
    (hs : ∀ U ∈ A, ∀ P ∈ irredSuppK U, P.natDegree ≤ L) :
    (∑ U ∈ A, sieve U * budget Y 3 (irredSuppK U)) ≤ 73 + 512 * Real.exp 30 := by
  let D := A.biUnion irredSuppK
  have hd (P : K[X]) (hp : P ∈ D) : P.Monic ∧ Irreducible P ∧ P.natDegree ≤ L := by
    obtain ⟨U,hU,hP⟩ := mem_biUnion.mp hp
    exact ⟨monic_of_mem_irredSuppK hP, irreducible_of_mem_irredSuppK hP, hs U hU P hP⟩
  have h (U : K[X]) (hu : U ∈ A) : irredSuppK U ∈ D.powerset :=
    mem_powerset.mpr (fun _ hp => mem_biUnion.mpr ⟨U,hu,hp⟩)
  rw [← sum_fiberwise_of_maps_to h]
  refine le_trans ?_ (mass_three hy D hl hd)
  unfold mass
  apply sum_le_sum
  intro S hS
  let B := A.filter (fun U => irredSuppK U = S)
  have hB (U) (hu : U ∈ B) := And.intro (hm U (mem_filter.mp hu).1) (mem_filter.mp hu).2
  have eq (U) (hu : U ∈ B) : sieve U * budget Y 3 (irredSuppK U) =
      budget Y 3 S * sieve U := by rw [(hB U hu).2, mul_comm]
  rw [sum_congr rfl eq, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (sieve_support_sum B S hB
    (fun P hp => (hd P (mem_powerset.mp hS hp)).2.1)) (budget_nonneg hy _ _)

/-- Case 1 profile bound averaged against the actual totient weight. This
version displays the precise difference-norm input for the smooth kernel.
It does not assume a bound for a *sum* over the arithmetic weights. -/
theorem sieve_profiles (Kmax : ℕ) {a n : ℕ} (ha : 0 < a) (han : a ≤ n)
    {x : ℝ} (hx : 20000 < x) (hax : (n:ℝ) ≤ a * x)
    {Y : ℝ} (hy : 0 < Y) (A : Finset K[X]) {L : ℕ} (hl : (L:ℝ) ≤ Y)
    (hm : ∀ U ∈ A, U.Monic) (hu : ∀ U ∈ A, 5 * U.natDegree ≤ 2 * n)
    (hs : ∀ U ∈ A, ∀ P ∈ irredSuppK U, P.natDegree ≤ L)
    {C : ℝ} (hc : 0 ≤ C)
    (henergy : ∀ U ∈ A, (∑ i ∈ range (n - U.natDegree + 1), (profile x n U i)^2) ≤
      (n:ℝ) * (C * budget Y 3 (irredSuppK U))^2 / x^3) :
    (n:ℝ) * (∑ U ∈ A, sieve U * (∑ k ∈ range Kmax,
      exactLayer (Ico a (n+1)) (k+2) (n-U.natDegree) (fun d => |cube univ d (profile x n U) 0|))) ≤
    ((1000/27 * Real.exp (3 * Real.sqrt 2)) * Real.sqrt (1 + Real.log x) * C /
      x ^ smoothCollarExponent) * (73 + 512 * Real.exp 30) := by
  have hx' : 0 < x := by linarith
  have hh : 0 ≤ 1 + Real.log x := by linarith [Real.log_nonneg (by linarith : 1 ≤ x)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (sieve_three hy A hl hm hs) (by positivity))
  rw [mul_sum, mul_sum]
  apply sum_le_sum
  intro U hU
  have h := profile_normalized Kmax ha han hx hax (hm U hU) (hu U hU) (sq_nonneg _) (henergy U hU)
  rw [Real.sqrt_mul hh, Real.sqrt_sq (mul_nonneg hc (budget_nonneg hy _ _))] at h
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left h (sieve_nonneg U)).trans
  exact le_of_eq (by ring)

end

end SuperPolyChar2.Part63.S86.ThreeSmallest
