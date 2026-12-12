import SuperPolyChar2.Part36b1bRarePairsAndDivisors
import SuperPolyChar2.Part45nSquarefullCount
import SuperPolyChar2.Part34a1SquareDivisorReduction

/-! # Binary exceptional fibres: divisor and squarefull costs

Uniform bounds for all nonzero polynomials of degree at most a fixed
multiple of n. The squarefull tail is integral and works on either the
monic layer or the entire vector space, including the zero polynomial.
-/
namespace SuperPolyChar2.Part58BExceptionDivisors

open Polynomial Finset Filter
open Char2Chowla.Part27a1 Char2Chowla.Part27a3A Char2Chowla.Part27b1A
open Char2Chowla.Part27b2A Part36b1b
open scoped Classical

private abbrev F := ZMod 2

private theorem binary_monic {p : F[X]} (hp : p ≠ 0) : p.Monic := by
  have hx : ∀ v : F, v = 0 ∨ v = 1 := by decide
  exact (hx p.leadingCoeff).resolve_left (leadingCoeff_ne_zero.mpr hp)

/-- No hidden multiplicative constant: choose an arbitrarily small
exponential budget after fixing the linear degree bound. -/
theorem divisor_count_subexponential (C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p : F[X], p ≠ 0 → p.natDegree ≤ C * n →
      ((monicDivisorsK p).card : ℝ) ≤ (2 : ℝ) ^ (ε * n) := by
  obtain ⟨B, _, hB⟩ := tauK_le_const_mul_rpow (K := F)
    (ε := (ε / 2) / ((C : ℝ) + 1)) (by positivity)
  have hlim := tendsto_pow_atTop_atTop_of_one_lt
    (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (by positivity : 0 < ε / 2))
  filter_upwards [hlim.eventually (eventually_ge_atTop B)] with n hn
  intro p hp hd
  have ht := hB p (binary_monic hp)
  simp only [qK, F, ZMod.card, Nat.cast_ofNat] at ht
  have hh : (p.natDegree : ℝ) ≤ ((C : ℝ) + 1) * n := by
    exact_mod_cast hd.trans (Nat.mul_le_mul_right n (Nat.le_succ C))
  have he : (ε / 2) / ((C : ℝ) + 1) * p.natDegree ≤ ε / 2 * n := by
    apply (mul_le_mul_of_nonneg_left hh (by positivity :
      0 ≤ (ε / 2) / ((C : ℝ) + 1))).trans_eq
    field_simp
  change B ≤ ((2 : ℝ) ^ (ε / 2)) ^ n at hn
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)] at hn
  refine ht.trans ((mul_le_mul hn
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) he)
      (by positivity) (by positivity)).trans_eq ?_)
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 1
  ring

/-- Integer form for a uniform divisor cap in finite incidence counts. -/
theorem divisor_count_subexponential_nat (C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p : F[X], p ≠ 0 → p.natDegree ≤ C * n →
      (monicDivisorsK p).card ≤ ⌊(2 : ℝ) ^ (ε * n)⌋₊ := by
  filter_upwards [divisor_count_subexponential C hε] with n hn
  exact fun p hp hd => Nat.le_floor (hn p hp hd)

/-- Each distinct prime gives at least two choices of divisor exponent. -/
theorem orbit_choices_le_divisors {p : F[X]} (hp : p ≠ 0) :
    2 ^ (irredSuppK p).card ≤ (monicDivisorsK p).card := by
  rw [card_monicDivisorsK_eq_prod (binary_monic hp)]
  calc
    _ = ∏ _ ∈ irredSuppK p, 2 := by simp
    _ ≤ _ := Finset.prod_le_prod fun _ h => Nat.succ_le_succ (multK_pos_of_mem_irredSuppK h)

/-- Any fixed number of colours per irreducible orbit also costs only
a subexponential factor. -/
theorem orbit_count_subexponential (C A : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p : F[X], p ≠ 0 → p.natDegree ≤ C * n →
      (A : ℝ) ^ (irredSuppK p).card ≤ (2 : ℝ) ^ (ε * n) := by
  filter_upwards [divisor_count_subexponential C
    (ε := ε / ((A : ℝ) + 1)) (by positivity)] with n hn
  intro p hp hd
  have hA : (A : ℝ) ≤ 2 ^ (A + 1) := by
    exact_mod_cast (Nat.le_succ A).trans (Nat.lt_two_pow_self.le)
  have hD : (2 : ℝ) ^ (irredSuppK p).card ≤ ((monicDivisorsK p).card : ℝ) := by
    exact_mod_cast orbit_choices_le_divisors hp
  refine (pow_le_pow_left₀ (by positivity) hA (irredSuppK p).card).trans ?_
  rw [← pow_mul, mul_comm, pow_mul]
  refine (pow_le_pow_left₀ (by positivity) (hD.trans (hn p hp hd)) (A + 1)).trans_eq ?_
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  push_cast
  field_simp

/-- Exact-degree bound, without a factor growing in r. -/
theorem powerful_count (S : Finset F[X]) {r : ℕ}
    (hs : ∀ p ∈ S, p.natDegree = r ∧ sqfullPartK p = p) :
    S.card ≤ 2 * 2 ^ (r / 2) := by
  have h := Part45n.count_square_cube_products S (D := r) (fun p hp => by
    obtain ⟨d, e⟩ := hs p hp
    obtain ⟨a, b, ha, hb, hab⟩ := Part45n.square_cube_representation p
    exact ⟨d, a, b, ha, hb, e.symm.trans hab⟩)
  simpa only [qK, F, ZMod.card] using h

/-- Version stated directly with the multiplicity criterion, including
the constant polynomial 1 at degree zero. -/
theorem powerful_count_of_mult (S : Finset F[X]) {r : ℕ}
    (hs : ∀ p ∈ S, p ≠ 0 ∧ p.natDegree = r ∧ ∀ P ∈ irredSuppK p, 2 ≤ multK p P) :
    S.card ≤ 2 * 2 ^ (r / 2) := by
  apply powerful_count
  intro p hp
  obtain ⟨h, d, e⟩ := hs p hp
  refine ⟨d, ?_⟩
  have hfilter : (irredSuppK p).filter (fun P => 2 ≤ multK p P) = irredSuppK p :=
    filter_eq_self.mpr e
  rw [sqfullPartK, hfilter]
  exact (monic_eq_prod_irredSuppK (binary_monic h)).symm

private theorem powerful_dvd (p : F[X]) : sqfullPartK p ∣ p := by
  by_cases h : p = 0
  · rw [h]
    exact dvd_zero _
  exact ⟨sqfreePartK p, (monic_eq_sqfreePartK_mul_sqfullPartK (binary_monic h)).trans
    (mul_comm _ _)⟩

private theorem powerful_degree (p : F[X]) : (sqfullPartK p).natDegree ≤ p.natDegree := by
  by_cases h : p = 0
  · simp [h, sqfullPartK, irredSuppK]
  exact natDegree_le_of_dvd (powerful_dvd p) h

section Population

variable {α : Type*} (s : Finset α) (f : α → F[X]) (N : ℕ)
    (hdeg : ∀ x ∈ s, (f x).natDegree ≤ N)
    (hdvd : ∀ D : F[X], D.Monic → D.natDegree ≤ N →
      (s.filter (fun x => D ∣ f x)).card ≤ 2 ^ (N - D.natDegree))

include hdeg hdvd in
private theorem shell_bound (k : ℕ) :
    (s.filter (fun x => (sqfullPartK (f x)).natDegree = k)).card *
      2 ^ ((k + 1) / 2) ≤ 2 * 2 ^ N := by
  classical
  let S := s.filter (fun x => (sqfullPartK (f x)).natDegree = k)
  let T := S.image (fun x => sqfullPartK (f x))
  change S.card * _ ≤ _
  by_cases hk : k ≤ N
  · have hT : ∀ D ∈ T, D.natDegree = k ∧
        ∃ a b : F[X], a.Monic ∧ b.Monic ∧ D = a ^ 2 * b ^ 3 := by
      intro D hD
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hD
      exact ⟨(mem_filter.mp hx).2, Part45n.square_cube_representation _⟩
    have hsize : T.card ≤ 2 * 2 ^ (k / 2) := by
      simpa only [qK, F, ZMod.card] using Part45n.count_square_cube_products T hT
    have hcover : S ⊆ T.biUnion (fun D => s.filter (fun x => D ∣ f x)) := by
      intro x hx
      exact mem_biUnion.mpr ⟨sqfullPartK (f x), mem_image_of_mem _ hx,
        mem_filter.mpr ⟨(mem_filter.mp hx).1, powerful_dvd _⟩⟩
    have hsum : S.card ≤ (2 * 2 ^ (k / 2)) * 2 ^ (N - k) := by
      calc
        _ ≤ ∑ D ∈ T, (s.filter (fun x => D ∣ f x)).card :=
          (card_le_card hcover).trans card_biUnion_le
        _ ≤ ∑ _ ∈ T, 2 ^ (N - k) := by
          apply sum_le_sum
          intro D hD
          obtain ⟨d, a, b, ha, hb, e⟩ := hT D hD
          have hm : D.Monic := e.symm ▸ (ha.pow 2).mul (hb.pow 3)
          simpa only [d] using hdvd D hm (d.le.trans hk)
        _ ≤ _ := by
          rw [sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right _ hsize
    apply (Nat.mul_le_mul_right _ hsum).trans_eq
    rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add, show
      k / 2 + (N - k + (k + 1) / 2) = N by omega]
  · have hz : S = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨hx', d⟩ := mem_filter.mp hx
      exact hk (d ▸ (powerful_degree (f x)).trans (hdeg x hx'))
    simp [hz]

include hdeg hdvd in
/-- A two-step geometric sum. No cardinality assumption is needed beyond
the local divisibility caps, and no loss polynomial in N enters the bound. -/
theorem powerful_tail (r : ℕ) :
    (s.filter (fun x => r ≤ (sqfullPartK (f x)).natDegree)).card *
      2 ^ ((r + 1) / 2) ≤ 8 * 2 ^ N := by
  classical
  let T (k : ℕ) := s.filter (fun x => k ≤ (sqfullPartK (f x)).natDegree)
  let L (k : ℕ) := s.filter (fun x => (sqfullPartK (f x)).natDegree = k)
  have split (k : ℕ) : (T k).card ≤ (L k).card + (T (k + 1)).card := by
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro x hx
    obtain ⟨hs, h⟩ := mem_filter.mp hx
    rcases h.eq_or_lt with e | e
    · exact mem_union_left _ (mem_filter.mpr ⟨hs, e.symm⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hs, e⟩)
  have H (m k : ℕ) (hm : N < k + m) : (T k).card * 2 ^ ((k + 1) / 2) ≤ 8 * 2 ^ N := by
    induction m generalizing k with
    | zero =>
      have hz : T k = ∅ := by
        apply eq_empty_of_forall_notMem
        intro x hx
        obtain ⟨hs, h⟩ := mem_filter.mp hx
        have := h.trans ((powerful_degree (f x)).trans (hdeg x hs))
        omega
      simp [hz]
    | succ m ih =>
      have h2 := ih (k + 2) (by omega)
      rw [show (k + 2 + 1) / 2 = (k + 1) / 2 + 1 by omega, pow_succ, ← mul_assoc] at h2
      have h0 : (L k).card * 2 ^ ((k + 1) / 2) ≤ 2 * 2 ^ N :=
        shell_bound s f N hdeg hdvd k
      have h1 : (L (k+1)).card * 2 ^ ((k + 1) / 2) ≤ 2 * 2 ^ N :=
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2)
          (show (k + 1) / 2 ≤ (k + 1 + 1) / 2 by omega))).trans
          (shell_bound s f N hdeg hdvd (k+1))
      have ht := Nat.mul_le_mul_right (2 ^ ((k + 1) / 2))
        ((split k).trans (Nat.add_le_add_left (split (k + 1)) _))
      rw [add_mul, add_mul, show k + 1 + 1 = k + 2 by omega] at ht
      omega
  exact H (N + 1) r (by omega)

end Population

/-- The uniform monic layer, cardinality 2^N. -/
theorem powerful_tail_monic (N r : ℕ) :
    letI : Fintype (MonicDegK F N) := fintypeMonicDegK F N
    (univ.filter (fun p : MonicDegK F N => r ≤ (sqfullPartK p.val).natDegree)).card *
      2 ^ ((r + 1) / 2) ≤ 8 * 2 ^ N := by
  let _ : Fintype (MonicDegK F N) := fintypeMonicDegK F N
  refine powerful_tail univ (fun p : MonicDegK F N => p.val) N
    (fun p _ => p.property.2.le) ?_ r
  intro D hm hd
  simpa only [qK, F, ZMod.card] using (Part36b1a.card_monicDegK_dvd hm hd).le

/-- The vector space of dimension N, with the zero vector retained. -/
theorem powerful_tail_degreeLT (N r : ℕ) :
    letI : Fintype (degreeLT F N) := fintypeDegreeLTK F N
    (univ.filter (fun p : degreeLT F N => r ≤ (sqfullPartK p.val).natDegree)).card *
      2 ^ ((r + 1) / 2) ≤ 8 * 2 ^ N := by
  let _ : Fintype (degreeLT F N) := fintypeDegreeLTK F N
  refine powerful_tail univ (fun p : degreeLT F N => p.val) N ?_ ?_ r
  · intro p _
    by_cases hp : p.val = 0
    · simp [hp]
    exact ((natDegree_lt_iff_degree_lt hp).mpr (mem_degreeLT.mp p.property)).le
  · intro D hm hd
    simpa [qK, F, ZMod.card] using
      (Part33a.card_degreeLTK_ap_dvd (Q := 1) (C := 0) hm isCoprime_one_left hd).le

/-! ## Truncating a large squarefull part when all repeated primes are small -/

private theorem truncate_power {e d T m : ℕ} (he : 2 ≤ e) (hm : m < T)
    (ht : T ≤ e * d + m) :
    ∃ k, 2 ≤ k ∧ k ≤ e ∧ T ≤ k * d + m ∧ k * d + m ≤ T + 2 * d := by
  have H : ∃ k : ℕ, 2 ≤ k ∧ T ≤ k * d + m := ⟨e, he, ht⟩
  let k := Nat.find H
  obtain ⟨hk, hl⟩ := Nat.find_spec H
  refine ⟨k, hk, Nat.find_min' H ⟨he, ht⟩, hl, ?_⟩
  change 2 ≤ k at hk
  by_cases h : k = 2
  · rw [h]
    omega
  have hprev := Nat.find_min H (show k - 1 < k by omega)
  have hp : (k - 1) * d + m < T :=
    lt_of_not_ge (fun hh => hprev ⟨by omega, hh⟩)
  rw [Nat.sub_mul, one_mul] at hp
  omega

private theorem square_cube_product (s : Finset F[X]) (e : F[X] → ℕ)
    (hs : ∀ p ∈ s, p.Monic ∧ 2 ≤ e p) :
    ∃ a b : F[X], a.Monic ∧ b.Monic ∧ (∏ p ∈ s, p ^ (e p)) = a ^ 2 * b ^ 3 := by
  let u (p : F[X]) := (e p - 3 * (e p % 2)) / 2
  let v (p : F[X]) := e p % 2
  refine ⟨∏ p ∈ s, p ^ (u p), ∏ p ∈ s, p ^ (v p),
    monic_prod_of_monic _ _ (fun p hp => (hs p hp).1.pow _),
    monic_prod_of_monic _ _ (fun p hp => (hs p hp).1.pow _), ?_⟩
  rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  rw [← pow_mul, ← pow_mul, ← pow_add]
  congr 1
  have := (hs p hp).2
  dsimp only [u, v]
  omega

private theorem truncate_product (s : Finset F[X]) (e : F[X] → ℕ) (T ℓ : ℕ)
    (hs : ∀ p ∈ s, p.Monic ∧ 2 ≤ e p ∧ p.natDegree ≤ ℓ)
    (hl : T ≤ (∏ p ∈ s, p ^ (e p)).natDegree) :
    ∃ U : F[X], U ∣ (∏ p ∈ s, p ^ (e p)) ∧ T ≤ U.natDegree ∧ U.natDegree ≤ T + 2 * ℓ ∧
      ∃ a b : F[X], a.Monic ∧ b.Monic ∧ U = a ^ 2 * b ^ 3 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, one_dvd _, ?_, by simp, 1, 1, monic_one, monic_one, by simp⟩
    simpa only [prod_empty] using hl
  | @insert p s hn ih =>
    have hrest : ∀ q ∈ s, q.Monic ∧ 2 ≤ e q ∧ q.natDegree ≤ ℓ :=
      fun q hq => hs q (mem_insert_of_mem hq)
    obtain ⟨hm, he, hd⟩ := hs p (mem_insert_self ..)
    rw [prod_insert hn] at hl ⊢
    let M := ∏ q ∈ s, q ^ (e q)
    have hM : M.Monic := monic_prod_of_monic _ _ (fun q hq => (hrest q hq).1.pow _)
    by_cases hh : T ≤ M.natDegree
    · obtain ⟨U, hU, h⟩ := ih hrest hh
      exact ⟨U, dvd_mul_of_dvd_right hU _, h⟩
    rw [(hm.pow _).natDegree_mul hM, hm.natDegree_pow] at hl
    obtain ⟨k, hk, hke, hkl, hku⟩ := truncate_power he (lt_of_not_ge hh) hl
    refine ⟨p ^ k * M, mul_dvd_mul (pow_dvd_pow _ hke) dvd_rfl, ?_, ?_, ?_⟩
    · rwa [(hm.pow _).natDegree_mul hM, hm.natDegree_pow]
    · rw [(hm.pow _).natDegree_mul hM, hm.natDegree_pow]
      exact hku.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hd) _)
    · let E : F[X] → ℕ := Function.update e p k
      have hE : ∀ q ∈ insert p s, q.Monic ∧ 2 ≤ E q := by
        intro q hq
        refine ⟨(hs q hq).1, ?_⟩
        by_cases eq : q = p
        · simpa only [eq, E, Function.update_self] using hk
        · simpa only [E, Function.update_of_ne eq] using (hs q hq).2.1
      have hsq := square_cube_product (insert p s) E hE
      have same : (∏ q ∈ s, q ^ E q) = M := by
        apply prod_congr rfl
        intro q hq
        have hne : q ≠ p := fun eq => hn (eq ▸ hq)
        rw [show E q = e q by exact Function.update_of_ne hne _ _]
      rw [prod_insert hn, same, show E p = k by exact Function.update_self ..] at hsq
      exact hsq

/-- A powerful divisor in the required degree window. Allowing a partial
last prime power (but never exponent one) improves the overshoot from
three maximum prime degrees to two. Both divisibility assertions are kept
so the divisor can be used directly in a congruence or a squarefull bound. -/
theorem powerful_cutoff {p : F[X]} {T ℓ : ℕ}
    (h : T ≤ (sqfullPartK p).natDegree)
    (small : ∀ P ∈ irredSuppK p, 2 ≤ multK p P → P.natDegree ≤ ℓ) :
    ∃ U : F[X], U ∣ sqfullPartK p ∧ U ∣ p ∧ T ≤ U.natDegree ∧ U.natDegree ≤ T + 2 * ℓ ∧
      ∃ a b : F[X], a.Monic ∧ b.Monic ∧ U = a ^ 2 * b ^ 3 := by
  let s := (irredSuppK p).filter (fun P => 2 ≤ multK p P)
  have hs : ∀ P ∈ s, P.Monic ∧ 2 ≤ multK p P ∧ P.natDegree ≤ ℓ := by
    intro P hP
    obtain ⟨hm, he⟩ := mem_filter.mp hP
    exact ⟨monic_of_mem_irredSuppK hm, he, small P hm he⟩
  obtain ⟨U, hU, rest⟩ := truncate_product s (multK p) T ℓ hs h
  exact ⟨U, hU, dvd_trans hU (powerful_dvd p), rest⟩

/-- Square-cube witnesses are themselves unchanged by squarefull extraction. -/
theorem powerful_square_cube {a b : F[X]} (ha : a.Monic) (hb : b.Monic) :
    sqfullPartK (a ^ 2 * b ^ 3) = a ^ 2 * b ^ 3 := by
  let U := a ^ 2 * b ^ 3
  have hU : U.Monic := (ha.pow 2).mul (hb.pow 3)
  have h : (irredSuppK U).filter (fun P => 2 ≤ multK U P) = irredSuppK U := by
    apply filter_eq_self.mpr
    intro P hp
    have hm := multK_pos_of_mem_irredSuppK hp
    have E : multK U P = 2 * multK a P + 3 * multK b P := by
      unfold U
      rw [ Part34.multK_mul (ha.pow 2).ne_zero (hb.pow 3).ne_zero,
        Part34.multK_pow ha.ne_zero, Part34.multK_pow hb.ne_zero]
    omega
  change sqfullPartK U = U
  rw [sqfullPartK, h]
  exact (monic_eq_prod_irredSuppK hU).symm

/-- A restricted divisibility law up to T + 2ℓ suffices on any screened
population. N can include the loss from a bounded common divisor. Only
moduli actually dividing a member of the population need to be checked. -/
theorem powerful_cutoff_tail {α : Type*} (s : Finset α) (f : α → F[X]) (N T ℓ : ℕ)
    (hN : T + 2 * ℓ ≤ N)
    (heavy : ∀ x ∈ s, T ≤ (sqfullPartK (f x)).natDegree)
    (small : ∀ x ∈ s, ∀ P ∈ irredSuppK (f x), 2 ≤ multK (f x) P → P.natDegree ≤ ℓ)
    (hdvd : ∀ D : F[X], D.Monic → D.natDegree ≤ T + 2 * ℓ →
      (∃ x ∈ s, D ∣ f x) → (s.filter (fun x => D ∣ f x)).card ≤ 2 ^ (N - D.natDegree)) :
    s.card * 2 ^ ((T + 1) / 2) ≤ 8 * 2 ^ N := by
  classical
  have choice (x : α) (hx : x ∈ s) :
      ∃ U : F[X], U.Monic ∧ U ∣ f x ∧ T ≤ (sqfullPartK U).natDegree ∧
        U.natDegree ≤ T + 2 * ℓ := by
    obtain ⟨U, _, hd, hl, hu, a, b, ha, hb, e⟩ := powerful_cutoff (heavy x hx) (small x hx)
    subst U
    exact ⟨_, (ha.pow 2).mul (hb.pow 3), hd, by rwa [powerful_square_cube ha hb], hu⟩
  choose! g hg using choice
  have hb (x : α) (hx : x ∈ s) : (g x).natDegree ≤ N := (hg x hx).2.2.2.trans hN
  have hD (D : F[X]) (hm : D.Monic) (_ : D.natDegree ≤ N) :
      (s.filter (fun x => D ∣ g x)).card ≤ 2 ^ (N - D.natDegree) := by
    by_cases hn : (s.filter (fun x => D ∣ g x)).Nonempty
    · obtain ⟨x, hx⟩ := hn
      obtain ⟨hs, he⟩ := mem_filter.mp hx
      obtain ⟨hm', hd, _, hu⟩ := hg x hs
      apply le_trans _ (hdvd D hm ((natDegree_le_of_dvd he hm'.ne_zero).trans hu)
        ⟨x, hs, dvd_trans he hd⟩)
      apply card_le_card
      intro y hy
      obtain ⟨hys, hyd⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hys, dvd_trans hyd (hg y hys).2.1⟩
    · rw [not_nonempty_iff_eq_empty.mp hn, card_empty]
      exact Nat.zero_le _
  have h := powerful_tail s g N hb hD T
  rwa [filter_eq_self.mpr (fun x hx => (hg x hx).2.2.1)] at h

end SuperPolyChar2.Part58BExceptionDivisors

#print axioms SuperPolyChar2.Part58BExceptionDivisors.divisor_count_subexponential
#print axioms SuperPolyChar2.Part58BExceptionDivisors.divisor_count_subexponential_nat
#print axioms SuperPolyChar2.Part58BExceptionDivisors.orbit_count_subexponential
#print axioms SuperPolyChar2.Part58BExceptionDivisors.powerful_count_of_mult
#print axioms SuperPolyChar2.Part58BExceptionDivisors.powerful_tail
#print axioms SuperPolyChar2.Part58BExceptionDivisors.powerful_tail_monic
#print axioms SuperPolyChar2.Part58BExceptionDivisors.powerful_tail_degreeLT
#print axioms SuperPolyChar2.Part58BExceptionDivisors.powerful_cutoff
#print axioms SuperPolyChar2.Part58BExceptionDivisors.powerful_cutoff_tail
