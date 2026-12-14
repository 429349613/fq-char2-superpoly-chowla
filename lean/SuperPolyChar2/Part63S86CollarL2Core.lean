import SuperPolyChar2.Part63S86SmoothMovingEndpoint
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Smooth-collar degree profiles: the finite heart of S80/S86

The collar in Part63 uses the *unnormalised* Mangoldt function; the
profile below is divided by n. We keep the degree tuple indexed (distinct
primes can have equal degrees). The linear-factor identity pays no
cardinality loss in weighted Cauchy. No prime equidistribution or Fourier
decay statement is assumed or asserted here.
-/

namespace SuperPolyChar2.Part63.S86

open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open SuperPolyChar2.Part36b1b SuperPolyChar2.Part46f SuperPolyChar2.Part46h1
open scoped Classical

noncomputable section

def shoulder (x : ℝ) (n d : ℕ) : ℝ :=
  halfWeight n d - s86SmoothDegreeWeight x n d

/-- The normalised odd collar, with x = 1/δ. -/
def kernel (x : ℝ) (n d : ℕ) : ℝ :=
  (shoulder x n d - shoulder x n (n-d)) / n

theorem shoulder_zero_left {x : ℝ} (hx : 20000 < x) {n d : ℕ} (hn : 0 < n)
    (hd : 100 * d ≤ 49 * n) : shoulder x n d = 0 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have h : (d : ℝ) / n ≤ 49/100 := by
    rw [div_le_iff₀ hn']
    have h' : 100 * (d : ℝ) ≤ 49 * n := by exact_mod_cast hd
    linarith
  have hh : 2 ≤ (1/2 - (d:ℝ)/n)*x := by
    calc
      (2:ℝ) ≤ 1/100 * 20000 := by norm_num
      _ ≤ _ := mul_le_mul (by linarith only [h]) hx.le (by norm_num) (by linarith only [h])
  rw [shoulder, s86SmoothDegreeWeight_eq_half_of_far _ _ _ hh, sub_self]

theorem shoulder_zero_right (x : ℝ) {n d : ℕ} (hd : n ≤ 2 * d) :
    shoulder x n d = 0 := by
  have h : (n:ℝ) ≤ 2 * d := by exact_mod_cast hd
  have hz : halfWeight n d = 0 := max_eq_left (by linarith only [h])
  rw [shoulder, s86SmoothDegreeWeight, hz, zero_mul, sub_self]

theorem kernel_zero {x : ℝ} (hx : 20000 < x) {n d : ℕ} (hn : 0 < n)
    (hd : 100 * d ≤ 49 * n ∨ 51 * n ≤ 100 * d) :
    kernel x n d = 0 := by
  unfold kernel
  rcases hd with h | h
  · rw [shoulder_zero_left hx hn h, shoulder_zero_right x (by omega : n ≤ 2 * (n - d)),
      sub_self, zero_div]
  · rw [shoulder_zero_right x (by omega : n ≤ 2 * d),
      shoulder_zero_left hx hn (by omega : 100 * (n - d) ≤ 49 * n), sub_self, zero_div]

variable {K : Type*} [Field K] [Fintype K]

/-- F_sm at integer displacement m; no squarefreeness is imposed on U. -/
def profile (x : ℝ) (n : ℕ) (U : K[X]) (m : ℕ) : ℝ :=
  ∑ a ∈ monicDivisorsK U, (muK a : ℝ) * kernel x n (m + a.natDegree)

theorem weighted_rows (w : ℕ → ℝ) {n : ℕ} {f : K[X]} (hf : f ∈ monics K n) :
    (∑ i ∈ range (n+1), w i * movingMuRow i f) =
      ∑ a ∈ monicDivisorsK f, (muK a : ℝ) * w a.natDegree := by
  have hdeg := (mem_monic_layer.mp hf).2
  have hs : ∀ a ∈ monicDegLeFinsetK K n, a.natDegree ∈ range (n+1) := by
    intro a ha
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_monicDegLeFinsetK.mp ha).2)
  have hfilter : (monicDegLeFinsetK K n).filter (· ∣ f) = monicDivisorsK f := by
    unfold monicDivisorsK
    rw [hdeg]
  rw [← hfilter, sum_filter, ← sum_fiberwise_of_maps_to hs]
  apply sum_congr rfl
  intro i hi
  have e : (monicDegLeFinsetK K n).filter (fun a => a.natDegree = i) =
      monics K i := by
    ext a
    simp only [mem_filter, mem_monicDegLeFinsetK, mem_monic_layer]
    have hi' := mem_range.mp hi
    exact ⟨fun p => ⟨p.1.1,p.2⟩, fun p => ⟨⟨p.1,by omega⟩,p.2⟩⟩
  rw [e, movingMuRow, mul_sum]
  apply sum_congr rfl
  intro a ha
  rw [(mem_monic_layer.mp ha).2]
  split <;> ring

/-- Exact connection to the S86 endpoint; the factor n is essential. -/
theorem actual_collar (x : ℝ) {n : ℕ} (hn : 0 < n) {f : K[X]}
    (hf : f ∈ monics K n) :
    movingSmoothCollar n (s86SmoothDegreeWeight x n) f = (n:ℝ) * profile x n f 0 := by
  have hrev : (∑ d ∈ range (n+1), shoulder x n d * movingMuRow (n-d) f) =
      ∑ d ∈ range (n+1), shoulder x n (n-d) * movingMuRow d f := by
    apply sum_bij (fun d _ => n-d)
    · intro d hd
      exact mem_range.mpr (by omega)
    · intro a ha b hb hab
      simp only [mem_range] at ha hb
      omega
    · intro b hb
      simp only [mem_range] at hb
      exact ⟨n-b, mem_range.mpr (by omega), by omega⟩
    · intro d hd
      have : n - (n-d) = d := by have := mem_range.mp hd; omega
      rw [this]
  change (∑ d ∈ range (n+1), shoulder x n d * (movingMuRow d f - movingMuRow (n-d) f)) = _
  simp only [profile, zero_add]
  rw [← weighted_rows (kernel x n) hf, mul_sum]
  simp_rw [mul_sub]
  rw [sum_sub_distrib, hrev, ← sum_sub_distrib]
  apply sum_congr rfl
  intro d _
  rw [← sub_mul, ← mul_assoc, kernel, mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]

/-- Away from zero on both the direct and the reversed profiles. -/
def Gap (n : ℕ) (F : ℕ → ℝ) : Prop := ∀ m, 100*m ≤ 9*n → F m = 0

theorem profile_gaps {x : ℝ} (hx : 20000 < x) {n : ℕ} (hn : 0 < n)
    {U : K[X]} (hu : U.Monic) (hs : 5 * U.natDegree ≤ 2 * n) :
    Gap n (profile x n U) ∧ Gap n (fun m => profile x n U (n - U.natDegree - m)) := by
  constructor
  · intro m hm
    apply sum_eq_zero
    intro a ha
    have hd := natDegree_le_of_dvd ((mem_monicDivisorsK hu.ne_zero).mp ha).2 hu.ne_zero
    rw [kernel_zero hx hn (Or.inl (by omega : 100 * (m + a.natDegree) ≤ 49 * n)), mul_zero]
  · intro m hm
    apply sum_eq_zero
    intro a _
    rw [kernel_zero hx hn (Or.inr (by omega :
      51 * n ≤ 100 * (n - U.natDegree - m + a.natDegree))), mul_zero]

variable {ι : Type*}

/-- Difference cube, indexed rather than a set of degrees. -/
def cube (s : Finset ι) (d : ι → ℕ) (F : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ a ∈ s.powerset, (-1:ℝ)^a.card * F (m + ∑ i ∈ a, d i)

theorem cube_insert [DecidableEq ι] {s : Finset ι} {j : ι} (hj : j ∉ s)
    (d : ι → ℕ) (F : ℕ → ℝ) (m : ℕ) :
    cube (insert j s) d F m = cube s d F m - cube s d F (m + d j) := by
  unfold cube
  rw [sum_powerset_insert hj, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro a ha
  have h : j ∉ a := notMem_mono (mem_powerset.mp ha) hj
  rw [card_insert_of_notMem h, sum_insert h, pow_succ, ← add_assoc]
  ring

/-- Inserting an index into every subcube that uses it. -/
private theorem sum_contains [DecidableEq ι] {s : Finset ι} {j : ι} (hj : j ∈ s)
    (d : ι → ℕ) (F : ℕ → ℝ) :
    (∑ a ∈ s.powerset, if j ∈ a then (-1:ℝ)^a.card * F (∑ i ∈ a, d i) else 0) =
      -cube (s.erase j) d F (d j) := by
  conv_lhs =>
    arg 1
    rw [← insert_erase hj]
  rw [sum_powerset_insert (notMem_erase _ _)]
  have hz : (∑ a ∈ (s.erase j).powerset, if j ∈ a then
      (-1:ℝ)^a.card * F (∑ i ∈ a, d i) else 0) = 0 := by
    apply sum_eq_zero
    intro a ha
    exact ite_eq_right (notMem_mono (mem_powerset.mp ha) (notMem_erase _ _))
  rw [hz, zero_add, cube, ← sum_neg_distrib]
  apply sum_congr rfl
  intro a ha
  have h : j ∉ a := notMem_mono (mem_powerset.mp ha) (notMem_erase _ _)
  rw [ite_eq_left (mem_insert_self _ _), card_insert_of_notMem h, sum_insert h, pow_succ]
  ring

def quotient (n : ℕ) (F : ℕ → ℝ) (m : ℕ) := (n:ℝ) * F m / m

theorem Gap.quotient_bound {n : ℕ} {F : ℕ → ℝ} (hF : Gap n F) (m : ℕ) :
    9 * |quotient n F m| ≤ 100 * |F m| := by
  by_cases h : 100*m ≤ 9*n
  · simp [quotient, hF m h]
  have hm : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hh : 9 * (n:ℝ) ≤ 100 * m := by exact_mod_cast (by omega : 9*n ≤ 100*m)
  rw [quotient, abs_div, abs_mul, Nat.abs_cast, Nat.abs_cast, ← mul_div_assoc,
    div_le_iff₀ hm]
  nlinarith only [mul_le_mul_of_nonneg_right hh (abs_nonneg (F m))]

/-- S80 (2.6) exactly, with the factor n cleared. -/
theorem linear_factor [DecidableEq ι] (s : Finset ι) (d : ι → ℕ) {F : ℕ → ℝ}
    (hF : F 0 = 0) (n : ℕ) :
    (n:ℝ) * cube s d F 0 =
      -∑ j ∈ s, (d j:ℝ) * cube (s.erase j) d (quotient n F) (d j) := by
  let g := quotient n F
  have hg (m : ℕ) : (n:ℝ) * F m = m * g m := by
    by_cases hm : m = 0
    · simp [hm, hF]
    exact (mul_div_cancel₀ _ (by exact_mod_cast hm : (m:ℝ) ≠ 0)).symm
  calc
    _ = ∑ a ∈ s.powerset, ∑ j ∈ s, (d j:ℝ) *
          (if j ∈ a then (-1:ℝ)^a.card * g (∑ i ∈ a, d i) else 0) := by
        rw [cube, mul_sum]
        apply sum_congr rfl
        intro a ha
        have he : s.filter (· ∈ a) = a := by
          ext i
          exact mem_filter.trans (and_iff_right_of_imp (fun h => mem_powerset.mp ha h))
        simp only [mul_ite, mul_zero, ← sum_filter, he]
        rw [zero_add, mul_left_comm, hg, ← sum_mul, Nat.cast_sum]
        ring
    _ = _ := by
        rw [sum_comm, ← sum_neg_distrib]
        apply sum_congr rfl
        intro j hj
        rw [← mul_sum, sum_contains hj, mul_neg]

/-- Pointwise weighted Cauchy: all factors d_j are removed from the
corresponding product denominator, without paying a factor |s|. -/
theorem weighted_cauchy [DecidableEq ι] (s : Finset ι) (d : ι → ℕ) {F : ℕ → ℝ} (hF : F 0 = 0)
    {n : ℕ} (hn : 0 < n) (hd : ∀ j ∈ s, 0 < d j) (hs : ∑ j ∈ s, d j ≤ n) :
    (n:ℝ) * (cube s d F 0)^2 / (∏ j ∈ s, (d j:ℝ)) ≤
      ∑ j ∈ s, (cube (s.erase j) d (quotient n F) (d j))^2 /
        (∏ i ∈ s.erase j, (d i:ℝ)) := by
  let g (j : ι) := cube (s.erase j) d (quotient n F) (d j)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs' : ∑ j ∈ s, (d j:ℝ) ≤ n := by exact_mod_cast hs
  have hp : 0 < (∏ j ∈ s, (d j:ℝ)) := prod_pos (fun j hj => by exact_mod_cast hd j hj)
  have hcs : (∑ j ∈ s, (d j:ℝ)*g j)^2 ≤ (∑ j ∈ s, (d j:ℝ)) * ∑ j ∈ s, (d j:ℝ)*(g j)^2 :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun _ _ => by positivity) (fun _ _ => by positivity)
      (fun _ _ => le_of_eq (by ring))
  have hh : (n:ℝ) * (cube s d F 0)^2 ≤ ∑ j ∈ s, (d j:ℝ)*(g j)^2 := by
    apply (mul_le_mul_iff_right₀ hn').mp
    rw [← mul_assoc, ← sq, ← mul_pow, linear_factor s d hF n, neg_sq]
    exact hcs.trans (mul_le_mul_of_nonneg_right hs' (sum_nonneg fun _ _ => by positivity))
  apply (div_le_div_of_nonneg_right hh hp.le).trans
  rw [sum_div]
  apply sum_le_sum
  intro j hj
  change (d j:ℝ) * (g j)^2 / _ ≤ (g j)^2 / _
  rw [← mul_prod_erase s (fun i => (d i:ℝ)) hj, mul_div_mul_left _ _ (by exact_mod_cast
    (hd j hj).ne' : (d j:ℝ) ≠ 0)]

/-- Adjoining one new prime is exactly one difference. No restriction
on squares inside the complementary factor U is needed. -/
theorem profile_mul_prime (x : ℝ) (n m : ℕ) {U P : K[X]} (hu : U.Monic)
    (hp : P.Monic) (hi : Irreducible P) (hc : IsCoprime P U) :
    profile x n (P*U) m = profile x n U m - profile x n U (m + P.natDegree) := by
  let W (m : ℕ) (a : K[X]) := (muK a : ℝ) * kernel x n (m + a.natDegree)
  let D := monicDivisorsK (P*U)
  let A := monicDivisorsK U
  have hnd : ¬ P ∣ U := hi.coprime_iff_not_dvd.mp hc
  have head : D.filter (fun a => ¬ P ∣ a) = A := by
    ext a
    simp only [D, A, mem_filter, mem_monicDivisorsK (hp.mul hu).ne_zero,
      mem_monicDivisorsK hu.ne_zero]
    exact ⟨fun h => ⟨h.1.1, (hi.coprime_iff_not_dvd.mpr h.2).symm.dvd_of_dvd_mul_left h.1.2⟩,
      fun h => ⟨⟨h.1, h.2.trans (dvd_mul_left _ _)⟩, fun hd => hnd (hd.trans h.2)⟩⟩
  have tail : (∑ a ∈ D.filter (fun a => P ∣ a), W m a) =
      -∑ a ∈ A, W (m + P.natDegree) a := by
    rw [← sum_neg_distrib, eq_comm]
    refine sum_nbij' (fun a => P*a) (fun a => a/P) ?_ ?_
      (fun a _ => mul_div_cancel_left₀ a hp.ne_zero) ?_ ?_
    · intro a ha
      obtain ⟨ham, had⟩ := (mem_monicDivisorsK hu.ne_zero).mp ha
      exact mem_filter.mpr ⟨(mem_monicDivisorsK (hp.mul hu).ne_zero).mpr
        ⟨hp.mul ham, mul_dvd_mul_left _ had⟩, dvd_mul_right _ _⟩
    · intro a ha
      obtain ⟨ha, b, hb⟩ := mem_filter.mp ha
      obtain ⟨ham,had⟩ := (mem_monicDivisorsK (hp.mul hu).ne_zero).mp ha
      rw [hb] at ham had
      rw [hb, mul_div_cancel_left₀ _ hp.ne_zero]
      exact (mem_monicDivisorsK hu.ne_zero).mpr ⟨hp.of_mul_monic_left ham,
        (mul_dvd_mul_iff_left hp.ne_zero).mp had⟩
    · intro a ha
      obtain ⟨b,hb⟩ := (mem_filter.mp ha).2
      rw [hb, mul_div_cancel_left₀ _ hp.ne_zero]
    · intro a ha
      obtain ⟨ham, had⟩ := (mem_monicDivisorsK hu.ne_zero).mp ha
      have cp : IsCoprime P a := hi.coprime_iff_not_dvd.mpr (fun hd => hnd (hd.trans had))
      simp only [W, muK_mul_coprime cp, muK_irreducible hi, Int.cast_mul,
        Int.cast_neg, Int.cast_one, hp.natDegree_mul ham, add_assoc]
      ring
  change (∑ a ∈ D, W m a) = (∑ a ∈ A, W m a) - ∑ a ∈ A, W (m + P.natDegree) a
  rw [← sum_filter_add_sum_filter_not D (fun a => P ∣ a) (W m), head, tail,
    add_comm, sub_eq_add_neg]

/-- S80 (2.3). For fixed U and indexed degrees the exact coefficient
is independent of the prime representatives. Repeated rough primes
are excluded explicitly by pairwise coprimality. -/
theorem profile_factor (x : ℝ) (n : ℕ) {U : K[X]} (hu : U.Monic)
    (s : Finset ι) (P : ι → K[X])
    (hp : ∀ i ∈ s, (P i).Monic ∧ Irreducible (P i) ∧ IsCoprime (P i) U)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsCoprime (P i) (P j)) (m : ℕ) :
    profile x n (U * ∏ i ∈ s, P i) m =
      cube s (fun i => (P i).natDegree) (profile x n U) m := by
  induction s using Finset.induction_on generalizing m with
  | empty => simp [cube]
  | @insert j s hj ih =>
    have hh := hp j (mem_insert_self _ _)
    have hs (i) (hi : i ∈ s) := hp i (mem_insert_of_mem hi)
    have hss : ∀ i ∈ s, ∀ k ∈ s, i ≠ k → IsCoprime (P i) (P k) :=
      fun i hi k hk => hsep i (mem_insert_of_mem hi) k (mem_insert_of_mem hk)
    have hcs : IsCoprime (P j) (∏ i ∈ s, P i) :=
      IsCoprime.prod_right (fun i hi => hsep j (mem_insert_self _ _) i
        (mem_insert_of_mem hi) (fun he => hj (he ▸ hi)))
    have hm := Polynomial.monic_prod_of_monic s P (fun i hi => (hs i hi).1)
    rw [prod_insert hj, mul_left_comm U, profile_mul_prime x n m (hu.mul hm)
      hh.1 hh.2.1 (hh.2.2.mul_right hcs), ih hs hss, ih hs hss, cube_insert hj]

theorem actual_degree_cube (x : ℝ) {n : ℕ} (hn : 0 < n) {U : K[X]} (hu : U.Monic)
    (s : Finset ι) (P : ι → K[X])
    (hp : ∀ i ∈ s, (P i).Monic ∧ Irreducible (P i) ∧ IsCoprime (P i) U)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsCoprime (P i) (P j))
    (hdeg : U.natDegree + ∑ i ∈ s, (P i).natDegree = n) :
    movingSmoothCollar n (s86SmoothDegreeWeight x n) (U * ∏ i ∈ s, P i) =
      (n:ℝ) * cube s (fun i => (P i).natDegree) (profile x n U) 0 := by
  have hm := Polynomial.monic_prod_of_monic s P (fun i hi => (hp i hi).1)
  have hf : U * ∏ i ∈ s, P i ∈ monics K n := by
    refine mem_monic_layer.mpr ⟨hu.mul hm, ?_⟩
    rw [hu.natDegree_mul hm, Polynomial.natDegree_prod_of_monic s P (fun i hi => (hp i hi).1)]
    exact hdeg
  rw [actual_collar x hn hf, profile_factor x n hu s P hp hsep]


theorem cube_map {κ : Type*} (e : κ ↪ ι) (s : Finset κ) (d : ι → ℕ) (F : ℕ → ℝ) (m : ℕ) :
    cube (s.map e) d F m = cube s (fun j => d (e j)) F m := by
  induction s using Finset.induction_on generalizing m with
  | empty => simp [cube]
  | @insert j s hj ih =>
    have he : e j ∉ s.map e := by simpa
    rw [map_insert, cube_insert he, cube_insert hj, ih, ih]

private theorem erase_index {k : ℕ} (j : Fin (k+1)) :
    (univ : Finset (Fin (k+1))).erase j = univ.map j.succAboveEmb := by
  rw [Fin.univ_succAbove k j, erase_cons]

/-- When the coordinate singled out in (2.6) is deleted, the omitted
degree becomes a free translation m. The sum is over *all* ordered
tuples and so carries the exact multiplicity k+1. -/
theorem deleted_coordinate_sum (D : Finset ℕ) (k : ℕ) (G : ℕ → ℝ) :
    (∑ d : Fin (k+1) → D, ∑ j : Fin (k+1),
      (cube (univ.erase j) (fun i => (d i).val) G (d j).val)^2 /
        (∏ i ∈ univ.erase j, ((d i).val:ℝ))) =
      ((k:ℝ)+1) * ∑ b : Fin k → D,
        (∑ m : D, (cube univ (fun i => (b i).val) G m.val)^2) /
          (∏ i, ((b i).val:ℝ)) := by
  rw [sum_comm]
  have hj (j : Fin (k+1)) :
      (∑ d : Fin (k+1) → D,
        (cube (univ.erase j) (fun i => (d i).val) G (d j).val)^2 /
          (∏ i ∈ univ.erase j, ((d i).val:ℝ))) =
      ∑ b : Fin k → D, (∑ m : D, (cube univ (fun i => (b i).val) G m.val)^2) /
          (∏ i, ((b i).val:ℝ)) := by
    rw [← Equiv.sum_comp (Fin.insertNthEquiv (fun _ => ↥D) j), Fintype.sum_prod_type, sum_comm]
    apply sum_congr rfl
    intro b _
    rw [sum_div]
    apply sum_congr rfl
    intro m _
    rw [erase_index, cube_map, prod_map]
    simp only [Fin.coe_succAboveEmb, Fin.insertNthEquiv_apply,
      Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  simp_rw [hj]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

/-- The positive degree layer E_k, with N the permitted total budget. -/
def layer (D : Finset ℕ) (k N : ℕ) (F : ℕ → ℝ) : ℝ :=
  (∑ d : Fin k → D, if (∑ i, (d i).val) ≤ N then
    (cube univ (fun i => (d i).val) F 0)^2 / (∏ i, ((d i).val:ℝ)) else 0) /
    (k.factorial:ℝ)

/-- P_k on the finite translation window D. This is no larger than
the energy extended to all integer translations by nonnegativity. -/
def translatedLayer (D : Finset ℕ) (k : ℕ) (G : ℕ → ℝ) : ℝ :=
  (∑ b : Fin k → D, (∑ m : D, (cube univ (fun i => (b i).val) G m.val)^2) /
    (∏ i, ((b i).val:ℝ))) / (k.factorial:ℝ)

/-- S80 (2.7), factorials included: n E_{k+1}(F) ≤ P_k(F̃).
No cardinality or degree multiplicity loss even on repeated-degree rows. -/
theorem layer_bound (D : Finset ℕ) (hD : ∀ m ∈ D, 0 < m) (k : ℕ)
    {n N : ℕ} (hn : 0 < n) (hN : N ≤ n) {F : ℕ → ℝ} (hF : F 0 = 0) :
    (n:ℝ) * layer D (k+1) N F ≤ translatedLayer D k (quotient n F) := by
  unfold layer translatedLayer
  rw [← mul_div_assoc, mul_sum]
  have hs : (∑ d : Fin (k+1) → D, (n:ℝ) *
      (if (∑ i, (d i).val) ≤ N then
        (cube univ (fun i => (d i).val) F 0)^2 / (∏ i, ((d i).val:ℝ)) else 0)) ≤
      ∑ d : Fin (k+1) → D, ∑ j : Fin (k+1),
        (cube (univ.erase j) (fun i => (d i).val) (quotient n F) (d j).val)^2 /
          (∏ i ∈ univ.erase j, ((d i).val:ℝ)) := by
    apply sum_le_sum
    intro d _
    split
    next h =>
      rw [← mul_div_assoc]
      exact weighted_cauchy (ι := Fin (k+1)) univ (fun i => (d i).val) hF hn
        (fun i _ => hD _ (d i).property) (h.trans hN)
    next =>
      rw [mul_zero]
      exact sum_nonneg fun _ _ => by positivity
  apply (div_le_div_of_nonneg_right hs (by positivity : (0:ℝ) ≤ (k+1).factorial)).trans
  rw [deleted_coordinate_sum, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    mul_div_mul_left _ _ (by positivity : (k:ℝ)+1 ≠ 0)]

theorem profile_layers (D : Finset ℕ) (hD : ∀ m ∈ D, 0 < m) (k : ℕ)
    {x : ℝ} (hx : 20000 < x) {n : ℕ} (hn : 0 < n)
    {U : K[X]} (hu : U.Monic) (hs : 5 * U.natDegree ≤ 2 * n) :
    let N := n - U.natDegree
    let f := profile x n U
    let g := fun m => f (N - m)
    (n:ℝ) * layer D (k+1) N f ≤ translatedLayer D k (quotient n f) ∧
    (n:ℝ) * layer D (k+1) N g ≤ translatedLayer D k (quotient n g) := by
  obtain ⟨hl,hr⟩ := profile_gaps hx hn hu hs
  exact ⟨layer_bound D hD k hn (Nat.sub_le _ _) (hl 0 (by omega)),
    layer_bound D hD k hn (Nat.sub_le _ _) (hr 0 (by omega))⟩


/-- Complementing a subset turns a translate at the omitted degree
into the reflected cube at zero. -/
theorem cube_reverse (s : Finset ι) (d : ι → ℕ) (F : ℕ → ℝ) {m N : ℕ}
    (hN : m + ∑ i ∈ s, d i = N) :
    cube s d F m = (-1:ℝ)^s.card * cube s d (fun j => F (N-j)) 0 := by
  unfold cube
  rw [mul_sum]
  refine sum_nbij' (fun a => s \ a) (fun a => s \ a)
    (fun _ _ => mem_powerset.mpr sdiff_subset) (fun _ _ => mem_powerset.mpr sdiff_subset)
    (fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h))
    (fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h)) ?_
  intro a ha
  have hs := mem_powerset.mp ha
  have hsum := sum_sdiff (f := d) hs
  have he : N - (0 + ∑ i ∈ s \ a, d i) = m + ∑ i ∈ a, d i := by omega
  have hsgn : (-1:ℝ)^s.card * (-1:ℝ)^(s \ a).card = (-1:ℝ)^a.card := by
    rw [← card_sdiff_add_card_eq_card hs, pow_add, mul_right_comm, ← sq, ← pow_mul,
      mul_comm _ 2, pow_mul, neg_sq, one_pow, one_pow, one_mul]
  dsimp only
  rw [he, ← mul_assoc, hsgn]

/-- Fixed-total layer on labelled degree tuples, with factorial normalisation. -/
def exactLayer (D : Finset ℕ) (r N : ℕ) (G : (Fin r → ℕ) → ℝ) : ℝ :=
  (∑ d : Fin r → D, if (∑ i, (d i).val) = N then
    G (fun i => (d i).val) / (∏ i, ((d i).val:ℝ)) else 0) / (r.factorial:ℝ)

private theorem omit_one_row {D : Finset ℕ} {k N : ℕ} {G : (Fin (k+1) → ℕ) → ℝ}
    {B : (Fin k → ℕ) → ℝ}
    (hB : ∀ b, 0 ≤ B b)
    (hGB : ∀ d, (∑ i, d i) = N → ∀ j : Fin (k+1), G d ≤ B (fun i => d (j.succAbove i)))
    (j : Fin (k+1)) :
    (∑ d : Fin (k+1) → D, if (∑ i, (d i).val) = N then
      G (fun i => (d i).val) / (∏ i ∈ univ.erase j, ((d i).val:ℝ)) else 0) ≤
    ∑ b : Fin k → D, if (∑ i, (b i).val) ≤ N then
      B (fun i => (b i).val) / (∏ i, ((b i).val:ℝ)) else 0 := by
  rw [← Equiv.sum_comp (Fin.insertNthEquiv (fun _ => ↥D) j), Fintype.sum_prod_type, sum_comm]
  apply sum_le_sum
  intro b _
  let v : Fin k → ℕ := fun i => (b i).val
  let u (m : D) : Fin (k+1) → ℕ := fun i => (j.insertNth (α := fun _ => ↥D) m b i).val
  have hu (m : D) (i : Fin k) : u m (j.succAbove i) = v i := by simp [u, v]
  have hsum (m : D) : (∑ i, u m i) = m.val + ∑ i, v i := by
    rw [Fin.sum_univ_succAbove _ j]
    simp only [hu]
    simp [u, v]
  have hprod (m : D) :
      (∏ i ∈ univ.erase j, (u m i:ℝ)) = ∏ i, (v i:ℝ) := by
    rw [erase_index, prod_map]
    simp only [Fin.coe_succAboveEmb, hu]
  change (∑ m : D, if (∑ i, u m i) = N then
    G (u m) / (∏ i ∈ univ.erase j, (u m i:ℝ)) else 0) ≤
    if (∑ i, v i) ≤ N then B v / (∏ i, (v i:ℝ)) else 0
  simp_rw [hsum, hprod]
  by_cases hm : ∃ m : D, m.val + ∑ i, v i = N
  · obtain ⟨m, hm⟩ := hm
    rw [sum_eq_single_of_mem m (mem_univ _)]
    · rw [ite_eq_left hm, ite_eq_left (by omega : (∑ i, v i) ≤ N)]
      have hb := hGB (u m) ((hsum m).trans hm) j
      simp only [hu] at hb
      exact div_le_div_of_nonneg_right hb (by positivity)
    · intro a _ han
      exact ite_eq_right (fun ha => han (Subtype.ext (by omega)))
  · push Not at hm
    simp only [hm, ite_false, sum_const_zero]
    split
    · exact div_nonneg (hB _) (by positivity)
    · exact le_rfl

/-- Average the identity N = ∑ d_i *before* deleting a coordinate.
This removes the extra factor r incurred by selecting a maximum. -/
theorem exactLayer_omit {D : Finset ℕ} (hD : ∀ m ∈ D, 0 < m) {k N : ℕ}
    {G : (Fin (k+1) → ℕ) → ℝ} {B : (Fin k → ℕ) → ℝ}
    (hB : ∀ b, 0 ≤ B b)
    (hGB : ∀ d, (∑ i, d i) = N → ∀ j : Fin (k+1), G d ≤ B (fun i => d (j.succAbove i))) :
    (N:ℝ) * exactLayer D (k+1) N G ≤
      (∑ b : Fin k → D, if (∑ i, (b i).val) ≤ N then
        B (fun i => (b i).val) / (∏ i, ((b i).val:ℝ)) else 0) / (k.factorial:ℝ) := by
  have hx (d : Fin (k+1) → D) :
      (N:ℝ) * (if (∑ i, (d i).val) = N then
        G (fun i => (d i).val) / (∏ i, ((d i).val:ℝ)) else 0) =
      ∑ j : Fin (k+1), if (∑ i, (d i).val) = N then
        G (fun i => (d i).val) / (∏ i ∈ univ.erase j, ((d i).val:ℝ)) else 0 := by
    by_cases hd : (∑ i, (d i).val) = N
    · simp only [hd, ite_true]
      rw [← hd, Nat.cast_sum, sum_mul]
      apply sum_congr rfl
      intro j hj
      have hj' : ((d j).val:ℝ) ≠ 0 := by exact_mod_cast (hD _ (d j).property).ne'
      rw [← mul_div_assoc, ← mul_prod_erase univ (fun i => ((d i).val:ℝ)) hj,
        mul_div_mul_left _ _ hj']
    · simp [hd]
  rw [exactLayer, ← mul_div_assoc, mul_sum]
  simp_rw [hx]
  rw [sum_comm]
  have HH := sum_le_sum (s := univ) (fun j _ => omit_one_row (D := D) hB hGB j)
  apply (div_le_div_of_nonneg_right HH (by positivity : (0:ℝ) ≤ (k+1).factorial)).trans
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul,
    mul_div_mul_left _ _ (by positivity : (((k+1 : ℕ):ℝ)) ≠ 0)]

/-- Strengthened S80 (2.5), retaining the full N and no factor k+1. -/
theorem exactLayer_cube {D : Finset ℕ} (hD : ∀ m ∈ D, 0 < m)
    (k N : ℕ) (F : ℕ → ℝ) :
    (N:ℝ) * exactLayer D (k+1) N (fun d => (cube univ d F 0)^2) ≤
      2 * (layer D k N F + layer D k N (fun j => F (N-j))) := by
  let R (m : ℕ) := F (N-m)
  let B (b : Fin k → ℕ) := 2 * ((cube univ b F 0)^2 + (cube univ b R 0)^2)
  have hB : ∀ b, 0 ≤ B b := fun _ => by unfold B; positivity
  apply (exactLayer_omit hD hB ?_).trans
  · unfold layer
    rw [← add_div, ← mul_div_assoc, ← sum_add_distrib, mul_sum]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro b _
    split
    · unfold B
      rw [← add_div, ← mul_div_assoc]
    · simp
  · intro d hd j
    let s := (univ : Finset (Fin (k+1))).erase j
    have hj : j ∉ s := notMem_erase _ _
    have he : insert j s = univ := insert_erase (mem_univ _)
    have hr := cube_reverse s d F (m := d j) (N := N)
      ((add_sum_erase _ _ (mem_univ j)).trans hd)
    have hw : cube univ d F 0 = cube s d F 0 - (-1:ℝ)^s.card * cube s d R 0 := by
      rw [← he, cube_insert hj, zero_add, hr]
    have hsig : ((-1:ℝ)^s.card * cube s d R 0)^2 = (cube s d R 0)^2 := by
      rw [mul_pow, ← pow_mul, mul_comm _ 2, pow_mul, neg_sq, one_pow, one_pow, one_mul]
    have hb : (cube univ d F 0)^2 ≤ 2 * ((cube s d F 0)^2 + (cube s d R 0)^2) := by
      rw [hw]
      nlinarith only [hsig, sq_nonneg (cube s d F 0 + (-1:ℝ)^s.card * cube s d R 0)]
    simp only [s, erase_index, cube_map, Fin.coe_succAboveEmb] at hb
    exact hb


/-- The companion unweighted bound N A_{k+1} ≤ L^k/k!. -/
theorem exactLayer_one {D : Finset ℕ} (hD : ∀ m ∈ D, 0 < m) (k N : ℕ) :
    (N:ℝ) * exactLayer D (k+1) N (fun _ => 1) ≤
      (∑ m : D, 1 / (m.val:ℝ))^k / (k.factorial:ℝ) := by
  have hh := exactLayer_omit hD (k := k) (N := N) (G := fun _ => 1) (B := fun _ => 1)
    (fun _ => zero_le_one) (fun _ _ _ => le_rfl)
  apply hh.trans
  have hp : (∑ m : D, 1 / (m.val:ℝ))^k =
      ∑ b : Fin k → D, 1 / (∏ i, ((b i).val:ℝ)) := by
    simpa only [prod_const, card_univ, Fintype.card_fin, prod_div_distrib, one_pow]
      using Fintype.prod_sum (fun (_ : Fin k) (m : D) => 1 / (m.val:ℝ))
  rw [hp]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro b _
  split
  · exact le_rfl
  · positivity

/-- Composition of the two finite reductions. In particular this bounds
the exact-degree mean square with both factors n and N recovered. -/
theorem profile_exactLayer_bound {D : Finset ℕ} (hD : ∀ m ∈ D, 0 < m)
    (k : ℕ) {x : ℝ} (hx : 20000 < x) {n : ℕ} (hn : 0 < n)
    {U : K[X]} (hu : U.Monic) (hs : 5 * U.natDegree ≤ 2 * n) :
    let N := n - U.natDegree
    let F := profile x n U
    let R := fun m => F (N-m)
    (n:ℝ) * ((N:ℝ) * exactLayer D (k+2) N (fun d => (cube univ d F 0)^2)) ≤
      2 * (translatedLayer D k (quotient n F) + translatedLayer D k (quotient n R)) := by
  obtain ⟨hl,hr⟩ := profile_layers D hD k hx hn hu hs
  have hh := exactLayer_cube hD (k+1) (n - U.natDegree) (profile x n U)
  apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (n:ℝ))).trans
  rw [mul_left_comm, mul_add]
  exact mul_le_mul_of_nonneg_left (add_le_add hl hr) (by norm_num)


/-! ## Positive triangular kernel, avoiding Fourier transform estimates

The reciprocal weight is a positive mixture of triangular kernels up to
an endpoint correction. This proves the required leading constant two
directly for translation energies, without estimating individual phases.
-/

variable {M : ℕ} [NeZero M]

def mass (f : ZMod M → ℝ) : ℝ := ∑ x, (f x)^2

def increment (d : ℕ) (f : ZMod M → ℝ) (x : ZMod M) : ℝ := f x - f (x + d)

private theorem shift_mass (f : ZMod M → ℝ) (d : ℕ) :
    (∑ x : ZMod M, (f (x + d))^2) = mass f :=
  Equiv.sum_comp (Equiv.addRight (d:ZMod M)) (fun x => (f x)^2)

theorem mass_nonneg (f : ZMod M → ℝ) : 0 ≤ mass f := sum_nonneg fun _ _ => sq_nonneg _

theorem mass_increment_le (f : ZMod M → ℝ) (d : ℕ) :
    mass (increment d f) ≤ 4 * mass f := by
  calc
    _ ≤ ∑ x : ZMod M, 2 * ((f x)^2 + (f (x + d))^2) := by
      apply sum_le_sum
      intro x _
      unfold increment
      nlinarith only [sq_nonneg (f x + f (x + d))]
    _ = _ := by rw [← mul_sum, sum_add_distrib, shift_mass, ← mass]; ring

private def pairMass (f : ZMod M → ℝ) (i j : ℕ) :=
  ∑ x : ZMod M, (f (x + i) - f (x + j))^2

private theorem pairMass_eq (f : ZMod M → ℝ) {i j : ℕ} (h : i ≤ j) :
    pairMass f i j = mass (increment (j-i) f) := by
  unfold pairMass mass increment
  rw [← Equiv.sum_comp (Equiv.addRight (i : ZMod M))
    (fun x : ZMod M => (f x - f (x + ↑(j-i)))^2)]
  simp only [Equiv.coe_addRight, Nat.cast_sub h, add_assoc, add_sub_cancel]

private theorem triangular_pairs (f : ZMod M → ℝ) (m : ℕ) :
    (∑ i ∈ range m, ∑ j ∈ range m, pairMass f i j) =
      2 * ∑ d ∈ range m, ((m:ℝ) - d) * mass (increment d f) := by
  have hsym (i j : ℕ) : pairMass f i j = pairMass f j i := by
    unfold pairMass
    apply sum_congr rfl
    intro x _
    ring
  have hz (i : ℕ) : pairMass f i i = 0 := by simp [pairMass]
  induction m with
  | zero => simp
  | succ m ih =>
    have hedge : (∑ j ∈ range m, pairMass f j m) =
        ∑ d ∈ range (m+1), mass (increment d f) := by
      rw [← sum_range_reflect (fun d => mass (increment d f)) (m+1)]
      conv_rhs => rw [sum_range_succ]
      have he : mass (increment (m + 1 - 1 - m) f) = 0 := by simp [increment, mass]
      rw [he, add_zero]
      apply sum_congr rfl
      intro j hj
      rw [pairMass_eq f (Nat.le_of_lt (mem_range.mp hj)), Nat.add_sub_cancel]
    have hstep : (∑ d ∈ range (m+1), (((m+1:ℕ):ℝ) - d) * mass (increment d f)) =
        (∑ d ∈ range m, ((m:ℝ) - d) * mass (increment d f)) +
        ∑ d ∈ range (m+1), mass (increment d f) := by
      have hpad : (∑ d ∈ range (m+1), ((m:ℝ) - d) * mass (increment d f)) =
          ∑ d ∈ range m, ((m:ℝ) - d) * mass (increment d f) := by
        rw [sum_range_succ, sub_self, zero_mul, add_zero]
      rw [← hpad, ← sum_add_distrib]
      apply sum_congr rfl
      intro d _
      push_cast
      ring
    have hflip : (∑ j ∈ range m, pairMass f m j) = ∑ j ∈ range m, pairMass f j m :=
      sum_congr rfl (fun j _ => hsym m j)
    rw [hstep, sum_range_succ]
    simp only [sum_range_succ, sum_add_distrib, hz, add_zero, hflip, ih, hedge]
    ring

private theorem pair_sum_le (g : ℕ → ℝ) (m : ℕ) :
    (∑ i ∈ range m, ∑ j ∈ range m, (g i - g j)^2) ≤
      2 * m * ∑ i ∈ range m, (g i)^2 := by
  have he : (∑ i ∈ range m, ∑ j ∈ range m, (g i - g j)^2) =
      2 * m * (∑ i ∈ range m, (g i)^2) - 2 * (∑ i ∈ range m, g i)^2 := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_range,
      nsmul_eq_mul, ← mul_sum, ← sum_mul]
    ring
  rw [he]
  exact sub_le_self _ (by positivity)

/-- Fejér positivity in physical space, with a real cyclic signal. -/
theorem triangular_mass (f : ZMod M → ℝ) (m : ℕ) :
    (∑ d ∈ range m, ((m:ℝ) - d) * mass (increment d f)) ≤ (m:ℝ)^2 * mass f := by
  apply (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 2)).mp
  rw [← triangular_pairs]
  unfold pairMass
  calc
    _ = ∑ x : ZMod M, ∑ i ∈ range m, ∑ j ∈ range m, (f (x + i) - f (x + j))^2 := by
      rw [sum_comm (s := univ)]
      exact sum_congr rfl (fun i _ => sum_comm)
    _ ≤ ∑ x : ZMod M, 2 * m * ∑ i ∈ range m, (f (x + i))^2 :=
      sum_le_sum (fun x _ => pair_sum_le (fun i => f (x+i)) m)
    _ = _ := by
      rw [← mul_sum, sum_comm]
      simp only [shift_mass, sum_const, card_range, nsmul_eq_mul]
      ring


private def coneCoeff (k : ℕ) : ℝ :=
  2 / ((k:ℝ) * (k+1) * (k+2))

private theorem cone_telescope {d b : ℕ} (hd : 0 < d) (hdb : d ≤ b) :
    (∑ k ∈ Ico d b, coneCoeff k * ((k:ℝ)+1-d)) =
      1 / (d:ℝ) - (2*b + 1 - d) / ((b:ℝ) * (b+1)) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  induction b, hdb using Nat.le_induction with
  | base =>
    rw [Ico_self, sum_empty]
    field_simp
    ring
  | succ b hb ih =>
    have hb' : 0 < (b:ℝ) := by exact_mod_cast hd.trans_le hb
    rw [sum_Ico_succ_top hb, ih, coneCoeff]
    push_cast
    field_simp
    ring

private theorem cone_upper {d b : ℕ} (hd : 0 < d) (hdb : d ≤ b) :
    1 / (d:ℝ) ≤ (∑ k ∈ Ico d b, coneCoeff k * ((k:ℝ)+1-d)) + 2 / b := by
  rw [cone_telescope hd hdb]
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hd.trans_le hdb
  have hu : (2*(b:ℝ)+1-d) / ((b:ℝ) * (b+1)) ≤ 2 / b := by
    rw [div_le_div_iff₀ (by positivity) hb']
    nlinarith only [show (0:ℝ) ≤ b by positivity, show (0:ℝ) ≤ b * (d:ℝ) by positivity]
  linarith only [hu]

private theorem cone_row_le (f : ZMod M → ℝ) {a k : ℕ} (hk : 0 < k) :
    (∑ d ∈ Ico a (k+1), mass (increment d f) * (coneCoeff k * ((k:ℝ)+1-d))) ≤
      2 * (1 / (k:ℝ)) * mass f := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hc : 0 ≤ coneCoeff k := by unfold coneCoeff; positivity
  have hcone : coneCoeff k * ((k:ℝ) + 1)^2 ≤ 2 * (1 / (k:ℝ)) := by
    unfold coneCoeff
    field_simp
    linarith
  calc
    _ = coneCoeff k * ∑ d ∈ Ico a (k+1),
        (((k+1:ℕ):ℝ)-d) * mass (increment d f) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro d _
      push_cast
      ring
    _ ≤ coneCoeff k * ∑ d ∈ range (k+1),
        (((k+1:ℕ):ℝ)-d) * mass (increment d f) := by
      apply mul_le_mul_of_nonneg_left _ hc
      apply sum_le_sum_of_subset_of_nonneg
      · exact fun d hd => mem_range.mpr (mem_Ico.mp hd).2
      · intro d hd _
        exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast (mem_range.mp hd).le)) (mass_nonneg _)
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_left (triangular_mass f (k+1)) hc).trans
      rw [← mul_assoc, Nat.cast_add, Nat.cast_one]
      exact mul_le_mul_of_nonneg_right hcone (mass_nonneg _)

/-- The sharp logarithmic coefficient two, by a positive mixture of
triangular energies. No characters, archimedean cutoff, or pointwise
frequency estimate are needed. Here b is exclusive. -/
theorem harmonic_mass (f : ZMod M → ℝ) {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    (∑ d ∈ Ico a b, mass (increment d f) / d) ≤
      (2 * (∑ d ∈ Ico a b, 1 / (d:ℝ)) + 8) * mass f := by
  have hb' : 0 < (b:ℝ) := by exact_mod_cast ha.trans_le hab
  have herr : (∑ _d ∈ Ico a b, 4 * mass f * (2 / (b:ℝ))) ≤ 8 * mass f := by
    rw [sum_const, nsmul_eq_mul, Nat.card_Ico]
    have hc : ((b-a:ℕ):ℝ) ≤ (b:ℝ) := by exact_mod_cast Nat.sub_le b a
    apply (mul_le_mul_of_nonneg_right hc (mul_nonneg (mul_nonneg (by norm_num)
      (mass_nonneg f)) (show (0:ℝ) ≤ 2/b by positivity))).trans
    field_simp
    linarith
  calc
    _ ≤ ∑ d ∈ Ico a b, ((∑ k ∈ Ico d b,
        mass (increment d f) * (coneCoeff k * ((k:ℝ)+1-d))) + 4 * mass f * (2 / (b:ℝ))) := by
      apply sum_le_sum
      intro d hd
      obtain ⟨had, hdb⟩ := mem_Ico.mp hd
      rw [← mul_sum, div_eq_mul_one_div]
      have h := mul_le_mul_of_nonneg_left (cone_upper (ha.trans_le had) hdb.le)
        (mass_nonneg (increment d f))
      rw [mul_add] at h
      exact h.trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (mass_increment_le f d) (by positivity)))
    _ ≤ _ := by
      rw [sum_add_distrib, sum_Ico_Ico_comm a b
        (fun d k => mass (increment d f) * (coneCoeff k * ((k:ℝ)+1-d))), add_mul]
      apply add_le_add _ herr
      rw [mul_sum, sum_mul]
      exact sum_le_sum (fun k hk => cone_row_le f (ha.trans_le (mem_Ico.mp hk).1))


/-- The same cube on a cyclic signal. -/
def cyclicCube (s : Finset ι) (d : ι → ℕ) (f : ZMod M → ℝ) (x : ZMod M) : ℝ :=
  cube s d (fun m => f (x+m)) 0

omit [NeZero M] in
theorem cyclicCube_insert [DecidableEq ι] {s : Finset ι} {j : ι} (hj : j ∉ s)
    (d : ι → ℕ) (f : ZMod M → ℝ) :
    cyclicCube (insert j s) d f = increment (d j) (cyclicCube s d f) := by
  funext x
  unfold cyclicCube increment
  rw [cube_insert hj]
  simp only [cube, zero_add, Nat.cast_add, add_assoc]

omit [NeZero M] in
theorem cyclicCube_map {κ : Type*} (e : κ ↪ ι) (s : Finset κ) (d : ι → ℕ) (f : ZMod M → ℝ) :
    cyclicCube (s.map e) d f = cyclicCube s (fun i => d (e i)) f :=
  funext (fun x => cube_map e s d (fun m => f (x+m)) 0)

def cyclicMass (D : Finset ℕ) (k : ℕ) (f : ZMod M → ℝ) : ℝ :=
  ∑ b : Fin k → D, mass (cyclicCube univ (fun i => (b i).val) f) /
    (∏ i, ((b i).val:ℝ))

private theorem cyclicMass_succ (D : Finset ℕ) (k : ℕ) (f : ZMod M → ℝ) :
    cyclicMass D (k+1) f =
      ∑ b : Fin k → D, (∑ m ∈ D,
        mass (increment m (cyclicCube univ (fun i => (b i).val) f)) / m) /
          (∏ i, ((b i).val:ℝ)) := by
  let j : Fin (k+1) := 0
  rw [cyclicMass, ← Equiv.sum_comp (Fin.insertNthEquiv (fun _ => ↥D) j),
    Fintype.sum_prod_type, sum_comm]
  apply sum_congr rfl
  intro b _
  rw [← sum_attach D, sum_div]
  apply sum_congr rfl
  intro m _
  let d := fun i => ((Fin.insertNthEquiv (fun _ => ↥D) j) (m,b) i).val
  change mass (cyclicCube univ d f) / (∏ i, (d i:ℝ)) = _
  rw [Fin.prod_univ_succAbove _ j, Fin.univ_succAbove k j, cons_eq_insert,
    cyclicCube_insert (by simp : j ∉ univ.map j.succAboveEmb), cyclicCube_map]
  simp only [Fin.coe_succAboveEmb, d, Fin.insertNthEquiv_apply, Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove, div_div]

theorem cyclicMass_bound (k : ℕ) (f : ZMod M → ℝ) {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    cyclicMass (Ico a b) k f ≤
      (2 * (∑ d ∈ Ico a b, 1 / (d:ℝ)) + 8)^k * mass f := by
  let C := 2 * (∑ d ∈ Ico a b, 1 / (d:ℝ)) + 8
  have hc : 0 ≤ C := by unfold C; positivity
  induction k with
  | zero =>
    have he : ∀ d : Fin 0 → ℕ, cyclicCube univ d f = f := by
      intro d
      funext x
      simp [cyclicCube, cube]
    simp only [cyclicMass, he]
    simp
  | succ k ih =>
    rw [cyclicMass_succ, pow_succ', mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left ih hc)
    rw [cyclicMass, mul_sum]
    apply sum_le_sum
    intro b' _
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (harmonic_mass _ ha hab) (by positivity)


private theorem inject_degrees {D : Finset ℕ} {k b : ℕ}
    (hD : ∀ d ∈ D, d < b) (hM : (k+1)*b < M)
    (G : ℕ → ℝ) (d : Fin k → D) :
    (∑ m : D, (cube univ (fun i => (d i).val) G m.val)^2) ≤
      mass (cyclicCube univ (fun i => (d i).val) (fun x : ZMod M => G x.val)) := by
  have hsmall (m : D) : m.val < M := (hD _ m.property).trans_le
    ((Nat.le_mul_of_pos_left b (by omega : 0 < k+1)).trans hM.le)
  let emb : D → ZMod M := fun m => ↑m.val
  have he : Function.Injective emb := by
    intro i j hij
    have hv := congrArg ZMod.val hij
    simpa only [emb, ZMod.val_natCast_of_lt (hsmall i),
      ZMod.val_natCast_of_lt (hsmall j), Subtype.val_inj] using hv
  unfold mass
  apply sum_le_sum_of_injOn emb he.injOn (fun _ _ => mem_univ _)
  · intro m _
    have hs (s : Finset (Fin k)) :
        m.val + ∑ i ∈ s, (d i).val < M := by
      have hv : (∑ i ∈ s, (d i).val) ≤ k*b := by
        calc
          _ ≤ ∑ _i ∈ s, b := sum_le_sum (fun i _ => (hD _ (d i).property).le)
          _ ≤ k*b := by
            rw [sum_const, smul_eq_mul]
            exact Nat.mul_le_mul_right b ((card_le_univ _).trans_eq (Fintype.card_fin _))
      rw [Nat.succ_mul] at hM
      have := hD _ m.property
      omega
    have hc : cube univ (fun i => (d i).val) G m.val =
        cyclicCube univ (fun i => (d i).val) (fun x : ZMod M => G x.val) (emb m) := by
      unfold cyclicCube cube
      apply sum_congr rfl
      intro s _
      simp only [emb, zero_add, ← Nat.cast_add, ZMod.val_natCast_of_lt (hs s)]
    exact le_of_eq (congrArg (fun x : ℝ => x^2) hc)
  · intro x _ _
    exact sq_nonneg _

/-- Finite substitute for (2.8). A single period larger than the whole
degree box prevents aliasing; M can be taken (k+1)*b + 1. -/
theorem translatedLayer_bound (k : ℕ) (G : ℕ → ℝ) {a b : ℕ}
    (ha : 0 < a) (hab : a ≤ b) (hM : (k+1)*b < M) :
    translatedLayer (Ico a b) k G ≤
      (2 * (∑ d ∈ Ico a b, 1 / (d:ℝ)) + 8)^k * mass (fun x : ZMod M => G x.val) /
        (k.factorial:ℝ) := by
  unfold translatedLayer
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply le_trans _ (cyclicMass_bound k (fun x : ZMod M => G x.val) ha hab)
  apply sum_le_sum
  intro d _
  exact div_le_div_of_nonneg_right (inject_degrees (fun i hi => (mem_Ico.mp hi).2)
    hM G d) (by positivity)


private theorem bounded_mass {n N : ℕ} {F : ℕ → ℝ} (hgap : Gap n F)
    (hs : ∀ i, N < i → F i = 0) :
    mass (fun x : ZMod M => quotient n F x.val) ≤
      ((100:ℝ)/9)^2 * ∑ i ∈ range (N+1), (F i)^2 := by
  unfold mass
  have he : (∑ x : ZMod M, (quotient n F x.val)^2) =
      ∑ x ∈ univ.filter (fun x : ZMod M => x.val ≤ N), (quotient n F x.val)^2 := by
    symm
    apply sum_subset (filter_subset _ _)
    intro x hx hnx
    have hx' : N < x.val := by simpa [hx] using hnx
    simp [quotient, hs _ hx']
  rw [he, mul_sum]
  apply sum_le_sum_of_injOn ZMod.val (ZMod.val_injective M).injOn
  · intro _ hx
    obtain ⟨x,hy,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hy).2)
  · intro x _
    have h : |quotient n F x.val| ≤ 100/9 * |F x.val| := by
      linarith only [hgap.quotient_bound x.val]
    have hs' := pow_le_pow_left₀ (abs_nonneg _) h 2
    rwa [sq_abs, mul_pow, sq_abs] at hs'
  · intro i _ _
    positivity

/-- Finite-degree version of (2.8) for the linear-factor quotient,
using the triangular inequality and no appeal to continuous Fourier. -/
theorem translated_quotient_bound (k : ℕ) {n N a b : ℕ}
    (ha : 0 < a) (hab : a ≤ b) {F : ℕ → ℝ} (hgap : Gap n F)
    (hs : ∀ i, N < i → F i = 0) :
    translatedLayer (Ico a b) k (quotient n F) ≤
      (2 * (∑ d ∈ Ico a b, 1 / (d:ℝ)) + 8)^k *
        (((100:ℝ)/9)^2 * ∑ i ∈ range (N+1), (F i)^2) / (k.factorial:ℝ) := by
  apply (translatedLayer_bound k (quotient n F) ha hab (Nat.lt_succ_self _)).trans
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (bounded_mass hgap hs) (by positivity)) (by positivity)

theorem profile_upper_support {x : ℝ} (hx : 20000 < x) {n : ℕ} (hn : 0 < n)
    {U : K[X]} (hs : 5 * U.natDegree ≤ 2 * n) :
    ∀ i, n - U.natDegree < i → profile x n U i = 0 := by
  intro i hi
  apply sum_eq_zero
  intro d _
  rw [kernel_zero hx hn (Or.inr (by omega :
    51 * n ≤ 100 * (i + d.natDegree))), mul_zero]

def harmonic (a b : ℕ) : ℝ := ∑ d ∈ Ico a b, 1 / (d:ℝ)

/-- The full actual Case 1 degree-profile second moment, with two
degrees of normalisation and every factorial explicit. The remaining
mass is that of F_sm, not the rough factors or an arbitrary test signal. -/
theorem profile_stratified_L2 (k : ℕ) {a b : ℕ} (ha : 0 < a) (hab : a ≤ b)
    {x : ℝ} (hx : 20000 < x) {n : ℕ} (hn : 0 < n) {U : K[X]} (hu : U.Monic)
    (hs : 5 * U.natDegree ≤ 2 * n) :
    let N := n - U.natDegree
    let F := profile x n U
    (n:ℝ) * ((N:ℝ) * exactLayer (Ico a b) (k+2) N (fun d => (cube univ d F 0)^2)) ≤
      4 * ((2 * harmonic a b + 8)^k *
        (((100:ℝ)/9)^2 * ∑ i ∈ range (N+1), (F i)^2) / (k.factorial:ℝ)) := by
  let N := n - U.natDegree
  let F := profile x n U
  let R := fun m => F (N-m)
  obtain ⟨hl, hr⟩ := profile_gaps hx hn hu hs
  have hR : ∀ i, N < i → R i = 0 := by
    intro i hi
    unfold R
    rw [Nat.sub_eq_zero_of_le hi.le]
    exact hl 0 (by omega)
  have he : (∑ i ∈ range (N+1), (R i)^2) = ∑ i ∈ range (N+1), (F i)^2 := by
    simpa only [Nat.add_sub_cancel] using sum_range_reflect (fun i => (F i)^2) (N+1)
  have hf := translated_quotient_bound k ha hab hl (profile_upper_support hx hn hs)
  have hg := translated_quotient_bound k ha hab hr hR
  change translatedLayer (Ico a b) k (quotient n R) ≤
    (2 * harmonic a b + 8)^k * (((100:ℝ)/9)^2 * ∑ i ∈ range (N+1), (R i)^2) /
      (k.factorial:ℝ) at hg
  rw [he] at hg
  have hD : ∀ d ∈ Ico a b, 0 < d := fun d hd => ha.trans_le (mem_Ico.mp hd).1
  apply (profile_exactLayer_bound hD k hx hn hu hs).trans
  apply (mul_le_mul_of_nonneg_left (add_le_add hf hg) (by norm_num : (0:ℝ) ≤ 2)).trans
  dsimp only [harmonic, N, F]
  linarith


theorem exactLayer_cauchy (D : Finset ℕ) (r N : ℕ) (G : (Fin r → ℕ) → ℝ) :
    (exactLayer D r N (fun d => |G d|))^2 ≤
      exactLayer D r N (fun _ => 1) * exactLayer D r N (fun d => (G d)^2) := by
  unfold exactLayer
  rw [div_pow, div_mul_div_comm, sq (r.factorial:ℝ)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro d _
    split <;> positivity
  · intro d _
    split <;> positivity
  · intro d _
    split
    · rw [div_pow, sq_abs, div_mul_div_comm, one_mul, sq (∏ i, ((d i).val:ℝ))]
    · simp

private theorem layer_sqrt_bound {A B E H S n N : ℝ} {k : ℕ}
    (hB : 0 ≤ B) (hE : 0 ≤ E) (hH : 0 ≤ H) (hn : 0 ≤ n) (hN : 0 ≤ N)
    (hcs : S^2 ≤ A*B)
    (ha : N*A ≤ H^(k+1) / ((k+1).factorial:ℝ))
    (hb : n*(N*B) ≤ 4 * ((2 * H + 8)^k * ((100/9)^2 * E) / (k.factorial:ℝ))) :
    Real.sqrt n * (N * S) ≤
      (200/9) * Real.sqrt (H * E) * ((Real.sqrt (H * (2 * H + 8)))^k / (k.factorial:ℝ)) := by
  have hk : (k.factorial:ℝ) ≤ ((k+1).factorial:ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ k)
  have ha' : N*A ≤ H^(k+1) / (k.factorial:ℝ) :=
    ha.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hk)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt hn]
  calc
    _ = n * N^2 * S^2 := by ring
    _ ≤ n * N^2 * (A * B) := mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = (N * A) * (n * (N * B)) := by ring
    _ ≤ _ := by
      apply (mul_le_mul ha' hb (by positivity) (by positivity)).trans
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ H * E),
        div_pow ((Real.sqrt (H * (2 * H + 8)))^k) _ 2, ← pow_mul,
        mul_comm k 2, pow_mul, Real.sq_sqrt (by positivity : 0 ≤ H * (2 * H + 8)), mul_pow]
      rw [pow_succ]
      exact le_of_eq (by ring)

/-- The L¹ cost of every finite collection of exact rough-degree layers
r=2,...,K+1. It is expressed in terms of the *single* profile energy.
The Cauchy and factorial sums are internal, not hypotheses. -/
theorem profile_stratified_L1 (Kmax : ℕ) {a b : ℕ} (ha : 0 < a) (hab : a ≤ b)
    {x : ℝ} (hx : 20000 < x) {n : ℕ} (hn : 0 < n) {U : K[X]} (hu : U.Monic)
    (hs : 5 * U.natDegree ≤ 2 * n) :
    let N := n - U.natDegree
    let F := profile x n U
    let H := harmonic a b
    Real.sqrt n * ((N:ℝ) * ∑ k ∈ range Kmax,
      exactLayer (Ico a b) (k+2) N (fun d => |cube univ d F 0|)) ≤
      (200/9) * Real.sqrt (H * ∑ i ∈ range (N+1), (F i)^2) *
        Real.exp (Real.sqrt (H * (2*H+8))) := by
  let N := n - U.natDegree
  let F := profile x n U
  let H := harmonic a b
  let E := ∑ i ∈ range (N+1), (F i)^2
  have hH : 0 ≤ H := by unfold H harmonic; positivity
  have hE : 0 ≤ E := sum_nonneg (fun _ _ => sq_nonneg _)
  have hD : ∀ d ∈ Ico a b, 0 < d := fun d hd => ha.trans_le (mem_Ico.mp hd).1
  dsimp only
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (Real.sum_le_exp_of_nonneg (Real.sqrt_nonneg (H * (2*H+8))) Kmax)
    (by positivity : 0 ≤ (200:ℝ)/9 * Real.sqrt (H * E)))
  rw [mul_sum, mul_sum, mul_sum]
  apply sum_le_sum
  intro k _
  have hB : 0 ≤ exactLayer (Ico a b) (k+2) N (fun d => (cube univ d F 0)^2) := by
    unfold exactLayer
    exact div_nonneg (sum_nonneg (fun _ _ => by split <;> positivity)) (by positivity)
  have ha' : (N:ℝ) * exactLayer (Ico a b) (k+2) N (fun _ => 1) ≤
      H^(k+1) / ((k+1).factorial:ℝ) := by
    have ht := exactLayer_one hD (k+1) N
    have he : (∑ m : Ico a b, 1 / (m.val:ℝ)) = H :=
      sum_attach (Ico a b) (fun d => 1 / (d:ℝ))
    rwa [he] at ht
  exact layer_sqrt_bound hB hE hH (by positivity) (by positivity)
    (exactLayer_cauchy (Ico a b) _ N (fun d => cube univ d F 0))
    ha' (profile_stratified_L2 k ha hab hx hn hu hs)


theorem harmonic_bound {a n : ℕ} (ha : 0 < a) (han : a ≤ n)
    {x : ℝ} (hax : (n:ℝ) ≤ a * x) :
    harmonic a (n+1) ≤ 1 + Real.log x := by
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have he (b : ℕ) (hb : a ≤ b) :
      harmonic a (b+1) ≤ 1 / (a:ℝ) + (Real.log b - Real.log a) := by
    induction b, hb using Nat.le_induction with
    | base => simp [harmonic]
    | succ b hb ih =>
      have hb' : 0 < (b:ℝ) := by exact_mod_cast ha.trans_le hb
      have hl := Real.log_le_sub_one_of_pos
        (div_pos hb' (by positivity : (0:ℝ) < b+1))
      rw [Real.log_div hb'.ne' (by positivity)] at hl
      have he' : (b:ℝ)/(b+1) - 1 = -(1/((b:ℝ)+1)) := by field_simp; ring
      rw [he'] at hl
      rw [harmonic, sum_Ico_succ_top (by omega : a ≤ b+1)]
      unfold harmonic at ih
      push_cast
      linarith only [ih,hl]
  have hn' : 0 < (n:ℝ) := by exact_mod_cast ha.trans_le han
  have hc : 1 / (a:ℝ) ≤ 1 := (div_le_iff₀ ha').mpr (by
    rw [one_mul]
    exact_mod_cast ha)
  apply (he n han).trans
  apply add_le_add hc
  rw [← Real.log_div hn'.ne' ha'.ne']
  exact Real.log_le_log (div_pos hn' ha') ((div_le_iff₀ ha').mpr (by rw [mul_comm]; exact hax))

theorem harmonic_exponential {H x : ℝ} (hH : 0 ≤ H) (hx : 0 < x)
    (hh : H ≤ 1 + Real.log x) :
    Real.exp (Real.sqrt (H * (2*H + 8))) ≤
      Real.exp (3 * Real.sqrt 2) * x ^ Real.sqrt 2 := by
  have hr : Real.sqrt (H * (2*H + 8)) ≤ Real.sqrt 2 * (H+2) := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      nlinarith
  rw [Real.rpow_def_of_pos hx, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (hr.trans (by
    nlinarith only [mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg 2)]))


private theorem normalise_profile {H x E I S : ℝ} {n N : ℕ}
    (hn : 0 < n) (hN : 3*n ≤ 5*N) (hx : 0 < x) (hH : 0 ≤ H)
    (hH' : H ≤ 1 + Real.log x) (hE : 0 ≤ E) (hI : 0 ≤ I)
    (henergy : E ≤ (n:ℝ) * I / x^3)
    (hS : Real.sqrt n * ((N:ℝ) * S) ≤
      200/9 * Real.sqrt (H * E) * Real.exp (Real.sqrt (H * (2 * H + 8)))) :
    (n:ℝ) * S ≤ (1000/27 * Real.exp (3 * Real.sqrt 2)) *
      Real.sqrt ((1 + Real.log x) * I) / x ^ smoothCollarExponent := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hN' : 3 * (n:ℝ) ≤ 5 * N := by exact_mod_cast hN
  have hnN : 0 < (N:ℝ) := by linarith only [hn', hN']
  have hlog : 0 ≤ 1 + Real.log x := hH.trans hH'
  let U := Real.sqrt ((1 + Real.log x) * I)
  have hU : 0 ≤ U := Real.sqrt_nonneg _
  have hu : Real.sqrt (H * E) ≤ Real.sqrt n * U / x^((3:ℝ)/2) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity), div_pow, mul_pow, Real.sq_sqrt hn'.le,
      ← Real.rpow_mul_natCast hx.le, show ((3:ℝ)/2)*(↑(2:ℕ)) = 3 by norm_num,
      Real.rpow_ofNat]
    unfold U
    rw [Real.sq_sqrt (by positivity)]
    apply (mul_le_mul hH' henergy hE hlog).trans
    exact le_of_eq (by ring)
  have hineq : Real.sqrt n * ((N:ℝ) * S) ≤
      Real.sqrt n * (200/9 * Real.exp (3 * Real.sqrt 2) * U / x ^ smoothCollarExponent) := by
    apply hS.trans
    apply (mul_le_mul (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 200/9))
      (harmonic_exponential hH hx hH') (by positivity) (by positivity)).trans
    unfold smoothCollarExponent
    rw [Real.rpow_sub hx, div_div_eq_mul_div]
    exact le_of_eq (by ring)
  have hns := (mul_le_mul_iff_right₀ (Real.sqrt_pos.mpr hn')).mp hineq
  apply (mul_le_mul_iff_right₀ hnN).mp
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left hns hn'.le).trans
  change _ ≤ (N:ℝ) * (1000/27 * Real.exp (3 * Real.sqrt 2) * U / x ^ smoothCollarExponent)
  have hmul : (n:ℝ) * (200/9) ≤ (N:ℝ) * (1000/27) := by linarith only [hN']
  rw [← mul_div_assoc, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmul
    (Real.exp_pos _).le) hU

/-- The discrete cutoff a may be ceil(n/x). The input I is explicitly
a majorant for the *smooth profile energy* x³/n ∑ F_sm². In particular
this theorem does not integrate it against the multiplicative U weights. -/
theorem profile_normalized (Kmax : ℕ) {a n : ℕ} (ha : 0 < a) (han : a ≤ n)
    {x : ℝ} (hx : 20000 < x) (hax : (n:ℝ) ≤ a * x)
    {U : K[X]} (hu : U.Monic) (hs : 5 * U.natDegree ≤ 2 * n)
    {I : ℝ} (hI : 0 ≤ I)
    (henergy : (∑ i ∈ range (n - U.natDegree + 1), (profile x n U i)^2) ≤ (n:ℝ) * I / x^3) :
    (n:ℝ) * (∑ k ∈ range Kmax, exactLayer (Ico a (n+1)) (k+2) (n-U.natDegree)
      (fun d => |cube univ d (profile x n U) 0|)) ≤
    (1000/27 * Real.exp (3 * Real.sqrt 2)) * Real.sqrt ((1 + Real.log x) * I) /
      x ^ smoothCollarExponent := by
  have hn := ha.trans_le han
  exact normalise_profile hn (N := n - U.natDegree) (by omega) (by linarith only [hx])
    (by unfold harmonic; positivity) (harmonic_bound ha han hax)
    (by positivity) hI henergy (profile_stratified_L1 Kmax ha (by omega) hx hn hu hs)

end
end SuperPolyChar2.Part63.S86
