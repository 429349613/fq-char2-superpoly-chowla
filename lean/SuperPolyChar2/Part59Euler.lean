import SuperPolyChar2.Part58MixedIdentification
import SuperPolyChar2.Part59Progressions

/-! # Convergence and positivity of the short-divisor main term

Averaging the squarefree divisor identity on a monic layer produces local
corrections at the distinct primes. A finite weighted sum over all monics
up to a cutoff controls the cumulative coefficients. Removing one copy
of a simple prime or two copies of a repeated prime bounds this sum
without an interchange of infinite products and sums.
-/

namespace SuperPolyChar2.Part59

open Polynomial Finset Filter UniqueFactorizationMonoid
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A Char2Chowla.Part27b2CS
open Part36b1b Part46f Part46h1 Part47e
open Part58Euler (cum partial_sum divisor_sqfree_powerset)
open Part58MixedIdentification (atomFor markFor markFor_prod)
open scoped Classical Topology
noncomputable section

attribute [local instance] fintypeMonicDegK
variable {K : Type*} [Field K] [Fintype K]

/-- The degree-weighted main term of the short-divisor expansion. -/
abbrev shortMain (h : K[X]) (J : ℕ) : ℝ := progressionMain h J

def shortKernel (h : K[X]) (j : ℕ) : ℝ :=
  ∑ C ∈ monics K j,
    if IsCoprime h C then (muK C : ℝ) / (residueUnitCount C : ℝ) else 0

/-- Partial summation retains the endpoint of the sharp cutoff. -/
theorem shortMain_formula (h : K[X]) (J : ℕ) :
    shortMain h J = (∑ i ∈ range J, cum (shortKernel h) i) -
      (J : ℝ) * cum (shortKernel h) J := by
  have hs := partial_sum 0 J (shortKernel h)
  simp only [Nat.cast_zero, zero_sub, neg_mul, ← sub_eq_add_neg] at hs
  rw [← hs, shortMain, progressionMain]
  refine sum_congr rfl fun j _ => ?_
  rw [shortKernel, mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun C _ => ?_
  split <;> ring

private theorem euler_monic_count (K : Type*) [Field K] [Fintype K] (d : ℕ) :
    (monics K d).card = qK K ^ d := by
  rw [monics, card_image_of_injective _ Subtype.val_injective, card_univ, card_monicDegK]

private theorem euler_qpos (K : Type*) [Field K] [Fintype K] :
    (0 : ℝ) < qK K := by
  exact_mod_cast (show 0 < qK K from Fintype.card_pos)

private theorem euler_qtwo (K : Type*) [Field K] [Fintype K] :
    (2 : ℝ) ≤ qK K := by
  exact_mod_cast (show 2 ≤ qK K from Fintype.one_lt_card)

private theorem euler_norm {P : K[X]} (hp : Irreducible P) :
    (2 : ℝ) ≤ (qK K : ℝ) ^ P.natDegree := by
  have hq := euler_qtwo K
  exact hq.trans (le_self_pow₀ (by linarith) hp.natDegree_pos.ne')

/-- Local factor on each prime in the support of the polynomial. -/
def localCorrection (h P : K[X]) : ℝ :=
  if P ∣ h then 1 else -1 / ((qK K : ℝ) ^ P.natDegree - 1)

/-- The local factor enters once regardless of the positive exponent. -/
def supportWeight (h F : K[X]) : ℝ :=
  ∏ P ∈ irredSuppK F, localCorrection h P

private theorem correction_le_one (h : K[X]) {P : K[X]} (hp : Irreducible P) :
    |localCorrection h P| ≤ 1 := by
  have hn := euler_norm hp
  unfold localCorrection
  split
  · simp
  · rw [abs_div, abs_neg, abs_one, abs_of_pos (by linarith)]
    exact (div_le_iff₀ (by linarith)).mpr (by linarith)

private theorem short_as_divisors (h : K[X]) (i : ℕ) :
    cum (shortKernel h) i =
      (∑ F ∈ monics K i, ∑ C ∈ monicDivisorsK F, markFor h C) / (qK K : ℝ) ^ i := by
  rw [← Part53AdditiveVaughanArithmetic.pair_layer (fun C _ => markFor h C), sum_div]
  unfold cum shortKernel
  refine sum_congr rfl fun j hj => ?_
  rw [sum_div]
  refine sum_congr rfl fun C hC => ?_
  have hd := (mem_monic_layer.mp hC).2
  have ji : j ≤ i := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [sum_const, nsmul_eq_mul, euler_monic_count, Nat.cast_pow, markFor, hd]
  split
  · have hq := euler_qpos K
    rw [show (qK K : ℝ) ^ i = (qK K : ℝ) ^ (i - j) * (qK K : ℝ) ^ j by
      rw [← pow_add, Nat.sub_add_cancel ji]]
    field_simp
  · simp

private theorem supportWeight_eq (h : K[X]) {F : K[X]} (fm : F.Monic) :
    (∑ C ∈ monicDivisorsK F, markFor h C) = supportWeight h F := by
  have sf : (∑ C ∈ monicDivisorsK F, markFor h C) =
      ∑ C ∈ (monicDivisorsK F).filter Squarefree, markFor h C := by
    rw [sum_filter]
    refine sum_congr rfl fun C _ => ?_
    by_cases hc : Squarefree C
    · rw [ite_eq_left hc]
    · simp [hc, markFor, muK_of_not_squarefree hc]
  rw [sf, divisor_sqfree_powerset fm, supportWeight]
  have expand :
      (∑ U ∈ (irredSuppK F).powerset, markFor h (∏ p ∈ U, p)) =
        ∑ U ∈ (irredSuppK F).powerset, ∏ p ∈ U, atomFor h p := by
    apply sum_congr rfl
    intro U hU
    exact markFor_prod h fun p hp =>
      ⟨monic_of_mem_irredSuppK (mem_powerset.mp hU hp),
       prime_of_mem_irredSuppK (mem_powerset.mp hU hp)⟩
  rw [expand, ← prod_one_add]
  refine prod_congr rfl fun p hp => ?_
  by_cases hd : p ∣ h
  · simp [atomFor, localCorrection, hd]
  · simp only [atomFor, localCorrection, ite_eq_right hd]
    have hq := euler_norm (prime_of_mem_irredSuppK hp).irreducible
    have hn : (qK K : ℝ) ^ p.natDegree - 1 ≠ 0 := by linarith
    field_simp
    ring

/-- Mean of the local corrections on one monic layer. -/
theorem short_average (h : K[X]) (i : ℕ) :
    cum (shortKernel h) i =
      ∑ F ∈ monics K i, supportWeight h F / (qK K : ℝ) ^ i := by
  rw [short_as_divisors, sum_div]
  exact sum_congr rfl fun _ hf =>
    congrArg (fun t : ℝ => t / (qK K : ℝ) ^ i) (supportWeight_eq h (mem_monic_layer.mp hf).1)

/-- Absolute support weight at a radius larger than the inverse field size. -/
def weightedMass (h F : K[X]) : ℝ :=
  |supportWeight h F| * ((qK K : ℝ) ^ (-(3 : ℝ) / 4)) ^ F.natDegree

private theorem weightedMass_nonneg (h F : K[X]) : 0 ≤ weightedMass h F := by
  unfold weightedMass
  positivity

theorem supportWeight_one (h : K[X]) : supportWeight h 1 = 1 := by
  have he : irredSuppK (1 : K[X]) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro p hp
    obtain ⟨_, hi, hd⟩ := (mem_irredSuppK_iff one_ne_zero).mp hp
    exact hi.not_isUnit (isUnit_of_dvd_one hd)
  rw [supportWeight, he, prod_empty]

private theorem weightedMass_one (h : K[X]) : weightedMass h 1 = 1 := by
  simp [weightedMass, supportWeight_one]

omit [Fintype K] in
private theorem support_prime_mul {P F : K[X]} (pm : P.Monic) (pi : Irreducible P)
    (fm : F.Monic) : irredSuppK (P * F) = insert P (irredSuppK F) := by
  ext R
  rw [mem_irredSuppK_iff (pm.mul fm).ne_zero, mem_insert, mem_irredSuppK_iff fm.ne_zero]
  constructor
  · rintro ⟨rm, ri, hd⟩
    rcases ri.prime.dvd_or_dvd hd with h | h
    · exact Or.inl (monic_prime_dvd_prime_eq rm pm ri.prime pi.prime h)
    · exact Or.inr ⟨rm, ri, h⟩
  · rintro (rfl | ⟨rm, ri, h⟩)
    · exact ⟨pm, pi, dvd_mul_right ..⟩
    · exact ⟨rm, ri, dvd_mul_of_dvd_right h _⟩

private theorem weightedMass_mul_le (h : K[X]) {P F : K[X]}
    (pm : P.Monic) (pi : Irreducible P) (fm : F.Monic) :
    weightedMass h (P * F) ≤ ((qK K : ℝ) ^ (-(3 : ℝ) / 4)) ^ P.natDegree * weightedMass h F := by
  have hw : |supportWeight h (P * F)| ≤ |supportWeight h F| := by
    unfold supportWeight
    rw [support_prime_mul pm pi fm]
    by_cases hp : P ∈ irredSuppK F
    · rw [insert_eq_of_mem hp]
    · rw [prod_insert hp, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (correction_le_one h pi)
  rw [weightedMass, weightedMass, pm.natDegree_mul fm, pow_add]
  exact (mul_le_mul_of_nonneg_right hw (by positivity)).trans_eq (by ring)

private theorem sum_multiples_le (D : ℕ) {P : K[X]} (pm : P.Monic)
    (f : K[X] → ℝ) (hf : ∀ G, 0 ≤ f G) :
    (∑ F ∈ monicDegLeFinsetK K D, if P ∣ F then f F else 0) ≤
      ∑ G ∈ monicDegLeFinsetK K D, f (P * G) := by
  let A := monicDegLeFinsetK K D
  have sub : A.filter (fun F => P ∣ F) ⊆ A.image (fun G => P * G) := by
    intro F hF
    obtain ⟨hA, G, hg⟩ := mem_filter.mp hF
    obtain ⟨fm, fd⟩ := mem_monicDegLeFinsetK.mp hA
    have gm := Monic.of_mul_monic_left pm (hg ▸ fm)
    rw [hg, pm.natDegree_mul gm] at fd
    exact mem_image.mpr ⟨G, mem_monicDegLeFinsetK.mpr ⟨gm, by omega⟩, hg.symm⟩
  rw [← sum_filter]
  apply (sum_le_sum_of_subset_of_nonneg sub (fun G _ _ => hf G)).trans_eq
  exact sum_image (fun _ _ _ _ e => mul_left_cancel₀ pm.ne_zero e)

private def primeCharge (h P : K[X]) : ℝ :=
  |localCorrection h P| * ((qK K : ℝ) ^ (-(3 : ℝ) / 4)) ^ P.natDegree +
    (((qK K : ℝ) ^ (-(3 : ℝ) / 4)) ^ P.natDegree) ^ 2

/-- One copy of a simple divisor or two copies of a repeated divisor suffice. -/
private theorem prime_mass_le (h : K[X]) (D : ℕ) {P : K[X]}
    (pm : P.Monic) (pi : Irreducible P) :
    (∑ F ∈ monicDegLeFinsetK K D, if P ∣ F then weightedMass h F else 0) ≤
      primeCharge h P * ∑ F ∈ monicDegLeFinsetK K D, weightedMass h F := by
  let A := monicDegLeFinsetK K D
  let x := ((qK K : ℝ) ^ (-(3 : ℝ) / 4)) ^ P.natDegree
  have hx : 0 ≤ x := by unfold x; positivity
  apply (sum_multiples_le D pm (weightedMass h) (weightedMass_nonneg h)).trans
  calc
    _ ≤ ∑ G ∈ A, (|localCorrection h P| * x * weightedMass h G +
        if P ∣ G then weightedMass h (P * G) else 0) := by
      refine sum_le_sum fun G hG => ?_
      by_cases hg : P ∣ G
      · rw [ite_eq_left hg]
        exact le_add_of_nonneg_left (mul_nonneg (mul_nonneg (abs_nonneg _) hx)
          (weightedMass_nonneg h G))
      · have gm := (mem_monicDegLeFinsetK.mp hG).1
        have hn : P ∉ irredSuppK G := fun hp =>
          hg ((mem_irredSuppK_iff gm.ne_zero).mp hp).2.2
        rw [ite_eq_right hg, add_zero, weightedMass, weightedMass, supportWeight,
          supportWeight, support_prime_mul pm pi gm, prod_insert hn, abs_mul,
          pm.natDegree_mul gm, pow_add]
        unfold x
        exact le_of_eq (by ring)
    _ ≤ |localCorrection h P| * x * (∑ G ∈ A, weightedMass h G) +
        ∑ G ∈ A, weightedMass h (P * (P * G)) := by
      rw [sum_add_distrib, ← mul_sum]
      exact add_le_add le_rfl (sum_multiples_le D pm (fun G => weightedMass h (P * G))
        (fun _ => weightedMass_nonneg ..))
    _ ≤ _ := by
      change _ ≤ (|localCorrection h P| * x + x ^ 2) * ∑ G ∈ A, weightedMass h G
      rw [add_mul]
      apply add_le_add le_rfl
      rw [mul_sum]
      apply sum_le_sum
      intro G hG
      have gm := (mem_monicDegLeFinsetK.mp hG).1
      rw [sq, mul_assoc]
      exact (weightedMass_mul_le h pm pi (pm.mul gm)).trans
        (mul_le_mul_of_nonneg_left (weightedMass_mul_le h pm pi gm) hx)

private theorem weightedMass_prefix (h : K[X]) (D : ℕ) :
    let A := monicDegLeFinsetK K D
    (∑ F ∈ A, weightedMass h F) ≤
      1 + (∑ P ∈ A.filter Irreducible, primeCharge h P) * ∑ F ∈ A, weightedMass h F := by
  intro A
  have h1 : (1 : K[X]) ∈ A := mem_monicDegLeFinsetK.mpr ⟨monic_one, by simp⟩
  calc
    _ ≤ ∑ F ∈ A, ((if F = 1 then (1 : ℝ) else 0) +
        ∑ P ∈ A.filter Irreducible, if P ∣ F then weightedMass h F else 0) := by
      apply sum_le_sum
      intro F hF
      have pos (P : K[X]) (_ : P ∈ A.filter Irreducible) :
          (0 : ℝ) ≤ if P ∣ F then weightedMass h F else 0 :=
        ite_nonneg (weightedMass_nonneg h F) le_rfl
      by_cases hf : F = 1
      · rw [ite_eq_left hf]
        exact (show weightedMass h F = 1 by rw [hf, weightedMass_one]).le.trans
          (le_add_of_nonneg_right (sum_nonneg pos))
      · rw [ite_eq_right hf, zero_add]
        obtain ⟨fm, fd⟩ := mem_monicDegLeFinsetK.mp hF
        have he : (irredSuppK F).Nonempty := by
          by_contra! hempty
          have fac := monic_eq_prod_irredSuppK fm
          rw [hempty, prod_empty] at fac
          exact hf fac
        obtain ⟨P, hp⟩ := he
        obtain ⟨pm, pi, pd⟩ := (mem_irredSuppK_iff fm.ne_zero).mp hp
        have hP : P ∈ A.filter Irreducible := mem_filter.mpr ⟨mem_monicDegLeFinsetK.mpr
          ⟨pm, (natDegree_le_of_dvd pd fm.ne_zero).trans fd⟩, pi⟩
        have ht := single_le_sum pos hP
        rwa [ite_eq_left pd] at ht
    _ ≤ _ := by
      rw [sum_add_distrib, sum_ite_eq', ite_eq_left h1, sum_comm, sum_mul]
      refine add_le_add le_rfl (sum_le_sum fun P hP => ?_)
      exact prime_mass_le h D (mem_monicDegLeFinsetK.mp (mem_filter.mp hP).1).1
        (mem_filter.mp hP).2

private theorem correction_sum {h : K[X]} (hh : h ≠ 0) (hd : h.natDegree ≤ 2)
    {d : ℕ} (dp : 0 < d) :
    (∑ P ∈ (monics K d).filter Irreducible, |localCorrection h P|) ≤ 4 := by
  let T := (monics K d).filter Irreducible
  have q2 := euler_qtwo K
  have hn : (2 : ℝ) ≤ (qK K : ℝ) ^ d :=
    q2.trans (le_self_pow₀ (by linarith) dp.ne')
  have hn' : (0 : ℝ) < (qK K : ℝ) ^ d - 1 := by linarith
  have hits : ((T.filter (fun P => P ∣ h)).card : ℝ) ≤ 2 := by
    have sub : T.filter (fun P => P ∣ h) ⊆ irredSuppK h := by
      intro P hP
      obtain ⟨hp, hv⟩ := mem_filter.mp hP
      obtain ⟨hm, hi⟩ := mem_filter.mp hp
      exact (mem_irredSuppK_iff hh).mpr ⟨(mem_monic_layer.mp hm).1, hi, hv⟩
    exact_mod_cast (card_le_card sub).trans
      ((Part35.card_irredSuppK_le_natDegree_35a hh).trans hd)
  have count : (T.card : ℝ) ≤ (qK K : ℝ) ^ d := by
    exact_mod_cast (card_filter_le (monics K d) Irreducible).trans_eq (euler_monic_count K d)
  calc
    _ ≤ ∑ P ∈ T, ((if P ∣ h then (1 : ℝ) else 0) + 1 / ((qK K : ℝ) ^ d - 1)) := by
      apply sum_le_sum
      intro P hP
      have pd := (mem_monic_layer.mp (mem_filter.mp hP).1).2
      rw [localCorrection, pd]
      split
      · rw [abs_one]
        exact le_add_of_nonneg_right (by positivity)
      · rw [zero_add, abs_div, abs_neg, abs_one, abs_of_pos hn']
    _ = ((T.filter (fun P => P ∣ h)).card : ℝ) + (T.card : ℝ) /
        ((qK K : ℝ) ^ d - 1) := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul,
        nsmul_eq_mul, mul_one, mul_one_div]
    _ ≤ 2 + 2 := add_le_add hits ((div_le_iff₀ hn').mpr (by linarith))
    _ = 4 := by norm_num

theorem shortRatio_le {q : ℝ} (hq : 4096 ≤ q) : q ^ (-(1 : ℝ) / 4) ≤ 1 / 4 := by
  have qp : 0 < q := by linarith
  apply le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) (by norm_num)
  rw [← Real.rpow_mul_natCast qp.le,
    show (-(1 : ℝ) / 4) * (↑(4 : ℕ)) = -1 by norm_num, Real.rpow_neg_one,
    inv_eq_one_div, div_le_iff₀ qp]
  linarith

private theorem primeCharge_layer {h : K[X]} (hh : h ≠ 0) (hd : h.natDegree ≤ 2)
    (hq : 4096 ≤ qK K) {d : ℕ} (dp : 0 < d) :
    (∑ P ∈ (monics K d).filter Irreducible, primeCharge h P) ≤
      5 * (1 / 16 : ℝ) ^ d := by
  let T := (monics K d).filter Irreducible
  let x := (qK K : ℝ) ^ (-(3 : ℝ) / 4)
  have qp := euler_qpos K
  have tau := shortRatio_le (q := (qK K : ℝ)) (by exact_mod_cast hq)
  have tn : 0 ≤ (qK K : ℝ) ^ (-(1 : ℝ) / 4) := by positivity
  have xn : 0 ≤ x := by unfold x; positivity
  have xb : x ≤ 1 / 16 := by
    have ht := pow_le_pow_left₀ tn tau 3
    rw [← Real.rpow_mul_natCast qp.le,
      show (-(1 : ℝ) / 4) * (↑(3 : ℕ)) = -3 / 4 by norm_num] at ht
    exact ht.trans (by norm_num)
  have x2 : (qK K : ℝ) * x ^ 2 ≤ 1 / 16 := by
    have e : (qK K : ℝ) * x ^ 2 = ((qK K : ℝ) ^ (-(1 : ℝ) / 4)) ^ 2 := by
      unfold x
      rw [← Real.rpow_mul_natCast qp.le, ← Real.rpow_mul_natCast qp.le]
      nth_rw 1 [← Real.rpow_one (qK K : ℝ)]
      rw [← Real.rpow_add qp]
      norm_num
    rw [e]
    exact (pow_le_pow_left₀ tn tau 2).trans (by norm_num)
  have count : (T.card : ℝ) ≤ (qK K : ℝ) ^ d := by
    exact_mod_cast (card_filter_le (monics K d) Irreducible).trans_eq (euler_monic_count K d)
  calc
    _ = ∑ P ∈ T, (|localCorrection h P| * x ^ d + (x ^ d) ^ 2) := by
      refine sum_congr rfl fun P hP => ?_
      rw [primeCharge, (mem_monic_layer.mp (mem_filter.mp hP).1).2]
    _ ≤ 4 * x ^ d + (qK K : ℝ) ^ d * (x ^ d) ^ 2 := by
      rw [sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (correction_sum hh hd dp) (by positivity))
        (mul_le_mul_of_nonneg_right count (by positivity))
    _ = 4 * x ^ d + ((qK K : ℝ) * x ^ 2) ^ d := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm d 2]
    _ ≤ 4 * (1 / 16 : ℝ) ^ d + (1 / 16 : ℝ) ^ d :=
      add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ xn xb d) (by norm_num))
        (pow_le_pow_left₀ (by positivity) x2 d)
    _ = _ := by ring

private theorem primeCharge_sum {h : K[X]} (hh : h ≠ 0) (hd : h.natDegree ≤ 2)
    (hq : 4096 ≤ qK K) (D : ℕ) :
    (∑ P ∈ (monicDegLeFinsetK K D).filter Irreducible, primeCharge h P) ≤ 1 / 3 := by
  have empty : (monics K 0).filter Irreducible = ∅ := by
    apply eq_empty_of_forall_notMem
    intro P hp
    obtain ⟨hm, hi⟩ := mem_filter.mp hp
    exact hi.natDegree_pos.ne' (mem_monic_layer.mp hm).2
  rw [sum_filter, Part58CRT.sum_layers]
  simp_rw [← sum_filter]
  rw [sum_range_succ', empty, sum_empty, add_zero]
  calc
    _ ≤ ∑ j ∈ range D, 5 * (1 / 16 : ℝ) ^ (j + 1) :=
      sum_le_sum (fun _ _ => primeCharge_layer hh hd hq (by omega))
    _ ≤ 1 / 3 := by
      simp_rw [pow_succ, ← mul_sum, ← sum_mul]
      rw [geom_sum_eq (by norm_num : (1 / 16 : ℝ) ≠ 1)]
      rw [show 5 * ((((1 : ℝ) / 16) ^ D - 1) / (1 / 16 - 1) * (1 / 16)) =
          (1 - (1 / 16 : ℝ) ^ D) / 3 by ring]
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 16) D]

/-- Finite degree cutoffs all have the same absolute majorant. -/
theorem weightedMass_bound {h : K[X]} (hh : h ≠ 0) (hd : h.natDegree ≤ 2)
    (hq : 4096 ≤ qK K) (D : ℕ) :
    (∑ F ∈ monicDegLeFinsetK K D, weightedMass h F) ≤ 3 / 2 := by
  have hb := weightedMass_prefix h D
  have hp := mul_le_mul_of_nonneg_right (primeCharge_sum hh hd hq D)
    (show 0 ≤ ∑ F ∈ monicDegLeFinsetK K D, weightedMass h F from
      sum_nonneg (fun F _ => weightedMass_nonneg h F))
  dsimp only at hb
  linarith

/-- The field-dependent geometric majorant for the cumulative coefficients. -/
theorem shortKernel_cum_q_bound {h : K[X]} (hh : h ≠ 0) (hd : h.natDegree ≤ 2)
    (hq : 4096 ≤ qK K) (i : ℕ) :
    |cum (shortKernel h) i| ≤ 3 / 2 * ((qK K : ℝ) ^ (-(1 : ℝ) / 4)) ^ i := by
  have sub : monics K i ⊆ monicDegLeFinsetK K i := by
    intro F hf
    obtain ⟨fm, fd⟩ := mem_monic_layer.mp hf
    exact mem_monicDegLeFinsetK.mpr ⟨fm, fd.le⟩
  have hm : (∑ F ∈ monics K i, weightedMass h F) ≤ 3 / 2 :=
    (sum_le_sum_of_subset_of_nonneg sub (fun F _ _ => weightedMass_nonneg h F)).trans
      (weightedMass_bound hh hd hq i)
  rw [short_average]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hm
    (show (0 : ℝ) ≤ ((qK K : ℝ) ^ (-(1 : ℝ) / 4)) ^ i by positivity))
  rw [sum_mul]
  refine le_of_eq (sum_congr rfl fun F hF => ?_)
  rw [abs_div, abs_of_pos (pow_pos (euler_qpos K) i), weightedMass,
    (mem_monic_layer.mp hF).2, mul_assoc, ← mul_pow,
    ← Real.rpow_add (euler_qpos K), show (-(3 : ℝ) / 4) + (-1 / 4) = -1 by norm_num,
    Real.rpow_neg_one,
    inv_pow, div_eq_mul_inv]

/-- A uniform geometric majorant over the full range of fields. -/
theorem shortKernel_cum_bound {h : K[X]} (hh : h ≠ 0) (hd : h.natDegree ≤ 2)
    (hq : 4096 ≤ qK K) (i : ℕ) :
    |cum (shortKernel h) i| ≤ 3 / 2 * (1 / 4 : ℝ) ^ i :=
  (shortKernel_cum_q_bound hh hd hq i).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (shortRatio_le (by exact_mod_cast hq)) i) (by norm_num))

private theorem shortKernel_cum_zero (h : K[X]) : cum (shortKernel h) 0 = 1 := by
  have layer : monics K 0 = {1} := by
    ext F
    rw [mem_monic_layer, mem_singleton]
    exact ⟨fun x => x.1.natDegree_eq_zero.mp x.2, by rintro rfl; simp⟩
  rw [short_average, layer, sum_singleton, supportWeight_one, pow_zero, div_one]

/-- The limit is explicitly the sum of the cumulative coefficients. -/
def shortSeries (h : K[X]) : ℝ := ∑' i, cum (shortKernel h) i

theorem shortKernel_summable {h : K[X]} (hh : h ≠ 0) (hd : h.natDegree ≤ 2)
    (hq : 4096 ≤ qK K) : Summable (cum (shortKernel h)) := by
  have hs := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num)).mul_left (3 / 2 : ℝ)
  exact hs.of_norm_bounded (fun i => by
    rw [Real.norm_eq_abs]
    exact shortKernel_cum_bound hh hd hq i)

/-- A quantitative lower bound that does not require an Euler product limit. -/
theorem shortSeries_lower {h : K[X]} (hh : h ≠ 0) (hd : h.natDegree ≤ 2)
    (hq : 4096 ≤ qK K) : 1 / 2 ≤ shortSeries h := by
  have hs := shortKernel_summable hh hd hq
  apply ge_of_tendsto hs.hasSum.tendsto_sum_nat
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [sum_range_succ', shortKernel_cum_zero]
  have htail : |∑ i ∈ range n, cum (shortKernel h) (i + 1)| ≤ 1 / 2 := by
    apply (abs_sum_le_sum_abs ..).trans
    apply (sum_le_sum (s := range n) (fun i _ => shortKernel_cum_bound hh hd hq (i + 1))).trans
    simp_rw [pow_succ, ← mul_sum, ← sum_mul]
    rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
    rw [show 3 / 2 * ((((1 : ℝ) / 4) ^ n - 1) / (1 / 4 - 1) * (1 / 4)) =
      (1 - (1 / 4 : ℝ) ^ n) / 2 by ring]
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) n]
  linarith [(abs_le.mp htail).1]

theorem shortMain_tendsto {h : K[X]} (hh : h ≠ 0) (hd : h.natDegree ≤ 2)
    (hq : 4096 ≤ qK K) :
    Tendsto (shortMain h) atTop (𝓝 (shortSeries h)) := by
  have hs := (shortKernel_summable hh hd hq).hasSum.tendsto_sum_nat
  have tail : Tendsto (fun J : ℕ => (J : ℝ) * cum (shortKernel h) J) atTop (𝓝 0) := by
    have lim := (tendsto_pow_const_mul_const_pow_of_lt_one 1
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)).const_mul (3 / 2 : ℝ)
    rw [mul_zero] at lim
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    apply squeeze_zero (fun _ => abs_nonneg _) _ lim
    intro J
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg J), pow_one]
    exact (mul_le_mul_of_nonneg_left (shortKernel_cum_bound hh hd hq J)
      (Nat.cast_nonneg J)).trans_eq (by ring)
  have e : shortMain h = fun J : ℕ =>
      (∑ i ∈ range J, cum (shortKernel h) i) - (J : ℝ) * cum (shortKernel h) J :=
    funext (shortMain_formula h)
  rw [e]
  simpa only [shortSeries, sub_zero] using hs.sub tail

/-- In particular, the short-divisor main term tends to a positive constant. -/
theorem shortMain_tendsto_pos {h : K[X]} (hh : h ≠ 0) (hd : h.natDegree ≤ 2)
    (hq : 4096 ≤ qK K) :
    ∃ S : ℝ, 0 < S ∧ Tendsto (shortMain h) atTop (𝓝 S) :=
  ⟨shortSeries h, lt_of_lt_of_le (by norm_num) (shortSeries_lower hh hd hq),
    shortMain_tendsto hh hd hq⟩

end
end SuperPolyChar2.Part59
