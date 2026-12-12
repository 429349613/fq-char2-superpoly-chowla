import Mathlib.RingTheory.PowerSeries.Trunc
import SuperPolyChar2.Part43bResidueSeries
import SuperPolyChar2.Part43aOrbitEnumeration

/-! # Binary correlation digits in all degrees and the denominator ideal -/

namespace SuperPolyChar2.ExtensionDigits
open Polynomial Finset Char2Chowla.Part27a1 Part43e Part43a Part43b
open scoped Classical
attribute [local instance] fintypeMonicDegK fintypeDegreeLTK

local notation "K" => ZMod 2
local notation "M" => MonicDegK K

private theorem linear_irred {p : K[X]} (h : p.natDegree = 1) : Irreducible p := by
  have hn : p ≠ 0 := by intro he; simp [he] at h
  exact irreducible_of_degree_eq_one (by rw [degree_eq_natDegree hn, h]; rfl)

private theorem zero_layer (x : M 0) : muK (x.1 + 1) = 0 := by
  rw [eq_one_of_monic_natDegree_zero x.2.1 x.2.2, CharTwo.add_self_eq_zero, muK_zero]

private theorem one_layer (x : M 1) : muK x.1 = -1 ∧ muK (x.1+1) = -1 :=
  ⟨muK_irreducible (linear_irred x.2.2),
   muK_irreducible (linear_irred (by rw [natDegree_add_one, x.2.2]))⟩

private theorem twin_three : twinSquarefreeCount 3 = 0 := by
  rw [show 3=2*1+1 by rfl, odd_count_residueMass]
  suffices ∀ x : M 1, residueMass x.1 = 0 by simp [this]
  intro x
  have hi := linear_irred x.2.2
  have hc : ¬IsCoprime (0:K[X]) x.1 := by
    rw [isCoprime_comm,hi.coprime_iff_not_dvd]
    simp
  unfold residueMass
  apply sum_eq_zero
  intro r _
  have hr : r.1.natDegree = 0 := by
    by_cases hz : r.1=0
    · simp [hz]
    have hh := natDegree_lt_of_mem_degreeLTK r.2 hz
    have := x.2.2
    omega
  have hr' : r.1 = 0 ∨ r.1 = 1 := by
    have hb : ∀ t : K, t=0 ∨ t=1 := by decide
    rcases hb (r.1.coeff 0) with he|he <;> rw [eq_C_of_natDegree_eq_zero hr,he] <;> simp
  rcases hr' with he|he <;> simp [residueWeight,he,hc,CharTwo.add_self_eq_zero]

private theorem twin_small : twinSquarefreeCount 2 = 2 ∧ twinSquarefreeCount 4 = 4 := by
  have h0 : twinSquarefreeCount 0 = 0 := by
    unfold twinSquarefreeCount
    exact sum_eq_zero (fun x _ => by rw [zero_layer x]; ring)
  have h1 : twinSquarefreeCount 1 = 2 := by
    unfold twinSquarefreeCount
    simp [fun x => (one_layer x).1,fun x => (one_layer x).2,card_monicDegK,qK,ZMod.card]
  have h2 := twinSquarefreeCount_recurrence 0
  have h4 := twinSquarefreeCount_recurrence 1
  norm_num [h0,h1,twin_three] at h2 h4
  omega

private noncomputable def weight {n : ℕ} (x : M n) := muK x.1 * muK (x.1+1)

private theorem range_weight {n : ℕ} (x : M n) : -1 ≤ weight x ∧ weight x ≤ 1 := by
  rw [←abs_le,weight,abs_mul]
  simpa using mul_le_mul (abs_muK_le_one x.1) (abs_muK_le_one (x.1+1))
    (abs_nonneg _) (by decide : (0:ℤ) ≤ 1)

private theorem sum_sq (n : ℕ) : twinSquarefreeCount n = ∑ x : M n, weight x ^ 2 := by
  simp only [twinSquarefreeCount,weight,mul_pow]
  congr 1
  congr 1
  exact Subsingleton.elim ..

private theorem sum_w (n : ℕ) : correlationSum n = ∑ x : M n, weight x := by
  unfold correlationSum weight
  congr 1
  congr 1
  exact Subsingleton.elim ..

private theorem bound (n : ℕ) :
    -twinSquarefreeCount n ≤ correlationSum n ∧ correlationSum n ≤ twinSquarefreeCount n := by
  rw [sum_sq, ←Finset.sum_neg_distrib]
  rw [sum_w]
  constructor <;> apply sum_le_sum <;> intro x _
  all_goals
    obtain ⟨hl,hu⟩ := range_weight x
    interval_cases weight x <;> norm_num

private theorem negative_pair : correlationSum 2 = -2 := by
  have hd : asCoordinate.natDegree=2 := by unfold asCoordinate; compute_degree!
  have hm : asCoordinate.Monic := by exact (monic_X.pow 2).add_of_left (by simp)
  let x : M 2 := ⟨asCoordinate,hm,hd⟩
  let y : M 2 := ⟨asCoordinate+1,hm.add_of_left (by
    rw [degree_eq_natDegree one_ne_zero,degree_eq_natDegree hm.ne_zero,hd]; norm_num),
    by rw [natDegree_add_one,hd]⟩
  have hx : muK asCoordinate = 1 := by
    have h := prime_comp_mobius (Q:=X+C (0:K)) (linear_irred (by simp))
    rw [nextCoeff_X_add_C] at h
    simpa using h
  have hy : muK (asCoordinate+1) = -1 := by
    have h := prime_comp_mobius (Q:=X+C (1:K)) (linear_irred (by simp))
    rw [nextCoeff_X_add_C] at h
    simpa [add_comp] using h
  have hne : x≠y := by
    intro h
    have h' : asCoordinate=asCoordinate+1 := congrArg Subtype.val h
    simp at h'
  have hsum : (4:ℤ) ≤ twinSquarefreeCount 2 - correlationSum 2 := by
    rw [sum_sq]
    rw [sum_w]
    rw [←Finset.sum_sub_distrib]
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (f:=fun t : M 2 => weight t ^ 2 - weight t)
      (Finset.subset_univ ({x,y} : Finset (M 2)))
      (fun i _ _ => by
        obtain ⟨hl,hu⟩ := range_weight i
        interval_cases weight i <;> norm_num)
    have hw : weight x = -1 := by simp [weight,x,hx,hy]
    have hw' : weight y = -1 := by simp [weight,y,add_assoc,CharTwo.add_self_eq_zero,hx,hy]
    norm_num [hne,hw,hw'] at hle
    rwa [Finset.sum_sub_distrib]
  have hlow := (bound 2).1
  rw [twin_small.1] at hlow hsum
  omega

private theorem positive_four : correlationSum 4 = 4 := by
  have hd : asCoordinate.natDegree=2 := by unfold asCoordinate; compute_degree!
  have hm : asCoordinate.Monic := by exact (monic_X.pow 2).add_of_left (by simp)
  let x : M 4 := ⟨X+asCoordinate^2,(hm.pow 2).add_of_right (by
    rw [degree_eq_natDegree X_ne_zero,degree_eq_natDegree (hm.pow 2).ne_zero,
      natDegree_pow,hd]; norm_num),by
    rw [natDegree_add_eq_right_of_natDegree_lt (by rw [natDegree_pow,hd];simp),
      natDegree_pow,hd]⟩
  have hw : weight x=1 := by
    apply Eq.trans (swapped_orbit_weight ((translation_swapped_iff x.1).mpr
      ⟨X^2,by simp [x,pow_comp]⟩))
    exact ite_eq_left (swapped_witness_squarefree (by decide : 2≤2))
  have hpos : 0 < twinSquarefreeCount 4 + correlationSum 4 := by
    rw [sum_sq]
    rw [sum_w]
    rw [←Finset.sum_add_distrib]
    apply sum_pos' _ ⟨x,mem_univ _,by norm_num [hw]⟩
    intro i _
    obtain ⟨hl,hu⟩ := range_weight i
    interval_cases weight i <;> norm_num
  have hu := (bound 4).2
  have he := (ZMod.intCast_eq_intCast_iff' _ _ 8).mp (correlation_mod_eight (by decide : 3≤4))
  rw [twin_small.2] at hu he hpos
  norm_num at he
  omega

/-- The full finite prefix before the prime-count congruence begins. -/
theorem initial_values : correlationSum 0=0 ∧ correlationSum 1=2 ∧
    correlationSum 2= -2 ∧ correlationSum 3=0 ∧ correlationSum 4=4 := by
  refine ⟨?_,?_,negative_pair,?_,positive_four⟩
  · exact sum_eq_zero (fun x _ => by rw [zero_layer x,mul_zero])
  · unfold correlationSum
    simp [fun x => (one_layer x).1,fun x => (one_layer x).2,card_monicDegK,qK,ZMod.card]
  · have h := bound 3
    rw [twin_three] at h
    omega

/-- The two squarefree progressions in the valuation-two locus. -/
theorem valuation_two_iff {n : ℕ} (hn : 5 ≤ n) :
    padicValInt 2 (correlationSum n) = 2 ↔
    ∃ s : ℕ, Squarefree s ∧ (n=4*s+1 ∨ n=4*s+2) := by
  have hp : 0 < (n-1)/2 := by omega
  rw [correlation_valuation_two_iff hn,← odd_Iq_iff hp,odd_Iq_iff_twice_squarefree hp]
  exact exists_congr (fun s => and_congr_right (fun _ => by omega))

/-- Exact coefficients of the third digit, using Euclidean division even for negative sums. -/
theorem correlationBitSeries_coeff_exact (n : ℕ) :
    PowerSeries.coeff n correlationBitSeries =
      if n=2 ∨ n=4 ∨ (∃ s : ℕ, Squarefree s ∧ (n=4*s+1 ∨ n=4*s+2))
      then 1 else 0 := by
  by_cases hn : 5 ≤ n
  · rw [Part43b.correlationBitSeries_coeff hn]
    have hp : 0 < (n-1)/2 := by omega
    have ho := odd_Iq_iff_twice_squarefree hp
    have hi : Odd (Iq K ((n-1)/2)) ↔
        n=2 ∨ n=4 ∨ (∃ s : ℕ, Squarefree s ∧ (n=4*s+1 ∨ n=4*s+2)) := by
      rw [ho,or_iff_right (show n≠2 by omega),or_iff_right (show n≠4 by omega)]
      clear ho
      exact exists_congr (fun s => and_congr_right (fun _ => by omega))
    split_ifs with h
    · exact (ZMod.natCast_eq_one_iff_odd).mpr (hi.mpr h)
    · exact ZMod.natCast_eq_zero_iff_even.mpr (Nat.not_odd_iff_even.mp ((not_congr hi).mpr h))
  · have he : ¬ ∃ s : ℕ, Squarefree s ∧ (n=4*s+1 ∨ n=4*s+2) := by
      rintro ⟨s,hs,hsn⟩
      have := hs.ne_zero
      omega
    simp only [he, or_false]
    obtain ⟨h0,h1,h2,h3,h4⟩ := initial_values
    rw [correlationBitSeries,PowerSeries.coeff_mk]
    interval_cases n <;> norm_num [h0,h1,h2,h3,h4]; decide

local notation "R" => ZMod 8

/-- A polynomial denominator is allowed to have arbitrary constant term. -/
def clears (q : R[X]) : Prop := ∃ p : R[X],
  (q : PowerSeries R) * correlationResidueSeries = (p : PowerSeries R)

private theorem const_two : C (2:R) = (2:R[X]) := by
  rw [show (2:R)=1+1 by norm_num,map_add,map_one];norm_num

private theorem clears_two : clears 2 := by
  let f := (C (2:R) : PowerSeries R) * correlationResidueSeries
  have he : (2 : R[X]) = C (2:R) := const_two.symm
  rw [he]
  refine ⟨PowerSeries.trunc 5 f,?_⟩
  apply PowerSeries.ext
  intro n
  rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
  split_ifs with h
  · rfl
  rw [Polynomial.coe_C,PowerSeries.coeff_C_mul,correlationResidueSeries,PowerSeries.coeff_mk]
  have hd := correlation_Iq_mod_eight (n:=n) (by omega)
  have hz : (2:ℤ) * correlationSum n % 8 = 0 := by omega
  have hc := (ZMod.intCast_eq_intCast_iff' ((2:ℤ)*correlationSum n) 0 8).mpr (by
    norm_num;omega)
  simpa using hc

private theorem clears_of_even {q : R[X]} (he : 2 ∣ q) : clears q := by
  obtain ⟨p,hp⟩ := clears_two
  obtain ⟨b,rfl⟩ := he
  refine ⟨b*p,?_⟩
  rw [mul_comm (2:R[X]) b,Polynomial.coe_mul,Polynomial.coe_mul,mul_assoc,hp]

private theorem clears_sub {q r : R[X]} (hq : clears (q+r)) (hr : clears r) :
    clears q := by
  obtain ⟨p,hp⟩ := hq
  obtain ⟨s,hs⟩ := hr
  refine ⟨p-s,?_⟩
  rw [Polynomial.coe_add,add_mul,hs] at hp
  have hsub : ((p-s : R[X]) : PowerSeries R) = (p : PowerSeries R) - (s : PowerSeries R) :=
    map_sub (Polynomial.coeToPowerSeries.ringHom : R[X] →+* PowerSeries R) p s
  rw [hsub]
  exact eq_sub_of_add_eq hp

private theorem clears_of_mul_X {q : R[X]} (hq : clears (q*X)) : clears q := by
  obtain ⟨p,hp⟩ := hq
  rw [mul_comm q X,Polynomial.coe_mul,Polynomial.coe_X,mul_assoc] at hp
  have h0 : p.coeff 0 = 0 := by
    rw [← Polynomial.coeff_coe,← hp]
    simp
  obtain ⟨b,rfl⟩ := X_dvd_iff.mpr h0
  rw [Polynomial.coe_mul,Polynomial.coe_X] at hp
  exact ⟨b,PowerSeries.X_mul_cancel hp⟩

/-- Exactly the even polynomials clear the series modulo eight. -/
theorem denominator_iff (q : R[X]) : clears q ↔ 2 ∣ q := by
  refine ⟨?_,clears_of_even⟩
  induction q using Polynomial.recOnHorner with
  | M0 => exact fun _ => dvd_zero _
  | MC p a h0 _ ih =>
    intro h
    have hc : ¬IsUnit a := by
      intro hu
      obtain ⟨s,hs⟩ := h
      exact correlationResidueSeries_nonrational ⟨s,p+C a,by simp [h0,hu],hs⟩
    have he : (2 : R[X]) ∣ C a := by
      have hcases : ∀ t : R, (∃ b, t*b=1) ∨ ∃ b, t=2*b := by decide
      rcases hcases a with ⟨b,hb⟩|⟨b,hb⟩
      · exact (hc (isUnit_of_dvd_one ⟨b,hb.symm⟩)).elim
      · exact ⟨C b,by rw [hb,map_mul,const_two]⟩
    exact dvd_add (ih (clears_sub h (clears_of_even he))) he
  | MX p _ ih => exact fun h => dvd_mul_of_dvd_left (ih (clears_of_mul_X h)) _

/-- The denominator ideal as an equality of sets. -/
theorem denominator_ideal :
    {q : R[X] | ∃ p : R[X], (q : PowerSeries R) * correlationResidueSeries = p} =
    (Ideal.span ({2} : Set R[X]) : Set R[X]) := by
  ext q
  exact (denominator_iff q).trans Ideal.mem_span_singleton.symm

/-- The indicator of exponents four times a squarefree positive integer. -/
noncomputable def fourthSeries (A : Type) [CommRing A] : PowerSeries A :=
  PowerSeries.mk fun n => if ∃ s : ℕ, Squarefree s ∧ n=4*s then 1 else 0

local notation "Y" => PowerSeries.X

private theorem paired_coeff (A : Type) [CommRing A] (n : ℕ) :
    PowerSeries.coeff n ((Y + Y^2) * fourthSeries A) =
      if ∃ s : ℕ, Squarefree s ∧ (n=4*s+1 ∨ n=4*s+2) then 1 else 0 := by
  have hc (k : ℕ) :
      PowerSeries.coeff n (Y^k * fourthSeries A) =
        if ∃ s : ℕ, Squarefree s ∧ n=4*s+k then 1 else 0 := by
    rw [PowerSeries.coeff_X_pow_mul',fourthSeries,PowerSeries.coeff_mk]
    split_ifs <;> first | rfl | grind
  have h1 := hc 1
  rw [pow_one] at h1
  rw [add_mul,map_add,h1,hc 2]
  split_ifs with a b c
  all_goals grind

private theorem offset_large {n : ℕ} (h : ∃ s : ℕ, Squarefree s ∧ (n=4*s+1 ∨ n=4*s+2)) :
    5 ≤ n := by
  obtain ⟨s,hs,he⟩ := h
  have := hs.ne_zero
  omega

/-- The generating series for the extracted bit, including the degree-two exception. -/
theorem correlationBitSeries_eq :
    correlationBitSeries = Y^2 + Y^4 + (Y + Y^2) * fourthSeries K := by
  apply PowerSeries.ext
  intro n
  rw [correlationBitSeries_coeff_exact, map_add,map_add,paired_coeff,
    PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
  by_cases hn : 5 ≤ n
  · simp [show n≠2 by omega,show n≠4 by omega]
  have h := mt (@offset_large n) hn
  simp only [h,or_false,ite_false,add_zero]
  split_ifs <;> first | omega | simp

/-- The original series over the residue ring, with no prefix omitted. -/
theorem correlationResidueSeries_eq :
    correlationResidueSeries = 2*Y - 2*Y^2 + 4*Y^4 +
      4*((Y + Y^2) * fourthSeries R) := by
  apply PowerSeries.ext
  intro n
  rw [correlationResidueSeries,PowerSeries.coeff_mk,map_add,map_add,map_sub,
    PowerSeries.coeff_ofNat_mul,PowerSeries.coeff_ofNat_mul,PowerSeries.coeff_ofNat_mul,
    PowerSeries.coeff_ofNat_mul,PowerSeries.coeff_X,PowerSeries.coeff_X_pow,
    PowerSeries.coeff_X_pow,paired_coeff]
  by_cases hn : 5 ≤ n
  · simp only [show n≠1 by omega,show n≠2 by omega,show n≠4 by omega,
      ite_false,mul_zero,sub_zero,zero_add,add_zero]
    have ho := correlation_mod_eight_eq_four_iff hn
    rw [odd_Iq_iff_twice_squarefree (by omega : 0 < (n-1)/2)] at ho
    have he : correlationSum n % 8 = 4 ↔
        ∃ s : ℕ, Squarefree s ∧ (n=4*s+1 ∨ n=4*s+2) := by
      rw [ho]
      clear ho
      exact exists_congr (fun s => and_congr_right (fun _ => by omega))
    split_ifs with h
    · have hm := he.mpr h
      have hc := (ZMod.intCast_eq_intCast_iff' (correlationSum n) 4 8).mpr (by norm_num; exact hm)
      simpa using hc
    · have hm := (not_congr he).mpr h
      have hd := correlation_Iq_mod_eight hn
      have hc := (ZMod.intCast_eq_intCast_iff' (correlationSum n) 0 8).mpr (by norm_num; omega)
      simpa using hc
  · have h := mt (@offset_large n) hn
    simp only [h,ite_false,mul_zero,add_zero]
    obtain ⟨h0,h1,h2,h3,h4⟩ := initial_values
    interval_cases n <;> norm_num [h0,h1,h2,h3,h4]

end SuperPolyChar2.ExtensionDigits
