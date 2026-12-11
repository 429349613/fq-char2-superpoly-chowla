import SuperPolyChar2.Part53TwinNormalizationTransfer
import Mathlib.Topology.Order.MonotoneConvergence

/-! # The actual Euler product and its deterministic high-prime tail -/
namespace SuperPolyChar2.Part53InfiniteSingular
open Filter Finset Polynomial
open Part53ArithmeticBoxes Part53HayesBinary Part53MovingBoxes
open Part53MovingSingularBridge Part53TypicalSingularTail Part53TwinNormalizationTransfer
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 900000

def prefixPrimes (d : ℕ) : Finset B[X] := Part53FixedRoughBinPrime.primesUpTo d

def prefixProduct (d : ℕ) (h : B[X]) : ℝ := singularTail (prefixPrimes d) h

/-- The cutoff starts after every possible prime divisor of the nonzero
shift. Convergence below identifies this infimum with the usual product. -/
def singularSeries (h : B[X]) : ℝ := ⨅ k : ℕ, prefixProduct (h.natDegree+k) h

private theorem prefix_mem {d : ℕ} {P : B[X]} :
    P∈prefixPrimes d ↔ P.Monic ∧ Irreducible P ∧ P.natDegree≤d :=
  Part53FixedRoughBinPrime.mem_primesUpTo

private theorem prefix_mono : Monotone prefixPrimes := by
  intro a b ab P hP
  obtain ⟨pm,pi,pd⟩ := prefix_mem.mp hP
  exact prefix_mem.mpr ⟨pm,pi,pd.trans ab⟩

private theorem prefix_nonneg (d : ℕ) (h : B[X]) : 0≤prefixProduct d h := by
  unfold prefixProduct singularTail
  apply prod_nonneg
  intro P hp
  have dp : 1≤P.natDegree := (prefix_mem.mp hp).2.1.natDegree_pos
  let s : ℝ := (Fintype.card B:ℝ)^P.natDegree
  have s2 : 2 ≤ s := by
    dsimp only [s]
    rw [ZMod.card,Nat.cast_ofNat]
    calc
      _ = (2:ℝ)^1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) dp
  change 0≤Part53AbsoluteRayBins.singular s (decide (P ∣ h))
  unfold Part53AbsoluteRayBins.singular
  exact div_nonneg (mul_nonneg (by linarith) (by split <;> linarith)) (sq_nonneg _)

private theorem prefix_split {a b : ℕ} (ab : a≤b) (h : B[X]) :
    prefixProduct b h=prefixProduct a h*singularTail (prefixPrimes b \ prefixPrimes a) h := by
  unfold prefixProduct singularTail
  rw [mul_comm]
  exact (Finset.prod_sdiff (prefix_mono ab)).symm

/-- Once all possible prime divisors have degree below m, the tail has
no positive first-order factor. The estimate is uniform in the shift. -/
theorem high_prime_tail (S : Finset B[X]) {h : B[X]} (hnz : h ≠ 0)
    {m : ℕ} (m0 : 0 < m) (hdeg : h.natDegree < m)
    (pm : ∀ P ∈ S, P.Monic) (pd : ∀ P ∈ S, m≤P.natDegree) :
    1-8*(1/2:ℝ)^m ≤ singularTail S h ∧ singularTail S h ≤ 1 := by
  have Z : hitBudget S h=0 := by
    unfold hitBudget
    apply sum_eq_zero
    intro P hp
    refine ite_eq_right fun dv => ?_
    exact (not_le_of_gt hdeg) ((pd P hp).trans (natDegree_le_of_dvd dv hnz))
  have B := singular_tail_budget S h m0 (by norm_num [ZMod.card]) pm pd
  rw [Z,Real.exp_zero] at B
  refine ⟨?_,B.2⟩
  norm_num [ZMod.card] at B
  linarith only [B.1]

private theorem prefix_tail_bounds {a b : ℕ} (_ab : a≤b) {h : B[X]} (hnz : h ≠ 0)
    (d : h.natDegree≤a) :
    1-8*(1/2:ℝ)^(a+1) ≤ singularTail (prefixPrimes b \ prefixPrimes a) h ∧
      singularTail (prefixPrimes b \ prefixPrimes a) h ≤ 1 := by
  apply high_prime_tail _ hnz (by omega) (by omega)
  · exact fun P hp => (prefix_mem.mp (Finset.mem_sdiff.mp hp).1).1
  · intro P hp
    obtain ⟨hi,ho⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨pm,pi,_⟩ := prefix_mem.mp hi
    by_contra! not
    exact ho (prefix_mem.mpr ⟨pm,pi,by omega⟩)

/-- The finite products in degree order converge for every nonzero shift,
not just on the admissible set. -/
theorem prefix_tendsto_singularSeries {h : B[X]} (hnz : h ≠ 0) :
    Tendsto (fun d => prefixProduct d h) atTop (𝓝 (singularSeries h)) := by
  let d := h.natDegree
  have anti : Antitone (fun k => prefixProduct (d+k) h) := by
    intro a b ab
    have AB : d+a≤d+b := by omega
    change prefixProduct (d+b) h≤prefixProduct (d+a) h
    rw [prefix_split AB h]
    exact mul_le_of_le_one_right (prefix_nonneg _ _) (prefix_tail_bounds AB hnz (by omega)).2
  have bd : BddBelow (Set.range (fun k => prefixProduct (d+k) h)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨k,rfl⟩
    exact prefix_nonneg _ _
  have H : Tendsto (fun k => prefixProduct (d+k) h) atTop (𝓝 (singularSeries h)) :=
    tendsto_atTop_ciInf anti bd
  have shift : Tendsto (fun n : ℕ => n-d) atTop atTop := by
    apply tendsto_atTop.mpr
    intro j
    filter_upwards [eventually_ge_atTop (j+d)] with n hn
    omega
  apply (H.comp shift).congr'
  filter_upwards [eventually_ge_atTop d] with n hn
  change prefixProduct (d+(n-d)) h=prefixProduct n h
  rw [Nat.add_sub_of_le hn]

/-- Truncation at any degree past the shift degree gives a deterministic
relative enclosure for the actual infinite product. -/
theorem prefix_singularSeries_bounds {a : ℕ} {h : B[X]} (hnz : h ≠ 0)
    (ha : h.natDegree≤a) :
    prefixProduct a h*(1-8*(1/2:ℝ)^(a+1)) ≤ singularSeries h ∧
      singularSeries h ≤ prefixProduct a h := by
  have T := prefix_tendsto_singularSeries hnz
  constructor
  · apply le_of_tendsto_of_tendsto tendsto_const_nhds T
    filter_upwards [eventually_ge_atTop a] with b ab
    rw [prefix_split ab h]
    exact mul_le_mul_of_nonneg_left (prefix_tail_bounds ab hnz ha).1 (prefix_nonneg a h)
  · apply le_of_tendsto_of_tendsto T tendsto_const_nhds
    filter_upwards [eventually_ge_atTop a] with b ab
    rw [prefix_split ab h]
    exact mul_le_of_le_one_right (prefix_nonneg a h) (prefix_tail_bounds ab hnz ha).2

private theorem prefix_admissible_lower (a : ℕ) {h : B[X]} (adm : (X*(X+1):B[X]) ∣ h) :
    (1:ℝ)/9 ≤ prefixProduct a h := by
  exact Part53AbsoluteRayBins.monic_singular_one_ninth (prefixPrimes a) (fun P => decide (P ∣ h))
    (by norm_num [ZMod.card]) (fun P hp => (prefix_mem.mp hp).1)
    (fun P hp => (prefix_mem.mp hp).2.1.natDegree_pos)
    (fun _ P hp d => decide_eq_true (binary_linear_dvd (prefix_mem.mp hp).1 d adm))

theorem singularSeries_admissible_lower {h : B[X]} (hnz : h ≠ 0) (adm : (X*(X+1):B[X]) ∣ h) :
    (1:ℝ)/9 ≤ singularSeries h := by
  exact le_of_tendsto_of_tendsto tendsto_const_nhds (prefix_tendsto_singularSeries hnz)
    (Eventually.of_forall (fun n => prefix_admissible_lower n adm))

theorem full_relative_error {n : ℕ} (x : Digits n) (xn : tail x ≠ 0)
    (adm : (X*(X+1):B[X]) ∣ tail x) :
    |singularSeries (tail x) / singularTail (full n) (tail x)-1| ≤ 8*(1/2:ℝ)^n := by
  have D := tail_degree x
  rw [degree_eq_natDegree xn] at D
  have d : (tail x).natDegree<n := WithBot.coe_lt_coe.mp D
  have nn : n-1+1=n := by omega
  have P := prefix_singularSeries_bounds xn (show (tail x).natDegree≤n-1 by omega)
  have pos : 0<prefixProduct (n-1) (tail x) := by
    linarith [prefix_admissible_lower (n-1) adm]
  change |singularSeries (tail x)/prefixProduct (n-1) (tail x)-1| ≤ _
  rw [nn] at P
  apply abs_le.mpr
  constructor
  · have L := (le_div_iff₀ pos).mpr (by simpa only [mul_comm] using P.1)
    linarith only [L]
  · have U : singularSeries (tail x)/prefixProduct (n-1) (tail x)≤1 :=
      (div_le_iff₀ pos).mpr (by rw [one_mul]; exact P.2)
    have G : 0≤8*(1/2:ℝ)^n := by positivity
    linarith only [U,G]

def nonzeroAdmissible (n : ℕ) : Finset (Digits n) := (admissible n).erase 0

private theorem zero_admissible (n : ℕ) : (0:Digits n)∈admissible n := by
  simp [admissible,map_zero]

theorem nonzero_admissible_card (n : ℕ) :
    (nonzeroAdmissible n).card=(admissible n).card-1 :=
  card_erase_of_mem (zero_admissible n)

/-- The omitted zero shift has precisely one point and density 2^(-n). -/
theorem zero_shift_density_tendsto :
    Tendsto (fun n => ((admissible n).card-(nonzeroAdmissible n).card:ℝ)/(2:ℝ)^n)
      atTop (𝓝 0) := by
  have H := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num)
  apply H.congr'
  apply Eventually.of_forall
  intro n
  have A : 1≤(admissible n).card := card_pos.mpr ⟨0,zero_admissible n⟩
  change (1/2:ℝ)^n =
    (((admissible n).card:ℝ)-(nonzeroAdmissible n).card)/(2:ℝ)^n
  rw [nonzero_admissible_card,Nat.cast_sub A,Nat.cast_one,
    show ((admissible n).card:ℝ)-(((admissible n).card:ℝ)-1)=1 by ring,div_pow,one_pow]

private theorem nonzero_tail {n : ℕ} {x : Digits n} (hx : x∈nonzeroAdmissible n) : tail x ≠ 0 := by
  intro z
  apply (mem_erase.mp hx).1
  funext i
  rw [←tail_coeff x i,z,coeff_zero]
  rfl

private theorem comparison_card {n : ℕ} (hn : 3≤n) :
    ((admissible n).card:ℝ)/2 ≤ (nonzeroAdmissible n).card ∧ 0<(nonzeroAdmissible n).card := by
  have C := (div_eq_iff (by positivity : (2:ℝ)^n≠0)).mp
    (binary_admissible_probability (show 2≤n by omega))
  change ((admissible n).card:ℝ)=1/4*2^n at C
  have P : (8:ℝ)≤2^n := by
    calc
      _ = (2:ℝ)^3 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hn
  have A2 : 2≤(admissible n).card := by
    exact_mod_cast (show (2:ℝ)≤(admissible n).card by linarith only [C,P])
  have A1 : 1≤(admissible n).card := by omega
  constructor
  · rw [nonzero_admissible_card,Nat.cast_sub A1,Nat.cast_one]
    have B : (2:ℝ)≤(admissible n).card := by exact_mod_cast A2
    linarith
  · rw [nonzero_admissible_card]
    omega

/-- Removing the zero shift preserves all the established convergence in
probability statements on the actual admissible set. -/
theorem inProbOne_nonzero (f : ∀ n, Digits n → ℝ) (H : InProbOne admissible f) :
    InProbOne nonzeroAdmissible f := by
  intro ε ε0
  have V : Tendsto (fun n => 2*failures admissible f ε n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (H ε ε0).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds V
    (Eventually.of_forall (fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) ?_
  filter_upwards [eventually_ge_atTop (3:ℕ)] with n hn
  let A := admissible n
  let B := nonzeroAdmissible n
  let a := A.filter (fun x => ε < |f n x-1|)
  let b := B.filter (fun x => ε < |f n x-1|)
  have cb : (b.card:ℝ)≤a.card := by
    exact_mod_cast card_le_card (by
      intro x hx
      have H := mem_filter.mp hx
      exact mem_filter.mpr ⟨(mem_erase.mp H.1).2,H.2⟩ : b⊆a)
  obtain ⟨L,pos⟩ := comparison_card hn
  have B0 : (0:ℝ)<B.card := by exact_mod_cast pos
  have A0 : (0:ℝ)<A.card := by exact_mod_cast card_pos.mpr ⟨0,zero_admissible n⟩
  change (b.card:ℝ)/(B.card:ℝ) ≤ 2*((a.card:ℝ)/(A.card:ℝ))
  calc
    _ ≤ (a.card:ℝ)/(B.card:ℝ) := div_le_div_of_nonneg_right cb B0.le
    _ ≤ (a.card:ℝ)/((A.card:ℝ)/2) := div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) L
    _ = _ := by field_simp

def infinitePrimeScale (n : ℕ) (x : Digits n) : ℝ :=
  primeScale n*singularSeries (tail x)

/-- The infinite-series normalization is a deterministic small relative
change on every nonzero admissible shift. -/
theorem infinite_prime_ratio_one :
    InProbOne nonzeroAdmissible (fun n x => infinitePrimeScale n x/fullPrimeScale n x) := by
  intro ε ε0
  have H := primeScale_div_powerScale
  have pq : ∀ᶠ n in atTop, primeScale n≠0 := by
    filter_upwards [(Metric.tendsto_nhds.mp H) 1 (by norm_num)] with n h
    intro e
    simp [Real.dist_eq,e] at h
  have geo := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num)
  have E : Tendsto (fun n => 8*(1/2:ℝ)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using geo.const_mul 8
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [pq,(Metric.tendsto_nhds.mp E) ε ε0] with n p0 en
  rw [Real.dist_eq,sub_zero] at en
  unfold failures
  have em : (nonzeroAdmissible n).filter (fun x =>
      ε < |infinitePrimeScale n x/fullPrimeScale n x-1|)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    have adm : (X*(X+1):B[X]) ∣ tail x := (mem_filter.mp (mem_erase.mp ha).2).2
    have R := full_relative_error x (nonzero_tail ha) adm
    have C : infinitePrimeScale n x/fullPrimeScale n x =
        singularSeries (tail x)/singularTail (full n) (tail x) := by
      unfold infinitePrimeScale fullPrimeScale
      rw [mul_div_mul_left _ _ p0]
    rw [C] at hb
    have en' : 8*(1/2:ℝ)^n≤ε := (abs_lt.mp en).2.le
    exact (not_lt_of_ge (R.trans en')) hb
  rw [em,card_empty,Nat.cast_zero,zero_div]

/-- The full infinite-product version of the normalization transfer,
with its upstream moving twin estimate retained as an explicit input. -/
theorem actual_twins_infinite_prime_of_moving (w height : ℕ → ℕ)
    (wlim : Tendsto w atTop atTop) (m : ∀ n, ↥(passed n (w n)) → ℕ)
    (moving_input : InProbOne admissible
      (fun n x => twins n x/movingScale w height m n x)) :
    InProbOne nonzeroAdmissible (fun n x => twins n x/infinitePrimeScale n x) := by
  refine inProbOne_transfer nonzeroAdmissible twins fullPrimeScale infinitePrimeScale ?_
    (inProbOne_nonzero _ (actual_twins_prime_normalized_of_moving w height wlim m moving_input))
    infinite_prime_ratio_one
  have H := primeScale_div_powerScale
  filter_upwards [(Metric.tendsto_nhds.mp H) 1 (by norm_num)] with n h
  intro x hx
  have p0 : primeScale n≠0 := by
    intro e
    simp [Real.dist_eq,e] at h
  have adm : (X*(X+1):B[X]) ∣ tail x := (mem_filter.mp (mem_erase.mp hx).2).2
  have s0 : singularTail (full n) (tail x)≠0 := by
    have L := prefix_admissible_lower (n-1) adm
    change (1:ℝ)/9 ≤ singularTail (full n) (tail x) at L
    linarith
  exact mul_ne_zero p0 s0
end
end SuperPolyChar2.Part53InfiniteSingular
#print axioms SuperPolyChar2.Part53InfiniteSingular.prefix_tendsto_singularSeries
#print axioms SuperPolyChar2.Part53InfiniteSingular.full_relative_error

#print axioms SuperPolyChar2.Part53InfiniteSingular.zero_shift_density_tendsto
#print axioms SuperPolyChar2.Part53InfiniteSingular.actual_twins_infinite_prime_of_moving

