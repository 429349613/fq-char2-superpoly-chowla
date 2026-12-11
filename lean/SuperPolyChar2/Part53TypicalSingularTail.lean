import SuperPolyChar2.Part53ArithmeticBoxes
import SuperPolyChar2.Part53MovingBoxes
import SuperPolyChar2.Part33aSelberg1DApModQ

/-! # Typical singular tail on binary shifts, with admissibility conditioning -/
namespace SuperPolyChar2.Part53TypicalSingularTail
open Polynomial Finset Filter Char2Chowla.Part27a1
open Part53HayesBinary Part53ArithmeticBoxes Part53MovingBoxes
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 900000

private def freeTailEquiv (n : ℕ) : Digits n ≃ degreeLT (ZMod 2) n := by
  apply Equiv.ofBijective (fun x => ⟨tail x,mem_degreeLT.mpr (tail_degree x)⟩)
  constructor
  · intro x y e
    have D : tail x=tail y := congrArg Subtype.val e
    funext i
    rw [←tail_coeff x i,←tail_coeff y i,D]
  · intro p
    let x : Digits n := fun i => p.val.coeff i.val
    refine ⟨x,Subtype.ext ?_⟩
    ext j
    by_cases low : j<n
    · exact tail_coeff x ⟨j,low⟩
    · have H := (degree_lt_iff_coeff_zero _ _).mp (mem_degreeLT.mp p.property)
      rw [tail_coeff_ge x (by omega),H j (by omega)]

/-- Modulo a monic polynomial of degree d≤n, exactly 2^(n-d) of the
2^n free shifts are divisible by it. No primality assumption is needed. -/
theorem free_shift_dvd_card {n : ℕ} {P : (ZMod 2)[X]} (pm : P.Monic)
    (dn : P.natDegree≤n) :
    (univ.filter (fun x : Digits n => P ∣ tail x)).card = 2^(n-P.natDegree) := by
  let _ : Fintype (degreeLT (ZMod 2) n) := fintypeDegreeLTK _ _
  let e := (freeTailEquiv n).subtypeEquiv
    (p:=fun x => P ∣ tail x) (q:=fun y => P ∣ y.val) (fun _ => Iff.rfl)
  have H := Fintype.card_congr e
  simp only [Fintype.card_subtype] at H
  rw [H]
  simpa [qK,ZMod.card] using
    (Part33a.card_degreeLTK_ap_dvd (K:=ZMod 2) (Q:=1) (D:=P) (C:=0) pm isCoprime_one_left dn)

theorem free_shift_dvd_probability {n : ℕ} {P : (ZMod 2)[X]} (pm : P.Monic)
    (dn : P.natDegree≤n) :
    ((univ.filter (fun x : Digits n => P ∣ tail x)).card:ℝ)/(2:ℝ)^n =
      (1/2:ℝ)^P.natDegree := by
  rw [free_shift_dvd_card pm dn,Nat.cast_pow]
  norm_num only [Nat.cast_ofNat]
  have E : (2:ℝ)^n=2^(n-P.natDegree)*2^P.natDegree := by rw [←pow_add,Nat.sub_add_cancel dn]
  rw [E,div_pow,one_pow]
  field_simp

theorem hitBudget_nonneg (S : Finset (ZMod 2)[X]) (h : (ZMod 2)[X]) :
    0≤hitBudget S h := by
  apply sum_nonneg
  intro P _
  change 0≤(if P ∣ h then 1/((Fintype.card (ZMod 2):ℝ)^P.natDegree-1) else 0)
  split
  · have H : (1:ℝ)≤(Fintype.card (ZMod 2):ℝ)^P.natDegree :=
      one_le_pow₀ (by norm_num [ZMod.card])
    exact div_nonneg (by norm_num) (sub_nonneg.mpr H)
  · norm_num

/-- First-order divisor mass is small in expectation, by summing the
exact divisibility probabilities. The truncation can be any finite subset
of degree m through n, in particular the omitted monic primes. -/
theorem mean_hitBudget {n m : ℕ} (S : Finset (ZMod 2)[X]) (m0 : 0 < m)
    (pm : ∀ P ∈ S, P.Monic)
    (dlo : ∀ P ∈ S, m≤P.natDegree)
    (dhi : ∀ P ∈ S, P.natDegree≤n) :
    (∑ x : Digits n,hitBudget S (tail x))/(2:ℝ)^n ≤ 4*(1/2:ℝ)^m := by
  let a (P : (ZMod 2)[X]) : ℝ := 1/(2^P.natDegree-1)
  have term (P : (ZMod 2)[X]) (hp : P ∈ S) :
      (∑ x : Digits n,if P ∣ tail x then a P else 0)/(2:ℝ)^n ≤
        2*(1/2:ℝ)^(2*P.natDegree) := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm,mul_div_assoc,
      free_shift_dvd_probability (pm P hp) (dhi P hp)]
    have D : (2:ℝ)≤2^P.natDegree := by
      calc
        _ = (2:ℝ)^1 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (m0.trans_le (dlo P hp))
    have aB : a P≤2/(2:ℝ)^P.natDegree := by
      dsimp [a]
      apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
      linarith
    calc
      _ ≤ (2/(2:ℝ)^P.natDegree)*(1/2:ℝ)^P.natDegree :=
        mul_le_mul_of_nonneg_right aB (by positivity)
      _ = _ := by rw [show 2*P.natDegree=P.natDegree+P.natDegree by omega,pow_add,div_pow,one_pow]; ring
  have GEO := Part53AbsoluteRayBins.monic_geometric_loss S m
    (by norm_num [ZMod.card]) pm dlo
  have GE : (∑ P ∈ S,(1/2:ℝ)^(2*P.natDegree)) ≤ 2*(1/2:ℝ)^m := by
    norm_num [ZMod.card] at GEO
    convert GEO using 1
    ring
  have rearrange :
      (∑ x : Digits n,hitBudget S (tail x))/(2:ℝ)^n =
        ∑ P ∈ S,(∑ x : Digits n,if P ∣ tail x then a P else 0)/(2:ℝ)^n := by
    simp only [hitBudget,ZMod.card,Nat.cast_ofNat,a]
    rw [sum_comm,sum_div]
  rw [rearrange]
  calc
    _ ≤ ∑ P ∈ S,2*(1/2:ℝ)^(2*P.natDegree) := sum_le_sum term
    _ ≤ _ := by rw [←mul_sum]; linarith only [GE]

/-- Markov after conditioning on any admissible set having density ≥ δ.
No independence of the divisibility events is used. -/
theorem conditional_hitBudget_bound {n m : ℕ} (S : Finset (ZMod 2)[X])
    (A : Finset (Digits n)) (m0 : 0 < m)
    (pm : ∀ P ∈ S, P.Monic)
    (dlo : ∀ P ∈ S, m≤P.natDegree)
    (dhi : ∀ P ∈ S, P.natDegree≤n)
    {δ t : ℝ} (δ0 : 0<δ) (t0 : 0<t) (dens : δ*(2:ℝ)^n≤(A.card:ℝ)) :
    ((A.filter (fun x => t≤hitBudget S (tail x))).card:ℝ)/(A.card:ℝ) ≤
      (4*(1/2:ℝ)^m)/(δ*t) := by
  let B := A.filter (fun x => t≤hitBudget S (tail x))
  have ac : 0<(A.card:ℝ) := (mul_pos δ0 (by positivity)).trans_le dens
  have M : (B.card:ℝ)*t ≤ ∑ x : Digits n,hitBudget S (tail x) := by
    calc
      _ = ∑ _x ∈ B,t := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ x ∈ B,hitBudget S (tail x) :=
        sum_le_sum (fun x hx => (mem_filter.mp hx).2)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hitBudget_nonneg S _)
  have E := (div_le_iff₀ (show (0:ℝ)<2^n by positivity)).mp
    (mean_hitBudget S m0 pm dlo dhi)
  change (B.card:ℝ)/(A.card:ℝ) ≤ _
  apply (div_le_div_iff₀ ac (mul_pos δ0 t0)).mpr
  have D := mul_le_mul_of_nonneg_left dens
    (show (0:ℝ)≤4*(1/2:ℝ)^m by positivity)
  have Mt := mul_le_mul_of_nonneg_left (M.trans E) δ0.le
  nlinarith only [D,Mt]

/-- On the complement of the Markov exceptional set the true finite
singular product is near 1, with additive error controlled explicitly. -/
theorem conditional_singular_tail_bound {n m : ℕ} (S : Finset (ZMod 2)[X])
    (A : Finset (Digits n)) (m0 : 0 < m)
    (pm : ∀ P ∈ S, P.Monic) (dlo : ∀ P ∈ S, m≤P.natDegree)
    (dhi : ∀ P ∈ S, P.natDegree≤n)
    {δ t ε : ℝ} (δ0 : 0<δ) (t0 : 0<t) (dens : δ*(2:ℝ)^n≤(A.card:ℝ))
    (low : 8*(1/2:ℝ)^m≤ε) (high : Real.exp t-1≤ε) :
    ((A.filter (fun x => ε < |singularTail S (tail x)-1|)).card:ℝ)/(A.card:ℝ) ≤
      (4*(1/2:ℝ)^m)/(δ*t) := by
  have subset :
      A.filter (fun x => ε < |singularTail S (tail x)-1|) ⊆
        A.filter (fun x => t≤hitBudget S (tail x)) := by
    intro x hx
    refine mem_filter.mpr ⟨(mem_filter.mp hx).1,?_⟩
    by_contra! ht
    have H := singular_tail_budget S (tail x) m0 (by norm_num [ZMod.card]) pm dlo
    have Hlo : 1-8*(1/2:ℝ)^m ≤ singularTail S (tail x) := by
      norm_num [ZMod.card] at H
      linarith only [H.1]
    have Hhi := H.2.trans (Real.exp_monotone ht.le)
    have absok : |singularTail S (tail x)-1|≤ε := abs_le.mpr (by constructor <;> linarith)
    exact (not_lt_of_ge absok) (mem_filter.mp hx).2
  exact (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card subset)
    (Nat.cast_nonneg _)).trans (conditional_hitBudget_bound S A m0 pm dlo dhi δ0 t0 dens)

/-- The binary local admissibility restriction has steady 1/4 density
on the whole free shift space once the degree is at least two. -/
theorem binary_admissible_probability {n : ℕ} (hn : 2≤n) :
    ((univ.filter (fun x : Digits n => (X*(X+1):(ZMod 2)[X]) ∣ tail x)).card:ℝ)/(2:ℝ)^n =
      1/4 := by
  have pm : (X*(X+1):(ZMod 2)[X]).Monic := monic_X.mul (monic_X_add_C 1)
  have D : (X*(X+1):(ZMod 2)[X]).natDegree=2 := by
    change (X*(X+C (1:ZMod 2))).natDegree=2
    rw [monic_X.natDegree_mul (monic_X_add_C 1),natDegree_X]
    simp
  rw [free_shift_dvd_probability pm (by simpa only [D] using hn),D]
  norm_num

/-- As the cutoff diverges, the omitted singular product tends to one
in probability inside any fixed-positive-density admissible set.
The finite truncations here contain only degrees at most n. -/
theorem typical_singular_tail_tendsto
    (S : ℕ → Finset (ZMod 2)[X]) (A : ∀ n, Finset (Digits n)) (m : ℕ → ℕ)
    (mlim : Tendsto m atTop atTop) {δ ε : ℝ} (δ0 : 0<δ) (ε0 : 0<ε)
    (ok : ∀ᶠ n in atTop, δ*(2:ℝ)^n≤((A n).card:ℝ) ∧
      (∀ P ∈ S n, P.Monic ∧ m n≤P.natDegree ∧ P.natDegree≤n)) :
    Tendsto (fun n => (((A n).filter (fun x => ε < |singularTail (S n) (tail x)-1|)).card:ℝ) /
      ((A n).card:ℝ)) atTop (𝓝 0) := by
  let t := Real.log (1+ε)
  have t0 : 0<t := Real.log_pos (by linarith)
  have high : Real.exp t-1≤ε := by dsimp [t]; rw [Real.exp_log (by positivity)]; linarith
  have geo : Tendsto (fun n => (1/2:ℝ)^(m n)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num)).comp mlim
  have E : Tendsto (fun n => 8*(1/2:ℝ)^(m n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using geo.const_mul 8
  have lowEvent : ∀ᶠ n in atTop, 8*(1/2:ℝ)^(m n)≤ε := by
    filter_upwards [(Metric.tendsto_nhds.mp E) ε ε0] with n hn
    rw [Real.dist_eq,sub_zero] at hn
    exact (abs_lt.mp hn).2.le
  have U : Tendsto (fun n => (4*(1/2:ℝ)^(m n))/(δ*t)) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_div] using (geo.const_mul 4).div_const (δ*t)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds U
    (Eventually.of_forall (fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) ?_
  filter_upwards [ok,tendsto_atTop.mp mlim 1,lowEvent] with n hn mn lo
  exact conditional_singular_tail_bound (S n) (A n) mn (fun P hp => (hn.2 P hp).1)
    (fun P hp => (hn.2 P hp).2.1) (fun P hp => (hn.2 P hp).2.2) δ0 t0 hn.1 lo high
/-- Degrees beyond the entire nonzero shift have no positive hit mass,
so they contribute only the field-uniform quadratic tail. -/
theorem beyond_shift_degree_tail {n m : ℕ} (S : Finset (ZMod 2)[X]) (x : Digits n)
    (xn : tail x ≠ 0) (m0 : 0 < m) (nm : n ≤ m)
    (pm : ∀ P ∈ S, P.Monic) (dlo : ∀ P ∈ S, m≤P.natDegree) :
    1-8*(1/2:ℝ)^m ≤ singularTail S (tail x) ∧ singularTail S (tail x) ≤ 1 := by
  have H := tail_degree x
  rw [degree_eq_natDegree xn] at H
  have deg : (tail x).natDegree < n := WithBot.coe_lt_coe.mp H
  have nohit : ∀ P ∈ S, ¬ P ∣ tail x := by
    intro P hp dv
    have L := (nm.trans (dlo P hp)).trans (natDegree_le_of_dvd dv xn)
    omega
  have E : hitBudget S (tail x)=0 := by
    unfold hitBudget
    exact sum_eq_zero (fun P hp => ite_eq_right (nohit P hp))
  have B := singular_tail_budget S (tail x) m0 (by norm_num [ZMod.card]) pm dlo
  rw [E,Real.exp_zero] at B
  refine ⟨?_,B.2⟩
  norm_num [ZMod.card] at B
  linarith only [B.1]
end
end SuperPolyChar2.Part53TypicalSingularTail
#print axioms SuperPolyChar2.Part53TypicalSingularTail.free_shift_dvd_probability
#print axioms SuperPolyChar2.Part53TypicalSingularTail.conditional_singular_tail_bound

#print axioms SuperPolyChar2.Part53TypicalSingularTail.typical_singular_tail_tendsto

#print axioms SuperPolyChar2.Part53TypicalSingularTail.beyond_shift_degree_tail


