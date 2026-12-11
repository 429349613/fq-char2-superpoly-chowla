import SuperPolyChar2.Part54CStripDivisorOverhead
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Summing completion errors over the actual monic degree boxes -/
namespace SuperPolyChar2.Part54CCompletionTariff
open Polynomial Finset Filter UniqueFactorizationMonoid
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical Topology
variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeMonicDegK

noncomputable def gradedSum (Da Db Dc : ℕ)
    (E : (a b c : ℕ) → MonicDegK K a → MonicDegK K b → MonicDegK K c → ℝ) : ℝ :=
  ∑ a ∈ range (Da+1), ∑ b ∈ range (Db+1), ∑ c ∈ range (Dc+1),
    ∑ x : MonicDegK K a, ∑ y : MonicDegK K b, ∑ z : MonicDegK K c, E a b c x y z

/-- Exact monic row multiplicities; rowwise real errors can have arbitrary
additional selection masks, provided their envelope is nonnegative. -/
theorem graded_le (Da Db Dc : ℕ) (R : ℝ) (e : ℕ → ℕ → ℕ → ℝ)
    (E : (a b c : ℕ) → MonicDegK K a → MonicDegK K b → MonicDegK K c → ℝ)
    (bound : ∀ a≤Da, ∀ b≤Db, ∀ c≤Dc, ∀ x y z, E a b c x y z ≤ e a b c)
    (budget : ∀ a≤Da, ∀ b≤Db, ∀ c≤Dc,
      (qK K:ℝ)^a * (qK K:ℝ)^b * (qK K:ℝ)^c * e a b c ≤ R) :
    gradedSum Da Db Dc E ≤ ((Da+1:ℕ):ℝ) * (Db+1:ℕ) * (Dc+1:ℕ) * R := by
  unfold gradedSum
  calc
    _ ≤ ∑ _a ∈ range (Da+1), ∑ _b ∈ range (Db+1), ∑ _c ∈ range (Dc+1), R := by
      apply sum_le_sum
      intro a ha
      apply sum_le_sum
      intro b hb
      apply sum_le_sum
      intro c hc
      have ha' : a≤Da := by simpa using (mem_range.mp ha)
      have hb' : b≤Db := by simpa using (mem_range.mp hb)
      have hc' : c≤Dc := by simpa using (mem_range.mp hc)
      calc
        _ ≤ ∑ _x : MonicDegK K a, ∑ _y : MonicDegK K b, ∑ _z : MonicDegK K c, e a b c :=
          sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun z _ =>
            bound a ha' b hb' c hc' x y z
        _ = (qK K:ℝ)^a * (qK K:ℝ)^b * (qK K:ℝ)^c * e a b c := by
          simp only [sum_const,card_univ,card_monicDegK,nsmul_eq_mul,Nat.cast_pow,mul_assoc]
        _ ≤ R := budget a ha' b hb' c hc'
    _ = _ := by simp only [sum_const,card_range,nsmul_eq_mul,mul_assoc]

/-- One complete side. The number of c of degree m cancels q^(-m),
and multiplying b's degree count also cancels q^(-b). -/
theorem mixed_graded_le (Da Db Dc B : ℕ) {L : ℝ} (L0 : 0≤L)
    (E : (a b c : ℕ) → MonicDegK K a → MonicDegK K b → MonicDegK K c → ℝ)
    (bound : ∀ a≤Da, ∀ b≤Db, ∀ c≤Dc, ∀ x y z, E a b c x y z ≤
      if b+c≤B then L * (qK K:ℝ)^(B-b-c) else 0) :
    gradedSum Da Db Dc E ≤ ((Da+1:ℕ):ℝ) * (Db+1:ℕ) * (Dc+1:ℕ) *
      (L * (qK K:ℝ)^(B+Da)) := by
  apply graded_le Da Db Dc _ _ E bound
  intro a ha b _ c _
  split_ifs with h
  · rw [show B-b-c=B-(b+c) by omega]
    calc
      _ = L * (qK K:ℝ)^(B+a) := by
        rw [show B+a=(a+b+c)+(B-(b+c)) by omega, pow_add, pow_add, pow_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by exact_mod_cast Fintype.card_pos (α:=K)) (by omega)) L0
  · simp [mul_nonneg L0 (by positivity : 0 ≤ (qK K:ℝ)^(B+Da))]

/-- Both incomplete sides: q^(c/2) times q^a q^b q^c pays the
degree budget Da+Db+3Dc/2. -/
theorem incomplete_graded_le (Da Db Dc : ℕ) {L : ℝ} (L0 : 0≤L)
    (E : (a b c : ℕ) → MonicDegK K a → MonicDegK K b → MonicDegK K c → ℝ)
    (bound : ∀ a≤Da, ∀ b≤Db, ∀ c≤Dc, ∀ x y z, E a b c x y z ≤
      L * (qK K:ℝ)^((c:ℝ)/2)) :
    gradedSum Da Db Dc E ≤ ((Da+1:ℕ):ℝ) * (Db+1:ℕ) * (Dc+1:ℕ) *
      (L * (qK K:ℝ)^((Da:ℝ)+Db+3*(Dc:ℝ)/2)) := by
  apply graded_le Da Db Dc _ _ E bound
  intro a ha b hb c hc
  have qp : (0:ℝ)<qK K := by exact_mod_cast Fintype.card_pos (α:=K)
  have q1 : (1:ℝ)≤qK K := by exact_mod_cast Fintype.card_pos (α:=K)
  simp_rw [←Real.rpow_natCast]
  calc
    _ = L * (qK K:ℝ)^((a:ℝ)+b+3*(c:ℝ)/2) := by
      rw [show (a:ℝ)+b+3*(c:ℝ)/2=((a:ℝ)+b+c)+(c:ℝ)/2 by ring]
      simp_rw [Real.rpow_add qp]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le q1 (by
      have aa : (a:ℝ)≤Da := by exact_mod_cast ha
      have bb : (b:ℝ)≤Db := by exact_mod_cast hb
      have cc : (c:ℝ)≤Dc := by exact_mod_cast hc
      linarith)) L0

open Part36b1b
variable [CharP K 2]

/-- Uniform q^(n/100) allowance for the squarefree multiplier 4^omega.
The field-dependent constant accounts for primes below degree 200. -/
theorem overhead_le {n : ℕ} {c : K[X]} (hm : c.Monic) (hs : Squarefree c)
    (hc : c.natDegree≤n) :
    (4:ℝ)^(normalizedFactors c).toFinset.card ≤
      (qK K:ℝ)^(2*((monicDegLeFinsetK K 200).card:ℝ)+(n:ℝ)/100) := by
  have Q : (2:ℝ)≤qK K := by exact_mod_cast two_le_qK (K:=K)
  have hb := Part54CStripDivisorOverhead.omega_shifted_bound hm hs 200
  have hb' : (200:ℝ)*(normalizedFactors c).toFinset.card ≤
      (c.natDegree:ℝ) + 200*(monicDegLeFinsetK K 200).card := by exact_mod_cast hb
  have hc' : (c.natDegree:ℝ)≤n := by exact_mod_cast hc
  calc
    _ ≤ ((qK K:ℝ)^2)^(normalizedFactors c).toFinset.card :=
      pow_le_pow_left₀ (by norm_num) (by nlinarith) _
    _ = (qK K:ℝ)^(2*((normalizedFactors c).toFinset.card:ℝ)) := by
      rw [←pow_mul,←Real.rpow_natCast]
      push_cast
      rfl
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)

/-- One budget covers both types of error. For balanced boxes require only
B ≤ 4n/5, as also holds for the rough-triprime long side. The two error
functions may select disjoint regimes and have arbitrary further masks. -/
theorem finite_budget_90 (n Da Db Dc B : ℕ) {L : ℝ} (L0 : 0≤L)
    (ha : 20*Da≤n) (hb : 20*Db≤n) (hc : 10000*Dc≤5207*n) (hB : 5*B≤4*n)
    (E M : (a b c : ℕ) → MonicDegK K a → MonicDegK K b → MonicDegK K c → ℝ)
    (ie : ∀ a≤Da, ∀ b≤Db, ∀ c≤Dc, ∀ x y (z : MonicDegK K c), E a b c x y z ≤
      if Squarefree z.1 then
        L*(4:ℝ)^(normalizedFactors z.1).toFinset.card*(qK K:ℝ)^((c:ℝ)/2)
      else 0)
    (me : ∀ a≤Da, ∀ b≤Db, ∀ c≤Dc, ∀ x y (z : MonicDegK K c), M a b c x y z ≤
      if Squarefree z.1 ∧ b+c≤B then
        L*(4:ℝ)^(normalizedFactors z.1).toFinset.card*(qK K:ℝ)^(B-b-c)
      else 0) :
    gradedSum Da Db Dc E + gradedSum Da Db Dc M ≤
      (2*L*(qK K:ℝ)^(2*((monicDegLeFinsetK K 200).card:ℝ))) *
        ((n:ℝ)+1)^3 * (qK K:ℝ)^((9/10:ℝ)*n) := by
  let q : ℝ := qK K
  let k : ℝ := 2*((monicDegLeFinsetK K 200).card:ℝ)
  have Q : 1≤q := by
    have hh : (2:ℝ)≤qK K := by exact_mod_cast two_le_qK (K:=K)
    dsimp [q]
    linarith
  have q0 : 0<q := by linarith
  have la : (Da:ℝ)≤(n:ℝ)/20 := by
    have : (20:ℝ)*Da≤n := by exact_mod_cast ha
    linarith
  have lb : (Db:ℝ)≤(n:ℝ)/20 := by
    have : (20:ℝ)*Db≤n := by exact_mod_cast hb
    linarith
  have lc : (Dc:ℝ)≤(5207/10000:ℝ)*n := by
    have : (10000:ℝ)*Dc≤5207*(n:ℝ) := by exact_mod_cast hc
    linarith
  have lB : (B:ℝ)≤(4/5:ℝ)*n := by
    have : (5:ℝ)*B≤4*(n:ℝ) := by exact_mod_cast hB
    linarith
  let U := L*q^(k+(n:ℝ)/100)
  have U0 : 0≤U := mul_nonneg L0 (by positivity)
  have EI : gradedSum Da Db Dc E ≤ ((Da+1:ℕ):ℝ) * (Db+1:ℕ) * (Dc+1:ℕ) *
        (U*q^((Da:ℝ)+Db+3*(Dc:ℝ)/2)) := by
    apply incomplete_graded_le Da Db Dc U0
    intro a ah b bh c ch x y z
    have D : z.1.natDegree≤n := by rw [z.2.2]; omega
    refine (ie a ah b bh c ch x y z).trans ?_
    split_ifs with hs
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (overhead_le z.2.1 hs D) L0) (by positivity)
    · exact mul_nonneg U0 (by positivity)
  have EM : gradedSum Da Db Dc M ≤ ((Da+1:ℕ):ℝ) * (Db+1:ℕ) * (Dc+1:ℕ) *
        (U*q^(B+Da)) := by
    apply mixed_graded_le Da Db Dc B U0
    intro a ah b bh c ch x y z
    have D : z.1.natDegree≤n := by rw [z.2.2]; omega
    refine (me a ah b bh c ch x y z).trans ?_
    split_ifs with hs hbc hbc
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (overhead_le z.2.1 hs.1 D) L0) (by positivity)
    · exact (hbc hs.2).elim
    · exact mul_nonneg U0 (by positivity)
    · norm_num
  have pref : ((Da+1:ℕ):ℝ) * (Db+1:ℕ) * (Dc+1:ℕ) ≤ ((n:ℝ)+1)^3 := by
    push_cast
    rw [pow_succ,pow_two]
    gcongr <;> linarith
  have base (r : ℝ) (hr : (n:ℝ)/100+r ≤ (9/10:ℝ)*n) :
      U*q^r ≤ L*q^k*q^((9/10:ℝ)*n) := by
    unfold U
    rw [Real.rpow_add q0, mul_assoc L, mul_assoc L, mul_assoc (q^k),←Real.rpow_add q0]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le Q hr) (by positivity)) L0
  have I := base ((Da:ℝ)+Db+3*(Dc:ℝ)/2) (by nlinarith)
  have J := base ((B:ℝ)+Da) (by linarith)
  rw [←Nat.cast_add,Real.rpow_natCast] at J
  have HI := EI.trans (mul_le_mul pref I (mul_nonneg U0 (by positivity)) (by positivity))
  have HM := EM.trans (mul_le_mul pref J (mul_nonneg U0 (by positivity)) (by positivity))
  linarith only [HI,HM, show
    ((n:ℝ)+1)^3*(L*q^k*q^((9/10:ℝ)*n)) =
    L*q^k*((n:ℝ)+1)^3*q^((9/10:ℝ)*n) by ring]

omit [Field K] [Fintype K] [CharP K 2] in
/-- The polynomial degree-count factors fit inside the 0.05 exponential
margin between the finite exponent budget and the stated 0.95 rate. -/
theorem eventual_margin {q : ℝ} (hq : 1<q) :
    ∀ᶠ n : ℕ in atTop, ((n:ℝ)+1)^3*q^((9/10:ℝ)*n) ≤
      8*q^((95/100:ℝ)*n) := by
  let b := q^(1/20:ℝ)
  have b1 : 1<b := Real.one_lt_rpow hq (by norm_num)
  have lim : Tendsto (fun n : ℕ => (n:ℝ)^3/b^n) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 3 b1
  filter_upwards [eventually_ge_atTop (1:ℕ),
      lim.eventually_lt_const (by norm_num : (0:ℝ)<1)] with n hn h
  have q0 : 0<q := by linarith
  have ne : (1:ℝ)≤n := by exact_mod_cast hn
  have hb : 0<b^n := pow_pos (by linarith) _
  have e : (n:ℝ)^3 ≤ q^((1/20:ℝ)*n) := by
    have H := ((div_lt_iff₀ hb).mp h).le
    rw [one_mul] at H
    unfold b at H
    rwa [Real.rpow_mul q0.le, Real.rpow_natCast]
  have poly : ((n:ℝ)+1)^3 ≤ 8*q^((1/20:ℝ)*n) := by
    calc
      _ ≤ (2*(n:ℝ))^3 := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = 8*(n:ℝ)^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left e (by norm_num)
  refine (mul_le_mul_of_nonneg_right poly (by positivity)).trans_eq ?_
  rw [mul_assoc,←Real.rpow_add q0]
  congr 2
  ring

/-- Uniform eventual error budget for all supported degree boxes.
The squarefree row envelopes are inputs supplied by completion. -/
theorem eventual_budget_95 {L : ℝ} (L0 : 0≤L) :
    ∀ᶠ n : ℕ in atTop, ∀ Da Db Dc B : ℕ,
      20*Da≤n → 20*Db≤n → 10000*Dc≤5207*n → 5*B≤4*n →
      ∀ E M : (a b c : ℕ) → MonicDegK K a → MonicDegK K b → MonicDegK K c → ℝ,
      (∀ a≤Da, ∀ b≤Db, ∀ c≤Dc, ∀ x y (z : MonicDegK K c), E a b c x y z ≤
        if Squarefree z.1 then
          L*(4:ℝ)^(normalizedFactors z.1).toFinset.card*(qK K:ℝ)^((c:ℝ)/2)
        else 0) →
      (∀ a≤Da, ∀ b≤Db, ∀ c≤Dc, ∀ x y (z : MonicDegK K c), M a b c x y z ≤
        if Squarefree z.1 ∧ b+c≤B then
          L*(4:ℝ)^(normalizedFactors z.1).toFinset.card*(qK K:ℝ)^(B-b-c)
        else 0) →
      gradedSum Da Db Dc E + gradedSum Da Db Dc M ≤
        (16*L*(qK K:ℝ)^(2*((monicDegLeFinsetK K 200).card:ℝ))) *
        (qK K:ℝ)^((95/100:ℝ)*n) := by
  have Q : (2:ℝ)≤qK K := by exact_mod_cast two_le_qK (K:=K)
  filter_upwards [eventual_margin (q:=(qK K:ℝ)) (by linarith)] with n marg
  intro Da Db Dc B ha hb hc hB E M ie me
  refine (finite_budget_90 n Da Db Dc B L0 ha hb hc hB E M ie me).trans ?_
  have H := mul_le_mul_of_nonneg_left marg (show
    0 ≤ 2*L*(qK K:ℝ)^(2*((monicDegLeFinsetK K 200).card:ℝ)) from by positivity)
  convert H using 1 <;> ring

end SuperPolyChar2.Part54CCompletionTariff

#print axioms SuperPolyChar2.Part54CCompletionTariff.mixed_graded_le
#print axioms SuperPolyChar2.Part54CCompletionTariff.incomplete_graded_le
#print axioms SuperPolyChar2.Part54CCompletionTariff.finite_budget_90
#print axioms SuperPolyChar2.Part54CCompletionTariff.eventual_margin
#print axioms SuperPolyChar2.Part54CCompletionTariff.eventual_budget_95
