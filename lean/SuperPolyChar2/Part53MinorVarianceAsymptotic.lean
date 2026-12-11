import SuperPolyChar2.Part53MinorParseval
import SuperPolyChar2.Part53LogSchedule

namespace SuperPolyChar2.Part53MinorVarianceAsymptotic
open Polynomial Finset Filter Part53HayesBinary Part53BoxParseval Part53AdditiveMinorArc
open Part53MinorParseval Part53ArithmeticBoxes Part53LogSchedule Part53ActualFrequencyBridge
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 900000

def minorPart {n : ℕ} (R : ℕ) (S : Finset (Digits n)) : Finset (Digits n) :=
  S.filter (TrueMinor R)

def rayPart {n : ℕ} (R : ℕ) (S : Finset (Digits n)) : Finset (Digits n) :=
  S.filter (fun a => ¬TrueMinor R a)

theorem mem_rayPart {n R : ℕ} {a : Digits n} {S : Finset (Digits n)} :
    a ∈ rayPart R S ↔ a ∈ S ∧
      (∃ N c : (ZMod 2)[X], ∃ k : ℕ, k ≤ n ∧ N.Monic ∧
        IsUnit (AdjoinRoot.mk N c) ∧ N.natDegree+k≤2*R ∧
        ∃ b : Digits k, ∀ i : Fin n, a i=ratBit N c i.val+upperBit b i) := by
  simp only [rayPart,mem_filter,TrueMinor,not_not]

theorem offbox_sum_split {n R : ℕ} (S : Finset (Digits n)) (f : Digits n → ℝ) :
    ∑ a ∈ S, f a = (∑ a ∈ minorPart R S, f a) + ∑ a ∈ rayPart R S, f a := by
  exact (sum_filter_add_sum_filter_not S (TrueMinor R) f).symm

/-- Split the actual shift variance into a genuine minor part and exactly
the frequencies with a rational-plus-top-digit representation. -/
theorem variance_split {n : ℕ} (R : ℕ) (H : AddSubgroup (Digits n)) (f g : Digits n → ℝ) :
    let S := (univ : Finset (Digits n)) \ retained H
    (∑ h,(correlation f g h-average H (correlation f g) h)^2) /
      (Fintype.card (Digits n):ℝ) =
        (∑ a ∈ minorPart R S, (transform f a*transform g a)^2) +
        ∑ a ∈ rayPart R S, (transform f a*transform g a)^2 := by
  dsimp only
  rw [average_offbox_variance]
  exact offbox_sum_split _ _

/-- An integer-only verification that the concrete logarithmic cut
fits strictly inside the true n-layer for all sufficiently large n. -/
theorem rankCut_lt_of_ge {n : ℕ} (hn : 240≤n) : rankCut n < n := by
  have aux (i : ℕ) : 24*((10+i)+1) < 2^(10+i) := by
    induction i with
    | zero => decide
    | succ i hi =>
      change 24*(10+i+2) < 2^(10+i+1)
      rw [pow_succ]
      omega
  let t := n/24
  have ht : 10≤t := by dsimp [t]; omega
  have te : 10+(t-10)=t := by omega
  have hei := aux (t-10)
  rw [te] at hei
  have hex : n+1<2^t := by dsimp [t] at *; omega
  have hl : Nat.log 2 (n+1)<t := Nat.log_lt_of_lt_pow (Nat.succ_ne_zero _) hex
  unfold rankCut
  dsimp [t] at hl
  omega

/-- Quantitative n^4 bound for the actual minor contribution. -/
theorem scaled_minor_bound {n : ℕ} (hn : 240≤n) (S : Finset (Digits n))
    (g : Digits n→ℝ) (g0 : ∀ x, |g x|≤1) :
    (n:ℝ)^4*(∑ a ∈ minorPart (rankCut n) S,
      (transform (primeDigits (n:=n)) a*transform g a)^2) ≤
      2 * (1/(((n+1:ℕ):ℝ)^3) + (n:ℝ)^4/(2:ℝ)^n) := by
  let T := minorPart (rankCut n) S
  let E : ℝ := ∑ a ∈ T, (transform (primeDigits (n:=n)) a*transform g a)^2
  let m : ℝ := n
  let P : ℝ := ((n+1:ℕ):ℝ)^7/(2:ℝ)^rankCut n
  let Q : ℝ := (2:ℝ)^n
  let U : ℝ := 1/(((n+1:ℕ):ℝ)^3)
  have Tminor : ∀ a∈T, TrueMinor (rankCut n) a :=
    fun a ha => (mem_filter.mp ha).2
  have L : m^2 * E ≤ 2*(P+m^2/Q) :=
    minor_product_squared T (rankCut_lt_of_ge hn) g g0 Tminor
  have L' : m^2*P ≤ U := minor_polynomial_budget n
  change m^4 * E ≤ 2*(U + m^4/Q)
  have scalar (m E P Q U : ℝ) (H : m^2*E≤2*(P+m^2/Q)) (H' : m^2*P≤U) :
      m^4*E≤2*(U+m^4/Q) := by
    calc
      _ = m^2*(m^2*E) := by ring
      _ ≤ m^2*(2*(P+m^2/Q)) := mul_le_mul_of_nonneg_left H (sq_nonneg _)
      _ = 2*(m^2*P+m^4/Q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add H' le_rfl) (by norm_num)
  exact scalar m E P Q U L L'

/-- True minor arcs contribute o(n^-4) for any varying retained set
and any real weights of absolute value at most one. -/
theorem scaled_minor_tendsto (S : (n : ℕ) → Finset (Digits n))
    (g : (n : ℕ) → Digits n→ℝ) (g0 : ∀ n x, |g n x|≤1) :
    Tendsto (fun n : ℕ => (n:ℝ)^4*(∑ a ∈ minorPart (rankCut n) (S n),
      (transform (primeDigits (n:=n)) a*transform (g n) a)^2)) atTop (𝓝 0) := by
  have hp : Tendsto (fun n : ℕ => 1/(((n+1:ℕ):ℝ)^3)) atTop (𝓝 0) := by
    have hcast : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    have H : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)^3) atTop atTop :=
      (tendsto_pow_atTop (by decide : 3≠0)).comp hcast
    exact (tendsto_inv_atTop_zero.comp H).congr (fun _ => (one_div _).symm)
  have hq : Tendsto (fun n : ℕ => (n:ℝ)^4/(2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 4 (by norm_num)
  have he := (tendsto_const_nhds (x:=2)).mul (hp.add hq)
  simp only [zero_add,mul_zero] at he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
  · exact Eventually.of_forall (fun _ => by positivity)
  · filter_upwards [eventually_ge_atTop (240:ℕ)] with n hn
    exact scaled_minor_bound hn (S n) (g n) (g0 n)


/-- Actual residue/top-digit boxes, rather than an abstract selected
frequency set, split into true minor arcs and represented ray modes. -/
theorem arithmetic_variance_split {n w : ℕ} (R : ℕ) (W : B[X]) (wn : w≤n)
    (f g : Digits n → ℝ) [Fintype (Char2Chowla.Part27a1.MonicDegK B n)] :
    let S := (univ : Finset (Digits n)) \ retained (boxMap W wn).ker
    (∑ x, (correlation f g x -
      ((∑ P : {P : Char2Chowla.Part27a1.MonicDegK B n //
          absoluteBox W wn P=absoluteBox W wn (monicOf x)},
        correlation f g ((monicEquiv n).symm P.val)) /
      (Fintype.card {P : Char2Chowla.Part27a1.MonicDegK B n //
          absoluteBox W wn P=absoluteBox W wn (monicOf x)}:ℝ)))^2) /
      (Fintype.card (Digits n):ℝ) =
        (∑ a ∈ minorPart R S, (transform f a*transform g a)^2) +
        ∑ a ∈ rayPart R S, (transform f a*transform g a)^2 := by
  dsimp only
  rw [arithmetic_offbox_variance]
  exact offbox_sum_split _ _

/-- The remaining ray-band estimate is the only extra input needed to
close the full scaled off-box variance in this binary model. -/
theorem scaled_variance_of_ray (H : (n : ℕ) → AddSubgroup (Digits n))
    (g : (n : ℕ) → Digits n→ℝ) (g0 : ∀ n x, |g n x|≤1)
    (ray : Tendsto (fun n : ℕ => (n:ℝ)^4*(
      ∑ a ∈ rayPart (rankCut n) ((univ : Finset (Digits n)) \ retained (H n)),
        (transform (primeDigits (n:=n)) a*transform (g n) a)^2)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n:ℝ)^4*((∑ h,
      (correlation (primeDigits (n:=n)) (g n) h -
        average (H n) (correlation (primeDigits (n:=n)) (g n)) h)^2) /
        (Fintype.card (Digits n):ℝ))) atTop (𝓝 0) := by
  have hm := scaled_minor_tendsto (fun n => (univ : Finset (Digits n)) \ retained (H n)) g g0
  have total := hm.add ray
  rw [add_zero] at total
  refine total.congr ?_
  intro n
  rw [variance_split (rankCut n) (H n),mul_add]

end
end SuperPolyChar2.Part53MinorVarianceAsymptotic

#print axioms SuperPolyChar2.Part53MinorVarianceAsymptotic.variance_split
#print axioms SuperPolyChar2.Part53MinorVarianceAsymptotic.scaled_minor_tendsto
#print axioms SuperPolyChar2.Part53MinorVarianceAsymptotic.arithmetic_variance_split
#print axioms SuperPolyChar2.Part53MinorVarianceAsymptotic.scaled_variance_of_ray
