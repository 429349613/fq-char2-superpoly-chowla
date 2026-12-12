import SuperPolyChar2.ExtensionTransfer

/-!
# From the discrete Hayes estimate to the binary prime input

The two external estimates are stated as a proposition, not postulated globally.
The reference is P. Pollack, "The exceptional set in the polynomial Goldbach
problem" (2011), Lemmas 2.2 and 2.3. The second estimate is
specialized to the Laurent polynomial with the given n negative digits and
no further digits. Thus its coefficient in degree -(n+1) vanishes.
-/

namespace SuperPolyChar2.ExtensionHayes

open Polynomial Finset Filter Char2Chowla.Part27a1
open Part53HayesBinary Part53ArithmeticBoxes Part53BoxParseval
open Part53ActualFrequencyBridge (ratBit)
open Part53MixedActualAssembly (primeProfile)
open ExtensionTransfer
open scoped Classical
noncomputable section
attribute [local instance] fintypeMonicDegK fintypeDegreeLTK

/-- Monic denominators of one fixed degree, including the unit layer. -/
def layer (d : ℕ) : Finset B[X] :=
  (univ : Finset (MonicDegK B d)).image Subtype.val

theorem mem_layer {D : B[X]} {d : ℕ} : D ∈ layer d ↔ D.Monic ∧ D.natDegree = d := by
  constructor
  · intro h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact x.property
  · intro h
    exact mem_image.mpr ⟨⟨D,h⟩,mem_univ _,rfl⟩

/-- Count representatives in the degree box, so Phi(1)=1. -/
def phi (D : B[X]) : ℝ :=
  Fintype.card {a : degreeLT B D.natDegree // IsCoprime a.val D}

/-- Unnormalized prime sum at a binary frequency with its unused digits zero. -/
def primeSum {n : ℕ} (v : Digits n) : ℝ :=
  ∑ P ∈ monicIrredFinsetK B n, walsh v (fun i => P.coeff i.val)

/-- The phase at the first unused digit is the sign of the rational bit
there, since subtraction and addition agree in the binary field. -/
def majorTerm {n : ℕ} (v : Digits n) (D a : B[X]) : ℝ :=
  if v = (fun i : Fin n => ratBit D a i.val) then
    (muK D : ℝ) / phi D * ((2:ℝ)^n / n) * (if ratBit D a n = 0 then 1 else -1)
  else 0

def hayesError (n : ℕ) : ℝ := 2 * (2:ℝ)^((3*(n:ℝ)+1)/4)

/-- Pollack, Lemma 2.2 with i=2, and the binary finite specialization of
the Farey cover and Lemma 2.3. The denominator is reduced even for the
zero frequency, whose representative is 0/1. -/
def HayesInput : Prop :=
  (∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℕ, (∑ D ∈ layer d, 1 / (phi D)^2) ≤ C / (2:ℝ)^d) ∧
  (∀ n : ℕ, 0 < n → ∀ v : Digits n, ∃ D a : B[X],
    D.Monic ∧ D.natDegree ≤ n/2 ∧ a.degree < D.degree ∧ IsCoprime a D ∧
    (∀ i : Fin n, i.val < n/2 + D.natDegree → v i = ratBit D a i.val) ∧
    |primeSum v - majorTerm v D a| < hayesError n)

def denominators (n : ℕ) : Finset B[X] :=
  (range (n/2+1)).biUnion layer

def cost (n : ℕ) (D : B[X]) : ℝ := 1 / ((n:ℝ) * phi D)

theorem mem_denominators {D : B[X]} {n : ℕ} :
    D ∈ denominators n ↔ D.Monic ∧ D.natDegree ≤ n/2 := by
  constructor
  · intro h
    obtain ⟨d,hd,hD⟩ := mem_biUnion.mp h
    obtain ⟨hm,he⟩ := mem_layer.mp hD
    exact ⟨hm, he.le.trans (Nat.le_of_lt_succ (mem_range.mp hd))⟩
  · rintro ⟨hm,hd⟩
    exact mem_biUnion.mpr ⟨_, mem_range.mpr (Nat.lt_succ_of_le hd), mem_layer.mpr ⟨hm,rfl⟩⟩

/-- Removing the monic leading term preserves the character at the chosen
Laurent polynomial, because the (n+1)-st digit is zero. -/
theorem transform_prime {n : ℕ} (v : Digits n) :
    transform (primeProfile n) v = primeSum v / (2:ℝ)^n := by
  have eq : (Fintype.card (Digits n) : ℝ) = 2^n := by simp [Digits,ZMod.card]
  unfold transform primeSum
  rw [eq]
  apply congrArg (fun x : ℝ => x / (2:ℝ)^n)
  simp only [primeProfile, ite_mul, one_mul, zero_mul, ← sum_filter]
  refine sum_bij (fun x _ => (monicOf x).val) ?_ ?_ ?_ ?_
  · intro x hx
    exact mem_monicIrredFinsetK.mpr ⟨(monicOf x).property.1,
      (monicOf x).property.2,(mem_filter.mp hx).2⟩
  · exact fun _ _ _ _ he => (monicEquiv n).injective (Subtype.ext he)
  · intro P hp
    obtain ⟨hm,hd,hi⟩ := mem_monicIrredFinsetK.mp hp
    let p : MonicDegK B n := ⟨P,hm,hd⟩
    let x := (monicEquiv n).symm p
    have he : (monicOf x).val = P := congrArg Subtype.val ((monicEquiv n).apply_symm_apply p)
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,he.symm ▸ hi⟩,he⟩
  · intro x _
    exact congrArg (walsh v) (funext (monicOf_coeff x)).symm

/-- The signs of the main term are discarded only after joining the
discrete approximation to the actual prime transform. -/
theorem rational_approximation (h : HayesInput) {n : ℕ} (hn : 0 < n) :
    RationalApproximation (primeProfile n) (denominators n)
      (hayesError n / (2:ℝ)^n) (cost n) := by
  intro v
  obtain ⟨D,a,hm,hd,_,_,_,happ⟩ := h.2 n hn v
  rw [transform_prime, abs_div, abs_of_pos (show 0 < (2:ℝ)^n by positivity)]
  by_cases he : v = (fun i : Fin n => ratBit D a i.val)
  · right
    refine ⟨D,mem_denominators.mpr ⟨hm,hd⟩,a,he,?_⟩
    have ha : |(muK D:ℝ)| ≤ 1 := by exact_mod_cast abs_muK_le_one D
    have hphi : 0 ≤ phi D := by unfold phi; positivity
    have hN : 0 < (2:ℝ)^n := by positivity
    have ht := abs_sub_abs_le_abs_sub (primeSum v) (majorTerm v D a)
    have hsign : |if ratBit D a n = 0 then (1:ℝ) else -1| = 1 := by
      split_ifs <;> norm_num
    have hmain : |majorTerm v D a| ≤ 1/phi D * (2^n/(n:ℝ)) := by
      rw [majorTerm,ite_eq_left he,abs_mul,hsign,mul_one,abs_mul,abs_div,
        abs_of_nonneg hphi,abs_of_nonneg (show (0:ℝ) ≤ 2^n/(n:ℝ) by positivity)]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ha hphi) (by positivity)
    have ht' : |primeSum v| ≤ hayesError n + 1/phi D * (2^n/(n:ℝ)) := by
      linarith only [ht,happ,hmain]
    refine (div_le_div_of_nonneg_right ht' hN.le).trans_eq ?_
    rw [add_div, cost, mul_div_assoc, div_right_comm ((2:ℝ)^n),div_self hN.ne']
    ring
  · left
    rw [majorTerm,ite_eq_right he,sub_zero] at happ
    exact div_le_div_of_nonneg_right happ.le (by positivity)

/-- The total denominator weight follows from one uniform estimate in each
degree. In particular the number of possible numerators never appears. -/
theorem denominator_cost {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ d : ℕ, (∑ D ∈ layer d, 1 / (phi D)^2) ≤ C / (2:ℝ)^d)
    {n : ℕ} (hn : 0 < n) :
    ∑ D ∈ denominators n, (cost n D)^2 * (2:ℝ)^D.natDegree ≤ C := by
  have dis : (range (n/2+1) : Set ℕ).PairwiseDisjoint layer := by
    intro i _ j _ hij
    rw [Function.onFun, disjoint_left]
    intro D hi hj
    exact hij ((mem_layer.mp hi).2.symm.trans (mem_layer.mp hj).2)
  unfold denominators
  rw [sum_biUnion dis]
  calc
    _ ≤ ∑ _d ∈ range (n/2+1), C/(n:ℝ)^2 := by
      apply sum_le_sum
      intro d _
      calc
        _ = (∑ D ∈ layer d, 1 / (phi D)^2) * ((2:ℝ)^d/(n:ℝ)^2) := by
          rw [sum_mul]
          apply sum_congr rfl
          intro D hd
          rw [(mem_layer.mp hd).2, cost, div_pow,mul_pow]
          ring
        _ ≤ C/(2:ℝ)^d * ((2:ℝ)^d/(n:ℝ)^2) :=
          mul_le_mul_of_nonneg_right (h d) (by positivity)
        _ = _ := by field_simp
    _ ≤ C := by
      rw [sum_const,card_range,nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ (by positivity),
        mul_comm _ C]
      apply mul_le_mul_of_nonneg_left _ hC
      exact_mod_cast (show n/2 + 1 ≤ n^2 from (show n/2 + 1 ≤ n by omega).trans
        (by nlinarith))

/-- Exact normalized square of the external error term. -/
theorem hayes_error_identity (n : ℕ) :
    (hayesError n / (2:ℝ)^n)^2 =
      4 * (2:ℝ)^(1/2:ℝ) * ((2:ℝ)^(-(1/2:ℝ)))^n := by
  have hp : (0:ℝ) < 2 := by norm_num
  have he : hayesError n / (2:ℝ)^n =
      2 * (2:ℝ)^(1/4:ℝ) * ((2:ℝ)^(-(1/4:ℝ)))^n := by
    rw [hayesError, mul_div_assoc, ← Real.rpow_natCast (2:ℝ) n, ← Real.rpow_sub hp,
      show (3*(n:ℝ)+1)/4 - n = 1/4 + (-(1/4:ℝ)) * n by ring, Real.rpow_add hp,
      Real.rpow_mul_natCast hp.le, mul_assoc]
  rw [he,mul_pow,mul_pow,pow_right_comm _ n 2,
    ← Real.rpow_mul_natCast hp.le,← Real.rpow_mul_natCast hp.le]
  norm_num

/-- Feed the two independent bounds into the finite prime-shift transfer,
with a single threshold uniform in the choice of polynomial loss. -/
theorem prime_input (h : HayesInput) :
    ∀ᶠ n : ℕ in atTop, ∀ P : ℝ, (n:ℝ)^4 ≤ P →
      ∃ (S : Finset B[X]) (e : ℝ) (c : B[X] → ℝ), PrimeInput n S e c P := by
  obtain ⟨C,hC,hphi⟩ := h.1
  filter_upwards [eventually_ge_atTop (1:ℕ),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop C,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop
      (4 * (2:ℝ)^(1/2:ℝ))] with n hn hcn hen
  intro P hp
  have hnp : (n:ℝ) ≤ P :=
    (le_self_pow₀ (by exact_mod_cast hn : (1:ℝ) ≤ n) (by decide : (4:ℕ) ≠ 0)).trans hp
  refine ⟨denominators n,hayesError n / (2:ℝ)^n,cost n,
    fun _ hd => (mem_denominators.mp hd).1,fun _ hd =>
      (mem_denominators.mp hd).2.trans (Nat.div_le_self _ _),rational_approximation h hn,?_,?_⟩
  · rw [hayes_error_identity]
    exact mul_le_mul_of_nonneg_right (hen.trans hnp) (by positivity)
  · exact (denominator_cost hC hphi hn).trans (hcn.trans hnp)

end
end SuperPolyChar2.ExtensionHayes
