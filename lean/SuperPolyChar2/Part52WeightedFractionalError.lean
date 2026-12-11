import SuperPolyChar2.Part52RealFractionalSieve
import SuperPolyChar2.Part48hDegreeAggregation

/-! # The actual upper-sieve size is paid for by the input cutoff -/
namespace SuperPolyChar2.Part52WeightedFractionalError
open Polynomial Finset Filter Char2Chowla.Part27a1
open Part49a Part49c Part48h Part52RealFractionalSieve
open scoped Classical Topology
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- The potentially large output weight costs only its support size.
A gap of one standard BV margin between the input cutoff and that
support suffices for the real four-term reduction. -/
theorem weighted_fractional_fast (w : ℕ→K[X]→ℝ) (R u z y : ℕ→ℕ)
    (support : ∀ᶠ n in atTop, R n≤n ∧ R n+bvMargin (qK K) n≤u n ∧
      u n≤z n ∧ 0<z n ∧ z n+y n≤n)
    (hw : ∀ᶠ n in atTop, ∀ F, |w n F|≤((R n:ℝ)+1)*(qK K:ℝ)^(R n)) :
    ∀ᶠ n in atTop,
      |sieveRow (w n) n (z n) (y n) -
        (roughRow (w n) n (u n)-markedRow (w n) n (u n) (z n) (y n)-
         ∑ d∈Ico (u n) (z n),weightedPrimeSum (w n) n d+
         markedShort (w n) n (u n) (z n) (y n))|≤(qK K:ℝ)^n/(n:ℝ)^7 := by
  have q2 : 2≤qK K := by exact_mod_cast (qK_cast_ge_two (K:=K))
  filter_upwards [support,hw,eventually_ge_atTop (1:ℕ),
    polynomial_block_absorption (q:=qK K) q2] with n sn wn n1 num
  obtain ⟨Rn,uR,uz,zp,fit⟩ := sn
  let q : ℝ := qK K
  let Rn1 : ℝ := (R n:ℝ)+1
  let D := bvMargin (qK K) n
  have q2' : 2≤q := by dsimp [q]; exact_mod_cast q2
  have qp : 0<q := by linarith
  have q1 : 1≤q := by linarith
  have np : (1:ℝ)≤n := by exact_mod_cast n1
  have qh : q⁻¹≤1/2 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) q2'
  have qh' : (1:ℝ)/2≤1-q⁻¹ := by linarith only [qh]
  have denpos : 0<1-q⁻¹ := by linarith only [qh']
  have tail : squareTail K (u n) ≤ 2*(q⁻¹)^(u n) := by
    unfold squareTail
    change (q⁻¹)^(u n)/(1-q⁻¹)≤_
    apply (div_le_iff₀ denpos).mpr
    have B := mul_le_mul_of_nonneg_left qh' (show 0≤2*(q⁻¹)^(u n) by positivity)
    nlinarith only [B]
  have qpow : q^(R n)*(q⁻¹)^(u n)≤(q⁻¹)^D := by
    have dec : (q⁻¹)^(u n)≤(q⁻¹)^(R n+D) :=
      pow_le_pow_of_le_one (by positivity) (by linarith only [qh]) uR
    apply (mul_le_mul_of_nonneg_left dec (pow_nonneg qp.le _)).trans_eq
    rw [pow_add,←mul_assoc,←mul_pow,mul_inv_cancel₀ qp.ne',one_pow,one_mul]
  have cancel : q^n*(q⁻¹)^D=q^(n-D) := by
    rw [inv_pow,show q^n=q^(n-D)*q^D by rw [←pow_add,Nat.sub_add_cancel (by omega : D≤n)]]
    rw [mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ qp.ne'),mul_one]
  have gross : Rn1*q^(R n)*(q^n*squareTail K (u n)) ≤ 2*Rn1*q^(n-D) := by
    calc
      _ ≤ Rn1*q^(R n)*(q^n*(2*(q⁻¹)^(u n))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left tail (by positivity)) (by positivity)
      _ = (2*Rn1)*q^n*(q^(R n)*(q⁻¹)^(u n)) := by ring
      _ ≤ (2*Rn1)*q^n*(q⁻¹)^D := mul_le_mul_of_nonneg_left qpow (by positivity)
      _ = _ := by rw [mul_assoc,cancel]
  have cardN : ((Icc (z n) (y n)).card:ℝ)≤(n:ℝ)+1 := by
    have S : Icc (z n) (y n)⊆range (n+1) := fun k hk =>
      mem_range.mpr (by have := (mem_Icc.mp hk).2; omega)
    have h := (card_le_card S).trans_eq (card_range _)
    exact_mod_cast h
  have Rbound : Rn1≤(n:ℝ)+1 := by dsimp [Rn1]; exact_mod_cast Nat.succ_le_succ Rn
  have poly : (1+((Icc (z n) (y n)).card:ℝ))*(2*Rn1) ≤ 28*(n:ℝ)^3 := by
    calc
      _ ≤ ((n:ℝ)+2)*(2*((n:ℝ)+1)) := mul_le_mul (by linarith only [cardN])
        (by linarith only [Rbound]) (by positivity) (by positivity)
      _ ≤ (3*(n:ℝ))*(4*(n:ℝ)) := mul_le_mul (by linarith only [np])
        (by linarith only [np]) (by positivity) (by positivity)
      _ ≤ _ := by nlinarith only [mul_nonneg (sq_nonneg (n:ℝ)) (show 0≤(n:ℝ)-1 by linarith)]
  have H := real_fractional_sieve (w n)
    (show 0<Rn1*q^(R n) by unfold Rn1; positivity) wn uz zp fit
  apply H.trans
  calc
    _ ≤ (1+((Icc (z n) (y n)).card:ℝ))*(2*Rn1*q^(n-D)) :=
      mul_le_mul_of_nonneg_left gross (by positivity)
    _ = ((1+((Icc (z n) (y n)).card:ℝ))*(2*Rn1))*q^(n-D) := by ring
    _ ≤ 28*(n:ℝ)^3*q^(n-D) := mul_le_mul_of_nonneg_right poly (by positivity)
    _ ≤ _ := num

end SuperPolyChar2.Part52WeightedFractionalError
#print axioms SuperPolyChar2.Part52WeightedFractionalError.weighted_fractional_fast
