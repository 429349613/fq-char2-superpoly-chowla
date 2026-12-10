import SuperPolyChar2.Part48a2VaughanWeights
import SuperPolyChar2.Part48b2MultiplicativeLargeSieve
import SuperPolyChar2.Part48e2DivisorMoment
import SuperPolyChar2.Part47i4MobiusCoefficients

/-! # Bilinear large-sieve estimates for the Vaughan decomposition

The auxiliary character or coprimality masks are fixed when taking the
mean square over prime moduli. The product bound keeps the original
reciprocal unit-group size in each summand.
-/

namespace SuperPolyChar2.Part48a

open Polynomial Finset Char2Chowla.Part27a1 Part47e Part48b
open scoped Classical

variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeMonicDegK

noncomputable def charLayer {I : Type*} (R : I → CharacterRow K) {A : ℕ}
    (w : MonicDegK K A → ℂ) (i : I) : ℂ :=
  ∑ F : MonicDegK K A, w F*(R i).2.value F.1

noncomputable def blockExponent (D A B : ℕ) : ℝ :=
  (((max (2*D) A:ℕ):ℝ) + (A:ℝ) + (max (2*D) B:ℕ) + (B:ℝ))/2 - D

theorem bilinear_large_sieve {I : Type*} [Fintype I] (R : I→CharacterRow K)
    (hinj : Function.Injective R) {D A B : ℕ} (degree : ∀ i,(R i).1.natDegree=D)
    (monic : ∀ i,(R i).1.Monic) (prim : ∀ i,Primitive (R i).2)
    (u : MonicDegK K A→ℂ) (v : MonicDegK K B→ℂ) {C : ℝ} (hC : 0≤C)
    (hu : ∑ a, ‖u a‖^2 ≤ (qK K:ℝ)^A) (hv : ∑ b, ‖v b‖^2 ≤ C^2*(qK K:ℝ)^B) :
    (∑ i, (residueUnitCount (R i).1:ℝ)⁻¹ * ‖charLayer R u i‖ * ‖charLayer R v i‖) ≤
      C*(qK K:ℝ)^(blockExponent D A B) := by
  classical
  let q : ℝ := qK K
  have hq : 0<q := by change 0<(Fintype.card K:ℝ); exact_mod_cast (Fintype.card_pos : 0<Fintype.card K)
  let w (i : I) := q^D/(residueUnitCount (R i).1:ℝ)
  have hw (i : I) : 0≤w i := div_nonneg (pow_nonneg hq.le _) (Nat.cast_nonneg _)
  let x i := Real.sqrt (w i) * ‖charLayer R u i‖
  let y i := Real.sqrt (w i) * ‖charLayer R v i‖
  have e (i : I) : x i*y i = q^D * ((residueUnitCount (R i).1:ℝ)⁻¹ *
      ‖charLayer R u i‖ * ‖charLayer R v i‖) := by
    calc _ = (Real.sqrt (w i))^2 * (‖charLayer R u i‖*‖charLayer R v i‖) := by dsimp [x,y];ring
         _ = _ := by rw [Real.sq_sqrt (hw i)]; dsimp [w];ring
  have normX : ∑ i, (x i)^2 ≤ q^(max (2*D) A + A) := by
    simp only [x,mul_pow,Real.sq_sqrt (hw _)]
    apply (multiplicative_large_sieve R hinj degree monic prim u).trans
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left hu (pow_nonneg hq.le _)
  have normY : ∑ i, (y i)^2 ≤ C^2*q^(max (2*D) B + B) := by
    simp only [y,mul_pow,Real.sq_sqrt (hw _)]
    apply (multiplicative_large_sieve R hinj degree monic prim v).trans
    rw [pow_add,mul_left_comm]
    exact mul_le_mul_of_nonneg_left hv (pow_nonneg hq.le _)
  let p := max (2*D) A + A + (max (2*D) B + B)
  have hsq : (∑ i, x i*y i)^2 ≤ C^2*q^p := by
    apply (Finset.sum_mul_sq_le_sq_mul_sq univ x y).trans
    apply (mul_le_mul normX normY (by positivity) (pow_nonneg hq.le _)).trans_eq
    rw [show q^p=q^(max (2*D) A+A)*q^(max (2*D) B+B) from pow_add ..]
    ring
  have hp : (q^((p:ℝ)/2))^2=q^p := by
    rw [←Real.rpow_natCast (q^((p:ℝ)/2)),←Real.rpow_mul hq.le]
    norm_num
  have hbound : (∑ i, x i*y i) ≤ C*q^((p:ℝ)/2) := by
    apply le_of_sq_le_sq _ (mul_nonneg hC (Real.rpow_nonneg hq.le _))
    rw [mul_pow,hp]
    exact hsq
  simp only [e,←Finset.mul_sum] at hbound
  apply (mul_le_mul_iff_right₀ (pow_pos hq D)).mp
  apply hbound.trans_eq
  rw [show (qK K:ℝ)=q by rfl,blockExponent,Real.rpow_sub hq,
    Real.rpow_natCast,mul_comm (q^D),mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ hq.ne')]
  congr 2
  dsimp only [p]
  push_cast
  ring

/-- The four regimes after applying the large sieve. The gain in the mixed
cases comes from the long-factor cutoffs `A,B > floor(N/4)`. -/
theorem blockExponent_bound {A B N D : ℕ} (hab : A+B=N)
    (hu : N/4<A) (hv : N/4<B) :
    blockExponent D A B ≤
      max ((N:ℝ)/2+D) (max (7*(N:ℝ)/8) ((N:ℝ)-D)) := by
  unfold blockExponent
  have hn : (A:ℝ)+B=N := by exact_mod_cast hab
  have ha : (N:ℝ)≤4*A := by exact_mod_cast (by omega : N ≤ 4*A)
  have hb : (N:ℝ)≤4*B := by exact_mod_cast (by omega : N ≤ 4*B)
  have x := le_max_left ((N:ℝ)/2+D) (max (7*(N:ℝ)/8) ((N:ℝ)-D))
  have y := (le_max_left (7*(N:ℝ)/8) ((N:ℝ)-D)).trans
    (le_max_right ((N:ℝ)/2+D) (max (7*(N:ℝ)/8) ((N:ℝ)-D)))
  have z := (le_max_right (7*(N:ℝ)/8) ((N:ℝ)-D)).trans
    (le_max_right ((N:ℝ)/2+D) (max (7*(N:ℝ)/8) ((N:ℝ)-D)))
  rcases le_total (2*D) A with h|h <;> rcases le_total (2*D) B with k|k <;>
    simp only [max_eq_left,max_eq_right,h,k, Nat.cast_mul,Nat.cast_ofNat] <;> linarith

open Part36b1b Part47c Part47k Part47j

noncomputable def largeExponent (N D : ℕ) : ℝ :=
  max ((N:ℝ)/2+D) (max (7*(N:ℝ)/8) ((N:ℝ)-D))

omit [Fintype K] in
private theorem value_le_one {m : K[X]} (ψ : PolynomialCharacter m) (a : K[X]) :
    ‖ψ.value a‖ ≤ 1 := by rw [ψ.norm_eq]; split <;> norm_num

/-- This factorization uses only multiplicativity. In particular the actual
polynomial weight does not change with the prime character. -/
private theorem coeff_factor {D A : ℕ} {M : K[X]} (ψ : PolynomialCharacter M)
    (i : PrimeRows K D) (f : K[X] → ℤ) :
    weightedCoeff (productCharacter (primeRow i).2 ψ) f A =
      charLayer primeRow (fun F : MonicDegK K A => ψ.value F.1*(f F.1:ℂ)) i := by
  rw [Part47i.weightedCoeff_eq_monic_layer]
  unfold charLayer
  apply sum_congr rfl
  intro F _
  change ((primeRow i).2.value F.1*ψ.value F.1)*(f F.1:ℂ) = _
  ring

/-- Actual prime family. The weight on the second polynomial can be either
of the two integer Vaughan weights, bounded by twice the number of divisors. -/
theorem prime_bilinear_layer {M : K[X]} (ψ : PolynomialCharacter M) (f : K[X]→ℤ)
    {N D A B : ℕ} (hab : A+B=N) (hu : N/4<A) (hv : N/4<B)
    (hf : ∀ b : MonicDegK K B, |(f b.1:ℝ)| ≤ 2*((monicDivisorsK b.1).card:ℝ)) :
    (∑ i : PrimeRows K D, (residueUnitCount (primeRow i).1:ℝ)⁻¹ *
      ‖weightedCoeff (productCharacter (primeRow i).2 ψ) muK A‖ *
      ‖weightedCoeff (productCharacter (primeRow i).2 ψ) f B‖) ≤
      (2*((N:ℝ)+1)^2)*(qK K:ℝ)^(largeExponent N D) := by
  classical
  let u (a : MonicDegK K A) := ψ.value a.1*(muK a.1:ℂ)
  let v (b : MonicDegK K B) := ψ.value b.1*(f b.1:ℂ)
  have h1 : (∑ a, ‖u a‖^2) ≤ (qK K:ℝ)^A := by
    calc _ ≤ ∑ _a : MonicDegK K A, (1:ℝ) := by
           apply sum_le_sum; intro a _
           have H : ‖(muK a.1:ℂ)‖≤1 := by simpa only [Complex.norm_intCast,Int.cast_abs] using
             (by exact_mod_cast abs_muK_le_one a.1 : (|muK a.1|:ℝ)≤1)
           exact pow_le_one₀ (norm_nonneg _) ((norm_mul ..).le.trans
             ((mul_le_of_le_one_left (norm_nonneg _) (value_le_one ψ _)).trans H))
         _ = _ := by simp [card_monicDegK]
  have h2 : (∑ b, ‖v b‖^2) ≤ (2*((N:ℝ)+1)^2)^2*(qK K:ℝ)^B := by
    have hv' (b : MonicDegK K B) : ‖v b‖ ≤ 2*((monicDivisorsK b.1).card:ℝ) := by
      dsimp only [v]
      rw [norm_mul,Complex.norm_intCast]
      exact (mul_le_of_le_one_left (abs_nonneg _) (value_le_one ψ _)).trans (hf b)
    calc _ ≤ ∑ b : MonicDegK K B, (2*((monicDivisorsK b.1).card:ℝ))^2 :=
           sum_le_sum fun b _ => pow_le_pow_left₀ (norm_nonneg _) (hv' b) _
         _ = 4*∑ b : MonicDegK K B, ((monicDivisorsK b.1).card:ℝ)^2 := by
           simp only [mul_pow,Finset.mul_sum]; norm_num
         _ ≤ 4*(((B+1:ℕ):ℝ)^3*(qK K:ℝ)^B) := by gcongr; exact Part48e.divisor_second_moment B
         _ ≤ _ := by
           push_cast
           rw [←mul_assoc,mul_pow,←pow_mul]
           apply mul_le_mul_of_nonneg_right _ (by positivity)
           have hn : (B:ℝ)+1 ≤ (N:ℝ)+1 := by exact_mod_cast (by omega : B+1≤N+1)
           have H : ((B:ℝ)+1)^3 ≤ ((N:ℝ)+1)^4 :=
             (pow_le_pow_left₀ (by positivity) hn 3).trans
               (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α:=ℝ) N] : 1≤(N:ℝ)+1) (by decide))
           simpa only [show (2:ℝ)^2=4 by norm_num,show 2*2=4 by decide] using
             mul_le_mul_of_nonneg_left H (by norm_num : 0≤(4:ℝ))
  simp_rw [coeff_factor]
  apply (bilinear_large_sieve primeRow primeRow_injective primeRow_degree primeRow_monic
    primeRow_primitive u v (by positivity) h1 h2).trans
  gcongr
  · exact_mod_cast (Fintype.card_pos : 1≤Fintype.card K)
  · exact blockExponent_bound hab hu hv

end SuperPolyChar2.Part48a
