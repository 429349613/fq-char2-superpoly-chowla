import SuperPolyChar2.Part58BVPrime
import SuperPolyChar2.Part53AdditiveMinorArc

/-!
# Ordinary Mangoldt distribution through 9n/20

The costs of both proper prime powers and the change of principal term
can be paid separately at this level. Include nonreduced classes with
main term zero; no uniformity in an unspecified residue is assumed.
-/

namespace SuperPolyChar2.Part58BV

open Polynomial Finset Filter Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part46f Part47e Part48b Part52PrimeDiscrepancy
open Part52PrimeAverage Part52PrimeSieveError Part52PrimeBudget
open Part53AdditiveVaughanArithmetic Part53AdditiveMinorArc
open scoped Classical Topology
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK

theorem principal_error {n : ℕ} (hn : 0<n) :
    |(qK K:ℝ)^n - (n:ℝ)*(Iq K n:ℝ)| ≤ sqrtCost K n := by
  have H := additive_proper_prime_power_error (fun _ : K[X] => (1:ℝ))
    (fun _ => by simp) hn
  rw [mangoldt_phase_prime_powers] at H
  have total : (∑ d ∈ n.divisors, ∑ _P ∈ monicIrredFinsetK K d, (d:ℝ)) = (qK K:ℝ)^n := by
    simp only [sum_const,nsmul_eq_mul]
    change ∑ d ∈ n.divisors,(Iq K d:ℝ)*d=_
    exact_mod_cast (by simpa only [mul_comm] using sum_divisors_mul_Iq_eq_pow (K:=K) n hn :
      ∑ d ∈ n.divisors, Iq K d*d=qK K^n)
  simp only [mul_one,total] at H
  simpa only [sum_const,nsmul_eq_mul,mul_one,Iq,sqrtCost] using H

theorem class_power_error {n : ℕ} (hn : 0<n) (m a : K[X]) :
    |(∑ G ∈ monics K n, if m ∣ G-a then (mangoldt G : ℝ) else 0)
        - (n:ℝ)*(residueCount n m a : ℝ)| ≤ sqrtCost K n := by
  have H := additive_proper_prime_power_error (fun G : K[X] => if m ∣ G-a then (1:ℝ) else 0)
    (fun _ => by split_ifs <;> simp) hn
  simp only [mul_ite,mul_one,mul_zero] at H
  have E : (∑ P ∈ monicIrredFinsetK K n, if m ∣ P-a then (1:ℝ) else 0) =
      (residueCount n m a:ℝ) := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  rw [E] at H
  exact H

omit [CharP K 2] in
theorem nonunit_count_zero {n k : ℕ} (kn : k<n) (m : SquarefreeModuli K k)
    {a : K[X]} (ha : ¬IsCoprime a m.1.1) : residueCount n m.1.1 a = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro P hp
  obtain ⟨hP,hd⟩ := mem_filter.mp hp
  obtain ⟨_,hi,pd⟩ := mem_monicIrredFinsetK_iff.mp hP
  have hc : IsCoprime P m.1.1 := hi.coprime_iff_not_dvd.mpr fun dv => by
    have bad := natDegree_le_of_dvd dv m.1.2.1.ne_zero
    rw [pd,m.1.2.2] at bad
    omega
  obtain ⟨u,v,e⟩ := hc
  obtain ⟨z,hz⟩ := hd
  apply ha
  refine ⟨u,v+u*z,?_⟩
  linear_combination e - u*hz

theorem mangoldt_row {n k : ℕ} (kn : k<n) (m : SquarefreeModuli K k) (a : K[X]) :
    |(∑ G ∈ monics K n, if m.1.1 ∣ G-a then (mangoldt G : ℝ) else 0)
      - (if IsCoprime a m.1.1 then (qK K:ℝ)^n / (residueUnitCount m.1.1:ℝ) else 0)| ≤
    (n:ℝ) * discrepancy n m.1.1 (if IsCoprime a m.1.1 then a else 1) + 2*sqrtCost K n := by
  have hn : 0<n := by omega
  have H := class_power_error hn m.1.1 a
  have sc : 0 ≤ sqrtCost K n := by unfold sqrtCost; positivity
  by_cases ha : IsCoprime a m.1.1
  · rw [ite_eq_left ha,ite_eq_left ha,discrepancy_real,localModel]
    have hp := Part48e.totient_pos m.1.2.1
    have p1 : 1 ≤ (residueUnitCount m.1.1:ℝ) := by
      have hnat : 0 < residueUnitCount m.1.1 := by exact_mod_cast hp
      exact_mod_cast hnat
    have E : |((qK K:ℝ)^n - (n:ℝ)*(Iq K n:ℝ)) / (residueUnitCount m.1.1:ℝ)|
          ≤ sqrtCost K n := by
      rw [abs_div,abs_of_pos hp]
      exact (div_le_self (abs_nonneg _) p1).trans (principal_error hn)
    have J := abs_le.mp H
    have U := abs_le.mp E
    rw [sub_div,mul_div_assoc] at U
    have J' := abs_le.mp (le_refl |(residueCount n m.1.1 a:ℝ) -
      (Iq K n:ℝ)/(residueUnitCount m.1.1:ℝ)|)
    have lo := mul_le_mul_of_nonneg_left J'.1 (Nat.cast_nonneg (α:=ℝ) n)
    have hi := mul_le_mul_of_nonneg_left J'.2 (Nat.cast_nonneg (α:=ℝ) n)
    exact abs_le.mpr ⟨by linarith only [J.1,U.2,lo],by linarith only [J.2,U.1,hi]⟩
  · rw [ite_eq_right ha, ite_eq_right ha]
    rw [nonunit_count_zero kn m ha, Nat.cast_zero,mul_zero] at H
    have d : 0 ≤ (n:ℝ)*discrepancy n m.1.1 1 := mul_nonneg (by positivity) (norm_nonneg _)
    linarith only [H,d,sc]

omit [CharP K 2] in
theorem sum_power_cost {T : ℕ} (tp : 0<T) (R n : ℕ) :
    (∑ k : Fin (R+1), ∑ _m : SquarefreeModuli K k.val, 2*sqrtCost K n) ≤
      2*scaledBudget K R T n := by
  have hq : 1 ≤ (qK K:ℝ) := by exact_mod_cast (Fintype.card_pos : 1≤Fintype.card K)
  have sc : 0 ≤ sqrtCost K n := by unfold sqrtCost; positivity
  have B (k : Fin (R+1)) :
      (∑ _m : SquarefreeModuli K k.val, 2*sqrtCost K n) ≤ (qK K:ℝ)^R*(2*sqrtCost K n) := by
    rw [sum_const,card_univ,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have c : Fintype.card (SquarefreeModuli K k.val) ≤ Fintype.card (MonicDegK K k.val) :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    rw [card_monicDegK] at c
    exact (show (Fintype.card (SquarefreeModuli K k.val):ℝ) ≤ (qK K:ℝ)^k.val by
      exact_mod_cast c).trans (pow_le_pow_right₀ hq (by omega))
  apply (sum_le_sum (fun k _ => B k)).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  have T1 : (1:ℝ)≤T := by exact_mod_cast (show 1≤T from tp)
  have h0 : 0 ≤ rate K T := by
    unfold rate
    exact mul_nonneg (by positivity) (sub_nonneg.mpr ((div_le_iff₀
      (by positivity : 0<112*(T:ℝ))).mpr (by linarith)))
  have r1 : (R:ℝ)+1 ≤ Real.exp 3 * ((R:ℝ)+1)^2 := by
    have re : 1 ≤ Real.exp 3 := Real.one_le_exp (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_right re (sq_nonneg ((R:ℝ)+1)),Nat.cast_nonneg (α:=ℝ) R]
  unfold scaledBudget
  rw [show ((R:ℝ)+1)*((qK K:ℝ)^R*(2*sqrtCost K n)) =
      2*(((R:ℝ)+1)*((qK K:ℝ)^R*sqrtCost K n)) by ring]
  exact mul_le_mul_of_nonneg_left (mul_le_mul r1
    (le_add_of_nonneg_left (by positivity)) (by positivity) (by positivity)) (by positivity)

/-- Unconditional ordinary BV, with the true zero principal term for
non-reduced residues. The residue may vary with n and with the modulus. -/
theorem squarefree_mangoldt_bv_all (A : ℕ) (R : ℕ → ℕ)
    (rp : ∀ᶠ n in atTop, 0<R n) (room : ∀ᶠ n in atTop, 20*R n≤9*n)
    (a : ∀ n : ℕ, ∀ k : Fin (R n+1), SquarefreeModuli K k.val → K[X]) :
    Tendsto (fun n : ℕ =>
      ((∑ k : Fin (R n+1), ∑ m : SquarefreeModuli K k.val,
        |(∑ F ∈ monics K n, if m.1.1 ∣ F-a n k m then (mangoldt F:ℝ) else 0) -
          (if IsCoprime (a n k m) m.1.1 then (qK K:ℝ)^n/(residueUnitCount m.1.1:ℝ) else 0)|)
        / (qK K:ℝ)^n) * (n:ℝ)^A) atTop (𝓝 0) := by
  have B := (budget_vanishes_45 (K:=K) A R room).const_mul 3
  rw [mul_zero] at B
  apply squeeze_zero' (Eventually.of_forall fun n => by positivity) _ B
  filter_upwards [rp,reserve_eventually R room] with n pos h
  let a' (k : Fin (R n+1)) (m : SquarefreeModuli K k.val) : K[X] :=
    if IsCoprime (a n k m) m.1.1 then a n k m else 1
  have ha (k m) : IsCoprime (a' k m) m.1.1 := by
    unfold a'
    split_ifs with p
    · exact p
    · exact isCoprime_one_left
  have P : (n:ℝ)*(∑ k : Fin (R n+1), ∑ m : SquarefreeModuli K k.val,
      discrepancy n m.1.1 (a' k m)) ≤ scaledBudget K (R n) (cubeCut n) n :=
    total_squarefree_discrepancy pos h.1 h.2.1 h.2.2 a' ha
  rw [←mul_assoc,←mul_div_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (sum_le_sum (fun (k : Fin (R n+1)) _ =>
    sum_le_sum fun m _ => mangoldt_row (by omega : k.val<n) m (a n k m))).trans
  simp only [sum_add_distrib]
  simp only [mul_sum] at P
  have E := sum_power_cost (K:=K) h.1 (R n) n
  change (∑ k : Fin (R n+1), ∑ m : SquarefreeModuli K k.val, (n:ℝ)*
    discrepancy n m.1.1 (a' k m)) +
    (∑ k : Fin (R n+1), ∑ _m : SquarefreeModuli K k.val, 2*sqrtCost K n) ≤ _
  linarith only [P,E]

/-- Reduced-residue form, in particular applicable to the fixed shift
on moduli coprime to it. -/
theorem squarefree_mangoldt_bv (A : ℕ) (R : ℕ → ℕ)
    (rp : ∀ᶠ n in atTop, 0<R n) (room : ∀ᶠ n in atTop, 20*R n≤9*n)
    (a : ∀ n : ℕ, ∀ k : Fin (R n+1), SquarefreeModuli K k.val → K[X])
    (ha : ∀ n k m, IsCoprime (a n k m) m.1.1) :
    Tendsto (fun n : ℕ =>
      ((∑ k : Fin (R n+1), ∑ m : SquarefreeModuli K k.val,
        |(∑ F ∈ monics K n, if m.1.1 ∣ F-a n k m then (mangoldt F:ℝ) else 0) -
          (qK K:ℝ)^n/(residueUnitCount m.1.1:ℝ)|)
        / (qK K:ℝ)^n) * (n:ℝ)^A) atTop (𝓝 0) := by
  simpa only [ha,ite_true] using squarefree_mangoldt_bv_all A R rp room a

end SuperPolyChar2.Part58BV

#print axioms SuperPolyChar2.Part58BV.squarefree_mangoldt_bv_all
#print axioms SuperPolyChar2.Part58BV.squarefree_mangoldt_bv
