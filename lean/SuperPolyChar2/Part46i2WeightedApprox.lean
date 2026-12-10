import SuperPolyChar2.Part46hSeparatedSums
import SuperPolyChar2.Part47e2SieveTypeI

/-! # Signed sieve approximation before the two Type I estimates -/

namespace SuperPolyChar2.Part46i

open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part46a Part46f Part46g Part46h Part46h1 Part47e
open scoped Classical
attribute [local instance] fintypeMonicDegK

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

omit [CharP K 2] in
private theorem separation (w u : K[X] → ℝ) {z y n : ℕ} (hy : y≤n) :
    (∑ F ∈ monics K n, (∑ P ∈ band z y F, w (F/P))*u F) =
    ∑ j ∈ Icc z y, ∑ P ∈ monicIrredFinsetK K j,
      ∑ a ∈ monics K (n-j), w a*u (P*a) := by
  classical
  rw [←marked_swap (fun P a => w a * u (P*a)) hy]
  apply sum_congr rfl
  intro F hF
  rw [sum_mul]
  apply sum_congr rfl
  intro P hp
  have hpF := (Polynomial.mem_normalizedFactors_iff (mem_monic_layer.mp hF).1.ne_zero).mp
    (Multiset.mem_toFinset.mp (mem_filter.mp hp).1)
  obtain ⟨a,ha⟩ := hpF.2.2
  rw [ha,mul_div_cancel_left₀ a hpF.1.ne_zero]

omit [CharP K 2] in
private theorem signed_error (u : K[X] → ℤ) (hu : ∀ a, |u a|≤1) (n z k : ℕ) :
    |(roughSum u n z : ℝ) - ∑ a ∈ monics K n, roughWeight K z k a * u a| ≤
      (qK K:ℝ)^n * ((primeMass K z)^k / k.factorial) := by
  classical
  unfold roughSum
  push_cast
  rw [←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ a ∈ monics K n, |(if Rough z a then (1:ℝ) else 0) - roughWeight K z k a| := by
      apply sum_le_sum
      intro a _
      have h : |(u a : ℝ)|≤1 := by exact_mod_cast hu a
      rw [←sub_mul,abs_mul]
      apply (mul_le_of_le_one_right (abs_nonneg _) h).trans_eq
      simp only [roughIndicator,Int.cast_ite,Int.cast_one,Int.cast_zero]
    _ ≤ _ := by
      rw [monics,Finset.sum_image (fun a _ b _ he => Subtype.ext he)]
      exact (rough_weight_L1 K z k n).trans_eq (by ring)

theorem total_rough_typeI_approx (f : K[X] → ℤ) (hf : ∀ a, |f a|≤1) (h : K[X])
    {n z₀ k z y : ℕ} (hz : 0<z) (hy : y≤n) :
    |(baseRough f h n z₀ : ℝ)| + |(markedBaseRough f h n z₀ z y : ℝ)| ≤
      roughTypeIMass K f h n z₀ k z y +
      (1+((Icc z y).card:ℝ)/(z:ℝ)) * (qK K:ℝ)^n * ((primeMass K z₀)^k/k.factorial) := by
  classical
  let M := (primeMass K z₀)^k / k.factorial
  have hM : 0≤M := by dsimp [M,primeMass]; positivity
  let W := roughWeight K z₀ k
  let u (a : K[X]) := (f (a+h):ℝ)
  have H := signed_error (fun a => f (a+h)) (fun a => hf _) n z₀ k
  let difference (j : ℕ) (P : K[X]) := (roughSum (fun a => f (P*a+h)) (n-j) z₀:ℝ) -
    ∑ a ∈ monics K (n-j), W a * u (P*a)
  have Hmark : |∑ j ∈ Icc z y, ∑ P ∈ monicIrredFinsetK K j, difference j P| ≤
      ((Icc z y).card:ℝ)/(z:ℝ)*((qK K:ℝ)^n*M) := by
    apply (abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ _j ∈ Icc z y, 1/(z:ℝ)*((qK K:ℝ)^n*M) := by
        apply sum_le_sum
        intro j hj
        obtain ⟨hlo,hhi⟩ := mem_Icc.mp hj
        apply (abs_sum_le_sum_abs ..).trans
        calc
          _ ≤ ∑ _P ∈ monicIrredFinsetK K j, (qK K:ℝ)^(n-j)*M :=
            sum_le_sum fun P _ => signed_error (fun a => f (P*a+h)) (fun a => hf _) _ _ _
          _ = ((Iq K j:ℝ)/(qK K:ℝ)^j)*((qK K:ℝ)^n*M) := by
            simp only [sum_const,nsmul_eq_mul,Iq]
            rw [show (qK K:ℝ)^n = (qK K:ℝ)^j*(qK K:ℝ)^(n-j) by
              rw [←pow_add]; congr 1; omega]
            have hq := qK_cast_pos (K:=K)
            field_simp
          _ ≤ _ := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            apply (div_le_div_iff₀ (pow_pos (qK_cast_pos (K:=K)) _) (by exact_mod_cast hz)).mpr
            rw [one_mul,mul_comm]
            exact_mod_cast (Nat.mul_le_mul_right (Iq K j) hlo).trans (Iq_upper_bound (K:=K) (by omega))
      _ = _ := by simp [div_eq_mul_inv,nsmul_eq_mul,mul_assoc]
  let v := ∑ a ∈ monics K n, W a*u a
  let v' := ∑ a ∈ monics K n, (∑ P ∈ band z y a, W (a/P))*u a
  have Hv : |(baseRough f h n z₀:ℝ)-v| ≤ (qK K:ℝ)^n*M := H
  have Hv' : |(markedBaseRough f h n z₀ z y:ℝ)-v'| ≤
      ((Icc z y).card:ℝ)/(z:ℝ)*((qK K:ℝ)^n*M) := by
    dsimp only [markedBaseRough,v']
    rw [separation W u hy]
    push_cast
    simpa only [difference,sum_sub_distrib] using Hmark
  have triangle (x b : ℝ) : |x| ≤ |x-b|+|b| := by simpa using abs_add_le (x-b) b
  change _ ≤ |v|+|v'|+_ * _ * M
  nlinarith only [Hv,Hv',triangle (baseRough f h n z₀) v,triangle (markedBaseRough f h n z₀ z y) v']

end SuperPolyChar2.Part46i
