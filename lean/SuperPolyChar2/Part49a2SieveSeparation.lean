import SuperPolyChar2.Part49aFractionalTies

/-! # Separated prime layers after fractional least-factor removal -/

namespace SuperPolyChar2.Part49a

open Polynomial Finset UniqueFactorizationMonoid
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part46a Part46f Part46g Part46h Part46h1
open scoped Classical

variable {K : Type*} [Field K] [Fintype K]

noncomputable def markedCofactorWeight (z y d : ℕ) (a : K[X]) : ℝ :=
  ∑ P ∈ band z y a, cofactorWeight d (a/P)

noncomputable def realPrimeLayer (f : K[X]→ℤ) (h : K[X]) (n d : ℕ) (α : K[X]→ℝ) : ℝ :=
  ∑ Q ∈ monicIrredFinsetK K d, ∑ a ∈ monics K (n-d), α a*(f (Q*a+h):ℝ)

omit [Fintype K] in
private theorem band_quotient_eq {z y : ℕ} {a P : K[X]} (hm : a.Monic) (hp : P∈band z y a) :
    P*(a/P)=a := by
  obtain ⟨hi,_,b,he⟩ := (Polynomial.mem_normalizedFactors_iff hm.ne_zero).mp
    (Multiset.mem_toFinset.mp (mem_filter.mp hp).1)
  rw [he,mul_div_cancel_left₀ b hi.ne_zero]

omit [Fintype K] in
theorem marked_cofactor_bounded {n : ℕ} {a : K[X]} (hd : a.natDegree≤n)
    (z y d : ℕ) : |markedCofactorWeight z y d a| ≤ (n:ℝ) := by
  have h₁ : (band z y a).card ≤ (normalizedFactors a).card :=
    (card_filter_le ..).trans (Multiset.toFinset_card_le _)
  have hpos : ∀ x ∈ (normalizedFactors a).map natDegree, 1≤x := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp hx
    exact (irreducible_of_normalized_factor p hp).natDegree_pos
  have hc := Multiset.card_nsmul_le_sum hpos
  simp only [Multiset.card_map,nsmul_eq_mul,Nat.cast_id,mul_one,sum_natDegree_normalizedFactors] at hc
  have hcap : (band z y a).card ≤ n := h₁.trans (hc.trans hd)
  unfold markedCofactorWeight
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _P ∈ band z y a,(1:ℝ) :=
      sum_le_sum fun P _ => by
        rw [abs_of_nonneg (cofactorWeight_mem_unit d _).1]; exact (cofactorWeight_mem_unit d _).2
    _ ≤ _ := by simpa using (show ((band z y a).card:ℝ)≤n by exact_mod_cast hcap)

private theorem marked_reindex (f : K[X]→ℤ) (h : K[X]) {n d z y : ℕ} (hfit : d+y≤n) :
    (∑ k ∈ Icc z y, ∑ P ∈ monicIrredFinsetK K k,
      weightedPrimeSum (fun a => (f (P*a+h):ℝ)) (n-k) d) =
        realPrimeLayer f h n d (markedCofactorWeight z y d) := by
  classical
  have expand (Q : K[X]) :
      (∑ a ∈ monics K (n-d), markedCofactorWeight z y d a * (f (Q*a+h):ℝ)) =
      ∑ k ∈ Icc z y, ∑ P ∈ monicIrredFinsetK K k,
         ∑ a ∈ monics K (n-d-k), cofactorWeight d a * (f (Q*(P*a)+h):ℝ) := by
    rw [←marked_swap (fun P a => cofactorWeight d a * (f (Q*(P*a)+h):ℝ)) (by omega : y≤n-d)]
    apply sum_congr rfl
    intro a ha
    rw [markedCofactorWeight,sum_mul]
    apply sum_congr rfl
    intro P hp
    rw [band_quotient_eq (mem_monic_layer.mp ha).1 hp]
  unfold realPrimeLayer weightedPrimeSum
  simp_rw [expand]
  rw [sum_comm (s:=monicIrredFinsetK K d) (t:=Icc z y)]
  apply sum_congr rfl
  intro k _
  rw [sum_comm (s:=monicIrredFinsetK K k)]
  apply sum_congr rfl
  intro Q _
  apply sum_congr rfl
  intro P _
  rw [show n-k-d=n-d-k by omega]
  exact sum_congr rfl (fun a _ => by rw [mul_left_comm P Q])

private theorem basic_split (f : K[X]→ℤ) (h : K[X]) {n z y : ℕ} (hy : y≤n) :
    sieveSum f h n z y = baseRough f h n z - markedBaseRough f h n z z y := by
  classical
  unfold sieveSum baseRough markedBaseRough roughSum
  rw [←marked_swap (fun P a => roughIndicator z a * f (P*a+h)) hy,←sum_sub_distrib]
  apply sum_congr rfl
  intro F hF
  rw [weight_eq_difference (mem_monic_layer.mp hF).1.ne_zero,sub_mul]
  congr 1
  calc
    _ = ∑ _p ∈ (band z y F).filter (fun P => Rough z (F/P)), f (F+h) := by simp
    _ = _ := by
      rw [sum_filter]
      apply sum_congr rfl
      intro P hp
      rw [band_quotient_eq (mem_monic_layer.mp hF).1 hp]
      unfold roughIndicator
      split_ifs <;> simp

private theorem single_error [CharP K 2] (φ : K[X]→ℤ) (hφ : ∀ a, |φ a|≤1)
    {n z₀ z : ℕ} (hz : z₀≤z) (hn : z≤n) :
    |(roughSum φ n z₀:ℝ) - roughSum φ n z -
      ∑ d ∈ Ico z₀ z, weightedPrimeSum (fun a => (φ a:ℝ)) n d| ≤ (qK K:ℝ)^n*squareTail K z₀ := by
  have h := weighted_rough_levels (fun a => (φ a:ℝ)) (fun a => by exact_mod_cast hφ a) hz hn
  unfold roughSum
  push_cast
  simpa only [sub_mul,sum_sub_distrib] using h

/-- Both original integer sieve weights, two real Type II sums, and a
square-tail error. No comparable degrees are merged into the short side. -/
theorem fractional_sieve [CharP K 2] (f : K[X]→ℤ) (hf : ∀ a, |f a|≤1) (h : K[X])
    {n z₀ z y : ℕ} (hz : z₀≤z) (hpos : 0<z) (hfit : z+y≤n) :
    |(sieveSum f h n z y : ℝ) -
      ((baseRough f h n z₀:ℝ) - markedBaseRough f h n z₀ z y -
        ∑ d ∈ Ico z₀ z, realPrimeLayer f h n d (cofactorWeight d) +
        ∑ d ∈ Ico z₀ z, realPrimeLayer f h n d (markedCofactorWeight z y d))| ≤
      (1 + ((Icc z y).card:ℝ)/(z:ℝ))*(qK K:ℝ)^n * squareTail K z₀ := by
  classical
  have qpos := qK_cast_pos (K:=K)
  have tailpos : 0≤squareTail K z₀ := by
    unfold squareTail
    have hq := qK_cast_ge_two (K:=K)
    have hi : (qK K:ℝ)⁻¹ < 1 := (inv_lt_one₀ qpos).mpr (by linarith)
    exact div_nonneg (by positivity) (by linarith)
  let err (k : ℕ) (P : K[X]) := (roughSum (fun a => f (P*a+h)) (n-k) z₀:ℝ) -
    roughSum (fun a => f (P*a+h)) (n-k) z -
      ∑ d ∈ Ico z₀ z,weightedPrimeSum (fun a => (f (P*a+h):ℝ)) (n-k) d
  have eb : |∑ k ∈ Icc z y,∑ P ∈ monicIrredFinsetK K k, err k P| ≤
      ((Icc z y).card:ℝ)/(z:ℝ)*((qK K:ℝ)^n*squareTail K z₀) := by
    apply (abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ _k ∈ Icc z y,1/(z:ℝ)*((qK K:ℝ)^n*squareTail K z₀) := by
        apply sum_le_sum
        intro k hk
        obtain ⟨hlo,hhi⟩ := mem_Icc.mp hk
        apply (abs_sum_le_sum_abs ..).trans
        calc
          _ ≤ ∑ _P ∈ monicIrredFinsetK K k,(qK K:ℝ)^(n-k)*squareTail K z₀ :=
            sum_le_sum fun P _ => single_error _ (fun a => hf (P*a+h)) hz (by omega)
          _ = ((Iq K k:ℝ)/(qK K:ℝ)^k)*((qK K:ℝ)^n*squareTail K z₀) := by
            simp only [sum_const,nsmul_eq_mul,Iq]
            rw [show (qK K:ℝ)^n=(qK K:ℝ)^k*(qK K:ℝ)^(n-k) by rw [←pow_add];congr 1;omega]
            field_simp
          _ ≤ _ := by
            apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by positivity) tailpos)
            apply (div_le_div_iff₀ (pow_pos qpos _) (by exact_mod_cast hpos)).mpr
            rw [one_mul,mul_comm]
            exact_mod_cast (Nat.mul_le_mul_right (Iq K k) hlo).trans (Iq_upper_bound (K:=K) (by omega))
      _ = _ := by simp [div_eq_mul_inv,mul_assoc,nsmul_eq_mul]
  have eqMark : (∑ k ∈ Icc z y,∑ P ∈ monicIrredFinsetK K k,∑ d ∈ Ico z₀ z,
      weightedPrimeSum (fun a => (f (P*a+h):ℝ)) (n-k) d) =
        ∑ d ∈ Ico z₀ z,realPrimeLayer f h n d (markedCofactorWeight z y d) := by
    simp_rw [sum_comm (s:=monicIrredFinsetK K _) (t:=Ico z₀ z)]
    rw [sum_comm]
    exact sum_congr rfl (fun d hd => marked_reindex f h (by have := mem_Ico.mp hd;omega))
  simp only [err,sum_sub_distrib,eqMark] at eb
  have ea := single_error (fun a => f (a+h)) (fun a => hf _) hz (show z≤n by omega)
  rw [basic_split f h (by omega : y≤n),Int.cast_sub]
  unfold baseRough markedBaseRough
  push_cast
  change |(roughSum _ _ _:ℝ) - ∑ k ∈ Icc z y, ∑ P ∈ monicIrredFinsetK K k, _ -
    (_ - _ - (∑ d ∈ Ico z₀ z, weightedPrimeSum (fun a => (f (a+h):ℝ)) n d) + _)| ≤ _
  calc
    _ = |(∑ k ∈ Icc z y,∑ P ∈ monicIrredFinsetK K k, (roughSum (fun a => f (P*a+h)) (n-k) z₀:ℝ)) -
      (∑ k ∈ Icc z y,∑ P ∈ monicIrredFinsetK K k, (roughSum (fun a => f (P*a+h)) (n-k) z:ℝ)) -
      (∑ d ∈ Ico z₀ z,realPrimeLayer f h n d (markedCofactorWeight z y d)) -
      ((roughSum (fun a => f (a+h)) n z₀:ℝ) - roughSum (fun a => f (a+h)) n z -
        ∑ d ∈ Ico z₀ z,weightedPrimeSum (fun a => (f (a+h):ℝ)) n d)| := by congr 1; ring
    _ ≤ _ := (abs_sub ..).trans (by nlinarith only [ea,eb])

end SuperPolyChar2.Part49a
