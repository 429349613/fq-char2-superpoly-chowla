import SuperPolyChar2.Part52PrimeLargeSieve
import SuperPolyChar2.Part52FixedTwist

/-! # The unsigned Vaughan trace with one fixed auxiliary character -/
namespace SuperPolyChar2.Part52TwistedPrimeLargeSieve
open Polynomial PowerSeries Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Char2Chowla.Part29b Part36b1b Part47a Part47c Part47e Part47j Part48a Part48b
open Part47k Part52PrimeVaughan Part52FixedTwist
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeMonicDegK

set_option maxHeartbeats 1000000 in
theorem twisted_long_block {I : Type*} [Fintype I] (row : I → CharacterRow K)
    (inj : Function.Injective row) {D A B : ℕ}
    (degree : ∀ i,(row i).1.natDegree=D)
    (monic : ∀ i,(row i).1.Monic) (prim : ∀ i, Primitive (row i).2)
    {g : K[X]} (ψ : PolynomialCharacter g)
    (a2 : 2*D≤A) (b2 : 2*D≤B) (ap : 0<A) (bp : 0<B) (v : ℕ) :
    (∑ i, (residueUnitCount (row i).1:ℝ)⁻¹ *
        ‖PowerSeries.coeff A
          ((weightedSeries (productCharacter (row i).2 ψ) muK-cut v (weightedSeries (productCharacter (row i).2 ψ) muK))*
            LSeries (productCharacter (row i).2 ψ))‖ * ‖(productCharacter (row i).2 ψ).eulerTrace B‖) ≤
      (B:ℝ)*((A:ℝ)+1)^2*(qK K:ℝ)^(A+B-D) := by
  classical
  let q : ℝ := qK K
  let u (F : MonicDegK K B) : ℂ := ψ.value F.1*((primePowerWeight B F.1 : ℂ)/(B:ℂ))
  let w (F : MonicDegK K A) : ℂ := ψ.value F.1*((-(divisorCut muK v F.1):ℤ):ℂ)
  have Bpos : 0<(B:ℝ) := by exact_mod_cast bp
  have ψ1 (F : K[X]) : ‖ψ.value F‖≤1 := by rw [ψ.norm_eq]; split_ifs <;> norm_num
  have h1 : (∑ F, ‖u F‖^2) ≤ q^B := by
    calc _ ≤ ∑ _F : MonicDegK K B, (1:ℝ) := by
           apply sum_le_sum
           intro F _
           have hb := primePowerWeight_bounds bp F.2.1 F.2.2
           apply pow_le_one₀ (norm_nonneg _)
           dsimp only [u]
           rw [norm_mul,norm_div, Complex.norm_intCast, Complex.norm_natCast,
             abs_of_nonneg (by exact_mod_cast hb.1)]
           exact (mul_le_of_le_one_left (div_nonneg
             (show 0≤(primePowerWeight B F.1:ℝ) by exact_mod_cast hb.1) Bpos.le) (ψ1 F.1)).trans
             ((div_le_one Bpos).mpr (by exact_mod_cast hb.2))
         _ = _ := by simp [q,card_monicDegK]
  have h2 : (∑ F, ‖w F‖^2) ≤ (((A:ℝ)+1)^2)^2*q^A := by
    have W (F : MonicDegK K A) : ‖w F‖ ≤ ((monicDivisorsK F.1).card:ℝ) := by
      dsimp only [w]
      rw [norm_mul]
      apply (mul_le_of_le_one_left (norm_nonneg _) (ψ1 F.1)).trans
      rw [Complex.norm_intCast,Int.cast_neg,abs_neg]
      exact_mod_cast divisorCut_bound F.2.1.ne_zero muK abs_muK_le_one v
    calc _ ≤ ∑ F : MonicDegK K A, ((monicDivisorsK F.1).card:ℝ)^2 :=
           sum_le_sum fun F _ => pow_le_pow_left₀ (norm_nonneg _) (W F) _
         _ ≤ (((A+1:ℕ):ℝ)^3)*q^A := Part48e.divisor_second_moment A
         _ ≤ _ := by
           push_cast
           rw [←pow_mul]
           apply mul_le_mul_of_nonneg_right _ (by positivity)
           exact pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α:=ℝ) A] : 1≤(A:ℝ)+1) (by decide)
  have h := bilinear_large_sieve row inj degree monic prim u w (by positivity) h1 h2
  have ex : blockExponent D B A = ((A+B-D:ℕ):ℝ) := by
    unfold blockExponent
    rw [max_eq_right b2,max_eq_right a2,Nat.cast_sub (by omega),Nat.cast_add]
    ring
  rw [ex, Real.rpow_natCast] at h
  have bχ (i) : ‖(productCharacter (row i).2 ψ).eulerTrace B‖ = (B:ℝ)*‖charLayer row u i‖ := by
    have hb : (B:ℂ)≠0 := by exact_mod_cast bp.ne'
    rw [←primePowerWeight_trace, Part47i.weightedCoeff_eq_monic_layer]
    have eq : (∑ F : MonicDegK K B, (productCharacter (row i).2 ψ).value F.1 * (primePowerWeight B F.1:ℂ)) =
        (B:ℂ)*charLayer row u i := by
      unfold charLayer
      rw [mul_sum]
      apply sum_congr rfl
      intro F _
      change ((row i).2.value F.1 * ψ.value F.1) * (primePowerWeight B F.1:ℂ) =
        (B:ℂ)*((ψ.value F.1*((primePowerWeight B F.1:ℂ)/(B:ℂ)))*(row i).2.value F.1)
      field_simp [hb]
    rw [eq,norm_mul,Complex.norm_natCast]
  have aχ (i) : PowerSeries.coeff A
      ((weightedSeries (productCharacter (row i).2 ψ) muK-cut v (weightedSeries (productCharacter (row i).2 ψ) muK))*
        LSeries (productCharacter (row i).2 ψ)) = charLayer row w i := by
    rw [prime_left_long_weight _ _ _ ap,Part47i.weightedCoeff_eq_monic_layer]
    unfold charLayer
    apply sum_congr rfl
    intro F _
    change ((row i).2.value F.1 * ψ.value F.1) * _ =
      (ψ.value F.1 * _) * (row i).2.value F.1
    ring
  calc
    _ = (B:ℝ)*∑ i, (residueUnitCount (row i).1:ℝ)⁻¹ *
        ‖charLayer row u i‖ * ‖charLayer row w i‖ := by
          simp_rw [aχ,bχ,mul_sum]
          apply sum_congr rfl
          intro i _
          ring
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h Bpos.le

/-- The whole degree-n trace, averaged over a fixed degree of primitive
conductors, gains q to the negative conductor degree in the sublinear
range. The theorem applies in particular to the squarefree rows. -/
theorem twisted_fixed_conductor_trace {I : Type*} [Fintype I] (row : I → CharacterRow K)
    (inj : Function.Injective row) {D n : ℕ}
    (degree : ∀ i,(row i).1.natDegree=D)
    (monic : ∀ i,(row i).1.Monic) (prim : ∀ i, Primitive (row i).2)
    {g : K[X]} (gm : g.Monic) (ψ : PolynomialCharacter g)
    (cop : ∀ i, IsCoprime g (row i).1)
    (dp : 0<D) (room : 6*(D+g.natDegree)≤n) :
    (∑ i, (residueUnitCount (row i).1:ℝ)⁻¹ * ‖(productCharacter (row i).2 ψ).eulerTrace n‖) ≤
      ((n:ℝ)+1)^4*(qK K:ℝ)^(n-D) := by
  classical
  let u := n/3
  let S := (Finset.antidiagonal n).filter (fun p => u<p.1 ∧ u<p.2)
  let A (p : ℕ×ℕ) (i : I) : ℂ :=
    PowerSeries.coeff p.1
      ((weightedSeries (productCharacter (row i).2 ψ) muK-cut u (weightedSeries (productCharacter (row i).2 ψ) muK))* LSeries (productCharacter (row i).2 ψ)) *
      (productCharacter (row i).2 ψ).eulerTrace p.2
  have np (i) : ¬(row i).2.IsPrincipal := by
    intro h
    have hn : ¬(row i).1 ∣ (1:K[X]) := fun hd => by
      have bad := natDegree_le_of_dvd hd (by simp : (1:K[X]) ≠ 0)
      rw [degree, natDegree_one] at bad
      omega
    obtain ⟨a, ha, _, hv⟩ := prim i 1 (one_dvd _) hn
    exact hv (h _ ha)
  have direct (i) : (productCharacter (row i).2 ψ).eulerTrace n = ∑ p ∈ S, A p i := by
    apply high_trace_long_layers _ (gm.mul (monic i))
      (product_nonprincipal (cop i) _ ψ (np i)) (u:=u) (v:=u)
    · dsimp [u]; omega
    · rw [natDegree_mul gm.ne_zero (monic i).ne_zero, degree]; dsimp [u]; omega
  have per_pair (p : ℕ×ℕ) (hp : p∈S) :
      ∑ i, (residueUnitCount (row i).1:ℝ)⁻¹ * ‖A p i‖ ≤
        ((n:ℝ)+1)^3*(qK K:ℝ)^(n-D) := by
    obtain ⟨ha,hg⟩ := mem_filter.mp hp
    have add : p.1+p.2=n := mem_antidiagonal.mp ha
    have ha' : 0<p.1 := Nat.zero_lt_of_lt hg.1
    have hb' : 0<p.2 := Nat.zero_lt_of_lt hg.2
    have ar : 2*D≤p.1 := by dsimp [u] at hg; omega
    have br : 2*D≤p.2 := by dsimp [u] at hg; omega
    have H := twisted_long_block row inj degree monic prim ψ ar br ha' hb' u
    simp only [A,norm_mul,←mul_assoc,add] at H ⊢
    apply H.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have h₁ : (p.1:ℝ)+1 ≤ (n:ℝ)+1 := by exact_mod_cast (show p.1+1≤n+1 by omega)
    have h₂ : (p.2:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast (show p.2≤n+1 by omega)
    calc
      _ ≤ ((n:ℝ)+1)*((n:ℝ)+1)^2 :=
        mul_le_mul h₂ (pow_le_pow_left₀ (by positivity) h₁ _) (by positivity) (by positivity)
      _ = _ := by ring
  have cap : S.card≤n+1 := by
    exact (card_filter_le ..).trans_eq (Finset.Nat.card_antidiagonal n)
  calc
    _ ≤ ∑ i, (residueUnitCount (row i).1:ℝ)⁻¹ * (∑ p ∈ S, ‖A p i‖) := by
      apply sum_le_sum
      intro i _
      rw [direct]
      exact mul_le_mul_of_nonneg_left (norm_sum_le ..) (by positivity)
    _ = ∑ p ∈ S, ∑ i, (residueUnitCount (row i).1:ℝ)⁻¹ * ‖A p i‖ := by
      simp_rw [mul_sum]
      rw [sum_comm]
    _ ≤ ∑ _p ∈ S, ((n:ℝ)+1)^3*(qK K:ℝ)^(n-D) := sum_le_sum per_pair
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have hcap : (S.card:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast cap
      calc
        _ ≤ ((n:ℝ)+1)*(((n:ℝ)+1)^3*(qK K:ℝ)^(n-D)) :=
          mul_le_mul_of_nonneg_right hcap (by positivity)
        _ = _ := by ring

set_option maxHeartbeats 1600000 in
/-- Transfer the fixed-twist long-block bound to actual prime sums.
The weight cap is counted on the variable conductors, not on the
larger product quotients. -/
theorem twisted_fixed_conductor_prime_sum {I : Type*} [Fintype I] (row : I → CharacterRow K)
    (inj : Function.Injective row) {D n : ℕ}
    (degree : ∀ i,(row i).1.natDegree=D)
    (monic : ∀ i,(row i).1.Monic) (prim : ∀ i, Primitive (row i).2)
    {g : K[X]} (gm : g.Monic) (ψ : PolynomialCharacter g)
    (cop : ∀ i, IsCoprime g (row i).1)
    (dp : 0<D) (room : 6*(D+g.natDegree)≤n)
    (weightCap : (∑ i, (residueUnitCount (row i).1:ℝ)⁻¹)≤(qK K:ℝ)^D)
    [CharP K 2] :
    (∑ i, (residueUnitCount (row i).1:ℝ)⁻¹ *
        ((n:ℝ)*‖∑ P∈monicIrredFinsetK K n, (productCharacter (row i).2 ψ).value P‖)) ≤
      ((n:ℝ)+1)^4*(qK K:ℝ)^(n-D) + (qK K:ℝ)^D*((n:ℝ)*(Real.sqrt (qK K))^n) := by
  let W (i : I) := (residueUnitCount (row i).1:ℝ)⁻¹
  let X (i : I) := productCharacter (row i).2 ψ
  let E := (n:ℝ)*(Real.sqrt (qK K))^n
  have point (i : I) : (n:ℝ)*‖∑ P∈monicIrredFinsetK K n,(X i).value P‖ ≤
      ‖(X i).eulerTrace n‖ + E := by
    let T := ∑ P∈monicIrredFinsetK K n,(X i).value P
    change (n:ℝ)*‖T‖ ≤ ‖(X i).eulerTrace n‖+E
    calc
      _ = ‖(n:ℂ)*T‖ := by rw [norm_mul,Complex.norm_natCast]
      _ = ‖(X i).eulerTrace n-((X i).eulerTrace n-(n:ℂ)*T)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖(X i).eulerTrace n‖+‖(X i).eulerTrace n-(n:ℂ)*T‖ := norm_sub_le ..
      _ ≤ _ := add_le_add_right (Part52RootGapArithmetic.prime_power_error (X i)
        (show 0<n by omega)) _
  change (∑ i, W i * _) ≤ _
  calc
    _ ≤ ∑ i, W i*(‖(X i).eulerTrace n‖+E) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (point i) (by positivity)
    _ = (∑ i, W i*‖(X i).eulerTrace n‖)+(∑ i, W i)*E := by
      simp only [mul_add,sum_add_distrib,sum_mul]
    _ ≤ _ := add_le_add (twisted_fixed_conductor_trace row inj degree monic prim gm ψ cop dp room)
      (mul_le_mul_of_nonneg_right weightCap (by positivity))

end SuperPolyChar2.Part52TwistedPrimeLargeSieve
#print axioms SuperPolyChar2.Part52TwistedPrimeLargeSieve.twisted_fixed_conductor_trace

#print axioms SuperPolyChar2.Part52TwistedPrimeLargeSieve.twisted_fixed_conductor_prime_sum
