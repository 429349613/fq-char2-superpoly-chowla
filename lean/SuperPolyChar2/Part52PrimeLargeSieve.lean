import SuperPolyChar2.Part52PrimeVaughan
import SuperPolyChar2.Part48a3VaughanBlocks
import SuperPolyChar2.Part48b3SquarefreeConductors

/-!
# Large sieve blocks for the genuine unsigned prime distribution

When both layer degrees dominate twice the conductor degree, the
multiplicative large sieve gives a full factor of q to the negative
conductor degree. No pointwise bound for such conductors is needed.
-/

namespace SuperPolyChar2.Part52PrimeLargeSieve

open Polynomial PowerSeries Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Char2Chowla.Part29b Part36b1b Part47a Part47c Part47e Part47j Part48a Part48b Part52PrimeVaughan
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeMonicDegK

set_option maxHeartbeats 1000000 in
theorem long_block {I : Type*} [Fintype I] (row : I → CharacterRow K)
    (inj : Function.Injective row) {D A B : ℕ}
    (degree : ∀ i,(row i).1.natDegree=D)
    (monic : ∀ i,(row i).1.Monic) (prim : ∀ i, Primitive (row i).2)
    (a2 : 2*D≤A) (b2 : 2*D≤B) (ap : 0<A) (bp : 0<B) (v : ℕ) :
    (∑ i, (residueUnitCount (row i).1:ℝ)⁻¹ *
        ‖PowerSeries.coeff A
          ((weightedSeries (row i).2 muK-cut v (weightedSeries (row i).2 muK))*
            LSeries (row i).2)‖ * ‖(row i).2.eulerTrace B‖) ≤
      (B:ℝ)*((A:ℝ)+1)^2*(qK K:ℝ)^(A+B-D) := by
  classical
  let q : ℝ := qK K
  let u (F : MonicDegK K B) : ℂ := (primePowerWeight B F.1 : ℂ)/(B:ℂ)
  let w (F : MonicDegK K A) : ℂ := (-(divisorCut muK v F.1):ℤ)
  have Bpos : 0<(B:ℝ) := by exact_mod_cast bp
  have h1 : (∑ F, ‖u F‖^2) ≤ q^B := by
    calc _ ≤ ∑ _F : MonicDegK K B, (1:ℝ) := by
           apply sum_le_sum
           intro F _
           have hb := primePowerWeight_bounds bp F.2.1 F.2.2
           apply pow_le_one₀ (norm_nonneg _)
           dsimp only [u]
           rw [norm_div, Complex.norm_intCast, Complex.norm_natCast,
             abs_of_nonneg (by exact_mod_cast hb.1)]
           exact (div_le_one Bpos).mpr (by exact_mod_cast hb.2)
         _ = _ := by simp [q,card_monicDegK]
  have h2 : (∑ F, ‖w F‖^2) ≤ (((A:ℝ)+1)^2)^2*q^A := by
    have W (F : MonicDegK K A) : ‖w F‖ ≤ ((monicDivisorsK F.1).card:ℝ) := by
      dsimp only [w]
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
  have bχ (i) : ‖(row i).2.eulerTrace B‖ = (B:ℝ)*‖charLayer row u i‖ := by
    have hb : (B:ℂ)≠0 := by exact_mod_cast bp.ne'
    rw [←primePowerWeight_trace, Part47i.weightedCoeff_eq_monic_layer]
    have eq : (∑ F : MonicDegK K B, (row i).2.value F.1 * (primePowerWeight B F.1:ℂ)) =
        (B:ℂ)*charLayer row u i := by
      unfold charLayer
      rw [mul_sum]
      apply sum_congr rfl
      intro F _
      dsimp [u]
      field_simp [hb]
    rw [eq,norm_mul,Complex.norm_natCast]
  have aχ (i) : PowerSeries.coeff A
      ((weightedSeries (row i).2 muK-cut v (weightedSeries (row i).2 muK))*
        LSeries (row i).2) = charLayer row w i := by
    rw [prime_left_long_weight _ _ _ ap,Part47i.weightedCoeff_eq_monic_layer]
    unfold charLayer
    apply sum_congr rfl
    intro F _
    exact mul_comm _ _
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
theorem fixed_conductor_trace {I : Type*} [Fintype I] (row : I → CharacterRow K)
    (inj : Function.Injective row) {D n : ℕ}
    (degree : ∀ i,(row i).1.natDegree=D)
    (monic : ∀ i,(row i).1.Monic) (prim : ∀ i, Primitive (row i).2)
    (dp : 0<D) (room : 6*D≤n) :
    (∑ i, (residueUnitCount (row i).1:ℝ)⁻¹ * ‖(row i).2.eulerTrace n‖) ≤
      ((n:ℝ)+1)^4*(qK K:ℝ)^(n-D) := by
  classical
  let u := n/3
  let S := (Finset.antidiagonal n).filter (fun p => u<p.1 ∧ u<p.2)
  let A (p : ℕ×ℕ) (i : I) : ℂ :=
    PowerSeries.coeff p.1
      ((weightedSeries (row i).2 muK-cut u (weightedSeries (row i).2 muK))* LSeries (row i).2) *
      (row i).2.eulerTrace p.2
  have np (i) : ¬(row i).2.IsPrincipal := by
    intro h
    have hn : ¬(row i).1 ∣ (1:K[X]) := fun hd => by
      have bad := natDegree_le_of_dvd hd (by simp : (1:K[X]) ≠ 0)
      rw [degree, natDegree_one] at bad
      omega
    obtain ⟨a, ha, _, hv⟩ := prim i 1 (one_dvd _) hn
    exact hv (h _ ha)
  have direct (i) : (row i).2.eulerTrace n = ∑ p ∈ S, A p i := by
    apply high_trace_long_layers _ (monic i) (np i) (u:=u) (v:=u)
    · dsimp [u]; omega
    · rw [degree]; dsimp [u]; omega
  have per_pair (p : ℕ×ℕ) (hp : p∈S) :
      ∑ i, (residueUnitCount (row i).1:ℝ)⁻¹ * ‖A p i‖ ≤
        ((n:ℝ)+1)^3*(qK K:ℝ)^(n-D) := by
    obtain ⟨ha,hg⟩ := mem_filter.mp hp
    have add : p.1+p.2=n := mem_antidiagonal.mp ha
    have ha' : 0<p.1 := Nat.zero_lt_of_lt hg.1
    have hb' : 0<p.2 := Nat.zero_lt_of_lt hg.2
    have ar : 2*D≤p.1 := by dsimp [u] at hg; omega
    have br : 2*D≤p.2 := by dsimp [u] at hg; omega
    have H := long_block row inj degree monic prim ar br ha' hb' u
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

/-- Concrete squarefree conductor family, with every primitive
character of each quotient included. -/
theorem squarefree_conductors_trace {D n : ℕ} (dp : 0<D) (room : 6*D≤n) :
    (∑ i : SquarefreeRows K D,
      (residueUnitCount (squarefreeRow i).1:ℝ)⁻¹ * ‖(squarefreeRow i).2.eulerTrace n‖) ≤
      ((n:ℝ)+1)^4*(qK K:ℝ)^(n-D) :=
  fixed_conductor_trace squarefreeRow squarefreeRow_injective (fun i => i.1.1.2.2)
    (fun i => i.1.1.2.1) (fun i => i.2.2) dp room

end SuperPolyChar2.Part52PrimeLargeSieve

#print axioms SuperPolyChar2.Part52PrimeLargeSieve.long_block
#print axioms SuperPolyChar2.Part52PrimeLargeSieve.fixed_conductor_trace
#print axioms SuperPolyChar2.Part52PrimeLargeSieve.squarefree_conductors_trace
