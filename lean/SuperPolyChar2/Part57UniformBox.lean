import SuperPolyChar2.Part57JointDebit

/-! # Uniform positive boxes for thin rough divisor shells

The full Chen weight is retained. The auxiliary roughness and strict lower
endpoint of the box range are essential to the statement. No external
cofactor or truncated inner coefficient sum is included.
-/

namespace SuperPolyChar2.Part57UniformBox

open Polynomial Filter Finset UniqueFactorizationMonoid
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part46a Part54CStripBinaryBox Part54CStripAux Part54CStripBoxes
open Part54CStripMajorant Part54CStripAggregation Part54CStripConcreteMain
open Part54CStripFinalAssembly Part54CTriprimeBoxCover Part54CActualTransition
open scoped Classical Topology

/-- One constant works throughout the open-quarter to closed-half range,
including degrees outside the two scheduled transition windows. -/
theorem uniform_box_upper :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ n : ℕ in atTop, ∀ A : ℕ, A≤n/2 ∧ n<4*A →
      boxMass shift n A ≤ C*(2:ℝ)^n/(n:ℝ)^3 := by
  obtain ⟨C,C0,M⟩ := weighted_zero_mode_upper
  obtain ⟨L,_,E⟩ := Part54CStripError.eventual_box_error_uniform
    Part54CStripErrorComplete.short_row_estimate
  obtain ⟨b,hb,A⟩ := exp_error_absorb (L:=L) (by norm_num : (1:ℝ)<2)
    (by norm_num : (95/100:ℝ)<1)
  have small : Tendsto (fun n : ℕ => (n:ℝ)^3/b^n) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 3 hb
  have same (n : ℕ) : Part54CStripError.mainMass n = signedBoxMain n := by
    unfold Part54CStripError.mainMass signedBoxMain Part54CStripAggregation.expand
    refine sum_congr (Finset.ext fun _ => by simp only [mem_product]) ?_
    intro r _
    rfl
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [M,E,A,small.eventually_lt_const (by norm_num : (0:ℝ)<1),
    eventually_gt_atTop (0:ℕ)] with n hM hE hA hS hn i hi
  have b0 : 0<b^n := pow_pos (zero_lt_one.trans hb) _
  have n0 : 0<(n:ℝ)^3 := by positivity
  have Q : (2:ℝ)^n/b^n ≤ (2:ℝ)^n/(n:ℝ)^3 :=
    div_le_div_of_nonneg_left (by positivity) n0 (((div_lt_iff₀ b0).mp hS).le.trans_eq (one_mul _))
  have U := ((le_abs_self _).trans (hE i hi)).trans (hA.trans Q)
  rw [same] at U
  have H : signedBoxMain n ≤ C*(2:ℝ)^n/(n:ℝ)^3 := hM
  rw [add_mul,add_div,one_mul]
  linarith only [H,U]

/-- The selected set may be any subset of the rough degree-n layer
with at least one monic divisor in the requested degree set. -/
def Covered (n : ℕ) (I : Finset ℕ) (S : Finset F[X]) : Prop :=
  ∀ P ∈ S, P.Monic ∧ P.natDegree=n ∧ Rough (auxCut n) P ∧
    ∃ d : F[X], d.Monic ∧ d ∣ P ∧ d.natDegree ∈ I

private theorem rough_factors {K : Type*} [Field K] {d v : K[X]} {z : ℕ}
    (dm : d.Monic) (vm : v.Monic) (hr : Rough z (d*v)) : Rough z d ∧ Rough z v := by
  constructor
  · intro p h
    apply hr
    rw [normalizedFactors_mul dm.ne_zero vm.ne_zero,Multiset.mem_add]
    exact Or.inl h
  · intro p h
    apply hr
    rw [normalizedFactors_mul dm.ne_zero vm.ne_zero,Multiset.mem_add]
    exact Or.inr h

theorem cover_le_boxes {n : ℕ} {I : Finset ℕ} {S : Finset F[X]}
    (hn : shift.natDegree<n) (ha : shift.natDegree<auxCut n)
    (fit : ∀ i ∈ I, i ≤ n) (cov : Covered n I S) :
    (∑ P ∈ S, |Part57JointDebit.weight n (P+shift)|) ≤ ∑ i ∈ I, boxMass shift n i := by
  let T : Finset (Σ _i : ℕ, F[X] × F[X]) := I.sigma (roughPairRow F (auxCut n) n)
  let mul (p : Σ _i : ℕ, F[X] × F[X]) : F[X] := p.2.1*p.2.2
  let W (P : F[X]) := |Part57JointDebit.weight n (P+shift)|
  have cover : ∀ P ∈ S, ∃ p ∈ T, mul p=P := by
    intro P hp
    obtain ⟨pm,pd,pr,d,dm,⟨v,hv⟩,di⟩ := cov P hp
    have vm : v.Monic := dm.of_mul_monic_left (hv ▸ pm)
    have vd : v.natDegree = n-d.natDegree := by
      rw [hv,dm.natDegree_mul vm] at pd
      omega
    have h := rough_factors dm vm (hv ▸ pr : Rough (auxCut n) (d*v))
    exact ⟨⟨d.natDegree,(d,v)⟩,mem_sigma.mpr ⟨di,mem_product.mpr
      ⟨mem_roughMonics.mpr ⟨dm,rfl,h.1⟩,mem_roughMonics.mpr ⟨vm,vd,h.2⟩⟩⟩,hv.symm⟩
  have H := Part54CTransitionCover.sum_over_cover S T mul W (fun _ => abs_nonneg _) cover
  unfold T at H
  rw [sum_sigma] at H
  refine H.trans (sum_le_sum ?_)
  intro i hi
  have il := fit i hi
  refine le_trans ?_ (rough_cover_le_box shift_monic hn ha le_rfl il)
  apply sum_le_sum
  intro p hp
  obtain ⟨u,v⟩ := mem_product.mp hp
  obtain ⟨um,ud,_⟩ := mem_roughMonics.mp u
  obtain ⟨vm,vd,_⟩ := mem_roughMonics.mp v
  have pd : (p.1*p.2).natDegree=n := by rw [um.natDegree_mul vm,ud,vd]; omega
  have ne := add_ne_zero_at_degree pd hn
  simpa [W,Part57JointDebit.weight,abs_mul,Part55Chen.polyLiouvilleR,
    Part55Chen.liouvilleR,abs_pow] using actual_majorant shift (p.1*p.2+shift) n ne

/-- Uniform in both the choice of degrees and the covered family. -/
theorem uniform_shell_upper :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ n : ℕ in atTop, ∀ (I : Finset ℕ) (S : Finset F[X]),
      (∀ i ∈ I, i≤n/2 ∧ n<4*i) → Covered n I S →
      (∑ P ∈ S, |Part57JointDebit.weight n (P+shift)|) ≤
        (I.card:ℝ)*(C*(2:ℝ)^n/(n:ℝ)^3) := by
  obtain ⟨C,C0,H⟩ := uniform_box_upper
  refine ⟨C,C0,?_⟩
  filter_upwards [H,eventually_ge_atTop (301:ℕ)] with n h large I S fit cov
  have hd : shift.natDegree<n := by rw [shift_natDegree]; omega
  have ha : shift.natDegree<auxCut n := by rw [shift_natDegree]; unfold auxCut; omega
  refine (cover_le_boxes hd ha (fun i hi => (fit i hi).1.trans (Nat.div_le_self _ _)) cov).trans ?_
  calc
    _ ≤ ∑ _i ∈ I, C*(2:ℝ)^n/(n:ℝ)^3 := sum_le_sum fun i hi => h i (fit i hi)
    _ = _ := by rw [sum_const,nsmul_eq_mul]

/-- Any o(n)-size collection of admissible degrees costs o(2^n/n²)
even in absolute value, on the full table. -/
theorem thin_shell (I : ℕ → Finset ℕ) (S : ℕ → Finset F[X])
    (fit : ∀ᶠ n in atTop, ∀ i ∈ I n, i≤n/2 ∧ n<4*i)
    (cov : ∀ᶠ n in atTop, Covered n (I n) (S n))
    (thin : Tendsto (fun n : ℕ => ((I n).card:ℝ)/n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n:ℝ)^2 *
      (∑ P ∈ S n, |Part57JointDebit.weight n (P+shift)|) / (2:ℝ)^n) atTop (𝓝 0) := by
  obtain ⟨C,_,H⟩ := uniform_shell_upper
  have V := thin.const_mul C
  rw [mul_zero] at V
  apply squeeze_zero' (Eventually.of_forall fun n => div_nonneg
    (mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)) (by positivity)) _ V
  filter_upwards [H,fit,cov,eventually_gt_atTop (0:ℕ)] with n h f c hn
  have np : (n:ℝ) ≠ 0 := by positivity
  calc
    _ ≤ (n:ℝ)^2 * (((I n).card:ℝ)*(C*(2:ℝ)^n/(n:ℝ)^3)) / (2:ℝ)^n :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h _ _ f c) (sq_nonneg _))
        (by positivity)
    _ = _ := by field_simp

end SuperPolyChar2.Part57UniformBox

#print axioms SuperPolyChar2.Part57UniformBox.uniform_box_upper
#print axioms SuperPolyChar2.Part57UniformBox.cover_le_boxes
#print axioms SuperPolyChar2.Part57UniformBox.uniform_shell_upper
#print axioms SuperPolyChar2.Part57UniformBox.thin_shell
