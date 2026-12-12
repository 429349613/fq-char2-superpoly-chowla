import SuperPolyChar2.Part58EulerPair
import SuperPolyChar2.Part58CRTMixed
import SuperPolyChar2.Part58BVEuler
import SuperPolyChar2.Part58WallProduct
import SuperPolyChar2.Part48eTotientCofactors
import SuperPolyChar2.Part53GeneralRoughPopulation

/-! # The corrected mixed divisor kernel as an average of local factors -/
namespace SuperPolyChar2.Part58MixedIdentification
open Polynomial Finset Filter UniqueFactorizationMonoid
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A Char2Chowla.Part27b2CS Part36b1b Part46f Part46h1 Part46l5 Part47e Part48e
open Part58 Part58Euler
open scoped Classical Topology
noncomputable section
attribute [local instance] fintypeMonicDegK
set_option maxHeartbeats 1000000

def mark (a : R) : ℝ :=
  if IsCoprime h a then (muK a : ℝ) * 2^a.natDegree / (residueUnitCount a : ℝ) else 0

theorem cum_as_divisors (i : ℕ) :
    cum mixedKernel i =
      (∑ F ∈ monics (ZMod 2) i, ∑ a ∈ monicDivisorsK F, mark a) / (2:ℝ)^i := by
  rw [← Part53AdditiveVaughanArithmetic.pair_layer (fun a _ => mark a), sum_div]
  unfold cum mixedKernel
  apply sum_congr rfl
  intro j hj
  rw [sum_div]
  apply sum_congr rfl
  intro a ha
  have nd := (mem_monic_layer.mp ha).2
  have ji : j ≤ i := by have := mem_range.mp hj; omega
  have card (d : ℕ) : (monics (ZMod 2) d).card = 2^d := by
    classical
    simp [monics, card_image_of_injective _ Subtype.val_injective, card_monicDegK, qK]
  rw [sum_const, nsmul_eq_mul, card, Nat.cast_pow]
  norm_num only [Nat.cast_ofNat]
  unfold mark
  rw [nd]
  split
  · rw [show (2:ℝ)^i = 2^(i-j)*2^j by rw [← pow_add, Nat.sub_add_cancel ji]]
    field_simp
  · simp

section Generic
variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeDegreeLTK

def atomFor (H p : K[X]) : ℝ :=
  if p ∣ H then 0 else -(qK K:ℝ)^p.natDegree / ((qK K:ℝ)^p.natDegree - 1)

def markFor (H a : K[X]) : ℝ :=
  if IsCoprime H a then (muK a : ℝ) * (qK K:ℝ)^a.natDegree / (residueUnitCount a : ℝ) else 0

theorem markFor_prod (H : K[X]) {U : Finset K[X]}
    (hp : ∀ p ∈ U, p.Monic ∧ Prime p) :
    markFor H (∏ p ∈ U, p) = ∏ p ∈ U, atomFor H p := by
  classical
  have hm (p) (pU : p∈U) := (hp p pU).1
  have eC : IsCoprime H (∏ p ∈ U, p) ↔ ∀ p∈U, ¬p∣H := by
    rw [IsCoprime.prod_right_iff]
    constructor
    · intro ch p hU
      rw [← (hp p hU).2.irreducible.coprime_iff_not_dvd]
      exact (ch p hU).symm
    · intro ch p hU
      exact ((hp p hU).2.irreducible.coprime_iff_not_dvd.mpr (ch p hU)).symm
  by_cases cop : IsCoprime H (∏ p ∈ U, p)
  · rw [markFor, ite_eq_left cop]
    have hz := eC.mp cop
    have sf := squarefree_of_monic_prod_primes_K U hm (fun p pU => (hp p pU).2)
    have mono : (∏ p ∈ U,p).Monic := monic_prod_of_monic U id hm
    have supp := irredSuppK_prod_monic_primes U hp
    have nd := (squarefree_iff_nodup_normalizedFactors mono.ne_zero).mp sf
    have hcard : (normalizedFactors (∏ p ∈ U,p)).card = U.card := by
      rw [← Multiset.toFinset_card_of_nodup nd]
      exact congrArg Finset.card supp
    have tot (V : Finset K[X]) (sub : V ⊆ U) :
        (residueUnitCount (∏ p ∈ V, p):ℝ) =
          ∏ p ∈ V, ((qK K:ℝ)^p.natDegree - 1) := by
      induction V using Finset.induction_on with
      | empty =>
        simp only [prod_empty]
        unfold residueUnitCount
        rw [filter_true_of_mem (fun _ _ => isCoprime_one_right),card_univ]
        rw [card_degreeLTK,natDegree_one,pow_zero,Nat.cast_one]
      | @insert p V hn ih =>
        have pin : p ∈ U := sub (mem_insert_self ..)
        have sv : V ⊆ U := fun x hx => sub (mem_insert_of_mem hx)
        have pcm : IsCoprime p (∏ x ∈ V,x) := by
          apply IsCoprime.prod_right
          intro x hx
          apply (hp p pin).2.irreducible.coprime_iff_not_dvd.mpr
          intro dv
          have eq := monic_prime_dvd_prime_eq (hm p pin) (hm x (sv hx)) (hp p pin).2 (hp x (sv hx)).2 dv
          exact hn (eq.symm ▸ hx)
        have mv : (∏ x ∈ V,x).Monic := monic_prod_of_monic V id (fun x hx => hm x (sv hx))
        rw [prod_insert hn,prod_insert hn,residue_unit_mul (hm p pin) mv pcm, Nat.cast_mul, ih sv]
        have base := totient_prime_power (hm p pin) (hp p pin).2.irreducible (e:=1) (by decide)
        simp only [one_mul,pow_one,Nat.sub_self,pow_zero] at base
        have q1 : 1 ≤ qK K ^ p.natDegree := Nat.pow_pos (by exact Fintype.card_pos)
        rw [base, Nat.cast_sub q1, Nat.cast_one, Nat.cast_pow]
    have dg : (∏ p ∈ U,p).natDegree = ∑ p ∈ U,p.natDegree := natDegree_prod_of_monic U id hm
    have hmuv : muK (∏ p ∈ U,p) = (-1:ℤ)^U.card := by
      unfold muK
      split
      · rename_i hs
        rw [hcard]
      · rename_i hs
        exact (hs sf).elim
    rw [hmuv, dg, tot U (Subset.refl U)]
    push_cast
    have E : (∏ p ∈ U, atomFor H p) = ∏ p ∈ U, (-(qK K:ℝ)^p.natDegree) / ((qK K:ℝ)^p.natDegree - 1) := by
      exact prod_congr rfl (fun p hp => ite_eq_right (hz p hp))
    rw [E, prod_div_distrib]
    have negp : (∏ p ∈ U, -(qK K:ℝ)^p.natDegree) =
        ∏ p ∈ U, (-1:ℝ)*(qK K:ℝ)^p.natDegree := by
      exact prod_congr rfl (fun p _ => by ring)
    rw [negp, prod_mul_distrib, prod_const, prod_pow_eq_pow_sum]
  · rw [markFor, ite_eq_right cop]
    obtain ⟨p, hpU, ph⟩ : ∃ p ∈ U, p ∣ H := by
      by_contra! hn
      exact cop (eC.mpr hn)
    symm
    exact prod_eq_zero hpU (by simp [atomFor,ph])

end Generic

def atom (p : R) : ℝ :=
  if p ∣ h then 0 else -(2:ℝ)^p.natDegree / ((2:ℝ)^p.natDegree - 1)

theorem mark_prod {U : Finset R} (hp : ∀ p ∈ U, p.Monic ∧ Prime p) :
    mark (∏ p ∈ U,p) = ∏ p ∈ U, atom p := by
  simpa only [markFor,atomFor,mark,atom,show (qK (ZMod 2):ℝ)=2 by simp [qK]] using
    markFor_prod h hp
def c1 (p : R) : ℝ := if p ∣ h then 1 else -1 / ((2:ℝ)^p.natDegree - 1)

def weight (F : R) : ℝ := ∏ p ∈ irredSuppK F, c1 p

theorem corrected_mixed (i : ℕ) :
    cum mixedKernel i = ∑ F ∈ monics (ZMod 2) i, weight F * ((2:ℝ)⁻¹)^F.natDegree := by
  rw [cum_as_divisors, sum_div]
  apply sum_congr rfl
  intro F hF
  obtain ⟨fm,fd⟩ := mem_monic_layer.mp hF
  have eqSq : (∑ a ∈ monicDivisorsK F, mark a) =
      ∑ a ∈ (monicDivisorsK F).filter Squarefree, mark a := by
    rw [sum_filter]
    apply sum_congr rfl
    intro a _
    by_cases hs : Squarefree a
    · rw [ite_eq_left hs]
    · simp [hs, mark, muK_of_not_squarefree hs]
  rw [eqSq, divisor_sqfree_powerset fm, weight, fd]
  have mapped :
      (∑ U ∈ (irredSuppK F).powerset, mark (∏ p ∈ U,p)) =
        ∑ U ∈ (irredSuppK F).powerset, ∏ p ∈ U, atom p := by
    apply sum_congr rfl
    intro U hU
    exact mark_prod (fun p hp =>
      ⟨monic_of_mem_irredSuppK (mem_powerset.mp hU hp),prime_of_mem_irredSuppK (mem_powerset.mp hU hp)⟩)
  rw [mapped, ← prod_one_add]
  have E : ∀ p ∈ irredSuppK F, 1 + atom p = c1 p := by
    intro p hp
    by_cases ht : p ∣ h
    · simp [atom,c1,ht]
    · simp only [atom,c1,ite_eq_right ht]
      have pp : 0 < p.natDegree := (prime_of_mem_irredSuppK hp).irreducible.natDegree_pos
      have bp : (1:ℝ) < 2^p.natDegree := one_lt_pow₀ (by norm_num) pp.ne'
      field_simp
      ring
  rw [prod_congr rfl E, inv_pow, div_eq_mul_inv]

theorem corrected_prefix (D : ℕ) :
    (∑ i ∈ range (D+1), cum mixedKernel i) =
      ∑ f ∈ monicDegLeFinsetK (ZMod 2) D, weight f * ((2:ℝ)⁻¹)^f.natDegree := by
  rw [Part58CRT.sum_layers]
  exact sum_congr rfl fun i _ => corrected_mixed i

theorem amplified_tail {D : ℕ} {a : R} (da : D ≤ a.natDegree) :
    |weight a * ((2:ℝ)⁻¹)^a.natDegree| ≤
      (5/6:ℝ)^D * (|weight a| * (3/5:ℝ)^a.natDegree) := by
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((2:ℝ)⁻¹)^a.natDegree)]
  rw [show ((2:ℝ)⁻¹) = (5/6:ℝ)*(3/5:ℝ) by norm_num, mul_pow]
  have B : (5/6:ℝ)^a.natDegree ≤ (5/6:ℝ)^D :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) da
  calc
    _ ≤ |weight a| * ((5/6:ℝ)^D * (3/5:ℝ)^a.natDegree) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right B (by positivity)) (abs_nonneg _)
    _ = _ := by ring

/-- A degree prefix is unaffected, up to a geometric tail, by completing its prime box. -/
theorem prefix_box_gap (D : ℕ) {A : Finset R} {C : ℝ}
    (hm : ∀ a ∈ A, a.Monic)
    (hA : ∀ a : R, a.Monic → a.natDegree ≤ D → a ∈ A)
    (bound : (∑ a ∈ A, |weight a| * (3/5:ℝ)^a.natDegree) ≤ C) :
    |(∑ a ∈ A, weight a * ((2:ℝ)⁻¹)^a.natDegree) -
      (∑ i ∈ range (D+1), cum mixedKernel i)| ≤ (5/6:ℝ)^D*C := by
  let T := monicDegLeFinsetK (ZMod 2) D
  have inc : T ⊆ A := fun a ha => hA a (mem_monicDegLeFinsetK.mp ha).1 (mem_monicDegLeFinsetK.mp ha).2
  rw [corrected_prefix, ← sum_sdiff_eq_sub inc]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ a ∈ A \ T, (5/6:ℝ)^D * (|weight a| * (3/5:ℝ)^a.natDegree) :=
      sum_le_sum (fun a ha => amplified_tail (by
        have has := mem_sdiff.mp ha
        by_contra! hl
        exact has.2 (mem_monicDegLeFinsetK.mpr ⟨hm a has.1, hl.le⟩)))
    _ ≤ _ := by
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => by positivity)).trans bound)
        (by positivity)

theorem layer_from_box (i : ℕ) {A : Finset R} {C : ℝ}
    (hA : ∀ a : R, a.Monic → a.natDegree ≤ i → a ∈ A)
    (bound : (∑ a ∈ A, |weight a| * (3/5:ℝ)^a.natDegree) ≤ C) :
    |cum mixedKernel i| ≤ (5/6:ℝ)^i*C := by
  rw [corrected_mixed]
  refine (abs_sum_le_sum_abs ..).trans ?_
  have inc : monics (ZMod 2) i ⊆ A := fun a ha =>
    hA a (mem_monic_layer.mp ha).1 (mem_monic_layer.mp ha).2.le
  calc
    _ ≤ ∑ a ∈ monics (ZMod 2) i, (5/6:ℝ)^i * (|weight a| * (3/5:ℝ)^a.natDegree) :=
      sum_le_sum (fun a ha => amplified_tail (mem_monic_layer.mp ha).2.ge)
    _ ≤ _ := by
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((sum_le_sum_of_subset_of_nonneg inc (fun _ _ _ => by positivity)).trans bound) (by positivity)

theorem main_box (D m : ℕ) (dm : D ≤ m) :
    ∃ A : Finset R, (∀ a ∈ A,a.Monic) ∧
      (∀ a : R, a.Monic → a.natDegree ≤ D → a ∈ A) ∧
      ((∏ P ∈ Part53InfiniteSingular.prefixPrimes D,
          (1 + c1 P * ∑ e ∈ range m, ((2:ℝ)⁻¹)^((e+1)*P.natDegree))) =
        ∑ a ∈ A, weight a * ((2:ℝ)⁻¹)^a.natDegree) ∧
      (∑ a ∈ A, |weight a| * (3/5:ℝ)^a.natDegree) ≤ Real.exp 32 := by
  obtain ⟨A,Am,Ai,ab,_⟩ := Part58BVEuler.box D m dm
  refine ⟨A,Am,Ai,ab c1 _,?_⟩
  have tc (p : R) : c1 p = Part58WallProduct.c1 p := rfl
  simp_rw [weight,Finset.abs_prod,← ab (fun p => |c1 p|) (3/5),tc]
  exact Part58WallProduct.mixed_bound D m

theorem prefix_near_singular (D : ℕ) :
    |Part53InfiniteSingular.prefixProduct D h -
      ∑ i ∈ range (D+1), cum mixedKernel i| ≤ (5/6:ℝ)^D*Real.exp 32 := by
  have lim := Part58WallProduct.mixed_limit D
  have lim' := (lim.sub_const (∑ i ∈ range (D+1), cum mixedKernel i)).abs
  apply le_of_tendsto lim'
  filter_upwards [eventually_ge_atTop D] with m dm
  obtain ⟨A,Am,Ai,ag,ab⟩ := main_box D m dm
  have eqc (p : R) : Part58WallProduct.c1 p = c1 p := rfl
  simp_rw [eqc]
  rw [ag]
  exact prefix_box_gap D Am Ai ab

theorem mixed_identification : MixedEuler mixedKernel := by
  refine ⟨?_, Real.exp 32, 5/6, Real.exp_nonneg _,by norm_num,by norm_num,?_⟩
  · have h0 : Tendsto (fun D : ℕ => Part53InfiniteSingular.prefixProduct D h) atTop (𝓝 S) :=
      Part53InfiniteSingular.prefix_tendsto_singularSeries Part54CStripBinaryBox.shift_monic.ne_zero
    have e0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (5/6:ℝ)) (by norm_num)).mul_const
      (Real.exp 32)
    rw [zero_mul] at e0
    have E : Tendsto (fun D : ℕ => Part53InfiniteSingular.prefixProduct D h -
      ∑ i ∈ range (D+1), cum mixedKernel i) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simp only [Real.norm_eq_abs]
      exact squeeze_zero (fun _ => abs_nonneg _) prefix_near_singular e0
    have tail : Tendsto (fun D => ∑ i ∈ range (D+1), cum mixedKernel i) atTop (𝓝 S) := by
      simpa only [sub_sub_cancel,sub_zero] using h0.sub E
    apply (tendsto_add_atTop_iff_nat 1).mp
    exact tail
  · intro i
    obtain ⟨A,_,Ai,_,ab⟩ := main_box i i le_rfl
    simpa only [mul_comm] using layer_from_box i Ai ab
end
end SuperPolyChar2.Part58MixedIdentification

#print axioms SuperPolyChar2.Part58MixedIdentification.mixed_identification
