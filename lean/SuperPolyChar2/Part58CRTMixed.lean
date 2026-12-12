import SuperPolyChar2.Part58WallDefs
import SuperPolyChar2.Part58BV
import SuperPolyChar2.Part52TypeIRowBridge
import SuperPolyChar2.Part53AdditiveMinorArc
import SuperPolyChar2.Part48b3SquarefreeConductors

/-! # Part 58: the mixed term on the full binary monic layer -/
namespace SuperPolyChar2.Part58CRT
open Polynomial Finset Filter Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part36b1b Part46f Part46h1 Part47e Part48b Part58
open scoped Classical Topology
noncomputable section
attribute [local instance] fintypeMonicDegK

def progression (n : ℕ) (a : R) : ℝ :=
  ∑ F ∈ monics (ZMod 2) n, if a ∣ F-h then Lambda F else 0

def mainTerm (n : ℕ) (a : R) : ℝ :=
  if IsCoprime h a then (2:ℝ)^n / (residueUnitCount a:ℝ) else 0

def totalError (n : ℕ) : ℝ :=
  letI : ∀ i : ℕ, Fintype (MonicDegK (ZMod 2) i) := fintypeMonicDegK (ZMod 2)
  ∑ i : Fin (L n+1), ∑ m : SquarefreeModuli (ZMod 2) i.val,
    |progression n m.1.1 - mainTerm n m.1.1|

theorem mixed_exact {n : ℕ} (hn : 2 < n) :
    bracket n (U n) Lambda =
      ∑ a ∈ monicDegLeFinsetK (ZMod 2) (L n), w n a * progression n a := by
  unfold bracket U
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  have hh : h.natDegree < n := by rwa [h,Part54CStripBinaryBox.shift_natDegree]
  unfold progression
  rw [← Part52TypeIRowBridge.shift_sum h hh (fun F => if a ∣ F-h then Lambda F else 0),
    mul_sum]
  apply sum_congr rfl
  intro f _
  rw [add_sub_cancel_right]
  split <;> simp

theorem sum_layers {K : Type*} [Field K] [Fintype K] {D : ℕ} (f : K[X] → ℝ) :
    (∑ a ∈ monicDegLeFinsetK K D, f a) =
      ∑ i ∈ range (D+1), ∑ a ∈ monics K i, f a := by
  change (∑ a ∈ (range (D+1)).biUnion (monics K), f a) = _
  rw [sum_biUnion]
  intro i _ j _ hne
  apply disjoint_left.mpr
  intro a hi hj
  exact hne ((mem_monic_layer.mp hi).2.symm.trans (mem_monic_layer.mp hj).2)

theorem mixed_model_eq (n : ℕ) :
    (∑ a ∈ monicDegLeFinsetK (ZMod 2) (L n), w n a * mainTerm n a) =
      (2:ℝ)^n * ∑ i ∈ range (L n+1), ((n:ℝ)-i) * mixedKernel i := by
  rw [sum_layers,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mixedKernel,mul_sum,mul_sum]
  apply sum_congr rfl
  intro a ha
  rw [w,(mem_monic_layer.mp ha).2,mainTerm]
  split <;> ring

theorem sum_squarefree {K : Type*} [Field K] [Fintype K] (i : ℕ) (f : K[X] → ℝ) :
    (∑ m : SquarefreeModuli K i, f m.1.1) =
    ∑ a ∈ monics K i, if Squarefree a then f a else 0 := by
  rw [monics,Finset.sum_image (fun _ _ _ _ he => Subtype.ext he), ←sum_filter]
  exact (Finset.sum_subtype _ (p:=fun a : MonicDegK K i => Squarefree a.1)
    (fun _ => by simp) (fun a => f a.1)).symm

theorem totalError_eq (n : ℕ) :
    totalError n = ∑ a ∈ monicDegLeFinsetK (ZMod 2) (L n),
      if Squarefree a then |progression n a - mainTerm n a| else 0 := by
  rw [sum_layers,←Fin.sum_univ_eq_sum_range]
  unfold totalError
  apply sum_congr rfl
  intro i _
  exact sum_squarefree i.val (fun a => |progression n a - mainTerm n a|)

theorem mixed_bound {n : ℕ} (hn : 2 < n) :
    |bracket n (U n) Lambda -
      (2:ℝ)^n * ∑ i ∈ range (L n+1), ((n:ℝ)-i) * mixedKernel i| ≤
        (n:ℝ) * totalError n := by
  rw [mixed_exact hn,←mixed_model_eq,←sum_sub_distrib,totalError_eq,mul_sum]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro a ha
  rw [←mul_sub,abs_mul,w]
  by_cases hs : Squarefree a
  · rw [ite_eq_left hs]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    have nd : a.natDegree ≤ n := by
      have := (mem_monicDegLeFinsetK.mp ha).2
      unfold L at this
      omega
    have hle : (a.natDegree : ℝ) ≤ n := by exact_mod_cast nd
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hle)]
    have hmu : |(muK a:ℝ)| ≤ 1 := by exact_mod_cast abs_muK_le_one a
    exact (mul_le_of_le_one_left (sub_nonneg.mpr hle) hmu).trans
      (sub_le_self _ (Nat.cast_nonneg _))
  · simp [hs,muK_of_not_squarefree hs]

theorem mixed_of_total_error
    (hv : Tendsto (fun n : ℕ => totalError n / (2:ℝ)^n * n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => bracket n (U n) Lambda / (2:ℝ)^n -
      ∑ i ∈ range (L n+1), ((n:ℝ)-i) * mixedKernel i) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hv
  filter_upwards [eventually_gt_atTop (2:ℕ)] with n hn
  rw [div_sub' (by positivity : (2:ℝ)^n ≠ 0),abs_div,abs_of_pos (by positivity : (0:ℝ)<2^n),
    div_mul_eq_mul_div, mul_comm (totalError n)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mixed_bound hn

/-- If a residue is not a unit, a contributing prime power has base
dividing the fixed shift. Both prime divisors of this shift are linear. -/
theorem nonunit_base {a P : R} {k : ℕ} (hk : 0 < k) (hp : Irreducible P)
    (hc : ¬ IsCoprime h a) (hd : a ∣ P^k - h) : P.natDegree = 1 := by
  have H : P ∣ a := by
    by_contra nd
    have hk : IsCoprime (P^k) a := (hp.coprime_iff_not_dvd.mpr nd).pow_left
    obtain ⟨t,ht⟩ := hd
    exact hc (by
      rw [show h = P^k + a*(-t) by linear_combination -ht]
      exact hk.add_mul_left_left _)
  have hph : P ∣ h := (dvd_sub_right (dvd_pow_self P hk.ne')).mp (H.trans hd)
  rw [h,Part54CStripBinaryBox.shift_factor] at hph
  have pd := hp.natDegree_pos
  rcases (UniqueFactorizationMonoid.irreducible_iff_prime.mp hp).dvd_or_dvd hph with hx|hx
  · have le := natDegree_le_of_dvd hx X_ne_zero
    rw [natDegree_X] at le
    omega
  · have hm : (X + 1 : R).Monic := by
      simpa only [map_one] using (monic_X_add_C (1 : ZMod 2))
    have le := natDegree_le_of_dvd hx hm.ne_zero
    rw [show (X + 1 : R) = X + C (1 : ZMod 2) by rw [map_one],natDegree_X_add_C] at le
    omega

private theorem monics_card {K : Type*} [Field K] [Fintype K] (n : ℕ) :
    (monics K n).card = qK K ^ n := by
  rw [monics,card_image_of_injective _ Subtype.val_injective,card_univ,card_monicDegK]

theorem nonunit_progression_le {a : R} (hc : ¬ IsCoprime h a) {n : ℕ} (hn : 0<n) :
    |progression n a| ≤ 2 := by
  let phase (F : R) : ℝ := if a ∣ F - h then 1 else 0
  have H : progression n a = ∑ G ∈ monics (ZMod 2) n,
      (Part53AdditiveVaughanArithmetic.mangoldt G : ℝ)*phase G := by
    simp [progression,Lambda,phase]
  rw [H,Part53AdditiveMinorArc.mangoldt_phase_prime_powers,
      sum_eq_single_of_mem 1 (Nat.one_mem_divisors.mpr hn.ne')]
  · apply (abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ _P ∈ monicIrredFinsetK (ZMod 2) 1, (1:ℝ) := by
        apply sum_le_sum
        intro P _
        unfold phase
        split <;> norm_num
      _ = ((monicIrredFinsetK (ZMod 2) 1).card : ℝ) := by simp
      _ ≤ 2 := by
        have hcard : (monicIrredFinsetK (ZMod 2) 1).card ≤ (monics (ZMod 2) 1).card :=
          card_filter_le _ Irreducible
        have count : (monics (ZMod 2) 1).card = 2 := by
          rw [monics_card]; simp [qK]
        exact_mod_cast hcard.trans_eq count
  · intro d hdvd hne
    apply sum_eq_zero
    intro P hp
    obtain ⟨_,hi,pd⟩ := mem_monicIrredFinsetK_iff.mp hp
    have nd : ¬ a ∣ P^(n/d)-h := fun hd => hne (pd.symm.trans (nonunit_base (Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hdvd)) (Nat.pos_of_mem_divisors hdvd)) hi hc hd))
    simp [phase,nd]

theorem mixed_asymptotic :
    Tendsto (fun n : ℕ => bracket n (U n) Lambda / (2:ℝ)^n -
      ∑ i ∈ range (L n+1), ((n:ℝ)-i) * mixedKernel i) atTop (𝓝 0) := by
  apply mixed_of_total_error
  have rp : ∀ᶠ n in atTop, 0<L n := by
    filter_upwards [eventually_ge_atTop (3:ℕ)] with n hn
    unfold L
    omega
  have room : ∀ᶠ n in atTop, 20*L n ≤ 9*n :=
    Eventually.of_forall fun _ => by unfold L; omega
  have B := Part58BV.squarefree_mangoldt_bv_all (K:=ZMod 2) 1 L rp room (fun _ _ _ => h)
  have q : qK (ZMod 2) = 2 := by simp [qK]
  simpa only [totalError,progression,Lambda,mainTerm,q,Nat.cast_ofNat,pow_one] using B
end
end SuperPolyChar2.Part58CRT
#print axioms SuperPolyChar2.Part58CRT.nonunit_progression_le
#print axioms SuperPolyChar2.Part58CRT.mixed_asymptotic
