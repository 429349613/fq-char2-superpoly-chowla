import SuperPolyChar2.Part41p4LiouvilleCubes
import SuperPolyChar2.Part44bTraceSieve
import SuperPolyChar2.Part46fSignedReduction

/-! # Elementary Type I bounds for small moduli via additive characters -/

namespace SuperPolyChar2.Part46j2

open Finset Filter Polynomial Char2Chowla.Part25d1 Char2Chowla.Part27a1 Char2Chowla.Part30a
open Part34 Part39a Part41k Part41p Part42b Part44b Part46f
open scoped Classical Topology

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK

/-- A single congruence, with the original unweighted monic summation. -/
noncomputable def classSum (f : K[X]→ℤ) (n : ℕ) (M r h : K[X]) : ℤ :=
  ∑ a ∈ monics K n, if M∣a-r then f (a+h) else 0

noncomputable def phaseForm (M u : K[X]) : K[X] →+ ZMod 2 where
  toFun x := trK ((frequencyWord 1 M (u*x)).coeff 0)
  map_zero' := by simp [frequencyWord]
  map_add' := by intro x y; simp [frequencyWord,mul_add,add_divByMonic,map_add]

private theorem mean_swap {A B : Type*} [Fintype A] [Fintype B] (f : A→B→ℝ) :
    wAvg (fun a => wAvg (f a)) = wAvg (fun b => wAvg (fun a => f a b)) := by
  simp only [wAvg,←Finset.sum_div,div_div]; rw [Finset.sum_comm,mul_comm]

private theorem abs_mean_le {A : Type*} [Fintype A] [Nonempty A] {f : A→ℝ} {v : ℝ}
    (h : ∀ x, |f x|≤v) : |wAvg f|≤v := by
  have hc : 0 < (Fintype.card A:ℝ) := by exact_mod_cast Fintype.card_pos
  rw [wAvg,abs_div,abs_of_pos hc,div_le_iff₀ hc]
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun i _ => h i)).trans_eq (by simp [mul_comm]))

/-- Orthogonality is needed for the full additive group of the quotient,
so prime powers, repeated markers and moduli sharing factors with the
shift are covered as well. -/
theorem class_of_walsh (f : K[X]→ℤ) (n : ℕ) (M r h : K[X]) (hm : M.Monic) {R : ℝ}
    (H : ∀ χ : K[X] →+ ZMod 2,
      |wAvg (fun a : MonicDegK K n => walshSign (χ a.1)*(f (a.1+h):ℝ))|≤R) :
    |(classSum f n M r h:ℝ)| ≤ (qK K:ℝ)^n * R := by
  classical
  have Qpos : 0<(qK K:ℝ)^n := pow_pos qK_cast_pos _
  have orth (a : K[X]) : wAvg (fun u : degreeLT K M.natDegree => primeSign M u.1 (a-r)) =
      if M∣a-r then 1 else 0 := by
    by_cases d : 0<M.natDegree
    · exact residue_orthogonality hm rfl d _
    have eq := eq_one_of_monic_natDegree_zero hm (by omega : M.natDegree=0)
    subst M
    simp only [one_dvd,ite_true]
    have one (x : degreeLT K (1:K[X]).natDegree) :
        primeSign (1:K[X]) x.1 (a-r)=1 := by simpa using primeSign_multiple (monic_one (R:=K)) x.1 (a-r)
    simp only [one,wAvg,sum_const,card_univ,nsmul_eq_mul,mul_one]
    exact div_self (by exact_mod_cast Fintype.card_ne_zero)
  have localMean (u : degreeLT K M.natDegree) :
      |wAvg (fun a : MonicDegK K n => primeSign M u.1 (a.1-r)*(f (a.1+h):ℝ))|≤R := by
    have hf (a : MonicDegK K n) : primeSign M u.1 (a.1-r)*(f (a.1+h):ℝ) =
        primeSign M u.1 (-r)*(walshSign (phaseForm M u.1 a.1)*(f (a.1+h):ℝ)) := by
      rw [sub_eq_add_neg,primeSign_add]; change _ = primeSign _ _ _*(primeSign _ _ _*_); ring
    simp_rw [hf]
    rw [wAvg,←mul_sum,mul_div_assoc,abs_mul,show |primeSign M u.1 (-r)|=1 by
      unfold primeSign walshSign; split_ifs <;> norm_num,one_mul]
    exact H (phaseForm M u.1)
  have full : (classSum f n M r h:ℝ)/(qK K:ℝ)^n =
      wAvg (fun a : MonicDegK K n => wAvg (fun u : degreeLT K M.natDegree =>
        primeSign M u.1 (a.1-r)*(f (a.1+h):ℝ))) := by
    have mult (a : MonicDegK K n) :
        wAvg (fun u : degreeLT K M.natDegree => primeSign M u.1 (a.1-r)*(f (a.1+h):ℝ)) =
          (if M∣a.1-r then (f (a.1+h):ℝ) else 0) := by
      rw [wAvg,←Finset.sum_mul,mul_div_right_comm,←wAvg,orth]
      split_ifs <;> simp
    simp_rw [mult]
    rw [wAvg,card_monicDegK,Nat.cast_pow]
    congr 1
    simp only [classSum,monics,Int.cast_sum,Int.cast_ite,Int.cast_zero]
    exact Finset.sum_image (fun _ _ _ _ eq => Subtype.ext eq)
  rw [mul_comm _ R,←div_le_iff₀ Qpos,←abs_of_pos Qpos,←abs_div,full,mean_swap]
  exact abs_mean_le localMean

/-- Single-class bound with full-space normalization and uniform shifts.
It is a saving relative to the class main scale when the modulus degree
is below the signed exponent. -/
def ElementaryAP (f : K[X]→ℤ) : Prop :=
  ∃ δ : ℝ, 0<δ ∧ ∀ᶠ n : ℕ in atTop, ∀ M r h : K[X], M.Monic → h.natDegree<n →
    |(classSum f n M r h:ℝ)| ≤ (qK K:ℝ)^n*(qK K:ℝ)^(-δ*n)

theorem mobius_elementary_ap : ElementaryAP (muK (K:=K)) := by
  have H := moving_walsh_exponential (K:=K) 1 (by decide)
  refine ⟨interior 1/2, half_pos (interior_pos 1), ?_⟩
  filter_upwards [H] with n hn
  intro M r h hm hd
  apply class_of_walsh _ _ _ _ _ hm
  intro χ
  have H' := hn (fun _ : Fin 1 => h) (fun _ _ _ => Subsingleton.elim _ _) (fun _ => hd) χ
  have ws (z : ZMod 2) : walshSign z = (Char2Chowla.Part1.signZ2 z:ℝ) := by
    unfold walshSign Char2Chowla.Part1.signZ2; split_ifs <;> norm_num
  simpa only [fullSpaceWalshCorrK,fullSpacePhaseCorrK,Fin.prod_univ_one,Int.cast_sum,Int.cast_mul,
    ←ws,wAvg,card_monicDegK,Nat.cast_pow,one_div_mul_eq_div,mul_comm] using H'

theorem liouville_elementary_ap : ElementaryAP (lambdaK (K:=K)) := by
  obtain ⟨c,C,hc,hC,H⟩ := moving_liouville_walsh_exponential (K:=K) 1 (by decide)
  have hq : 1<(qK K:ℝ) := by exact_mod_cast (Fintype.one_lt_card : 1<Fintype.card K)
  have pay := absorb_q_polynomial (q:= (qK K:ℝ)) (a:=c) (δ:=c/2) hq (by linarith) hC 0
  refine ⟨c/2,half_pos hc,?_⟩
  filter_upwards [H,pay] with n hn hp
  intro M r h hm hd
  apply class_of_walsh _ _ _ _ _ hm
  intro χ
  have H' := hn (fun _ : Fin 1 => h) (fun _ _ _ => Subsingleton.elim _ _) (fun _ => hd) χ
  simp only [pow_zero,mul_one] at hp
  apply le_trans _ hp
  simpa only [Fin.prod_univ_one,wAvg,card_monicDegK,Nat.cast_pow,
    show lamK (K:=K)=lambdaK (K:=K) by rfl] using H'

end SuperPolyChar2.Part46j2
