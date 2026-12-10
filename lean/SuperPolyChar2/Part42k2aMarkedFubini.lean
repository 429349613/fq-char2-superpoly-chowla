import SuperPolyChar2.Part41aInvariant
import SuperPolyChar2.Part42k0AxisCertificate

/-! # The fixed-axis signed double-marked moment -/

namespace SuperPolyChar2.Part42k

open Polynomial Finset Char2Chowla.Part27a1
open SuperPolyChar2.Part32a SuperPolyChar2.Part32d SuperPolyChar2.Part39a
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance markedMeanBox (m : ℕ) : Fintype (degreeLT K m) := fintypeDegreeLTK K m
noncomputable local instance markedMeanMonic (n : ℕ) : Fintype (MonicDegK K n) := fintypeMonicDegK K n

/-- The same monic-degree measure is obtained by averaging over any fixed Frobenius axis. -/
theorem monic_axis_avg {n m : ℕ} (π : K[X]) (hn : π.natDegree+2*m≤n+1)
    (f : K[X] → ℝ) :
    wAvg (fun a : MonicDegK K n => f a.1) =
      wAvg (fun a : MonicDegK K n => wAvg (fun u : degreeLT K m => f (a.1+π*u.1^2))) := by
  classical
  have hsum (u : degreeLT K m) :
      (∑ a : MonicDegK K n, f (a.1+π*u.1^2)) = ∑ a : MonicDegK K n, f a.1 := by
    let e := (monicOfDegLT (K:=K) n).symm.trans
      ((Equiv.addRight (axisShiftEl π hn u)).trans (monicOfDegLT n))
    apply Fintype.sum_equiv e
    intro a
    change f (a.1+π*u.1^2) = f ((monicOfDegLT n ((monicOfDegLT n).symm a+axisShiftEl π hn u)).1)
    rw [monicOfDegLT_add]
    simp [axisShiftEl]
  unfold wAvg
  congr 1
  rw [← Finset.sum_div,Finset.sum_comm]
  simp_rw [hsum]
  have hp : (Fintype.card (degreeLT K m) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [nsmul_eq_mul,hp]

private theorem abs_avg_le_avg_abs {A : Type*} [Fintype A] (f : A → ℝ) :
    |wAvg f| ≤ wAvg (fun x => |f x|) := by
  unfold wAvg
  have hd : |(Fintype.card A:ℝ)| = (Fintype.card A:ℝ) := abs_of_nonneg (by positivity)
  rw [abs_div,hd]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

private theorem abs_avg_le_one {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ)
    (hf : ∀ x, |f x| ≤ 1) : |wAvg f| ≤ 1 := by
  apply (abs_avg_le_avg_abs f).trans
  unfold wAvg
  rw [div_le_iff₀ (show 0 < (Fintype.card A:ℝ) by exact_mod_cast Fintype.card_pos),one_mul]
  exact (Finset.sum_le_sum (g:=fun _ => (1:ℝ)) (fun i _ => hf i)).trans_eq (by simp)

/-- A bad row is charged its actual witness weight. The exceptional set need not itself
be invariant under the axis translation. -/
theorem marked_fubini {n m : ℕ} (π : K[X]) (hn : π.natDegree+2*m≤n+1)
    (Y f : K[X] → ℝ) (hY : ∀ a, 0≤Y a) (hfix : ∀ a u, Y (a+π*u^2)=Y a)
    (hf : ∀ a, |f a|≤1) (Bad : MonicDegK K n → Prop) [DecidablePred Bad]
    {ε : ℝ} (hε : 0≤ε)
    (hgood : ∀ a : MonicDegK K n, ¬ Bad a → 0<Y a.1 →
      |wAvg (fun u : degreeLT K m => f (a.1+π*u.1^2))|≤ ε) :
    |wAvg (fun a : MonicDegK K n => Y a.1*f a.1)| ≤
      ε*wAvg (fun a : MonicDegK K n => Y a.1) +
        wAvg (fun a : MonicDegK K n => if Bad a then Y a.1 else 0) := by
  have h := monic_axis_avg π hn (fun a => Y a*f a)
  simp_rw [hfix] at h
  have hinner (a : MonicDegK K n) :
      wAvg (fun u : degreeLT K m => Y a.1*f (a.1+π*u.1^2)) =
        Y a.1*wAvg (fun u : degreeLT K m => f (a.1+π*u.1^2)) := by
    unfold wAvg
    rw [←Finset.mul_sum,mul_div_assoc]
  simp_rw [hinner] at h
  conv_lhs => rw [h]
  apply (abs_avg_le_avg_abs _).trans
  have hh (a : MonicDegK K n) :
      |Y a.1*wAvg (fun u : degreeLT K m => f (a.1+π*u.1^2))| ≤
        ε*Y a.1+(if Bad a then Y a.1 else 0) := by
    rw [abs_mul,abs_of_nonneg (hY _)]
    by_cases hb : Bad a
    · rw [ite_eq_left hb]
      have hlocal := abs_avg_le_one _ (fun u : degreeLT K m => hf (a.1+π*u.1^2))
      exact (mul_le_mul_of_nonneg_left hlocal (hY _)).trans (by
        rw [mul_one]; exact le_add_of_nonneg_left (mul_nonneg hε (hY _)))
    · rw [ite_eq_right hb,add_zero,mul_comm ε]
      by_cases hy : Y a.1=0
      · simp [hy]
      · exact mul_le_mul_of_nonneg_left (hgood a hb (lt_of_le_of_ne (hY _) (Ne.symm hy))) (hY _)
  apply (Part41a.mean_mono hh).trans_eq
  unfold wAvg
  rw [Finset.sum_add_distrib,←Finset.mul_sum,add_div,mul_div_assoc]

end SuperPolyChar2.Part42k
