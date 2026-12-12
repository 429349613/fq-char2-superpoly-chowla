import SuperPolyChar2.Part58WallFinite
import SuperPolyChar2.Part53AdditiveMinorArc
import Mathlib.Data.EReal.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Analysis.SpecificLimits.Normed

/-! # The proper-prime-power loss for the actual two-sided Mangoldt correlation -/
namespace SuperPolyChar2.Part58
open Polynomial Finset Filter Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part36b1b Part46f Part46h1 Part53AdditiveVaughanArithmetic
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 800000

def primeMass (n : ℕ) (f : R) : ℝ := if Irreducible f then (n:ℝ) else 0

def twins (n : ℕ) : Finset R :=
  (monicIrredFinsetK (ZMod 2) n).filter (fun p => Irreducible (p+h))

theorem primeMass_bracket (n : ℕ) :
    bracket n (primeMass n) (primeMass n) = (n:ℝ)^2 * (twins n).card := by
  have e : (monics (ZMod 2) n).filter Irreducible = monicIrredFinsetK (ZMod 2) n := rfl
  calc
    _ = ∑ _p ∈ twins n, (n:ℝ)^2 := by
      rw [twins,← e,sum_filter,sum_filter,bracket]
      refine sum_congr rfl fun f _ => ?_
      unfold primeMass
      split_ifs <;> simp [pow_two]
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]

theorem Lambda_bound {n : ℕ} (hn : 0 < n) {f : R} (hf : f ∈ monics (ZMod 2) n) :
    |Lambda f| ≤ n := by
  obtain ⟨fm,fd⟩ := mem_monic_layer.mp hf
  obtain ⟨lb,ub⟩ := Part52PrimeVaughan.primePowerWeight_bounds hn fm fd
  rw [Lambda,mangoldt,fd,abs_of_nonneg (by exact_mod_cast lb)]
  exact_mod_cast ub

theorem one_power_error {n : ℕ} (hn : 2 < n) (A : R → ℝ)
    (ha : ∀ f ∈ monics (ZMod 2) n, |A f| ≤ n) :
    |bracket n Lambda A - bracket n (primeMass n) A| ≤
      (n:ℝ)^2 * Real.sqrt 2 ^ n := by
  let p (f : R) := if f ∈ monics (ZMod 2) n then A (f+h) / (n:ℝ) else 0
  have np : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have p1 (f) : |p f| ≤ 1 := by
    unfold p
    split_ifs with hf
    · rw [abs_div,abs_of_pos np,div_le_iff₀ np,one_mul]
      exact ha _ (shift_mem hn hf)
    · simp
  have H := Part53AdditiveMinorArc.additive_proper_prime_power_error p p1
    (show 0 < n by omega)
  have e1 : (n:ℝ)*(∑ f ∈ monics (ZMod 2) n, (mangoldt f : ℝ)*p f) = bracket n Lambda A := by
    rw [mul_sum,bracket]
    apply sum_congr rfl
    intro f hf
    rw [show p f = A (f+h)/(n:ℝ) from ite_eq_left hf,Lambda]
    field_simp
  have e2 : (n:ℝ)*((n:ℝ)*∑ f ∈ monicIrredFinsetK (ZMod 2) n, p f) = bracket n (primeMass n) A := by
    have e : (monics (ZMod 2) n).filter Irreducible = monicIrredFinsetK (ZMod 2) n := rfl
    rw [←e,sum_filter,mul_sum,mul_sum,bracket]
    apply sum_congr rfl
    intro f hf
    rw [show p f = A (f+h)/(n:ℝ) from ite_eq_left hf,primeMass]
    split_ifs <;> field_simp; ring
  have eq : (qK (ZMod 2):ℝ) = 2 := by norm_num [qK,ZMod.card]
  rw [eq] at H
  rw [←e1,←e2,←mul_sub,abs_mul,abs_of_pos np,pow_two,mul_assoc]
  exact mul_le_mul_of_nonneg_left H np.le

/-- A deterministic O(n² 2^(n/2)) error, with both orientations paid. -/
theorem proper_power_error {n : ℕ} (hn : 2 < n) :
    |bracket n Lambda Lambda - (n:ℝ)^2 * (twins n).card| ≤
      2 * ((n:ℝ)^2 * Real.sqrt 2 ^ n) := by
  have ha := one_power_error hn Lambda (fun _ hf => Lambda_bound (by omega) hf)
  have hb := one_power_error hn (primeMass n) (by
    intro f _
    unfold primeMass
    split_ifs <;> simp)
  rw [bracket_comm hn Lambda (primeMass n),primeMass_bracket] at hb
  rw [two_mul]
  exact (abs_sub_le _ (bracket n (primeMass n) Lambda) _).trans (add_le_add ha hb)

theorem power_error_tendsto :
    Tendsto (fun n : ℕ => (bracket n Lambda Lambda - (n:ℝ)^2 * (twins n).card) / (2:ℝ)^n)
      atTop (𝓝 0) := by
  have rr : Real.sqrt 2/2 < 1 := by
    rw [div_lt_iff₀ (by norm_num : (0:ℝ)<2),one_mul]
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have lim := (tendsto_pow_const_mul_const_pow_of_lt_one 2 (by positivity) rr).const_mul 2
  rw [mul_zero] at lim
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  refine (squeeze_zero' (Eventually.of_forall fun _ =>
    abs_nonneg _) ?_ lim)
  filter_upwards [eventually_gt_atTop (2:ℕ)] with n hn
  rw [abs_div,abs_of_pos (by positivity : (0:ℝ)<2^n),div_pow,←mul_div_assoc,←mul_div_assoc]
  exact div_le_div_of_nonneg_right (proper_power_error hn) (by positivity)

/-- Use the extended-real lower limit, not a convention for unbounded real sequences. -/
def SingleWall : Prop :=
  ((-S:ℝ) : EReal) < liminf (fun n => ((Tgt n / (2:ℝ)^n : ℝ) : EReal)) atTop

theorem twins_of_remainder
    (main : Tendsto (fun n : ℕ => (bracket n Lambda Lambda - Tgt n) / (2:ℝ)^n)
      atTop (𝓝 S))
    (wall : SingleWall) :
    ∀ᶠ n : ℕ in atTop, ∃ P : R, P.Monic ∧ P.natDegree = n ∧
      Irreducible P ∧ Irreducible (P+h) := by
  obtain ⟨c,hc,hlim⟩ := EReal.exists_between_coe_real wall
  have hcs : -c < S := neg_lt.mp (EReal.coe_lt_coe_iff.mp hc)
  have big := (main.sub power_error_tendsto).eventually (lt_mem_nhds (show -c < S-0 by simpa))
  filter_upwards [big,eventually_lt_of_lt_liminf hlim] with n hn ht
  have ht' : c < Tgt n / (2:ℝ)^n := EReal.coe_lt_coe_iff.mp ht
  change -c < (bracket n Lambda Lambda - Tgt n) / (2:ℝ)^n -
    (bracket n Lambda Lambda - (n:ℝ)^2 * (twins n).card) / (2:ℝ)^n at hn
  have ne : (twins n).Nonempty := by
    by_contra H
    rw [not_nonempty_iff_eq_empty.mp H,card_empty,Nat.cast_zero,mul_zero,sub_zero,sub_div] at hn
    linarith
  obtain ⟨p,hp⟩ := ne
  obtain ⟨hp,hq⟩ := mem_filter.mp hp
  obtain ⟨pm,pi,pd⟩ := mem_monicIrredFinsetK_iff.mp hp
  exact ⟨p,pm,pd,pi,hq⟩

end
end SuperPolyChar2.Part58
#print axioms SuperPolyChar2.Part58.proper_power_error
#print axioms SuperPolyChar2.Part58.power_error_tendsto
#print axioms SuperPolyChar2.Part58.twins_of_remainder
