import SuperPolyChar2.Part64CollarHeavyFourier
import SuperPolyChar2.Part64CollarLight
import SuperPolyChar2.Part64TraceReflection
import SuperPolyChar2.Part64Definitions
import SuperPolyChar2.Part63S94SpliceCaseOne
import SuperPolyChar2.Part63S94SpliceLimit

/-!
# The two genuine unequal-degree smooth collars

First bound the unsigned local mass with a guard on the degree of the
partner. Then restrict to the actual long interval by the exact
reflection. The level-one trace condition is never discarded in the
Goldbach main term.
-/
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter MeasureTheory
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A Char2Chowla.Part27b2CS
open SuperPolyChar2.Part36b1b SuperPolyChar2.Part46f SuperPolyChar2.Part46h1
open SuperPolyChar2.Part63 SuperPolyChar2.Part63.S86CaseTwo SuperPolyChar2.Part63.S94Splice
open SuperPolyChar2.Part63.S86.CaseOne
open scoped Classical Topology
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK
set_option maxHeartbeats 3900000
set_option maxRecDepth 4096

def absoluteEntry (x : ℝ) (m k : ℕ) (h F : K[X]) : ℝ :=
  |movingSmoothCollar m (s86SmoothDegreeWeight x m) F| * guardedGamma k (F+h)

def heavyConst (K : Type*) [Field K] [Fintype K] : ℝ :=
  freqDecayConst K * FourierMoment collarSchwartz (FExp+1) * FourierMoment spliceSchwartz (YExp+1)

omit [CharP K 2] in
theorem heavyConst_nonneg : 0≤heavyConst K := by
  unfold heavyConst
  apply mul_nonneg (mul_nonneg _ (integral_nonneg fun _ => by positivity)) (integral_nonneg fun _ => by positivity)
  unfold freqDecayConst freqConst Part52JointBinBound.rate
  positivity

theorem guarded_heavy {n m k : ℕ} (hn : 3≤ n) (hm : n-1≤ m ∧ m≤ n) (hk : n-1≤ k ∧ k≤ n)
    {h : K[X]} (h0 : h≠0) (ha : qK K=2 → X*(X+1)∣h) {δ : ℝ} (d0 : 0<δ) (d1 : δ≤1) :
    (∑ F : MonicDegK K m, if GoodPair n h F.val ∧ heavySmoothRegion δ m F.val then
        absoluteEntry (1/δ) m k h F.val else 0) / (qK K:ℝ)^m ≤
      heavyConst K * movingSingular h * Real.exp (-(3:ℝ)/(100*δ)) := by
  have mp : 0 < m := by omega
  have mr : 0<(m:ℝ) := by exact_mod_cast mp
  have c : 0 ≤ δ*(m:ℝ)*(k:ℝ) := by positivity
  let f := collarSchwartz
  let g := spliceSchwartz
  have point (F : MonicDegK K m) :
      (if GoodPair n h F.val ∧ heavySmoothRegion δ m F.val then absoluteEntry (1/δ) m k h F.val else 0) ≤
      (δ*(m:ℝ)*(k:ℝ))*(if GoodPair n h F.val ∧ heavySmoothRegion δ m F.val then
        ‖schwartzMu f (δ*m) ((m:ℝ)/2) F.val‖*‖schwartzMu g k 0 (F.val+h)‖ else 0) := by
    by_cases hh : GoodPair n h F.val ∧ heavySmoothRegion δ m F.val
    · rw [ite_eq_left hh,ite_eq_left hh]
      unfold absoluteEntry guardedGamma
      split
      · have N := normalized_collar_abs mp F.prop.1 F.prop.2 d0
        rw [abs_div,abs_of_pos mr,div_eq_iff mr.ne'] at N
        rw [N,fixedGammaUnnormalized,abs_mul,abs_of_nonneg (Nat.cast_nonneg k),fixedGamma_abs]
        unfold f g
        apply le_of_eq
        ring
      · simp only [mul_zero]
        positivity
    · rw [ite_eq_right hh,ite_eq_right hh,mul_zero]
  apply (div_le_div_of_nonneg_right (sum_le_sum fun F _ => point F) (by positivity)).trans
  rw [←mul_sum,mul_div_assoc]
  exact (unequal_heavy_schwartz hn hm hk d0 d1 h0 ha f g ((m:ℝ)/2) 0).trans_eq (by unfold heavyConst f g; ring)

theorem exceptional_adjacent_mass (K : Type*) [Field K] [Fintype K] [CharP K 2]
    {δ : ℝ} (d0 : 0<δ) (d1 : δ≤1) :
    ∃ C : ℝ, 0<C ∧ ∀ {n m : ℕ} {h : K[X]}, n-1≤ m → m≤ n →
      (∑ F ∈ sqfullExceptional (K:=K) δ m, if GoodPair n h F.val then
        ((monicDivisorsK F.val).card:ℝ)*(monicDivisorsK (F.val+h)).card else 0)/(qK K:ℝ)^m ≤
        C*(qK K:ℝ)^(-δ*m/4:ℝ) := by
  obtain ⟨B,b₀,T⟩ := tauK_le_const_mul_rpow (K:=K) (ε:=δ/8) (by positivity)
  let q : ℝ := qK K
  have q₀ : 0<q := qK_cast_pos (K:=K)
  have q₁ : 1<q := by linarith [qK_cast_ge_two (K:=K)]
  let V := (1-q^(-(1/2:ℝ)))⁻¹ ^2
  have v₀ : 0<V := by
    unfold V
    have hlt : q^(-(1/2:ℝ))<1 := by
      rw [Real.rpow_neg q₀.le]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow q₁ (by norm_num))
    exact sq_pos_of_pos (inv_pos.mpr (sub_pos.mpr hlt))
  refine ⟨B^2*V*q^(3/4:ℝ),by positivity,?_⟩
  intro n m h hl hu
  let E := sqfullExceptional (K:=K) δ m
  let W := B*q^((δ/8)*n)
  have part (F : MonicDegK K m) : (if GoodPair n h F.val then
      ((monicDivisorsK F.val).card:ℝ)*(monicDivisorsK (F.val+h)).card else 0)≤W^2 := by
    split
    · rename_i hf
      rw [pow_two]
      have g (G : K[X]) (gM : G.Monic) (gD : G.natDegree≤ n) :
          ((monicDivisorsK G).card:ℝ) ≤ W :=
        (T G gM).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le q₁.le
            (mul_le_mul_of_nonneg_left (by exact_mod_cast gD) (by positivity))) b₀.le)
      exact mul_le_mul (g _ F.prop.1 (by rw [F.prop.2]; exact hu)) (g _ hf.2.1 hf.2.2)
        (Nat.cast_nonneg _) (by positivity)
    · positivity
  have nn : (n:ℝ)≤(m:ℝ)+1 := by exact_mod_cast (show n≤ m+1 by omega)
  have ep : (1:ℝ)/2-δ*m/2+(δ/8*n)*2≤3/4+(-δ*m/4) := by
    nlinarith only [mul_le_mul_of_nonneg_left nn d0.le,d1]
  change _/q^m ≤ _
  calc
    _ ≤ (∑ _F∈E,W^2)/q^m :=
      div_le_div_of_nonneg_right (sum_le_sum fun F _=>part F) (by positivity)
    _ = ((E.card:ℝ)/q^m)*W^2 := by rw [sum_const,nsmul_eq_mul]; ring
    _ ≤ V*q^(1/2-δ*m/2:ℝ)*W^2 :=
      mul_le_mul_of_nonneg_right (exceptional_card d0.le m) (by positivity)
    _ = B^2*V*q^(1/2-δ*m/2+(δ/8*n)*2:ℝ) := by
      unfold W
      rw [mul_pow,←Real.rpow_mul_natCast q₀.le,Real.rpow_add q₀]
      norm_num
      ring
    _ ≤ B^2*V*q^(3/4+(-δ*m/4):ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le q₁.le ep) (by positivity)
    _ = _ := by rw [Real.rpow_add q₀,mul_assoc,mul_assoc]; ring

omit [CharP K 2] in
theorem entry_divisor_bound {m k : ℕ} (hm : 0 < m) {h : K[X]} {δ : ℝ}
    (d0 : 0<δ) (d1 : δ≤1) (F : MonicDegK K m) :
    absoluteEntry (1/δ) m k h F.val ≤
      ((m:ℝ)*(k:ℝ)*supBound collarSchwartz*supBound spliceSchwartz) *
        ((monicDivisorsK F.val).card:ℝ)*(monicDivisorsK (F.val+h)).card := by
  unfold absoluteEntry guardedGamma
  have mr : 0<(m:ℝ) := by exact_mod_cast hm
  split
  · have Z := normalized_collar_abs hm F.prop.1 F.prop.2 d0
    rw [abs_div,abs_of_pos mr,div_eq_iff mr.ne'] at Z
    rw [Z,fixedGammaUnnormalized,abs_mul,abs_of_nonneg (Nat.cast_nonneg k),fixedGamma_abs]
    have A := schwartzMu_divisor_bound collarSchwartz (δ*m) ((m:ℝ)/2) F.val
    have B := schwartzMu_divisor_bound spliceSchwartz k 0 (F.val+h)
    have P := mul_le_of_le_one_left (norm_nonneg (schwartzMu collarSchwartz (δ*m) ((m:ℝ)/2) F.val)) d1
    have M := (mul_le_mul_of_nonneg_right (P.trans A) mr.le)
    exact (mul_le_mul M (mul_le_mul_of_nonneg_left B (Nat.cast_nonneg k))
      (by positivity) (mul_nonneg (mul_nonneg (supBound_nonneg _) (Nat.cast_nonneg _)) mr.le)).trans_eq
      (by ring)
  · rw [mul_zero]
    unfold supBound
    positivity

end
end SuperPolyChar2.Part64

#print axioms SuperPolyChar2.Part64.guarded_heavy
#print axioms SuperPolyChar2.Part64.exceptional_adjacent_mass
#print axioms SuperPolyChar2.Part64.entry_divisor_bound