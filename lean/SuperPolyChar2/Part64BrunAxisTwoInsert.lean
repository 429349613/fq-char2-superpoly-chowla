import SuperPolyChar2.Part64BrunAxisTwoRows
import SuperPolyChar2.Part64AxisTwoBlocks
import SuperPolyChar2.Part63LowDiagonalSquareTail

/-! Source-side removal, clipping and actual W insertion for Orientation 2. -/
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter Part63 Part34 Part36b1b Part46f Part32a
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical Topology BigOperators
noncomputable section
attribute [local instance] fintypeMonicDegK fintypeDegreeLTK
variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {N d e r J : ℕ} {H : K[X]}
  {ρ : Fin J → ℕ}

def axisTwoWithW (ρ : Fin J → ℕ) (r N d : ℕ) (H : K[X]) (R : Finset (MonicDegK K e))
    (w : K[X]→K[X]→K[X]→K[X]→ℂ) : ℂ :=
  axisTwoTrueRows N d H R (fun M D A B =>
    w M D A B * axisTwoWeight ρ r (sqPartK M) (sqfCoreK M) H A)

private theorem gb_axisTwo_nested_cs {ι : Type*} (S : Finset ι)
    (w : ι → ℂ) (b c : ι → ℝ) (hb : ∀ i ∈ S, 0 ≤ b i)
    (hc : ∀ i ∈ S, 0 ≤ c i) (hw : ∀ i ∈ S, ‖w i‖^2 ≤ b i*c i) :
    ‖∑ i ∈ S, w i‖^2 ≤ (∑ i ∈ S, b i)*(∑ i ∈ S, c i) :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    (sum_sq_le_sum_mul_sum_of_sq_le_mul S hb hc hw)

omit [CharP K 2] in
private theorem axisTwo_trueRows_nonneg (R : Finset (MonicDegK K e)) (w : K[X]→K[X]→K[X]→K[X]→ℝ)
    (hw : ∀ M D A B, 0 ≤ w M D A B) : 0 ≤ axisTwoTrueRows N d H R w := by
  unfold axisTwoTrueRows
  refine sum_nonneg fun M _ => sum_nonneg fun D _ => ?_
  split
  · exact sum_nonneg fun B _ => hw _ _ _ _
  · exact le_rfl

set_option maxHeartbeats 850000 in
omit [CharP K 2] in
theorem axisTwo_trueRows_mul_cs (R : Finset (MonicDegK K e))
    (f g : K[X]→K[X]→K[X]→K[X]→ℂ) :
    ‖axisTwoTrueRows N d H R (fun M D A B => f M D A B * g M D A B)‖^2 ≤
      axisTwoTrueRows N d H R (fun M D A B => ‖f M D A B‖^2) *
      axisTwoTrueRows N d H R (fun M D A B => ‖g M D A B‖^2) := by
  let W (w : K[X]→K[X]→K[X]→K[X]→ℂ) (M : MonicDegK K e) (D : MonicDegK K d) :=
    if IsCoprime M.val D.val ∧ IsCoprime (M.val*D.val) H then
      ∑ B∈axisTwoBRows M.val D.val H (N+1-e), w M.val D.val ((M.val*B.val+H)/ₘ D.val) B.val else 0
  let W' (w : K[X]→K[X]→K[X]→K[X]→ℂ) (M : MonicDegK K e) (D : MonicDegK K d) : ℝ :=
    if IsCoprime M.val D.val ∧ IsCoprime (M.val*D.val) H then
      ∑ B∈axisTwoBRows M.val D.val H (N+1-e), ‖w M.val D.val ((M.val*B.val+H)/ₘ D.val) B.val‖^2 else 0
  let w := fun M D A B => f M D A B * g M D A B
  have hp (w : K[X]→K[X]→K[X]→K[X]→ℂ) (M : MonicDegK K e) (D : MonicDegK K d) : 0 ≤ W' w M D := by
    unfold W'
    split
    · exact sum_nonneg fun _ _ => sq_nonneg _
    · exact le_rfl
  change ‖∑ M∈R, ∑ D, W w M D‖^2 ≤ (∑ M∈R, ∑ D, W' f M D)*(∑ M∈R,∑ D,W' g M D)
  refine gb_axisTwo_nested_cs R _ _ _ (fun M _ => sum_nonneg fun D _ => hp f M D)
    (fun M _ => sum_nonneg fun D _ => hp g M D) ?_
  intro M _
  refine gb_axisTwo_nested_cs univ _ _ _ (fun D _ => hp f M D) (fun D _ => hp g M D) ?_
  intro D _
  by_cases h : IsCoprime M.val D.val ∧ IsCoprime (M.val*D.val) H
  · dsimp only [W,W']
    rw [ite_eq_left h,ite_eq_left h,ite_eq_left h]
    refine gb_axisTwo_nested_cs _ _ _ _ (fun _ _ => sq_nonneg _) (fun _ _ => sq_nonneg _) ?_
    intro B _
    simp only [w,norm_mul,mul_pow,le_rfl]
  · simp [W,W',h]

omit [CharP K 2] in
private theorem gb_axisTwo_trueRows_sub (R : Finset (MonicDegK K e))
    (f g : K[X]→K[X]→K[X]→K[X]→ℂ) :
    axisTwoTrueRows N d H R f - axisTwoTrueRows N d H R g =
      axisTwoTrueRows N d H R (fun M D A B => f M D A B - g M D A B) := by
  unfold axisTwoTrueRows
  rw [←sum_sub_distrib]
  refine sum_congr rfl fun M _ => ?_
  rw [←sum_sub_distrib]
  refine sum_congr rfl fun D _ => ?_
  by_cases h : IsCoprime M.val D.val ∧ IsCoprime (M.val*D.val) H
  · rw [ite_eq_left h,ite_eq_left h,ite_eq_left h,sum_sub_distrib]
  · simp [h]

set_option maxHeartbeats 900000 in
theorem axisTwo_trueRows_w_square (hm : H.Monic) (hH : H.natDegree=N+1) (hde : d+e≤N)
    (ρ : Fin J → ℕ) (r : ℕ) (R : Finset (MonicDegK K e)) :
    axisTwoTrueRows N d H R (fun M _ A _ =>
      ‖axisTwoWeight ρ r (sqPartK M) (sqfCoreK M) H A-1‖^2) =
      ∑ M∈R,axisTwoWError ρ r (sqPartK M.val) (sqfCoreK M.val) H d (N-e-d) := by
  unfold axisTwoTrueRows
  refine sum_congr rfl fun M _ => ?_
  unfold axisTwoWError
  rw [← (sqPartK_props M.property.1).2.2.2,M.property.2,
    show e+(N-e-d)=N-d by omega,
    compactShortSide,sum_filter,sum_image Subtype.val_injective.injOn]
  refine sum_congr rfl fun D _ => ?_
  by_cases hC : IsCoprime M.val D.val ∧ IsCoprime (M.val*D.val) H
  · rw [ite_eq_left hC,ite_eq_left hC]
    exact axisTwo_A_B_reindex hm hH D M hde (fun A _ =>
      ‖axisTwoWeight ρ r (sqPartK M.val) (sqfCoreK M.val) H A-1‖^2)
  · rw [ite_eq_right hC,ite_eq_right hC]

set_option maxHeartbeats 1100000 in
/-- Only the genuine nonnegative W variance enters the restoration.
The q in this formula is the explicit larger-layer moment cost, not an
extra factor in the signed-main normalization. -/
theorem axisTwo_insert_weight_bound (hm : H.Monic) (hH : H.natDegree=N+1) (hde : d+e≤N)
    (R : Finset (MonicDegK K e)) (ρ : Fin J → ℕ) (r c : ℕ)
    (w : K[X]→K[X]→K[X]→K[X]→ℂ) {V : ℝ} (hV : 0 ≤ V)
    (hw : ∀ (D : MonicDegK K d) (A : MonicDegK K (N-d))
      (M : MonicDegK K e), M∈axisTwoTrueModuli R H D.val A.val →
      ‖w M.val D.val A.val ((D.val*A.val+H)/ₘ M.val)‖^2 ≤
        (compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+H))^c)
    (hE : ∀ M ∈ R, axisTwoWError ρ r (sqPartK M.val) (sqfCoreK M.val) H d (N-e-d) ≤
      V*(qK K:ℝ)^(N-e)) :
    ‖(axisTwoWithW ρ r N d H R w - axisTwoTrueRows N d H R w) / (qK K:ℂ)^N‖^2 ≤
      ((N:ℝ)+2)^(2^((c+2)*2)-1)*(qK K:ℝ)*V := by
  let q : ℝ := qK K
  let g (M _D A _B : K[X]) := axisTwoWeight ρ r (sqPartK M) (sqfCoreK M) H A - 1
  have q0 : 0 < q := qK_cast_pos
  have hcs := axisTwo_trueRows_mul_cs (N:=N) (d:=d) (H:=H) R w g
  have hmom := axisTwo_trueRows_moment hm hH hde R c (fun M D A B => ‖w M D A B‖^2) hw
  have hw₀ : 0 ≤ ((N:ℝ)+2)^(2^((c+2)*2)-1)*q^(N+1) := by positivity
  have hE' : axisTwoTrueRows N d H R (fun M D A B => ‖g M D A B‖^2) ≤ V*q^N := by
    dsimp only [g]
    rw [axisTwo_trueRows_w_square hm hH hde]
    calc
      _ ≤ ∑ _M ∈ R, V*q^(N-e) := sum_le_sum hE
      _ = (R.card:ℝ)*(V*q^(N-e)) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ q^e*(V*q^(N-e)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        change (R.card:ℝ) ≤ (qK K:ℝ)^e
        exact_mod_cast ((card_le_card (subset_univ R)).trans_eq (by rw [card_univ,card_monicDegK]))
      _ = V*q^N := by
        rw [mul_left_comm,←pow_add,show e+(N-e)=N by omega]
  have hI : axisTwoWithW ρ r N d H R w - axisTwoTrueRows N d H R w =
      axisTwoTrueRows N d H R (fun M D A B => w M D A B * g M D A B) := by
    unfold axisTwoWithW
    rw [gb_axisTwo_trueRows_sub]
    simp only [g,mul_sub,mul_one]
  rw [hI,norm_div,norm_pow,Complex.norm_natCast,div_pow]
  apply (div_le_iff₀ (by positivity : 0 < (q^N)^2)).mpr
  have ha := mul_le_mul hmom hE' (axisTwo_trueRows_nonneg R _ (fun _ _ _ _ => sq_nonneg _)) hw₀
  refine (hcs.trans ha).trans_eq ?_
  rw [pow_succ q N]
  ring

/-- Uniform insertion with an arbitrary fixed target power. The
input is a finite error estimate for the exact native W on every kept M. -/
theorem axisTwo_insert_weight_power (hm : H.Monic) (hH : H.natDegree=N+1) (hde : d+e≤N)
    (hn : 2 ≤ N) (R : Finset (MonicDegK K e)) (ρ : Fin J → ℕ) (r c B : ℕ)
    (w : K[X]→K[X]→K[X]→K[X]→ℂ) {C : ℝ} (hC : 0 ≤ C) (hN : (qK K:ℝ)*C ≤ N)
    (hw : ∀ (D : MonicDegK K d) (A : MonicDegK K (N-d))
      (M : MonicDegK K e), M∈axisTwoTrueModuli R H D.val A.val →
      ‖w M.val D.val A.val ((D.val*A.val+H)/ₘ M.val)‖^2 ≤
        (compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+H))^c)
    (hE : ∀ M ∈ R, axisTwoWError ρ r (sqPartK M.val) (sqfCoreK M.val) H d (N-e-d) /
      ((qK K:ℝ)^(N-e)) ≤ C/(N:ℝ)^(2*(2^((c+2)*2)-1)+2*B+1)) :
    ‖(axisTwoWithW ρ r N d H R w - axisTwoTrueRows N d H R w) / (qK K:ℂ)^N‖ * (N:ℝ)^B ≤ 1 := by
  let E := 2^((c+2)*2)-1
  let q : ℝ := qK K
  let x := ‖(axisTwoWithW ρ r N d H R w - axisTwoTrueRows N d H R w) / (qK K:ℂ)^N‖
  have hn' : (2:ℝ) ≤ N := by exact_mod_cast hn
  have hP : ((N:ℝ)+2)^E ≤ (N:ℝ)^(2*E) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
  have hq : 0 < q := qK_cast_pos
  have hp : 0 < (N:ℝ) := by linarith
  have h := axisTwo_insert_weight_bound hm hH hde R ρ r c w
    (V:=C/(N:ℝ)^(2*E+2*B+1)) (by positivity) hw
    (fun M hM => (div_le_iff₀ (pow_pos hq _)).mp (hE M hM))
  change x*(N:ℝ)^B ≤ 1
  apply le_of_sq_le_sq _ zero_le_one
  calc
    (x*(N:ℝ)^B)^2 = x^2*(N:ℝ)^(2*B) := by rw [mul_pow,←pow_mul,Nat.mul_comm B 2]
    _ ≤ (((N:ℝ)+2)^E*q*(C/(N:ℝ)^(2*E+2*B+1)))*(N:ℝ)^(2*B) :=
      mul_le_mul_of_nonneg_right h (pow_nonneg hp.le _)
    _ ≤ ((N:ℝ)^(2*E)*q*(C/(N:ℝ)^(2*E+2*B+1)))*(N:ℝ)^(2*B) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hP hq.le) (by positivity)) (by positivity)
    _ = q*C/(N:ℝ) := by rw [pow_add _ (2*E+2*B) 1,pow_add _ (2*E) (2*B),pow_one]; field_simp
    _ ≤ 1^2 := by rw [one_pow]; exact (div_le_one hp).mpr hN

end
end SuperPolyChar2.Part64

#print axioms SuperPolyChar2.Part64.axisTwo_trueRows_mul_cs
#print axioms SuperPolyChar2.Part64.axisTwo_trueRows_w_square
#print axioms SuperPolyChar2.Part64.axisTwo_insert_weight_bound
#print axioms SuperPolyChar2.Part64.axisTwo_insert_weight_power
