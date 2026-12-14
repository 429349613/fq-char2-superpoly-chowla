import SuperPolyChar2.Part64BrunAxisTwoCut
import SuperPolyChar2.Part64BrunAxisTwoSigned

/-! Complete pre-Cauchy recovery for the real Orientation 2 source. -/
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter Part63 Part34 Part36b1b Part46f Part32a
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical Topology BigOperators
noncomputable section
attribute [local instance] fintypeMonicDegK fintypeDegreeLTK
variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {N d e r J : ℕ} {H : K[X]}

def axisTwoPreprocessExp (C : ℕ) := 2^((2*(4*C+1)+2)*2)-1

private theorem gb_axisTwo_canonical_W_zero_of_nonunit (ρ : Fin J→ℕ) (r d a : ℕ)
    {M : K[X]} (hM : M.Monic) (hn : ¬ IsCoprime M H) :
    axisTwoWError ρ r (sqPartK M) (sqfCoreK M) H d a = 0 := by
  unfold axisTwoWError
  rw [←(sqPartK_props hM).2.2.2]
  have he : compactShortSide M H d = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro D hd
    exact hn (compactShortSide_mem.mp hd).2.2.of_mul_left_left
  rw [he,sum_empty]

set_option maxHeartbeats 1800000 in
/-- All three restorations are for the native normalization q^N. The
only W input is the fixed-M nonnegative variance on the kept, unit modes. -/
theorem axisTwo_source_preprocessed
    (hm : H.Monic) (hH : H.natDegree=N+1) (hde : d+e≤N)
    (hn : 2 ≤ N) (hq : qK K ≤ N) (hgap : 3*(Nat.clog 2 N)^2+d≤e)
    (ρ : Fin J→ℕ) (r C B : ℕ) {Cw : ℝ} (hCw : 0≤Cw) (hNw : (qK K:ℝ)*Cw≤N)
    (hLarge : 2^(2*(2*axisTwoPreprocessExp C+2*B+2)+1) ≤ N)
    (α β : K[X]→ℂ) (L : K[X]→Finset K[X]) (γ : K[X]→K[X]→ℂ)
    (hα : ∀ B : MonicDegK K (N+1-e), ‖α B.val‖ ≤ compactDivisorMass B.val^C)
    (hβ : ∀ M : MonicDegK K e, ‖β M.val‖ ≤ compactDivisorMass M.val^C)
    (hL : ∀ D E, E∈L D → E.Monic)
    (hγ : ∀ D E, E∈L D → ‖γ D E‖ ≤ compactDivisorMass D^C * compactDivisorMass E^C)
    (hW : ∀ M ∈ compactAxisKept K e (axisTwoSquareModes N d e),
      IsCoprime M.val H →
      axisTwoWError ρ r (sqPartK M.val) (sqfCoreK M.val) H d (N-e-d) /
        ((qK K:ℝ)^(N-e)) ≤ Cw/(N:ℝ)^(2*axisTwoPreprocessExp C+2*B+1)) :
    ‖axisTwoSourceSum (N+1) H d e α β (compactAxisShortTag L γ) / (qK K:ℂ)^N -
      axisTwoSignedW ρ (axisTwoSquareModes N d e) d e (N-e-d) r
        (compactAxisAlphaClip N (axisTwoClipPower B C) α) β (compactAxisShortTag L γ) H‖ *
      (N:ℝ)^B ≤ 3 := by
  let S := axisTwoSquareModes N d e
  let R := compactAxisKept K e S
  let p := axisTwoClipPower B C
  let a := N-e-d
  let α' := compactAxisAlphaClip N p α
  let tag := compactAxisShortTag L γ
  let w := axisTwoTrueCoeff H α β tag
  let w' := axisTwoTrueCoeff H α' β tag
  let c := 2*(4*C+1)
  let Q := (qK K:ℂ)^N
  let X := axisTwoTrueRows N d H (univ:Finset (MonicDegK K e)) w
  let Y := axisTwoTrueRows N d H R w
  let Z := axisTwoTrueRows N d H R w'
  let W := axisTwoWithW ρ r N d H R w'
  have hbound {R' : Finset (MonicDegK K e)} {f : K[X]→ℂ}
      (hf : ∀ B : MonicDegK K (N+1-e), ‖f B.val‖≤compactDivisorMass B.val^C)
      (D : MonicDegK K d) (A : MonicDegK K (N-d))
      (M : MonicDegK K e) (hM : M∈axisTwoTrueModuli R' H D.val A.val) :
      ‖axisTwoTrueCoeff H f β tag M.val D.val A.val ((D.val*A.val+H)/ₘ M.val)‖^2 ≤
        (compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+H))^c := by
    have h := (axisTwo_trueCoeff_bound hm hH hde R' C f β L γ hf hβ hL hγ D A M hM).1
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by rw [←pow_mul,Nat.mul_comm (4*C+1) 2])
  have hXY : ‖(X-Y)/Q‖*(N:ℝ)^B ≤ 1 :=
    axisTwo_square_error hm hH hde hn hq hgap c B hLarge w (hbound hα)
  have hYZ : ‖(Y-Z)/Q‖*(N:ℝ)^B ≤ 1 :=
    axisTwo_clip_error hm hH hde hn hq R C B α β L γ hα hβ hL hγ
  have hα' (B : MonicDegK K (N+1-e)) : ‖α' B.val‖ ≤ compactDivisorMass B.val^C :=
    (compact_axis_clip_norm N p α B.val).1.trans (hα B)
  have hWZ : ‖(W-Z)/Q‖*(N:ℝ)^B ≤ 1 := by
    refine axisTwo_insert_weight_power hm hH hde hn R ρ r c B w' hCw hNw (hbound hα') ?_
    intro M hM
    by_cases hc : IsCoprime M.val H
    · exact hW M hM hc
    · rw [gb_axisTwo_canonical_W_zero_of_nonunit ρ r d (N-e-d) M.property.1 hc,zero_div]
      positivity
  have hS' (b : ℕ) (hb : b∈S) : 2*b≤e := by
    have hh := axisTwo_square_mode_fit hb
    omega
  have hW' : W/Q=axisTwoSignedW ρ S d e a r α' β tag H :=
    axisTwo_withW_eq_signed ρ S r hde hS' α' β tag
  rw [←axisTwoTrueRows_eq_source,←hW']
  change ‖X/Q-W/Q‖*(N:ℝ)^B ≤ 3
  have he : X/Q-W/Q = ((X-Y)/Q+(Y-Z)/Q)-(W-Z)/Q := by ring
  rw [he]
  have hnorm := (norm_sub_le ((X-Y)/Q+(Y-Z)/Q) ((W-Z)/Q)).trans
    (add_le_add (norm_add_le ((X-Y)/Q) ((Y-Z)/Q)) (le_refl ‖(W-Z)/Q‖))
  refine (mul_le_mul_of_nonneg_right hnorm (by positivity : 0≤(N:ℝ)^B)).trans ?_
  rw [add_mul,add_mul]
  exact (add_le_add (add_le_add hXY hYZ) hWZ).trans (by norm_num)

end
end SuperPolyChar2.Part64

#print axioms SuperPolyChar2.Part64.gb_axisTwo_canonical_W_zero_of_nonunit
#print axioms SuperPolyChar2.Part64.axisTwo_source_preprocessed
