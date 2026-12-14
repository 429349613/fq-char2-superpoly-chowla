import SuperPolyChar2.Part64AxisTwoFrozenRows
import SuperPolyChar2.Part63CompactAxisOuter

/-! Uniform pointwise envelopes for the true Orientation 2 frozen weights. -/
namespace SuperPolyChar2.Part64
open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part32a Part46f SuperPolyChar2.Part63
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {J r a k d e N : ℕ} {s Q H D π : K[X]} {ρ : Fin J → ℕ}
attribute [local instance] fintypeMonicDegK
set_option maxHeartbeats 1050000

theorem axisTwo_frozen_norm_le (β : K[X]→ℂ) (U : MonicDegK K k)
    (hs : s.Monic) (qm : Q.Monic) (dm : D.Monic) (hm : H.Monic)
    (md : (s^2*Q).natDegree=e) (dd : D.natDegree=d) (hd : H.natDegree=N+1)
    (hn : e+d+a=N) (hp : IsMonicOfDegree π r) (hk : r+a=2*k+1)
    (hr : r ≤ a+1) (hN : 4 ≤ N)
    (hρ : ∀ i,0 < ρ i ∧ ρ i ≤ N ∧ 4*N ≤ qK K^ρ i) :
    ‖axisTwoFrozen ρ β s Q H D π a U‖ ≤ ‖β (s^2*Q)‖*(N:ℝ)^(3*J) := by
  have hh : s.natDegree*2+Q.natDegree=e := by
    rw [(hs.pow 2).natDegree_mul qm,natDegree_pow] at md
    omega
  have hp0 := compact_axis_density_lower ((hs.pow 2).mul qm).ne_zero hN ρ (fun i =>
    ⟨(hρ i).1,(hρ i).2.1,(Nat.mul_le_mul_left _ (show (s^2*Q).natDegree ≤ N by omega)).trans
      (hρ i).2.2⟩)
  let p := compactWitnessDensity ρ (s^2*Q)
  have hdp : 0 < p := pos_of_mul_pos_left (zero_lt_one.trans_le hp0) (by positivity)
  have hrec : 1/p ≤ (N:ℝ)^(2*J) :=
    (div_le_iff₀ hdp).mpr (by rw [mul_comm]; exact hp0)
  let M := s^2*Q
  let E := axisTwoEReal s Q H D a
  let V := longConductor π s Q E U.val
  let X₀ := if π∣M*(M*(compactAxisSection π a U).val+E)*H then (0:ℂ)
    else axisDivisorCount ρ M V
  change ‖if Squarefree Q ∧ IsCoprime M D ∧ IsCoprime (M*D) H
    then β M*X₀/(p:ℂ) else 0‖ ≤ _
  by_cases hg : Squarefree Q ∧ IsCoprime M D ∧ IsCoprime (M*D) H
  · rw [ite_eq_left hg]
    have hE : E.degree < ((e+a:ℕ):WithBot ℕ) :=
      (axisTwo_E_real_spec hs qm dm hm md dd hd (by omega) hg.2.1 0).2.1
    have eQ : 2*s.natDegree+Q.natDegree=e := by omega
    have hE' : E.degree < ((2*s.natDegree+Q.natDegree+a:ℕ):WithBot ℕ) := by rwa [eQ]
    have hC : IsMonicOfDegree V (s.natDegree+Q.natDegree+k) :=
      compact_axis_conductor_degree hs qm hp U hk hE'
    have NN : s.natDegree+Q.natDegree+k ≤ N := by omega
    have hX₀ : ‖X₀‖ ≤ (N:ℝ)^J := by
      unfold X₀
      split
      · rw [norm_zero]
        positivity
      · exact compact_axis_divisor_mass hC (fun i => (hρ i).1)
          (fun i => (Nat.div_le_self _ (ρ i)).trans NN) M
    have n0 : (0:ℝ) ≤ N := Nat.cast_nonneg _
    calc
      ‖β M*X₀/(p:ℂ)‖ = ‖β M‖*‖X₀‖*(1/p) := by
        rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hdp,
          div_eq_mul_one_div]
      _ ≤ ‖β M‖*(N:ℝ)^J*(N:ℝ)^(2*J) := mul_le_mul
        (mul_le_mul_of_nonneg_left hX₀ (norm_nonneg _)) hrec
        (one_div_nonneg.mpr hdp.le) (mul_nonneg (norm_nonneg _) (pow_nonneg n0 _))
      _ = ‖β M‖*(N:ℝ)^(3*J) := by
        rw [mul_assoc,←pow_add,show J+2*J=3*J by omega]
  · rw [ite_eq_right hg,norm_zero]
    exact mul_nonneg (norm_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)

end
end SuperPolyChar2.Part64
#print axioms SuperPolyChar2.Part64.axisTwo_frozen_norm_le
