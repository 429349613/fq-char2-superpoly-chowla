
import SuperPolyChar2.Part64AxisTwoBlocks
import SuperPolyChar2.Part64AxisTwoOffdiagGeometry
import SuperPolyChar2.Part63CompactAxisFrobenius

/-! The actual Orientation 2 frozen coefficients on the shared odd-derivative fibres. -/
namespace SuperPolyChar2.Part64
open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part32a Part46f SuperPolyChar2.Part63
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {J r a k m d e n : ℕ} {s Q H D π : K[X]} {ρ : Fin J → ℕ}
attribute [local instance] fintypeMonicDegK
set_option maxHeartbeats 880000

def axisTwoB0 (s Q H D : K[X]) (a : ℕ) : K[X] :=
  axisTwoBStar (s^2*Q) H D+D*axisTwoTop a (Q.nextCoeff+H.nextCoeff+D.nextCoeff)

def axisTwoEReal (s Q H D : K[X]) (a : ℕ) : K[X] :=
  ((s^2*Q)*axisTwoB0 s Q H D a+H)/ₘ D

omit [Fintype K] in
theorem axisTwo_E_real_spec (hs : s.Monic) (qm : Q.Monic) (dm : D.Monic)
    (hm : H.Monic) (md : (s^2*Q).natDegree=e) (dd : D.natDegree=d) (hd : H.natDegree=n)
    (hn : e+d+a+1=n) (hc : IsCoprime (s^2*Q) D) (Z : K[X]) :
    let E := axisTwoEReal s Q H D a
    D*E=(s^2*Q)*axisTwoB0 s Q H D a+H ∧ E.degree < ((e+a:ℕ):WithBot ℕ) ∧
      axisTwoAReal s Q H D a Z = (s^2*Q)*(X^a+Z)+E := by
  have x := axisTwo_A_intercept (a:=a) ((hs.pow 2).mul qm) dm hm hc md dd hd hn Z
  dsimp only at x ⊢
  unfold axisTwoEReal axisTwoB0 axisTwoAReal axisTwoBReal
  rw [axisTwo_trace_mul_square hs qm] at x
  simpa only [add_comm H.nextCoeff Q.nextCoeff] using x

omit [Fintype K] in
omit [CharP K 2] in
theorem axisTwo_B0_class_const (dm : D.Monic) {Q' : K[X]}
    (hc : IsCoprime (s^2*Q) D)
    (hq : D∣Q-Q') (ht : Q.nextCoeff=Q'.nextCoeff) :
    axisTwoB0 s Q H D a=axisTwoB0 s Q' H D a := by
  have hq' : D∣s^2*Q-s^2*Q' := by
    rw [←mul_sub]
    exact dvd_mul_of_dvd_right hq _
  obtain ⟨_,hB⟩ := compact_axis_lift_congr dm hc hq' H
  unfold axisTwoB0 axisTwoBStar
  rw [hB,ht]

def axisTwoFrozen (ρ : Fin J → ℕ) (β : K[X]→ℂ)
    (s Q H D π : K[X]) (a : ℕ) (U : MonicDegK K k) : ℂ :=
  let M := s^2*Q
  let E := axisTwoEReal s Q H D a
  let A₀ := M*(compactAxisSection π a U).val+E
  if Squarefree Q ∧ IsCoprime M D ∧ IsCoprime (M*D) H then
    β M * (if π∣M*A₀*H then 0 else axisDivisorCount ρ M (longConductor π s Q E U.val)) /
      (compactWitnessDensity ρ M:ℂ)
  else 0

theorem axisTwo_frozen_support {β : K[X]→ℂ} {U : MonicDegK K k}
    (h : axisTwoFrozen ρ β s Q H D π a U≠0) :
    Squarefree Q ∧ IsCoprime (s^2*Q) D ∧ IsCoprime ((s^2*Q)*D) H ∧
      ¬π∣s^2*Q ∧ ¬π∣s^2*Q*(compactAxisSection π a U).val+axisTwoEReal s Q H D a ∧
      axisDivisorCount ρ (s^2*Q) (longConductor π s Q (axisTwoEReal s Q H D a) U.val)≠0 := by
  unfold axisTwoFrozen at h
  dsimp only at h
  split at h
  · rename_i g
    have M : ¬π∣s^2*Q*(s^2*Q*(compactAxisSection π a U).val+axisTwoEReal s Q H D a)*H := by
      intro e
      rw [ite_eq_left e,mul_zero,zero_div] at h
      exact h rfl
    rw [ite_eq_right M] at h
    exact ⟨g.1,g.2.1,g.2.2,
      (fun he => M (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left he _) _)),
      (fun he => M (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right he _) _)),
      (fun he => h (by rw [he,mul_zero,zero_div]))⟩
  · exact False.elim (h rfl)

theorem axisTwo_signedQ_shared_fibre (β : K[X]→ℂ) (tag : K[X]→K[X]→ℂ)
    (hs : s.Monic) (qm : Q.Monic) (dm : D.Monic) (hm : H.Monic)
    (md : (s^2*Q).natDegree=e) (dd : D.natDegree=d) (hd : H.natDegree=n) (hn : e+d+a+1=n)
    (U : MonicDegK K k) (Z x : K[X])
    (box : X^a+Z=(compactAxisSection π a U).val+π*x^2)
    (deriv : axisD π (X^a+Z)=U.val) :
    let A := s^2*Q*((compactAxisSection π a U).val+π*x^2)+axisTwoEReal s Q H D a
    axisTwoSignedQ ρ β tag s Q H D a Z π =
      axisTwoFrozen ρ β s Q H D π a U*((muK A:ℂ)*tag D A) := by
  intro A
  let M := s^2*Q
  let E := axisTwoEReal s Q H D a
  let A₀ := M*(compactAxisSection π a U).val+E
  by_cases ok : Squarefree Q ∧ IsCoprime M D ∧ IsCoprime (M*D) H
  · have eA : axisTwoAReal s Q H D a Z=A := by
      have h := (axisTwo_E_real_spec hs qm dm hm md dd hd hn ok.2.1 Z).2.2
      change axisTwoAReal s Q H D a Z=M*(X^a+Z)+E at h
      simpa only [box] using h
    have cA : axisD (π*Q) A=longConductor π s Q E U.val := by
      change axisD (π*Q) (M*((compactAxisSection π a U).val+π*x^2)+E)=_
      rw [←box,←longConductor_eq_axisD,deriv]
    have mask : π∣M*A*H ↔ π∣M*A₀*H := by
      have ee : M*A*H=M*A₀*H+π*(M^2*x^2*H) := by
        unfold A A₀ M E
        ring
      rw [ee,dvd_add_left (dvd_mul_right π _)]
    unfold axisTwoSignedQ axisTwoFrozen
    dsimp only
    rw [ite_eq_left ok,ite_eq_left ok,eA,cA,mask]
    ring
  · unfold axisTwoSignedQ axisTwoFrozen
    dsimp only
    rw [ite_eq_right ok,ite_eq_right ok,zero_mul]

end
end SuperPolyChar2.Part64
#print axioms SuperPolyChar2.Part64.axisTwo_E_real_spec
#print axioms SuperPolyChar2.Part64.axisTwo_signedQ_shared_fibre
