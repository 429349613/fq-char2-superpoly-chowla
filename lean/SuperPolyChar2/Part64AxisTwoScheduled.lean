import SuperPolyChar2.Part64AxisTwoActualPair
import SuperPolyChar2.Part64AxisTwoOuterCross
import SuperPolyChar2.Part64AxisTwoFrozenBound
import SuperPolyChar2.Part63CompactAxisAbsorb

/-! Scheduled off-diagonal bound for the signed W term, with actual two-label fibres. -/
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part32a Part46f SuperPolyChar2.Part63
open scoped Classical Topology
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {J r a k m d e N v C R G₀ z : ℕ} {H : K[X]} {ρ : Fin J → ℕ}
attribute [local instance] fintypeMonicDegK fintypeDegreeLTK
set_option maxHeartbeats 1700000

theorem axisTwo_scheduled_offdiag (j₀ : Fin J) (hinj : Function.Injective ρ)
    (S : Finset ℕ) (hS : ∀ b∈S,2*b+d+1 ≤ e ∧ b ≤ (Nat.clog 2 N)^2)
    (hh : IsMonicOfDegree H (N+1)) (hN : 4 ≤ N) (hn : e+d+a=N)
    (hm : r+2*m=a+1) (hk : r+a=2*k+1) (hr : 16*N/J ≤ r)
    (hρ : ∀ i,0 < ρ i ∧ e+r+v < 2*(J*ρ i) ∧ 3*ρ i < m ∧ 2*ρ i < r)
    (hsum : (∑ i,ρ i)=e+r+v)
    (hR : 1 ≤ R) (hv : 6*R+2 ≤ v) (hpoly : 8*N ≤ qK K^G₀)
    (hG₀ : (2*G₀+1)*8^(2*J+1) ≤ R)
    (hbase : (Nat.clog 2 N)^2+2*G₀ ≤ R/3)
    (large : ∀ r d u : ℕ,16*N/J ≤ r → d+r+v < 2*(J*u) → 6*R+2 ≤ u ∧ 4*N ≤ qK K^u)
    (β : K[X]→ℂ) (L : K[X]→Finset K[X]) (ξ : K[X]→K[X]→ℂ)
    (hβ : ∀ F : MonicDegK K e,‖β F.val‖ ≤ compactDivisorMass F.val^C)
    (hL : ∀ M T,T∈L M → T.Monic ∧ T.natDegree ≤ z)
    (hξ : ∀ M T,T∈L M → ‖ξ M T‖ ≤ compactDivisorMass M^C*compactDivisorMass T^C)
    {A t : ℝ} (hA : 0 < A) (ht : (qK K:ℝ)^(z+1) ≤ t)
    (hτ : ∀ F : K[X],F.Monic → F.natDegree ≤ N → compactDivisorMass F ≤ A)
    (hshort : 2*z ≤ R) :
    let W := A^C*(N:ℝ)^(3*J)
    let G := t*A^(2*C)
    axisTwoOffDiagonal ρ S e d a r β (compactAxisShortTag L ξ) H ≤
      2*(W^2*G^2*((qK K:ℝ)^G₀)⁻¹) := by
  intro W G
  have hρ' (i : Fin J) : 0 < ρ i ∧ ρ i ≤ N ∧ 4*N ≤ qK K^(ρ i) :=
    ⟨(hρ i).1,by have := (hρ i).2.2.2; omega,(large r e _ hr (hρ i).2.1).2⟩
  have hsize : z ≤ N := by
    have a0 := (large r e _ hr (hρ j₀).2.1).1
    have a1 := (hρ' j₀).2.1
    omega
  have rr : 0 < r := by have := (hρ j₀).2.2.2; omega
  have spec (i : Fin J) : 6*R+2 ≤ ρ i ∧ 3*ρ i < m ∧ ρ i < r := by
    have hp := hρ i
    exact ⟨(large r e _ hr hp.2.1).1,hp.2.2.1,by omega⟩
  refine axisTwo_offdiag_bound ρ S e d a r β (compactAxisShortTag L ξ) H
    (fun b hb => (hS b hb).1) rr (by positivity) ?_
  intro b hb s D u c π hπ Q₀ hq Q₁ htq
  obtain ⟨pm,pd,prime⟩ := mem_monicIrredFinsetK.mp hπ
  have hp : IsMonicOfDegree π r := ⟨pd,pm⟩
  have fit := (hS b hb).1
  let F : Fin 2 → MonicDegK K (e-2*b) := ![Q₀,Q₁]
  have Fmem (i : Fin 2) : F i∈axisTwoClass D u c (e-2*b) := by
    fin_cases i
    · exact hq
    · exact (mem_erase.mp htq).2
  have Fne : F 0≠F 1 := fun h => (mem_erase.mp htq).1 h.symm
  have hG : (∑ E∈L D.val,‖ξ D.val E‖) ≤ G := by
    have head (T) (hT : T∈L D.val) : compactDivisorMass T ≤ A :=
      hτ T (hL _ _ hT).1 ((hL _ _ hT).2.trans hsize)
    refine (compact_axis_short_tag_norm _ ξ
      (hτ D.val D.property.1 (by rw [D.property.2];omega)) head (hξ D.val)).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hcard := compact_axis_label_card (L D.val) (fun T hT => (hL _ _ hT).2)
    exact (show ((L D.val).card:ℝ) ≤ (qK K:ℝ)^(z+1) by exact_mod_cast hcard).trans ht
  have hW (i : Fin 2) (U : MonicDegK K k) :
      ‖axisTwoFrozen ρ β s.val (F i).val H D.val π a U‖ ≤ W := by
    have md : (s.val^2*(F i).val).natDegree=e := by
      rw [(s.property.1.pow 2).natDegree_mul (F i).property.1,natDegree_pow,
        s.property.2,(F i).property.2]
      omega
    have mm : (s.val^2*(F i).val).Monic := (s.property.1.pow 2).mul (F i).property.1
    refine (axisTwo_frozen_norm_le β U s.property.1 (F i).property.1 D.property.1 hh.monic
      md D.property.2 hh.natDegree_eq hn hp hk (by omega) hN hρ').trans ?_
    exact mul_le_mul_of_nonneg_right ((hβ ⟨_,mm,md⟩).trans (pow_le_pow_left₀
      (compactDivisorMass_nonneg _) (hτ _ mm (by omega)) _)) (by positivity)
  have low (T) (hT : T∈L D.val) : T.Monic ∧ 2*T.natDegree ≤ R :=
    ⟨(hL _ _ hT).1,(Nat.mul_le_mul_left _ (hL _ _ hT).2).trans hshort⟩
  exact (le_abs_self _).trans (axisTwo_actual_pair_bound j₀ hinj β L ξ s D u c F Fmem Fne
    hh hn (by omega) hp prime hm hk spec hsum hR hv
    (by have := (hS b hb).2; omega) hG₀ hpoly (by omega) low hG hW)

end
end SuperPolyChar2.Part64
#print axioms SuperPolyChar2.Part64.axisTwo_scheduled_offdiag
