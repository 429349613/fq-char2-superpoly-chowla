import SuperPolyChar2.Part64AxisTwoEndpointHelpers

/-! The fixed-M Bessel and later signed pair estimates use precisely one
common axis schedule, chosen uniformly before the moving target. -/
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part32a Part46f SuperPolyChar2.Part63
open scoped Classical Topology
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {J : ℕ}
attribute [local instance] fintypeMonicDegK fintypeDegreeLTK
set_option maxHeartbeats 1300000

theorem axisTwo_joint_schedule (δ : ℝ) (hδ : 0 < δ) (hJ : 0 < J) (C A B : ℕ) :
    ∃ η C₀ : ℝ,0 < η ∧ 0 < C₀ ∧
    ∀ᶠ N : ℕ in atTop,∀ e d z : ℕ,
      3*(Nat.clog 2 N)^2+d ≤ e → 68*N ≤ J*(N-2*e) →
      (e:ℝ) ≤ (1/2-δ)*((N:ℝ)+1) → (z:ℝ)+1 ≤ η*N →
      let a := N-e-d
      let S := axisTwoRetainedDegrees N d e
      ∃ (ρ : Fin J → ℕ) (r k m : ℕ),0 < r ∧ e+d+a=N ∧
        r+2*m=a+1 ∧ r+a=2*k+1 ∧ (∀ i,0 < (ρ i) ∧ ρ i ≤ N ∧ 4*N ≤ qK K^(ρ i)) ∧
        (∀ (s Q H : K[X]),s.Monic → Q.Monic → Squarefree Q →
          IsCoprime (s^2*Q) H → H.Monic → H.natDegree=N+1 →
          Q.natDegree+2*s.natDegree=e → s.natDegree ≤ (Nat.clog 2 N)^2 →
          1 ≤ compactWitnessDensity ρ (s^2*Q)*(N:ℝ)^(2*J) ∧
          axisTwoWError ρ r s Q H d a/((qK K:ℝ)^a*(qK K:ℝ)^d) ≤ C₀/(N:ℝ)^A) ∧
        ∀ (H : K[X]) (β : K[X]→ℂ) (L : K[X]→Finset K[X]) (ξ : K[X]→K[X]→ℂ),
          IsMonicOfDegree H (N+1) →
          (∀ F : MonicDegK K e,‖β F.val‖ ≤ compactDivisorMass F.val^C) →
          (∀ M T,T∈L M → T.Monic ∧ T.natDegree ≤ z) →
          (∀ M T,T∈L M → ‖ξ M T‖ ≤ compactDivisorMass M^C*compactDivisorMass T^C) →
          axisTwoOffDiagonal ρ S e d a r β (compactAxisShortTag L ξ) H ≤ 1/(N:ℝ)^B := by
  obtain ⟨η,hη,Ev⟩ := axisTwo_offdiag_eventually K hJ C B
  obtain ⟨C₀,hC₀,E⟩ := axisTwo_fixedM_w_uniform (K:=K) δ hδ hJ
  obtain ⟨Nw,Hw⟩ := E A
  refine ⟨η,C₀,hη,hC₀,?_⟩
  filter_upwards [Ev,eventually_ge_atTop Nw] with N nV nW
  obtain ⟨v,hv,V⟩ := nV
  intro e d z hg hh he hz a S
  obtain ⟨r,k,m,hr,_,_,ha,hm,hk,hmon,hsum,hρ,hW⟩ :=
    Hw N nW e d v (by omega) hh hv he
  let ρ := witnessDegree J (e+r+v)
  have hh : 0 < r := by have := (hρ ⟨0,hJ⟩).2.2.2;omega
  obtain ⟨size,cross⟩ := V S e d a r k m z ρ (fun _ hb => axisTwo_retained_fit hb)
    ha hm hk hr hmon.injective hsum hρ hz
  exact ⟨ρ,r,k,m,hh,ha,hm,hk,size,hW,cross⟩

end
end SuperPolyChar2.Part64
#print axioms SuperPolyChar2.Part64.axisTwo_joint_schedule
