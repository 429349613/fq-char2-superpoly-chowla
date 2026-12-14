import SuperPolyChar2.Part64AxisTwoScheduled

/-! Select one small tag cutoff and one inner marker target before all
arithmetic data in the Orientation 2 window. -/
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part32a Part46f SuperPolyChar2.Part63
open scoped Classical Topology
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {J : ℕ}
attribute [local instance] fintypeMonicDegK fintypeDegreeLTK
set_option maxHeartbeats 1500000

theorem axisTwo_offdiag_eventually (K : Type*) [Field K] [Fintype K] [CharP K 2]
    (hJ : 0 < J) (C B : ℕ) :
    ∃ η : ℝ,0 < η ∧ ∀ᶠ N : ℕ in atTop,∃ v : ℕ,J*v ≤ N ∧
      ∀ (S : Finset ℕ) (e d a r k m z : ℕ) (ρ : Fin J → ℕ),
        (∀ b∈S,2*b+d+1 ≤ e ∧ b ≤ (Nat.clog 2 N)^2) →
        e+d+a=N → r+2*m=a+1 → r+a=2*k+1 → 16*N/J ≤ r →
        Function.Injective ρ → (∑ i,ρ i)=e+r+v →
        (∀ i,0 < ρ i ∧ e+r+v < 2*(J*ρ i) ∧ 3*ρ i < m ∧ 2*ρ i < r) →
        (z:ℝ)+1 ≤ η*N →
        (∀ i,0 < ρ i ∧ ρ i ≤ N ∧ 4*N ≤ qK K^(ρ i)) ∧
        ∀ (H : K[X]) (β : K[X]→ℂ) (L : K[X]→Finset K[X]) (ξ : K[X]→K[X]→ℂ),
          IsMonicOfDegree H (N+1) →
          (∀ F : MonicDegK K e,‖β F.val‖ ≤ compactDivisorMass F.val^C) →
          (∀ M T,T∈L M → T.Monic ∧ T.natDegree ≤ z) →
          (∀ M T,T∈L M → ‖ξ M T‖ ≤ compactDivisorMass M^C*compactDivisorMass T^C) →
          axisTwoOffDiagonal ρ S e d a r β (compactAxisShortTag L ξ) H ≤ 1/(N:ℝ)^B := by
  obtain ⟨R₀,hr₀,N₀,hN₀⟩ := compact_axis_pair_params hJ
  have qN : 2 ≤ qK K := Fintype.one_lt_card
  have q1 : (1:ℝ) < qK K := by exact_mod_cast qN
  have q0 := zero_lt_one.trans q1
  obtain ⟨η,hη,hηR,habs⟩ := compact_axis_gain_absorb (qK K:ℝ) q1 hr₀ J C B
  obtain ⟨A,hA,hτ⟩ := compact_axis_tau_envelope K hη
  obtain ⟨N₁,hN₁⟩ := habs A hA
  refine ⟨η,hη,?_⟩
  filter_upwards [eventually_ge_atTop N₀,eventually_ge_atTop N₁,eventually_ge_atTop 4] with N n₀ n₁ n₄
  obtain ⟨v,R,G₀,hJv,hR,hv,_,hRG,hpoly,hG,hb,large⟩ := hN₀ N n₀ _ qN
  refine ⟨v,hJv,?_⟩
  intro S e d a r k m z ρ hS hn hm hk hr hinj hsum hρ hz
  have spec (i : Fin J) : 0 < ρ i ∧ ρ i ≤ N ∧ 4*N ≤ qK K^(ρ i) :=
    ⟨(hρ i).1,by have := (hρ i).2.2.2;omega,(large r e _ hr (hρ i).2.1).2⟩
  refine ⟨spec,?_⟩
  intro H β L ξ hh hβ hL hξ
  have hshort : 2*z ≤ R := by
    have hRG' : (N:ℝ) ≤ (R₀:ℝ)*G₀ := by exact_mod_cast hRG
    have hg : (2:ℝ)*z ≤ G₀ := by
      calc
        (2:ℝ)*z ≤ 2*η*N := by linarith only [hz]
        _ ≤ 2*η*((R₀:ℝ)*G₀) := mul_le_mul_of_nonneg_left hRG' (by positivity)
        _ ≤ _ := by rw [←mul_assoc];exact mul_le_of_le_one_left (by positivity) hηR
    have hh' : 2*z ≤ G₀ := by exact_mod_cast hg
    omega
  have hcard : (qK K:ℝ)^(z+1) ≤ (qK K:ℝ)^(η*(N:ℝ)) := by
    rw [←Real.rpow_natCast (qK K:ℝ) (z+1),Nat.cast_add,Nat.cast_one]
    exact Real.rpow_le_rpow_of_exponent_le q1.le hz
  exact (axisTwo_scheduled_offdiag ⟨0,hJ⟩ hinj S hS hh n₄ hn hm hk hr hρ hsum hR hv hpoly hG hb large
    β L ξ hβ hL hξ (mul_pos hA (Real.rpow_pos_of_pos q0 _)) hcard (hτ N) hshort).trans
      (hN₁ N n₁ G₀ hRG)

end
end SuperPolyChar2.Part64
#print axioms SuperPolyChar2.Part64.axisTwo_offdiag_eventually
