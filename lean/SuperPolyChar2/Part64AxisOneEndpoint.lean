import SuperPolyChar2.Part64AxisOneOuter
import SuperPolyChar2.Part64AxisOneCross

/-!
# Orientation 1: end-to-end signed Type II for strong polynomial Goldbach

Both η and the lower degree cutoff precede the monic moving target.
No actual signed Möbius, switching, or distribution premise remains.
The normalization is by the true smaller-degree monic box.
-/
namespace SuperPolyChar2.Part64
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27a2A
open Char2Chowla.Part27a2B Char2Chowla.Part27a3A Char2Chowla.Part27b2A
open Part32a Part34 Part36b1b Part63
open scoped Classical
noncomputable section
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK

set_option maxHeartbeats 1500000 in
theorem axisOne_long_uniform (K : Type*) [Field K] [Fintype K] [CharP K 2]
    {J : ℕ} (hJ : 0 < J) (C B : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ d l z : ℕ,
    3*(Nat.clog 2 n)^2+l ≤ d → 68*n ≤ J*(n-2*d) → (z:ℝ)+1 ≤ δ*(n:ℝ) →
    ∀ h : K[X], IsMonicOfDegree h (n+2) →
    ∀ (α β : K[X] → ℂ) (L : K[X] → Finset K[X]) (γ : K[X] → K[X] → ℂ),
    (∀ A : MonicDegK K (l+(n+1-d-l)), ‖α A.val‖ ≤ compactDivisorMass A.val ^ C) →
    (∀ D : MonicDegK K d, ‖β D.val‖ ≤ compactDivisorMass D.val ^ C) →
    (∀ M, ∀ E ∈ L M, E.Monic ∧ E.natDegree ≤ z) →
    (∀ M, ∀ E ∈ L M, ‖γ M E‖ ≤ compactDivisorMass M ^ C * compactDivisorMass E ^ C) →
    ‖compactAxisSourceSum h (univ : Finset (MonicDegK K d)) l (n+1-d-l)
      (compactAxisCoupled h α β (compactAxisShortTag L γ)) / (qK K:ℂ)^(n+1)‖ * (n:ℝ)^B ≤ 1 := by
  obtain ⟨R,hR,N₁,hN₁⟩ := compact_axis_pair_params hJ
  obtain ⟨N₂,hN₂⟩ := axisOne_offdiagonal_uniform K hJ C B
  let p := 2*compactAxisAlphaCut (B+3) (2*C+2) C
  have hq : 2 ≤ qK K := Fintype.one_lt_card
  have hq' : (1:ℝ) < qK K := by exact_mod_cast hq
  obtain ⟨δ,hδ,hδR,habs⟩ := compact_axis_gain_absorb (qK K:ℝ) hq' hR J C (2*(B+p)+2)
  obtain ⟨A,hA,hτ⟩ := compact_axis_tau_envelope K hδ
  obtain ⟨N₃,hN₃⟩ := habs A hA
  refine ⟨δ,hδ,max 4 (max N₁ (max N₂ N₃)),?_⟩
  intro n hn d l z hg hw hz h hh α β L γ hα hβ hL hγ
  obtain ⟨hn₀,hn'⟩ := max_le_iff.mp hn
  obtain ⟨hn₁,hn''⟩ := max_le_iff.mp hn'
  obtain ⟨hn₂,hn₃⟩ := max_le_iff.mp hn''
  obtain ⟨v,H,D,hJv,hH,hv,_,hRD,hpoly,hD,hbH,hsch⟩ := hN₁ n hn₁ _ hq
  obtain ⟨r,k,m,hr,_,_,ha,hm,hk,hmon,ht,hρ,hpay⟩ := hN₂ n hn₂ d l v hg hw hJv
  let T : K[X] → K[X] → Finset K[X] := fun M F =>
    if F = 0 then ∅ else (L M).filter (fun E => E ∣ F)
  have hT (M F) : T M F ⊆ monicDivisorsK F := by
    by_cases hf : F = 0
    · simp [T,hf]
    intro E hE
    rw [show T M F = (L M).filter (fun E => E ∣ F) from ite_eq_right hf] at hE
    exact (mem_monicDivisorsK hf).mpr ⟨(hL _ _ (mem_filter.mp hE).1).1,(mem_filter.mp hE).2⟩
  have hTag (M F : K[X]) (hf : F ≠ 0) :
      compactAxisTag T γ M F = compactAxisShortTag L γ M F := by
    simp only [compactAxisTag,T,ite_eq_right hf,compactAxisShortTag]
  have hsame : compactAxisCoupled h α β (compactAxisShortTag L γ) =
      compactAxisCoupled h α β (compactAxisTag T γ) := by
    funext D₀ A₀ M F
    by_cases hf : F = 0
    · simp [compactAxisCoupled,hf,muK_zero]
    · simp only [compactAxisCoupled,hTag M F hf]
  have hγ' (M F) (E) (hE : E ∈ T M F) :
      ‖γ M E‖ ≤ compactDivisorMass M ^ C * compactDivisorMass E ^ C := by
    by_cases hf : F = 0
    · simp [T,hf] at hE
    rw [show T M F = (L M).filter (fun E => E ∣ F) from ite_eq_right hf] at hE
    exact hγ _ _ (mem_filter.mp hE).1
  have hshort : 2*z ≤ H := by
    have hRD' : (n:ℝ) ≤ (R:ℝ)*D := by exact_mod_cast hRD
    have hsz : (2:ℝ)*(z:ℝ) ≤ D := by
      calc
        (2:ℝ)*(z:ℝ) ≤ 2*δ*n := by linarith only [hz]
        _ ≤ 2*δ*((R:ℝ)*D) := mul_le_mul_of_nonneg_left hRD' (by positivity)
        _ ≤ D := by rw [← mul_assoc]; exact mul_le_of_le_one_left (by positivity) hδR
    have hd : 2*z ≤ D := by exact_mod_cast hsz
    omega
  have hq0 : 0 < (qK K:ℝ) := zero_lt_one.trans hq'
  have hcard : (qK K:ℝ)^(z+1) ≤ (qK K:ℝ)^(δ*(n:ℝ)) := by
    rw [← Real.rpow_natCast (qK K:ℝ) (z+1),Nat.cast_add,Nat.cast_one]
    exact Real.rpow_le_rpow_of_exponent_le hq'.le hz
  rw [hsame]
  refine (hpay h hh α β T γ hα hβ hT hγ').2 ?_
  exact (axisOne_signed_cross_bound ⟨0,hJ⟩ hmon.injective hh hn₀ ha hm hk hr hρ ht
    hH hv hpoly hD hbH hsch β _ L γ hTag hL hβ hγ
    (mul_pos hA (Real.rpow_pos_of_pos hq0 _)) hcard (hτ n) hshort).trans
      (hN₃ n hn₃ D hRD)


/-- User-facing statement on the unreindexed box. Here target degree
is `n+2`, and the smaller monic degree is therefore `n+1`. -/
theorem axisOne_source_uniform (K : Type*) [Field K] [Fintype K] [CharP K 2]
    {J : ℕ} (hJ : 0<J) (C B : ℕ) :
    ∃ η : ℝ, 0<η ∧ ∃ N : ℕ, ∀ n : ℕ, N≤n → ∀ d l z : ℕ,
    3*(Nat.clog 2 n)^2+l≤d → 68*n≤J*(n-2*d) → (z:ℝ)+1≤η*(n:ℝ) →
    ∀ h : K[X], IsMonicOfDegree h (n+2) →
    ∀ (α β : K[X]→ℂ) (L : K[X]→Finset K[X]) (γ : K[X]→K[X]→ℂ),
    (∀ A : MonicDegK K (n+1-d), ‖α A.val‖≤compactDivisorMass A.val^C) →
    (∀ D : MonicDegK K d, ‖β D.val‖≤compactDivisorMass D.val^C) →
    (∀ M E, E∈L M → E.Monic ∧ E.natDegree≤z) →
    (∀ M E, E∈L M → ‖γ M E‖≤compactDivisorMass M^C * compactDivisorMass E^C) →
    ‖axisOneSourceSum (n+2) h d l α β (compactAxisShortTag L γ) / (qK K:ℂ)^(n+1)‖ *
      (n:ℝ)^B≤1 := by
  obtain ⟨η,hη,N,hN⟩ := axisOne_long_uniform K hJ C B
  refine ⟨η,hη,max N 1,?_⟩
  intro n hn d l z hdi hwin hz h hh α β L γ hα hβ hL hγ
  have hn₁ : 1≤n := (le_max_right _ _).trans hn
  have hd : 2*d≤n := by
    by_contra! h
    rw [show n-2*d=0 by omega,Nat.mul_zero] at hwin
    omega
  have hdl : d+l≤n+1 := by omega
  have he : l+(n+1-d-l)=n+1-d := by omega
  have hp := hN n ((le_max_left _ _).trans hn) d l z hdi hwin hz h hh α β L γ
    (by rwa [he]) hβ hL hγ
  rw [axisOne_source_eq (by omega : d+l≤n+2-1) (by omega : 1≤n+2)
    hh α β (compactAxisShortTag L γ),show n+2-1=n+1 by omega]
  exact hp

end
end SuperPolyChar2.Part64
