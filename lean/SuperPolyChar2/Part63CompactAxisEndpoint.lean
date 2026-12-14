import SuperPolyChar2.Part63CompactAxisCross
import SuperPolyChar2.Part63CompactAxisUniformPair
import SuperPolyChar2.Part63CompactAxisOuter
import SuperPolyChar2.Part63CompactAxisAbsorb

/-!
# The full compact long-axis estimate over each fixed even finite field

All constants and both degree schedules are chosen before h, α, β, and
the short polynomial lists. The tags can depend on M, but cannot inspect
F otherwise than by E | F. This restriction first enters in the signed
distinct-Q estimate, not in the diagonal or in the W insertion.
-/
namespace SuperPolyChar2.Part63
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27a2A
open Char2Chowla.Part27a2B Char2Chowla.Part27a3A Char2Chowla.Part27b2A
open Part32a Part34 Part36b1b
open scoped Classical
noncomputable section
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {d l a J k r m n v H D C z : ℕ} {h : K[X]} {ρ : Fin J → ℕ}

/-- The crossing estimate with the scheduled labels and actual
arithmetic weight, before asymptotic absorption. -/
theorem compact_axis_signed_cross_bound (j₀ : Fin J) (hinj : Function.Injective ρ)
    (hh : h.degree < (n:WithBot ℕ)) (hn : 4 ≤ n) (hn' : d+l+a=n)
    (hm : r+2*m=a+1) (hk : r+a=2*k+1) (hz : 16*n/J ≤ r)
    (hρ : ∀ i, 0 < ρ i ∧ d+r+v < 2*(J*ρ i) ∧ 3*ρ i < m ∧ 2*ρ i < r)
    (ht : (∑ i, ρ i) = d+r+v)
    (hH : 1 ≤ H) (hv : 6*H+2 ≤ v) (hpoly : 8*n ≤ qK K^D)
    (hD : (2*D+1)*8^(2*J+1) ≤ H)
    (hbH : (Nat.clog 2 n)^2+2*D ≤ H/3)
    (hsch : ∀ r d u : ℕ, 16*n/J ≤ r → d+r+v < 2*(J*u) → 6*H+2 ≤ u ∧ 4*n ≤ qK K^u)
    (β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ)
    (L : K[X] → Finset K[X]) (γ : K[X] → K[X] → ℂ)
    (hTag : ∀ M F : K[X], F ≠ 0 → tag M F = compactAxisShortTag L γ M F)
    (hL : ∀ M, ∀ E ∈ L M, E.Monic ∧ E.natDegree ≤ z)
    (hβ : ∀ D : MonicDegK K d, ‖β D.val‖ ≤ compactDivisorMass D.val ^ C)
    (hγ : ∀ M, ∀ E ∈ L M,
      ‖γ M E‖ ≤ compactDivisorMass M ^ C * compactDivisorMass E ^ C)
    {R t : ℝ} (hR : 0 < R) (ht' : (qK K:ℝ)^(z+1) ≤ t)
    (hτ : ∀ f : K[X], f.Monic → f.natDegree ≤ n → compactDivisorMass f ≤ R)
    (hshort : 2*z ≤ H) :
    let S := (range ((Nat.clog 2 n)^2+1)).filter fun b => 2*b+l ≤ d
    let W := R^C*(n:ℝ)^(3*J)
    let G := t*R^(2*C)
    compactAxisSignedCross ρ S d l a r β tag h ≤
      2*(W^2*G^2*((qK K:ℝ)^D)⁻¹) := by
  intro S W G
  have h0 := hρ j₀
  have hr : 0 < r := by omega
  have hrr : r ≤ a+1 := by omega
  have hsize : z ≤ n := by
    have h' := (hsch r d _ hz h0.2.1).1
    omega
  have hρ' (i) : 0 < ρ i ∧ ρ i ≤ n ∧ 4*n ≤ qK K^ρ i := by
    have hi := hρ i
    exact ⟨hi.1,by omega,(hsch r d _ hz hi.2.1).2⟩
  rw [compactAxisSignedCross,compact_axis_cross_identity ρ S d l β tag h hm hk]
  refine compact_axis_outer_bound ρ S d l a r k m β tag h
    (fun b hb => (mem_filter.mp hb).2) hr (by positivity) ?_
  intro b hb s M u π hπ Q₀ _ Q₁ hQ
  have hb' := (mem_filter.mp hb).2
  have hbs : s.val.natDegree ≤ (Nat.clog 2 n)^2 := by
    rw [s.property.2]
    exact Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hb).1)
  have hd : 2*s.val.natDegree+(d-2*b) = d := by rw [s.property.2]; omega
  let Q : Fin 2 → K[X] := ![Q₀.val,Q₁.val]
  have hQm (i : Fin 2) : IsMonicOfDegree (Q i) (d-2*b) := by
    fin_cases i
    · exact ⟨Q₀.property.2,Q₀.property.1⟩
    · exact ⟨Q₁.property.2,Q₁.property.1⟩
  have hne : Q 0 ≠ Q 1 := fun he => (mem_erase.mp hQ).1 (Subtype.ext he.symm)
  have hM : IsMonicOfDegree M.val l := ⟨M.property.2,M.property.1⟩
  obtain ⟨hpm,hpd,hpi⟩ := mem_monicIrredFinsetK.mp hπ
  have hpm' : IsMonicOfDegree π r := ⟨hpd,hpm⟩
  have hG : (∑ E ∈ L M.val, ‖γ M.val E‖) ≤ G := by
    have hE (E) (hE : E ∈ L M.val) : compactDivisorMass E ≤ R :=
      hτ E (hL _ E hE).1 ((hL _ E hE).2.trans hsize)
    refine (compact_axis_short_tag_norm _ γ
      (hτ M.val M.property.1 (by rw [M.property.2]; omega)) hE (hγ M.val)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hcard := compact_axis_label_card (L M.val) (fun E hE => (hL _ E hE).2)
    exact (show ((L M.val).card:ℝ) ≤ (qK K:ℝ)^(z+1) by exact_mod_cast hcard).trans ht'
  have hW (U : MonicDegK K k) (i) :
      ‖compactAxisFrozen ρ β s.val (Q i) h M.val π a U‖ ≤ W := by
    have hDg : (s.val^2*Q i).natDegree = d := by
      rw [(s.property.1.pow 2).natDegree_mul (hQm i).monic,natDegree_pow,(hQm i).natDegree_eq,hd]
    have hDm := (s.property.1.pow 2).mul (hQm i).monic
    refine (compact_axis_frozen_norm_le β U s.property.1 (hQm i).monic hM hpm' hh
      hk hrr hn (by rwa [hDg]) hρ').trans ?_
    exact mul_le_mul_of_nonneg_right ((hβ ⟨_,hDm,hDg⟩).trans
      (pow_le_pow_left₀ (compactDivisorMass_nonneg _) (hτ _ hDm (by omega)) _)) (by positivity)
  exact (le_abs_self _).trans (compact_axis_scheduled_pair j₀ hinj s.property.1 hQm hne
    hM hpm' hpi hh (by omega) hd hn' hbs hm hk hz (fun i => (hρ i).2) ht
    hH hv hpoly hD hbH hsch L γ (hTag M.val) (fun E he =>
      ⟨(hL _ E he).1,(Nat.mul_le_mul_left _ (hL _ E he).2).trans hshort⟩)
    (fun U _ => hW U) hG)

set_option maxHeartbeats 1200000 in
/-- Full normalized long-axis estimate, in the fixed-J window. All
large-degree quantifiers precede the moving target and every arithmetic
weight. No analytic or correlation assumption remains. The short list
may be an arbitrary M-dependent subset of *all* monic E up to z; its
coefficients need not separate M and E. -/
theorem compact_axis_long_uniform (K : Type*) [Field K] [Fintype K] [CharP K 2]
    {J : ℕ} (hJ : 0 < J) (C B : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ d l z : ℕ,
    3*(Nat.clog 2 n)^2+l ≤ d → 68*n ≤ J*(n-2*d) → (z:ℝ)+1 ≤ δ*(n:ℝ) →
    ∀ h : K[X], h ≠ 0 → h.degree < (n:WithBot ℕ) →
    ∀ (α β : K[X] → ℂ) (L : K[X] → Finset K[X]) (γ : K[X] → K[X] → ℂ),
    (∀ A : MonicDegK K (l+(n-d-l)), ‖α A.val‖ ≤ compactDivisorMass A.val ^ C) →
    (∀ D : MonicDegK K d, ‖β D.val‖ ≤ compactDivisorMass D.val ^ C) →
    (∀ M, ∀ E ∈ L M, E.Monic ∧ E.natDegree ≤ z) →
    (∀ M, ∀ E ∈ L M, ‖γ M E‖ ≤ compactDivisorMass M ^ C * compactDivisorMass E ^ C) →
    ‖compactAxisSourceSum h (univ : Finset (MonicDegK K d)) l (n-d-l)
      (compactAxisCoupled h α β (compactAxisShortTag L γ)) / (qK K:ℂ)^n‖ * (n:ℝ)^B ≤ 1 := by
  obtain ⟨R,hR,N₁,hN₁⟩ := compact_axis_pair_params hJ
  obtain ⟨N₂,hN₂⟩ := compact_axis_offdiagonal_uniform K hJ C B
  let p := compactAxisAlphaCut (B+1+1) (2*C+2) C
  have hq : 2 ≤ qK K := Fintype.one_lt_card
  have hq' : (1:ℝ) < qK K := by exact_mod_cast hq
  obtain ⟨δ,hδ,hδR,habs⟩ := compact_axis_gain_absorb (qK K:ℝ) hq' hR J C (2*(B+p)+2)
  obtain ⟨A,hA,hτ⟩ := compact_axis_tau_envelope K hδ
  obtain ⟨N₃,hN₃⟩ := habs A hA
  refine ⟨δ,hδ,max 4 (max N₁ (max N₂ N₃)),?_⟩
  intro n hn d l z hg hw hz h hne hh α β L γ hα hβ hL hγ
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
  refine (hpay h hne hh α β T γ hα hβ hT hγ').2 ?_
  exact (compact_axis_signed_cross_bound ⟨0,hJ⟩ hmon.injective hh hn₀ ha hm hk hr hρ ht
    hH hv hpoly hD hbH hsch β _ L γ hTag hL hβ hγ
    (mul_pos hA (Real.rpow_pos_of_pos hq0 _)) hcard (hτ n) hshort).trans
      (hN₃ n hn₃ D hRD)

/-- Real compactness margin formulation of the same estimate.
The label cutoff may be chosen uniformly as a small positive fraction
of n, and in particular may follow any sublinear schedule. -/
theorem compact_axis_long_delta (K : Type*) [Field K] [Fintype K] [CharP K 2]
    {ε : ℝ} (hε : 0 < ε) (C B : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ d l z : ℕ,
    3*(Nat.clog 2 n)^2+l ≤ d → (d:ℝ) ≤ (1/2-ε)*(n:ℝ) → (z:ℝ)+1 ≤ δ*(n:ℝ) →
    ∀ h : K[X], h ≠ 0 → h.degree < (n:WithBot ℕ) →
    ∀ (α β : K[X] → ℂ) (L : K[X] → Finset K[X]) (γ : K[X] → K[X] → ℂ),
    (∀ A : MonicDegK K (l+(n-d-l)), ‖α A.val‖ ≤ compactDivisorMass A.val ^ C) →
    (∀ D : MonicDegK K d, ‖β D.val‖ ≤ compactDivisorMass D.val ^ C) →
    (∀ M, ∀ E ∈ L M, E.Monic ∧ E.natDegree ≤ z) →
    (∀ M, ∀ E ∈ L M, ‖γ M E‖ ≤ compactDivisorMass M ^ C * compactDivisorMass E ^ C) →
    ‖compactAxisSourceSum h (univ : Finset (MonicDegK K d)) l (n-d-l)
      (compactAxisCoupled h α β (compactAxisShortTag L γ)) / (qK K:ℂ)^n‖ * (n:ℝ)^B ≤ 1 := by
  obtain ⟨J,hJ⟩ := exists_nat_ge (34/ε)
  have hJ' : 0 < J := by exact_mod_cast (lt_of_lt_of_le (by positivity : (0:ℝ) < 34/ε) hJ)
  have hp := (div_le_iff₀ hε).mp hJ
  obtain ⟨δ,hδ,N,hN⟩ := compact_axis_long_uniform K hJ' C B
  refine ⟨δ,hδ,N,?_⟩
  intro n hn d l z hg hd
  have hpos : (0:ℝ) ≤ n := by positivity
  have h₂ : 2*d ≤ n := by
    have hhalf : 2*(d:ℝ) ≤ (n:ℝ) := by nlinarith [mul_nonneg hε.le hpos]
    exact_mod_cast hhalf
  have hwin : 68*(n:ℝ) ≤ (J:ℝ)*((n:ℝ)-2*d) := by
    calc
      68*(n:ℝ) ≤ (J:ℝ)*(2*ε*n) := by nlinarith only [mul_le_mul_of_nonneg_right hp hpos]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hd]) (by positivity)
  have hb : 68*n ≤ J*(n-2*d) := by
    apply (Nat.cast_le (α:=ℝ)).mp
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h₂,Nat.cast_mul]
    norm_num
    exact hwin
  exact hN n hn d l z hg hb

end
end SuperPolyChar2.Part63
