import SuperPolyChar2.Part64AxisOneTail
import SuperPolyChar2.Part63CompactAxisCoupled

/-! True source to signed blocks, for the unequal-degree orientation. -/
namespace SuperPolyChar2.Part64
open Polynomial Finset Char2Chowla.Part27a1 Part63 Part36b1b Part34
open scoped Classical
noncomputable section
attribute [local instance] fintypeMonicDegK
variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {d a n l : ℕ}

set_option maxHeartbeats 1300000 in
omit [CharP K 2] in
theorem axisOne_source_trim {d a : ℕ}
    (C B l : ℕ) (α β : K[X] → ℂ) (T : K[X] → K[X] → Finset K[X])
    (γ : K[X] → K[X] → ℂ) {h : K[X]} (hh : IsMonicOfDegree h (d+(l+a)+1))
    (hn : 3≤n) (hbase : d+(l+a)=n+1) (hqN : qK K≤n)
    (hbig : axisOneSquareBudget B (2*C+2)≤n)
    (hα : ∀ A : MonicDegK K (l+a), ‖α A.val‖ ≤ compactDivisorMass A.val ^ C)
    (hβ : ∀ D : MonicDegK K d, ‖β D.val‖ ≤ compactDivisorMass D.val ^ C)
    (hT : ∀ M F, T M F ⊆ monicDivisorsK F)
    (hγ : ∀ M F, ∀ E ∈ T M F,
      ‖γ M E‖ ≤ compactDivisorMass M ^ C * compactDivisorMass E ^ C) :
    let R := univ \ compactAxisBadSquare K d ((Nat.clog 2 n)^2)
    let α' := compactAxisAlphaClip (n+1) (compactAxisAlphaCut (B+1) (2*C+2) C) α
    let tag := compactAxisTag T γ
    ‖compactAxisSourceSum h (univ : Finset (MonicDegK K d)) l a (compactAxisCoupled h α β tag) -
      compactAxisSourceSum h R l a (compactAxisCoupled h α' β tag)‖ *
        (n:ℝ)^B ≤ 2*(qK K:ℝ)^(n+1) := by
  intro R α' tag
  let w := compactAxisCoupled h α β tag
  let u := fun (D : MonicDegK K d) (A : MonicDegK K (l+a)) =>
    ∑ M ∈ compactAxisInnerSet D.val A.val h l, w D.val A.val M ((D.val*A.val+h) /ₘ M)
  have hw (D A) : ‖u D A‖ ≤
      (compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+h))^(2*C+2) :=
    (axisOne_coupled_bounds C l α β T γ hh D A (hα A) (hβ D) hT hγ).1
  have hs := axisOne_bad_square_power B (2*C+2) hbase hh hn hqN hbig u hw
  have ht := axisOne_bad_alpha B (2*C+2) C hh (by omega) (by omega) R
    (fun A => α A.val) hα u hw
  let V := compactAxisSourceSum h R l a w
  have hsplit : compactAxisSourceSum h (univ : Finset (MonicDegK K d)) l a w - V =
      ∑ D ∈ compactAxisBadSquare K d ((Nat.clog 2 n)^2), ∑ A, u D A := by
    change (∑ D, ∑ A, u D A) - (∑ D ∈ R, ∑ A, u D A) = _
    exact sub_eq_iff_eq_add'.mpr (sum_sdiff (subset_univ _)).symm
  have hclip := compact_axis_clip_sub h R l a (compactAxisAlphaCut (B+1) (2*C+2) C) α β tag
  dsimp only at hclip
  rw [hbase] at hclip ht
  refine (mul_le_mul_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub _ V _)
    (pow_nonneg (Nat.cast_nonneg _) _)).trans ?_
  rw [add_mul,two_mul,hsplit]
  apply add_le_add hs
  unfold V w α'
  rw [hclip]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) ht
  apply pow_le_pow_left₀ (by positivity)
  exact_mod_cast Nat.le_succ n


theorem axisOne_insert_uniform (K : Type*) [Field K] [Fintype K] [CharP K 2]
    {J : ℕ} (hJ : 0 < J) (c B : ℕ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ d l v : ℕ, l ≤ d →
    68*n ≤ J*(n-2*d) → J*v ≤ n →
    let z := 16*n/J
    ∃ r k m : ℕ, z ≤ r ∧ z ≤ m ∧ k = r+m ∧ d+l+(n+1-d-l) = n+1 ∧
      r+2*m = n+1-d-l ∧ r+(n+1-d-l) = 2*k ∧
    let ρ := witnessDegree J (d+r+v)
    StrictMono ρ ∧ (∑ i, ρ i) = d+r+v ∧
      (∀ i, 0 < ρ i ∧ d+r+v < 2*(J*ρ i) ∧ 3*ρ i < m ∧ 2*ρ i < r) ∧
    ∀ h : K[X], IsMonicOfDegree h (n+2) →
    ∀ R : Finset (MonicDegK K d), (∀ D ∈ R, D ∉ compactAxisBadSquare K d ((Nat.clog 2 n)^2)) →
    ∀ w : K[X] → K[X] → K[X] → K[X] → ℂ,
    (∀ D ∈ R, ∀ A : MonicDegK K (l+(n+1-d-l)), ∀ M ∈ compactAxisInnerSet D.val A.val h l,
      ‖w D.val A.val M ((D.val*A.val+h) /ₘ M)‖ ≤
        (compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+h))^c) →
    ‖compactAxisInsertedSum h R l (n+1-d-l) r ρ w - compactAxisSourceSum h R l (n+1-d-l) w‖ *
      (n:ℝ)^B ≤ (qK K:ℝ)^(n+1) := by
  obtain ⟨C,hC,h⟩ := axisOne_weight_uniform (hayesSqrtRoots_charTwo K) hJ
  let p := 2*compactAxisLiftExponent c+2*B+2
  obtain ⟨N,hN⟩ := h p
  obtain ⟨L,hL⟩ := exists_nat_gt C
  refine ⟨max N (max L (max (qK K) 3)),?_⟩
  intro n hn d l v hl hd hv z
  obtain ⟨h₁,h₂,hqN,h₃⟩ := show N ≤ n ∧ L ≤ n ∧ qK K≤n ∧ 3≤n by omega
  have hCn : C ≤ (n:ℝ) := hL.le.trans (Nat.cast_le.mpr h₂)
  obtain ⟨r,k,m,hr,hm,hkr,ha,hrm,hk,hpos⟩ := hN n h₁ d l v hl hd hv
  obtain ⟨hmon,ht,hgap,hW⟩ := hpos
  refine ⟨r,k,m,hr,hm,hkr,ha,hrm,hk,hmon,ht,hgap,?_⟩
  intro h hh R hR w hw
  have hne := hh.ne_zero
  let ρ := witnessDegree J (d+r+v)
  have ha' : d+(l+(n+1-d-l))=n+1 := by omega
  have hW' (D : MonicDegK K d) (hD : D ∈ R) :
      compactWError ρ (sqPartK D.val) (sqfCoreK D.val) h l (n+1-d-l) r /
        ((qK K:ℝ)^(n+1-d-l)*(qK K:ℝ)^l) ≤ C/(n:ℝ)^p := by
    obtain ⟨hs,hQ,hsq,he⟩ := sqPartK_props D.property.1
    by_cases hu : IsCoprime D.val h
    · have hu' : IsCoprime (sqfCoreK D.val) h := by
        have hco : IsCoprime ((sqPartK D.val)^2*sqfCoreK D.val) h := he ▸ hu
        exact hco.of_mul_left_right
      have hd' : (sqfCoreK D.val).natDegree+2*(sqPartK D.val).natDegree = d := by
        have hdeg := congrArg natDegree he
        rw [D.property.2,(hs.pow 2).natDegree_mul hQ,natDegree_pow] at hdeg
        omega
      have hcut : (sqPartK D.val).natDegree ≤ (Nat.clog 2 n)^2 := by
        by_contra! hbad
        exact hR D hD (mem_filter.mpr ⟨mem_univ _,_,hs,hbad,_,he⟩)
      exact (hW _ _ h hs hQ hsq hu' hne hh hd' hcut).2
    · have hempty : compactShortSide D.val h l = ∅ := by
        apply eq_empty_of_forall_notMem
        intro M hM
        exact hu (compactShortSide_mem.mp hM).2.2.of_mul_left_left
      unfold compactWError
      rw [← he,hempty,sum_empty,zero_div]
      positivity
  have H : IsMonicOfDegree h (d+(l+(n+1-d-l))+1) := by rwa [ha']
  exact axisOne_insert_power R r c B ρ ha' H h₃ hqN C hCn hW' w hw

private theorem compact_axis_three_errors {N B : ℕ} {q : ℕ} (hq : 0 < q)
    (hn : 3 ≤ N) (X Y Z : ℂ)
    (hxy : ‖X-Y‖*(N:ℝ)^(B+1) ≤ 2*(q:ℝ)^(N+1))
    (hzy : ‖Z-Y‖*(N:ℝ)^(B+1) ≤ (q:ℝ)^(N+1)) :
    ‖X/(q:ℂ)^(N+1)-Z/(q:ℂ)^(N+1)‖ * (N:ℝ)^B ≤ 1 := by
  have hQ : 0 < (q:ℝ)^(N+1) := by positivity
  have he : ‖X-Z‖*(N:ℝ)^(B+1) ≤ 2*(q:ℝ)^(N+1)+(q:ℝ)^(N+1) := by
    refine (mul_le_mul_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub _ Y _)
      (by positivity)).trans ?_
    rw [add_mul,norm_sub_rev Y Z]
    exact add_le_add hxy hzy
  rw [← sub_div,norm_div,norm_pow,Complex.norm_natCast,div_mul_eq_mul_div,
    div_le_iff₀ hQ,one_mul]
  have hN : (3:ℝ) ≤ N := by exact_mod_cast hn
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < N by linarith)
  rw [mul_assoc,←pow_succ]
  exact he.trans (by nlinarith only [hN,hQ])


set_option maxHeartbeats 1400000 in
theorem axisOne_coupled_uniform (K : Type*) [Field K] [Fintype K] [CharP K 2]
    {J : ℕ} (hJ : 0 < J) (C B : ℕ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ d l v : ℕ,
    2*(Nat.clog 2 n)^2+l ≤ d → 68*n ≤ J*(n-2*d) → J*v ≤ n →
    let z := 16*n/J
    ∃ r k m : ℕ, z ≤ r ∧ z ≤ m ∧ k = r+m ∧ d+l+(n+1-d-l) = n+1 ∧
      r+2*m = n+1-d-l ∧ r+(n+1-d-l) = 2*k ∧
    let ρ := witnessDegree J (d+r+v)
    StrictMono ρ ∧ (∑ i, ρ i) = d+r+v ∧
      (∀ i, 0 < ρ i ∧ d+r+v < 2*(J*ρ i) ∧ 3*ρ i < m ∧ 2*ρ i < r) ∧
    ∀ h : K[X], IsMonicOfDegree h (n+2) →
    ∀ (α β : K[X] → ℂ) (T : K[X] → K[X] → Finset K[X]) (γ : K[X] → K[X] → ℂ),
    (∀ A : MonicDegK K (l+(n+1-d-l)), ‖α A.val‖ ≤ compactDivisorMass A.val ^ C) →
    (∀ D : MonicDegK K d, ‖β D.val‖ ≤ compactDivisorMass D.val ^ C) →
    (∀ M F, T M F ⊆ monicDivisorsK F) →
    (∀ M F, ∀ E ∈ T M F,
      ‖γ M E‖ ≤ compactDivisorMass M ^ C * compactDivisorMass E ^ C) →
    let S := (range ((Nat.clog 2 n)^2+1)).filter fun b => 2*b+l ≤ d
    let α' := compactAxisAlphaClip (n+1) (compactAxisAlphaCut (B+2) (2*C+2) C) α
    let tag := compactAxisTag T γ
    ‖compactAxisSourceSum h (univ : Finset (MonicDegK K d)) l (n+1-d-l)
          (compactAxisCoupled h α β tag) / (qK K:ℂ)^(n+1) -
        compactSignedW ρ S d l (n+1-d-l) r α' β tag h‖ * (n:ℝ)^B ≤ 1 := by
  obtain ⟨N,hN⟩ := axisOne_insert_uniform K hJ (2*C+2) (B+1)
  let N' := axisOneSquareBudget (B+1) (2*C+2)
  refine ⟨max N (max N' (max (qK K) 3)),?_⟩
  intro n hn d l v hl hd hv z
  obtain ⟨h₁,h₂,hqN,h₃⟩ := show N ≤ n ∧ N' ≤ n ∧ qK K≤n ∧ 3 ≤ n by omega
  obtain ⟨r,k,m,hr,hm,hkr,ha,hrm,hk,hmon,ht,hgap,hW⟩ := hN n h₁ d l v (by omega) hd hv
  refine ⟨r,k,m,hr,hm,hkr,ha,hrm,hk,hmon,ht,hgap,?_⟩
  intro h hh α β T γ hα hβ hT hγ S α' tag
  have ha' : d+(l+(n+1-d-l)) = n+1 := by omega
  have hh' : IsMonicOfDegree h (d+(l+(n+1-d-l))+1) := by rwa [ha']
  have hS (b) (hb : b ∈ S) : 2*b ≤ d := by
    have := (mem_filter.mp hb).2
    omega
  let R := compactAxisKept K d S
  have hR : R = univ \ compactAxisBadSquare K d ((Nat.clog 2 n)^2) :=
    compact_axis_kept_eq K hl
  have hOK (D) (hD : D ∈ R) : D ∉ compactAxisBadSquare K d ((Nat.clog 2 n)^2) :=
    (mem_sdiff.mp (hR ▸ hD)).2
  have htrim := axisOne_source_trim (a:=n+1-d-l) C (B+1) l α β T γ hh'
    h₃ ha' hqN h₂ hα hβ hT hγ
  dsimp only at htrim
  rw [← hR] at htrim
  have hrest := hW h hh R hOK (compactAxisCoupled h α' β tag) (by
    intro D _ A M hM
    exact (axisOne_coupled_bounds C l α' β T γ hh' D A
      ((compact_axis_clip_norm _ _ α A.val).1.trans (hα A)) (hβ D) hT hγ).2 M hM)
  rw [← compact_axis_inserted_eq_signed _ _ _ _ _ _ hS,ha]
  exact compact_axis_three_errors (show 0 < qK K from Fintype.card_pos)
    h₃ _ _ _ htrim hrest

end
end SuperPolyChar2.Part64
