import SuperPolyChar2.Part63CompactAxisLift
import SuperPolyChar2.Part63CompactAxisBlocks
import SuperPolyChar2.Part63CompactAxisPacking

/-!
# Coupled short labels in the signed W main term

This is an exact transfer to the same signed block sum which appears
in the long-axis Cauchy decomposition. The A-gate is not relaxed, and
the two short labels need not separate from each other.
-/
namespace SuperPolyChar2.Part63
open Polynomial Finset Char2Chowla.Part27a1 Part36b1b Part34
open scoped Classical
noncomputable section
attribute [local instance] fintypeMonicDegK

variable {K : Type*} [Field K] [Fintype K] {J : ℕ}

/-- The admissibility gate is part of the outer A-weight, not of X₀. -/
def compactAxisCoupled (h : K[X]) (α β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ)
    (D A M F : K[X]) : ℂ :=
  (if IsCoprime h A then α A else 0) * (β D * (muK F : ℂ) * tag M F)

variable [CharP K 2]

private theorem compact_axis_row_inserted (ρ : Fin J → ℕ) (l a r : ℕ)
    (α β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ) (s Q h : K[X]) :
    (if Squarefree Q then
      ∑ M ∈ compactShortSide (s^2*Q) h l, ∑ X₀ : MonicDegK K a,
        compactAxisLiftedWeight h (compactAxisCoupled h α β tag) (s^2*Q) M X₀.val *
          compactAxisWeight ρ r s Q h (compactAxisLift (s^2*Q) h M).2 X₀.val
     else 0) =
      ∑ M : MonicDegK K l, ∑ X₀ : MonicDegK K a, compactSignedRow ρ r α β tag s Q h M.val X₀.val := by
  by_cases hq : Squarefree Q
  · rw [ite_eq_left hq,compactShortSide,sum_filter,sum_image (by
      intro x _ y _ he
      exact Subtype.ext he)]
    refine sum_congr rfl fun M _ => ?_
    by_cases hm : IsCoprime (s^2*Q) M.val ∧ IsCoprime (s^2*Q*M.val) h
    · rw [ite_eq_left hm]
      refine sum_congr rfl fun X₀ _ => ?_
      simp only [compactSignedRow, ite_eq_left (And.intro hq hm), compactOuterA,
        compactAxisLiftedWeight, compactAxisCoupled]
      rw [mul_assoc]
    · simp [hm,compactSignedRow,hq]
  · simp [hq,compactSignedRow]

/-- Exact identification of the signed main term in (s,M,X₀,Q) order.
This has the full q^n normalization and no restriction excluding (s,Q)>1. -/
theorem compact_axis_inserted_eq_signed (ρ : Fin J → ℕ)
    (S : Finset ℕ) (d l a r : ℕ) (hS : ∀ b ∈ S, 2*b ≤ d)
    (α β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ) (h : K[X]) :
    compactAxisInsertedSum h (compactAxisKept K d S) l a r ρ (compactAxisCoupled h α β tag) /
      (qK K:ℂ)^(d+l+a) = compactSignedW ρ S d l a r α β tag h := by
  let f := fun s Q : K[X] =>
    ∑ M ∈ compactShortSide (s^2*Q) h l, ∑ X₀ : MonicDegK K a,
      compactAxisLiftedWeight h (compactAxisCoupled h α β tag) (s^2*Q) M X₀.val *
        compactAxisWeight ρ r s Q h (compactAxisLift (s^2*Q) h M).2 X₀.val
  have he : compactAxisInsertedSum h (compactAxisKept K d S) l a r ρ (compactAxisCoupled h α β tag) =
      ∑ D ∈ compactAxisKept K d S, f (sqPartK D.val) (sqfCoreK D.val) := by
    unfold compactAxisInsertedSum
    refine sum_congr rfl fun D _ => ?_
    unfold f
    rw [← (sqPartK_props D.property.1).2.2.2]
  rw [he,compact_axis_square_sum S hS f,compactSignedW]
  congr 1
  refine sum_congr rfl fun b _ => sum_congr rfl fun s _ => ?_
  rw [sum_filter]
  calc
    _ = ∑ Q : MonicDegK K (d-2*b), ∑ M : MonicDegK K l, ∑ X₀ : MonicDegK K a,
        compactSignedRow ρ r α β tag s.val Q.val h M.val X₀.val := by
        exact sum_congr rfl fun Q _ =>
          compact_axis_row_inserted ρ l a r α β tag s.val Q.val h
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm

/-- A dependent finite E mask suffices; in particular one can take
the squarefree tags of degree at most z'. -/
def compactAxisTag (T : K[X] → K[X] → Finset K[X]) (γ : K[X] → K[X] → ℂ)
    (M F : K[X]) : ℂ :=
  ∑ E ∈ T M F, γ M E

omit [CharP K 2] in
/-- Coupled labels and true μ, on any subset of the admissible M.
No change of variables is used in this estimate. -/
theorem compact_axis_coupled_subset_bound
    (C : ℕ) (α β : K[X] → ℂ) (T : K[X] → K[X] → Finset K[X])
    (γ : K[X] → K[X] → ℂ) {D A h : K[X]} (hX : D*A ≠ 0) (hY : D*A+h ≠ 0)
    (hα : ‖α A‖ ≤ compactDivisorMass A ^ C)
    (hβ : ‖β D‖ ≤ compactDivisorMass D ^ C)
    (hT : ∀ M F, T M F ⊆ monicDivisorsK F)
    (hγ : ∀ M F, ∀ E ∈ T M F,
      ‖γ M E‖ ≤ compactDivisorMass M ^ C * compactDivisorMass E ^ C)
    (S : Finset K[X]) (hS : S ⊆ monicDivisorsK (D*A+h)) :
    ‖∑ M ∈ S, compactAxisCoupled h α β (compactAxisTag T γ) D A M ((D*A+h) /ₘ M)‖ ≤
      (compactDivisorMass (D*A)*compactDivisorMass (D*A+h))^(2*C+2) := by
  let g := if IsCoprime h A then α A else 0
  have hg : ‖g‖ ≤ compactDivisorMass A ^ C := by
    unfold g
    split
    · exact hα
    · rw [norm_zero]
      exact pow_nonneg (compactDivisorMass_nonneg _) _
  let F := fun M : K[X] => (D*A+h) /ₘ M
  let z := fun M E : K[X] => g * (β D * (muK (F M) : ℂ) * γ M E)
  have hsum : (∑ M ∈ S, compactAxisCoupled h α β (compactAxisTag T γ) D A M (F M)) =
      ∑ M ∈ S, ∑ E ∈ T M (F M), z M E := by
    unfold compactAxisCoupled compactAxisTag z g
    simp_rw [mul_sum]
  change ‖∑ M ∈ S, compactAxisCoupled h α β (compactAxisTag T γ) D A M (F M)‖ ≤ _
  rw [hsum]
  refine compact_axis_inner_weight_le hX hY C S (fun M => T M (F M)) z hS
    (fun M _ => hT M (F M)) ?_
  intro M _ E hE
  have hμ : ‖(muK (F M) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast abs_muK_le_one (F M)
  have hush : ‖β D‖ * ‖(muK (F M) : ℂ)‖ ≤ compactDivisorMass D ^ C :=
    (mul_le_of_le_one_right (norm_nonneg _) hμ).trans hβ
  unfold z
  rw [norm_mul,norm_mul,norm_mul,← mul_assoc,mul_comm ‖g‖]
  exact mul_le_mul (mul_le_mul hush hg (norm_nonneg _) (pow_nonneg
    (compactDivisorMass_nonneg _) _)) (hγ M _ E hE)
      (norm_nonneg _) (mul_nonneg (pow_nonneg (compactDivisorMass_nonneg _) _)
        (pow_nonneg (compactDivisorMass_nonneg _) _))

omit [CharP K 2] in
/-- Both the original complete M-sum and each M-row satisfy the
hypotheses of the square-tail and insertion estimates, respectively. -/
theorem compact_axis_coupled_bounds {d b : ℕ}
    (C l : ℕ) (α β : K[X] → ℂ) (T : K[X] → K[X] → Finset K[X])
    (γ : K[X] → K[X] → ℂ) {h : K[X]} (hh : h.degree < ((d+b:ℕ) : WithBot ℕ))
    (D : MonicDegK K d) (A : MonicDegK K b)
    (hα : ‖α A.val‖ ≤ compactDivisorMass A.val ^ C)
    (hβ : ‖β D.val‖ ≤ compactDivisorMass D.val ^ C)
    (hT : ∀ M F, T M F ⊆ monicDivisorsK F)
    (hγ : ∀ M F, ∀ E ∈ T M F,
      ‖γ M E‖ ≤ compactDivisorMass M ^ C * compactDivisorMass E ^ C) :
    let w := compactAxisCoupled h α β (compactAxisTag T γ)
    let Y := D.val*A.val+h
    let P := (compactDivisorMass (D.val*A.val)*compactDivisorMass Y)^(2*C+2)
    ‖∑ M ∈ compactAxisInnerSet D.val A.val h l, w D.val A.val M (Y /ₘ M)‖ ≤ P ∧
      ∀ M ∈ compactAxisInnerSet D.val A.val h l, ‖w D.val A.val M (Y /ₘ M)‖ ≤ P := by
  have hX := D.property.1.mul A.property.1
  have hlt : h.degree < (D.val*A.val).degree := by
    rw [degree_eq_natDegree hX.ne_zero,D.property.1.natDegree_mul A.property.1,
      D.property.2,A.property.2]
    exact hh
  have hY := (hX.add_of_left hlt).ne_zero
  have H := compact_axis_coupled_subset_bound C α β T γ hX.ne_zero hY hα hβ hT hγ
  intro w Y P
  refine ⟨H _ (filter_subset _ _),?_⟩
  intro M hM
  have hI : M ∈ monicDivisorsK Y := (mem_filter.mp hM).1
  have hb := H {M} (singleton_subset_iff.mpr hI)
  rw [sum_singleton] at hb
  exact hb

/-- Explicit polynomial cut for the separated outer A coefficient. -/
def compactAxisAlphaClip (n p : ℕ) (α : K[X] → ℂ) (A : K[X]) : ℂ :=
  if (n:ℝ)^p < ‖α A‖ then 0 else α A

omit [Fintype K] [CharP K 2] in
theorem compact_axis_clip_norm (n p : ℕ) (α : K[X] → ℂ) (A : K[X]) :
    ‖compactAxisAlphaClip n p α A‖ ≤ ‖α A‖ ∧
      ‖compactAxisAlphaClip n p α A‖ ≤ (n:ℝ)^p := by
  unfold compactAxisAlphaClip
  split
  · rw [norm_zero]
    exact ⟨norm_nonneg _,by positivity⟩
  · exact ⟨le_rfl,le_of_not_gt (by assumption)⟩

omit [CharP K 2] in
/-- The difference after clipping α is exactly a filtered sum over
the original A-box; the inner labels remain unchanged. -/
theorem compact_axis_clip_sub {d : ℕ} (h : K[X]) (R : Finset (MonicDegK K d))
    (l a p : ℕ) (α β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ) :
    let n := d+(l+a)
    let w := compactAxisCoupled h α β tag
    let w' := compactAxisCoupled h (compactAxisAlphaClip n p α) β tag
    compactAxisSourceSum h R l a w - compactAxisSourceSum h R l a w' =
      ∑ D ∈ R, ∑ A ∈ (univ : Finset (MonicDegK K (l+a))).filter
        (fun A => (n:ℝ)^p < ‖α A.val‖),
        ∑ M ∈ compactAxisInnerSet D.val A.val h l, w D.val A.val M ((D.val*A.val+h) /ₘ M) := by
  intro n w w'
  unfold compactAxisSourceSum
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun D _ => ?_
  rw [sum_filter,← sum_sub_distrib]
  refine sum_congr rfl fun A _ => ?_
  by_cases hb : (n:ℝ)^p < ‖α A.val‖
  · simp [w',w,compactAxisCoupled,compactAxisAlphaClip,hb]
  · simp [w',w,compactAxisCoupled,compactAxisAlphaClip,hb]

set_option maxHeartbeats 600000 in
/-- Both exceptional sets are paid on the original sample, before
inserting W or separating the short labels. -/
theorem compact_axis_source_trim {d a : ℕ}
    (C B l : ℕ) (α β : K[X] → ℂ) (T : K[X] → K[X] → Finset K[X])
    (γ : K[X] → K[X] → ℂ) {h : K[X]} (hh : h.degree < ((d+(l+a):ℕ) : WithBot ℕ))
    (hn : 2 ≤ d+(l+a))
    (hbig : 2^(2*(compactAxisMassExponent (2*C+2)+1+B*2)+1) ≤ d+(l+a))
    (hα : ∀ A : MonicDegK K (l+a), ‖α A.val‖ ≤ compactDivisorMass A.val ^ C)
    (hβ : ∀ D : MonicDegK K d, ‖β D.val‖ ≤ compactDivisorMass D.val ^ C)
    (hT : ∀ M F, T M F ⊆ monicDivisorsK F)
    (hγ : ∀ M F, ∀ E ∈ T M F,
      ‖γ M E‖ ≤ compactDivisorMass M ^ C * compactDivisorMass E ^ C) :
    let n := d+(l+a)
    let R := univ \ compactAxisBadSquare K d ((Nat.clog 2 n)^2)
    let α' := compactAxisAlphaClip n (compactAxisAlphaCut B (2*C+2) C) α
    let tag := compactAxisTag T γ
    ‖compactAxisSourceSum h (univ : Finset (MonicDegK K d)) l a (compactAxisCoupled h α β tag) -
      compactAxisSourceSum h R l a (compactAxisCoupled h α' β tag)‖ *
        (n:ℝ)^B ≤ 2*(qK K:ℝ)^n := by
  intro n R α' tag
  let w := compactAxisCoupled h α β tag
  let u := fun (D : MonicDegK K d) (A : MonicDegK K (l+a)) =>
    ∑ M ∈ compactAxisInnerSet D.val A.val h l, w D.val A.val M ((D.val*A.val+h) /ₘ M)
  have hw (D A) : ‖u D A‖ ≤
      (compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+h))^(2*C+2) :=
    (compact_axis_coupled_bounds C l α β T γ hh D A (hα A) (hβ D) hT hγ).1
  have hs := compact_axis_bad_square_power B (2*C+2) hh hbig u hw
  have ht := compact_axis_bad_alpha B (2*C+2) C hh hn R (fun A => α A.val) hα u hw
  let V := compactAxisSourceSum h R l a w
  have hsplit : compactAxisSourceSum h (univ : Finset (MonicDegK K d)) l a w - V =
      ∑ D ∈ compactAxisBadSquare K d ((Nat.clog 2 n)^2), ∑ A, u D A := by
    change (∑ D, ∑ A, u D A) - (∑ D ∈ R, ∑ A, u D A) = _
    exact sub_eq_iff_eq_add'.mpr (sum_sdiff (subset_univ _)).symm
  have hclip := compact_axis_clip_sub h R l a (compactAxisAlphaCut B (2*C+2) C) α β tag
  refine (mul_le_mul_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub _ V _)
    (pow_nonneg (Nat.cast_nonneg _) _)).trans ?_
  rw [add_mul,two_mul,hsplit]
  apply add_le_add hs
  unfold V w α'
  rw [hclip]
  exact ht

/-- Normalize the complete source error after clipping, insertion and
the exact change to signed block coordinates. -/
private theorem compact_axis_three_errors {N B : ℕ} {q : ℕ} (hq : 0 < q)
    (hn : 3 ≤ N) (X Y Z : ℂ)
    (hxy : ‖X-Y‖*(N:ℝ)^(B+1) ≤ 2*(q:ℝ)^N)
    (hzy : ‖Z-Y‖*(N:ℝ)^(B+1) ≤ (q:ℝ)^N) :
    ‖X/(q:ℂ)^N-Z/(q:ℂ)^N‖ * (N:ℝ)^B ≤ 1 := by
  have hQ : 0 < (q:ℝ)^N := by positivity
  have he : ‖X-Z‖*(N:ℝ)^(B+1) ≤ 2*(q:ℝ)^N+(q:ℝ)^N := by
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

set_option maxHeartbeats 1200000 in
/-- Unconditional complete insertion theorem for the signed moving-shift
long-axis sum. The only sum left is compactSignedW. This result makes
no assertion that the latter has cancellation. -/
theorem compact_axis_coupled_uniform (K : Type*) [Field K] [Fintype K] [CharP K 2]
    {J : ℕ} (hJ : 0 < J) (C B : ℕ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ d l v : ℕ,
    2*(Nat.clog 2 n)^2+l ≤ d → 68*n ≤ J*(n-2*d) → J*v ≤ n →
    let z := 16*n/J
    ∃ r k m : ℕ, z ≤ r ∧ z ≤ m ∧ k+1 = r+m ∧ d+l+(n-d-l) = n ∧
      r+2*m = n-d-l+1 ∧ r+(n-d-l) = 2*k+1 ∧
    let ρ := witnessDegree J (d+r+v)
    StrictMono ρ ∧ (∑ i, ρ i) = d+r+v ∧
      (∀ i, 0 < ρ i ∧ d+r+v < 2*(J*ρ i) ∧ 3*ρ i < m ∧ 2*ρ i < r) ∧
    ∀ h : K[X], h ≠ 0 → h.degree < (n : WithBot ℕ) →
    ∀ (α β : K[X] → ℂ) (T : K[X] → K[X] → Finset K[X]) (γ : K[X] → K[X] → ℂ),
    (∀ A : MonicDegK K (l+(n-d-l)), ‖α A.val‖ ≤ compactDivisorMass A.val ^ C) →
    (∀ D : MonicDegK K d, ‖β D.val‖ ≤ compactDivisorMass D.val ^ C) →
    (∀ M F, T M F ⊆ monicDivisorsK F) →
    (∀ M F, ∀ E ∈ T M F,
      ‖γ M E‖ ≤ compactDivisorMass M ^ C * compactDivisorMass E ^ C) →
    let S := (range ((Nat.clog 2 n)^2+1)).filter fun b => 2*b+l ≤ d
    let α' := compactAxisAlphaClip n (compactAxisAlphaCut (B+1) (2*C+2) C) α
    let tag := compactAxisTag T γ
    ‖compactAxisSourceSum h (univ : Finset (MonicDegK K d)) l (n-d-l)
          (compactAxisCoupled h α β tag) / (qK K:ℂ)^n -
        compactSignedW ρ S d l (n-d-l) r α' β tag h‖ * (n:ℝ)^B ≤ 1 := by
  obtain ⟨N,hN⟩ := compact_axis_insert_uniform K hJ (2*C+2) (B+1)
  let N' := 2^(2*(compactAxisMassExponent (2*C+2)+1+(B+1)*2)+1)
  refine ⟨max N (max N' 3),?_⟩
  intro n hn d l v hl hd hv z
  obtain ⟨h₁,h₂,h₃⟩ := show N ≤ n ∧ N' ≤ n ∧ 3 ≤ n by omega
  obtain ⟨r,k,m,hr,hm,hkr,ha,hrm,hk,hmon,ht,hgap,hW⟩ := hN n h₁ d l v (by omega) hd hv
  refine ⟨r,k,m,hr,hm,hkr,ha,hrm,hk,hmon,ht,hgap,?_⟩
  intro h hne hh α β T γ hα hβ hT hγ S α' tag
  have ha' : d+(l+(n-d-l)) = n := by omega
  have hh' : h.degree < ((d+(l+(n-d-l)):ℕ) : WithBot ℕ) := by rwa [ha']
  have hS (b) (hb : b ∈ S) : 2*b ≤ d := by
    have := (mem_filter.mp hb).2
    omega
  let R := compactAxisKept K d S
  have hR : R = univ \ compactAxisBadSquare K d ((Nat.clog 2 n)^2) :=
    compact_axis_kept_eq K hl
  have hOK (D) (hD : D ∈ R) : D ∉ compactAxisBadSquare K d ((Nat.clog 2 n)^2) :=
    (mem_sdiff.mp (hR ▸ hD)).2
  have htrim := compact_axis_source_trim (a:=n-d-l) C (B+1) l α β T γ hh'
    (by omega) (by rwa [ha']) hα hβ hT hγ
  dsimp only at htrim
  rw [ha',← hR] at htrim
  have hrest := hW h hne hh R hOK (compactAxisCoupled h α' β tag) (by
    intro D _ A M hM
    exact (compact_axis_coupled_bounds C l α' β T γ hh' D A
      ((compact_axis_clip_norm _ _ α A.val).1.trans (hα A)) (hβ D) hT hγ).2 M hM)
  rw [← compact_axis_inserted_eq_signed _ _ _ _ _ _ hS,ha]
  exact compact_axis_three_errors (show 0 < qK K from Fintype.card_pos)
    h₃ _ _ _ htrim hrest

end
end SuperPolyChar2.Part63
