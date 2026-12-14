import SuperPolyChar2.Part63CompactAxisCoupled
import SuperPolyChar2.Part63CompactAxisDiagonal

/-!
# The only surviving compact block term is off-diagonal

The coefficient clipping, two short labels, square part, density,
and diagonal are paid before the signed remainder is exposed. No sign
condition on that remainder is used. It is crucial that the diagonal
and cross sums are over the same original blocks.
-/
namespace SuperPolyChar2.Part63
open Polynomial Finset Char2Chowla.Part27a1 Part36b1b
open scoped Classical
noncomputable section
attribute [local instance] fintypeMonicDegK

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {J : ℕ}

/-- Total *signed* mass; neither the inner products nor the blocks are
replaced by their absolute values. -/
def compactAxisSignedCross (ρ : Fin J → ℕ) (S : Finset ℕ) (d l a r : ℕ)
    (β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ) (h : K[X]) : ℝ :=
  ∑ i ∈ compactAxisBlocks K S l a r, compactBlockWeight K d l a r i.1 *
    compactBlockCross ρ d β tag h i

private theorem compact_cross_pay {B p : ℕ} {n D X : ℝ}
    (hn : 0 < n) (z w : ℂ)
    (hzw : ‖z-w‖ * n^(B+1) ≤ 1)
    (hw : ‖w‖^2 ≤ 2*(n^p)^2*(D+X))
    (hd : D ≤ 1/n^(2*(B+p)+2)) :
    (‖z‖ * n^B)^2 ≤ 6/n^2 + 4*n^(2*(B+p))*X := by
  have he : ‖z-w‖^2*(n^B)^2 ≤ 1/n^2 := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [← mul_pow,← mul_pow,mul_assoc,← pow_succ]
    exact (pow_le_pow_left₀ (by positivity) hzw 2).trans_eq (one_pow _)
  have hdiag : n^(2*(B+p))*D ≤ 1/n^2 := by
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity),pow_add] at hd
    rwa [mul_comm (n^(2*(B+p))),mul_assoc]
  have h₁ : ‖z‖^2 ≤ 2*‖z-w‖^2+2*‖w‖^2 := by
    have htri : ‖z‖ ≤ ‖z-w‖+‖w‖ := by
      simpa using norm_add_le (z-w) w
    have h₁ := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith only [h₁,sq_nonneg (‖z-w‖-‖w‖)]
  have hpow : n^(2*(B+p)) = (n^B)^2*(n^p)^2 := by
    rw [Nat.mul_comm 2,pow_mul,pow_add,mul_pow]
  calc
    (‖z‖*n^B)^2 = ‖z‖^2*(n^B)^2 := mul_pow _ _ _
    _ ≤ (2*‖z-w‖^2+2*(2*(n^p)^2*(D+X)))*(n^B)^2 :=
      mul_le_mul_of_nonneg_right (h₁.trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hw (by norm_num)))) (sq_nonneg _)
    _ = 2*(‖z-w‖^2*(n^B)^2)+4*(n^(2*(B+p))*D)+4*n^(2*(B+p))*X := by
      rw [hpow]
      ring
    _ ≤ 2*(1/n^2)+4*(1/n^2)+4*n^(2*(B+p))*X :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left he (by norm_num))
        (mul_le_mul_of_nonneg_left hdiag (by norm_num))) le_rfl
    _ = _ := by ring

/-- A one-sided estimate on the signed cross mass suffices, without
termwise absolute values. -/
theorem compact_axis_signed_cross_sufficient {B p : ℕ} {n X : ℝ} (hn : 4 ≤ n) (z : ℂ)
    (hz : (‖z‖ * n^B)^2 ≤ 6/n^2 + 4*n^(2*(B+p))*X)
    (hX : X ≤ 1/n^(2*(B+p)+2)) : ‖z‖ * n^B ≤ 1 := by
  have hn' : 0 < n := by linarith
  have hcross : n^(2*(B+p))*X ≤ 1/n^2 := by
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity),pow_add] at hX
    rwa [mul_comm (n^(2*(B+p))),mul_assoc]
  refine le_of_sq_le_sq (hz.trans ?_) zero_le_one
  rw [one_pow,mul_assoc]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hcross (by norm_num))).trans ?_
  rw [← mul_div_assoc,← add_div,div_le_iff₀ (by positivity)]
  nlinarith

set_option maxHeartbeats 950000 in
/-- Actual normalized source, with no unevaluated diagonal or Hayes
input. Only the signed, distinct Q-pairs are still present. -/
theorem compact_axis_offdiagonal_uniform (K : Type*) [Field K] [Fintype K] [CharP K 2]
    {J : ℕ} (hJ : 0 < J) (C B : ℕ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ d l v : ℕ,
    3*(Nat.clog 2 n)^2+l ≤ d → 68*n ≤ J*(n-2*d) → J*v ≤ n →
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
    let p := compactAxisAlphaCut (B+1+1) (2*C+2) C
    let tag := compactAxisTag T γ
    let L := compactAxisSourceSum h (univ : Finset (MonicDegK K d)) l (n-d-l)
          (compactAxisCoupled h α β tag) / (qK K:ℂ)^n
    let X := compactAxisSignedCross ρ S d l (n-d-l) r β tag h
    (‖L‖ * (n:ℝ)^B)^2 ≤ 6/(n:ℝ)^2 + 4*(n:ℝ)^(2*(B+p))*X ∧
      (X ≤ 1/(n:ℝ)^(2*(B+p)+2) → ‖L‖ * (n:ℝ)^B ≤ 1) := by
  let p := compactAxisAlphaCut (B+1+1) (2*C+2) C
  let A := 2*(B+p)+2
  obtain ⟨N,hN⟩ := compact_axis_coupled_uniform K hJ C (B+1)
  let N' := 2^(10+J+6*J+2*compactAxisLiftExponent (2*C+2)+A)
  refine ⟨max N (max N' 4),?_⟩
  intro n hn d l v hl hd hv z
  obtain ⟨h₁,h₂₃⟩ := max_le_iff.mp hn
  obtain ⟨h₂,h₃⟩ := max_le_iff.mp h₂₃
  obtain ⟨r,k,m,hr,hm,hkr,ha,hrm,hk,hmon,ht,hgap,hW⟩ := hN n h₁ d l v
    ((Nat.add_le_add_right (Nat.mul_le_mul_right _ (by decide : 2 ≤ 3)) l).trans hl) hd hv
  refine ⟨r,k,m,hr,hm,hkr,ha,hrm,hk,hmon,ht,hgap,?_⟩
  intro h hne hh α β T γ hα hβ hT hγ S p' tag L X
  let ρ := witnessDegree J (d+r+v)
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast h₃
  have hn0 : (0:ℝ) < n := (by norm_num : (0:ℝ) < 4).trans_le hn'
  have hp : 0 < r := (Nat.zero_le _).trans_lt ((hgap ⟨0,hJ⟩).2.2.2)
  have hρ (i : Fin J) : r < 2*(J*ρ i) ∧ 2*ρ i < r := by
    obtain ⟨_,H,_,H'⟩ := hgap i
    exact ⟨((Nat.le_add_left r d).trans (Nat.le_add_right _ v)).trans_lt H,H'⟩
  have hS (b) (hb : b ∈ S) : b ≤ (Nat.clog 2 n)^2 :=
    Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hb).1)
  have hdiag := compact_axis_diag_coupled ρ S β T γ h C A hJ hh hk hp
    ((Nat.le_add_right r (2*m)).trans_eq hrm) hr ha h₂ hρ hS hl hβ hT hγ
  let α' := compactAxisAlphaClip n p α
  let Y := compactSignedW ρ S d l (n-d-l) r α' β tag h
  have herr : ‖L-Y‖ * (n:ℝ)^(B+1) ≤ 1 := hW h hne hh α β T γ hα hβ hT hγ
  have hw := compact_axis_block_cauchy_split ρ S d l (n-d-l) r α' β tag h
    (fun _ hb => (mem_filter.mp hb).2) hp (pow_nonneg hn0.le p)
    (fun j _ => (compact_axis_clip_norm n p α j).2)
  have H : (‖L‖ * (n:ℝ)^B)^2 ≤ 6/(n:ℝ)^2 + 4*(n:ℝ)^(2*(B+p))*X :=
    compact_cross_pay (B:=B) (p:=p) (X:=X) (D:=∑ i ∈ compactAxisBlocks K S l (n-d-l) r,
      compactBlockWeight K d l (n-d-l) r i.1 * compactBlockDiag ρ d β tag h i) hn0 L Y herr hw hdiag
  exact ⟨H,compact_axis_signed_cross_sufficient (B:=B) (p:=p) (X:=X) hn' L H⟩

end
end SuperPolyChar2.Part63
