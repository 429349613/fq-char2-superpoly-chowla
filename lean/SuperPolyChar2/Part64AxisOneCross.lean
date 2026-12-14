import SuperPolyChar2.Part64AxisOneCoupled
import SuperPolyChar2.Part64AxisOneDiagonal
import SuperPolyChar2.Part63CompactAxisCross

/-! Orientation 1: the actual source error and diagonal are paid
before the one-sided, signed distinct-Q bound is applied. -/
namespace SuperPolyChar2.Part64
open Polynomial Finset Char2Chowla.Part27a1 Part36b1b Part63
open scoped Classical
noncomputable section
attribute [local instance] fintypeMonicDegK
variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {J : ℕ}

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


set_option maxHeartbeats 1300000 in
theorem axisOne_offdiagonal_uniform (K : Type*) [Field K] [Fintype K] [CharP K 2]
    {J : ℕ} (hJ : 0 < J) (C B : ℕ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ d l v : ℕ,
    3*(Nat.clog 2 n)^2+l ≤ d → 68*n ≤ J*(n-2*d) → J*v ≤ n →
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
    let p := 2*compactAxisAlphaCut (B+3) (2*C+2) C
    let tag := compactAxisTag T γ
    let L := compactAxisSourceSum h (univ : Finset (MonicDegK K d)) l (n+1-d-l)
          (compactAxisCoupled h α β tag) / (qK K:ℂ)^(n+1)
    let X := compactAxisSignedCross ρ S d l (n+1-d-l) r β tag h
    (‖L‖ * (n:ℝ)^B)^2 ≤ 6/(n:ℝ)^2 + 4*(n:ℝ)^(2*(B+p))*X ∧
      (X ≤ 1/(n:ℝ)^(2*(B+p)+2) → ‖L‖ * (n:ℝ)^B ≤ 1) := by
  let p := 2*compactAxisAlphaCut (B+3) (2*C+2) C
  let A := 2*(B+p)+2
  obtain ⟨N,hN⟩ := axisOne_coupled_uniform K hJ C (B+1)
  let N' := 2^(11+J+6*J+2*compactAxisLiftExponent (2*C+2)+A)
  refine ⟨max N (max N' (max (qK K) 4)),?_⟩
  intro n hn d l v hl hd hv z
  obtain ⟨h₁,h₂₃⟩ := max_le_iff.mp hn
  obtain ⟨h₂,hq4⟩ := max_le_iff.mp h₂₃
  obtain ⟨hqN,h₃⟩ := max_le_iff.mp hq4
  obtain ⟨r,k,m,hr,hm,hkr,ha,hrm,hk,hmon,ht,hgap,hW⟩ := hN n h₁ d l v
    ((Nat.add_le_add_right (Nat.mul_le_mul_right _ (by decide : 2 ≤ 3)) l).trans hl) hd hv
  refine ⟨r,k,m,hr,hm,hkr,ha,hrm,hk,hmon,ht,hgap,?_⟩
  intro h hh α β T γ hα hβ hT hγ S p' tag L X
  let ρ := witnessDegree J (d+r+v)
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast h₃
  have hn0 : (0:ℝ) < n := (by norm_num : (0:ℝ) < 4).trans_le hn'
  have hp : 0 < r := (Nat.zero_le _).trans_lt ((hgap ⟨0,hJ⟩).2.2.2)
  have hρ (i : Fin J) : r < 2*(J*ρ i) ∧ 2*ρ i < r := by
    obtain ⟨_,H,_,H'⟩ := hgap i
    exact ⟨((Nat.le_add_left r d).trans (Nat.le_add_right _ v)).trans_lt H,H'⟩
  have hS (b) (hb : b ∈ S) : b ≤ (Nat.clog 2 n)^2 :=
    Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hb).1)
  have hdiag := axisOne_diag_coupled ρ S β T γ h C A hJ hh hk hp
    (by have := (hgap ⟨0,hJ⟩).2.2.1; omega) hr ha h₂ hqN hρ hS hl hβ hT hγ
  let p₀ := compactAxisAlphaCut (B+3) (2*C+2) C
  let α' := compactAxisAlphaClip (n+1) p₀ α
  let Y := compactSignedW ρ S d l (n+1-d-l) r α' β tag h
  have herr : ‖L-Y‖ * (n:ℝ)^(B+1) ≤ 1 := hW h hh α β T γ hα hβ hT hγ
  have hw := compact_axis_block_cauchy_split ρ S d l (n+1-d-l) r α' β tag h
    (fun _ hb => (mem_filter.mp hb).2) hp (pow_nonneg hn0.le p)
    (fun j _ => ((compact_axis_clip_norm (n+1) p₀ α j).2).trans (by
      have hpow : (↑(n+1:ℕ):ℝ)≤(n:ℝ)^2 := by push_cast; nlinarith
      change (↑(n+1:ℕ):ℝ)^p₀ ≤ (n:ℝ)^(2*p₀)
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) hpow _))
  have H : (‖L‖ * (n:ℝ)^B)^2 ≤ 6/(n:ℝ)^2 + 4*(n:ℝ)^(2*(B+p))*X :=
    compact_cross_pay (B:=B) (p:=p) (X:=X) (D:=∑ i ∈ compactAxisBlocks K S l (n+1-d-l) r,
      compactBlockWeight K d l (n+1-d-l) r i.1 * compactBlockDiag ρ d β tag h i) hn0 L Y herr hw hdiag
  exact ⟨H,compact_axis_signed_cross_sufficient (B:=B) (p:=p) (X:=X) hn' L H⟩

end
end SuperPolyChar2.Part64
