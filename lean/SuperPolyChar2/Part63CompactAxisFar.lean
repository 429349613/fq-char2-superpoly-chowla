import SuperPolyChar2.Part63CompactAxisEndpoint
import SuperPolyChar2.Part63CompactAxisBrunTags
import SuperPolyChar2.Part63CompactBrunLimit

/-!
# Ordered and reflected off-diagonal Γ cells in the moving compact box

The gate is originally 1_{(h,X)=1} on the first argument X. For the
reverse order, translation X ↦ X+h swaps both arguments and preserves
the gate in characteristic two. The sign in a Γ cell belongs to the
cofactor; the single tag E=1 uses no shifted support condition.
-/
namespace SuperPolyChar2.Part63
open Polynomial Finset Filter Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical Topology
noncomputable section
attribute [local instance] fintypeMonicDegK

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- The actual cell, not two independent rows or an absolute majorant. -/
theorem compact_axis_far_shape {h : K[X]} {d l n : ℕ}
    (hd : h.degree < n) (hle : d+l ≤ n) :
    CompactBrunAxisShape n h d l 0 (moveCofactorCell n h d l) := by
  have he : moveCofactorCell n h d l =
      movingGatedBracket n h (compactBrunPlain d) (compactBrunPlain l) := by
    unfold moveCofactorCell movingGatedBracket compactBrunPlain
    refine sum_congr rfl fun F _ => ?_
    have hG : (F.val+h).Monic ∧ (F.val+h).natDegree = n := (monicMovingShift hd F).property
    rw [compactBrunRow_mu F.property.1 F.property.2 (by omega : d ≤ n),
      compactBrunRow_mu hG.1 hG.2 (by omega : l ≤ n)]
  rw [he]
  exact compact_axis_plain_shape hd hle

/-- Uniformly in the moving shift, one ordered far cell has arbitrary
negative-power saving, with no average over either degree. -/
theorem compact_axis_far_power {δ : ℝ} (hδ : 0 < δ) (B : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ h : K[X], h ≠ 0 → h.degree < n →
      ∀ d l : ℕ, (d:ℝ) ≤ (1/2-δ)*n → 3*(Nat.clog 2 n)^2+l ≤ d →
      |moveCofactorCell n h d l / (qK K:ℝ)^n| * (n:ℝ)^B ≤ 1 := by
  obtain ⟨σ,hσ,N,hN⟩ := compact_axis_long_delta K hδ 2 B
  obtain ⟨N',hN'⟩ := exists_nat_ge (1/σ)
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop N'] with n hn hn'
  intro h hne hh d l hd hgap
  have hz : (0:ℝ)+1 ≤ σ*n := by
    rw [zero_add,mul_comm]
    exact (div_le_iff₀ hσ).mp (hN'.trans (Nat.cast_le.mpr hn'))
  have hle : d+l ≤ n := by
    have h₂ : 2*d ≤ n := by
      exact_mod_cast (show 2*(d:ℝ) ≤ n by
        nlinarith [mul_nonneg hδ.le (Nat.cast_nonneg (α:=ℝ) n)])
    omega
  obtain ⟨α,β,L,γ,hα,hβ,hL,hγ,hb⟩ := compact_axis_far_shape hh hle
  have hcert := hN n hn d l 0 hgap hd (by simpa using hz) h hne hh α β L γ hα hβ hL hγ
  rw [abs_div,abs_of_nonneg (by positivity : 0 ≤ (qK K:ℝ)^n),← Real.norm_eq_abs,
    ← Complex.norm_real,hb]
  rw [norm_div,norm_pow,Complex.norm_natCast] at hcert
  exact hcert

/-- Either orientation of the large mismatch, including the axes with a
small index. A lower cutoff on min(i,j) is not needed. -/
def compactAxisFar (δ : ℝ) (n : ℕ) : Finset (ℕ × ℕ) :=
  ((range (n+1)) ×ˢ (range (n+1))).filter fun p =>
    (p.1:ℝ) ≤ (1/2-δ)*n ∧ (p.2:ℝ) ≤ (1/2-δ)*n ∧
      (3*(Nat.clog 2 n)^2+p.1 ≤ p.2 ∨ 3*(Nat.clog 2 n)^2+p.2 ≤ p.1)

/-- Summation at the square normalization needed for the genuine compact
weights. Applied here with B=5: n²⋅(n+1)²/n⁵ ≤ 4/n. -/
theorem compactAxisFar_uniform {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ h : K[X], h ≠ 0 → h.degree < n →
      ∀ S ⊆ compactAxisFar δ n,
        (n:ℝ)^2 * (∑ p ∈ S, |moveCofactorCell n h p.1 p.2 / (qK K:ℝ)^n|) < ε := by
  obtain ⟨b,hb⟩ := exists_nat_gt (4/ε)
  filter_upwards [compact_axis_far_power (K:=K) hδ 5,
    eventually_ge_atTop b, eventually_ge_atTop 1] with n hv hn hn₁
  intro h hne hd S hS
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn₁
  have hn0 : (0:ℝ) < n := zero_lt_one.trans_le hn'
  have hε' : 4/(n:ℝ) < ε := by
    rw [div_lt_iff₀ hn0,mul_comm]
    exact (div_lt_iff₀ hε).mp (hb.trans_le (Nat.cast_le.mpr hn))
  let A := fun p : ℕ × ℕ => |moveCofactorCell n h p.1 p.2 / (qK K:ℝ)^n|
  have hcell (p) (hp : p ∈ S) : A p ≤ 1/(n:ℝ)^5 := by
    rw [le_div_iff₀ (by positivity)]
    obtain ⟨hl,hr,hgap⟩ := (mem_filter.mp (hS hp)).2
    rcases hgap with hleft|hright
    · unfold A moveCofactorCell
      rw [movingGatedBracket_comm hd]
      exact hv h hne hd p.2 p.1 hr hleft
    · exact hv h hne hd p.1 p.2 hl hright
  have hcard : (S.card:ℝ) ≤ (2*n:ℝ)^2 := by
    have hsub : S ⊆ ((range (n+1)) ×ˢ (range (n+1))) :=
      fun _ hp => (mem_filter.mp (hS hp)).1
    have hc := card_le_card hsub
    rw [card_product,card_range,← sq] at hc
    exact_mod_cast hc.trans (Nat.pow_le_pow_left (by omega : n+1 ≤ 2*n) 2)
  refine lt_of_le_of_lt ?_ hε'
  calc
    _ ≤ (n:ℝ)^2 * ∑ _ ∈ S, 1/(n:ℝ)^5 :=
      mul_le_mul_of_nonneg_left (sum_le_sum hcell) (sq_nonneg _)
    _ ≤ (n:ℝ)^2 * ((2*n:ℝ)^2 * (1/(n:ℝ)^5)) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard (by positivity))
        (sq_nonneg _)
    _ = 4/(n:ℝ) := by field_simp; ring

/-- Uniformly after actual smooth weights and singular normalization. -/
theorem compactAxisFar_smooth_uniform {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ h : K[X], MovingPrimePower.Admissible n h →
      ∀ S ⊆ compactAxisFar δ n, ∀ x : ℝ,
      |(∑ p ∈ S, s86SmoothDegreeWeight x n p.1 * s86SmoothDegreeWeight x n p.2 *
        moveCofactorCell n h p.1 p.2) / ((qK K:ℝ)^n * movingSingular h)| < ε := by
  filter_upwards [compactAxisFar_uniform (K:=K) hδ (by positivity : 0 < ε/9)] with n hn
  intro h hh S hS x
  have hb := hn h hh.1 hh.2.1 S hS
  have hl := movingSingular_ge_ninth hh.2.2
  have hp : 0 < movingSingular h := lt_of_lt_of_le (by norm_num) hl
  let A (p : ℕ × ℕ) := moveCofactorCell n h p.1 p.2 / (qK K:ℝ)^n
  let w := s86SmoothDegreeWeight x n
  rw [← div_div,abs_div,abs_of_pos hp,div_lt_iff₀ hp,sum_div]
  simp only [mul_div_assoc (_ * _ : ℝ)]
  calc
    _ ≤ ∑ p ∈ S, |w p.1 * w p.2 * A p| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ S, (n:ℝ)^2 * |A p| := by
      refine sum_le_sum fun p _ => ?_
      have hw (d : ℕ) : w d ≤ n :=
        (s94_smooth_weight_le_half x n d).trans (by linarith [Nat.cast_nonneg (α := ℝ) n])
      rw [abs_mul,abs_of_nonneg (mul_nonneg (s94_smooth_weight_nonneg x n p.1)
        (s94_smooth_weight_nonneg x n p.2)),pow_two]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hw _) (hw _)
        (s94_smooth_weight_nonneg x n p.2) (by positivity)) (abs_nonneg _)
    _ = (n:ℝ)^2 * ∑ p ∈ S, |A p| := (mul_sum ..).symm
    _ < ε/9 := hb
    _ ≤ ε * movingSingular h := by nlinarith

end
end SuperPolyChar2.Part63
