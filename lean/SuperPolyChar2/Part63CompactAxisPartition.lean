import SuperPolyChar2.Part63CompactAxisFar
import SuperPolyChar2.Part63S94SpliceChannels

/-!
# Exact three-region partition of the signed cofactor box

For every fixed x the true smooth compact support has the margin 1/x.
We first remove the whole long-axis region, then the part of the thin
Brun seam still present. All remaining indices lie below 11n/100 in
both coordinates. No condition is imposed on the overlap between the
two original estimates, and no estimate of a signed total is reused
for a selected subset.
-/
namespace SuperPolyChar2.Part63
open Polynomial Finset Filter Char2Chowla.Part27a1
open scoped Classical Topology
noncomputable section
attribute [local instance] fintypeMonicDegK

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {n : ℕ} {δ x : ℝ}

def compactAxisBox (δ : ℝ) (n : ℕ) : Finset (ℕ × ℕ) :=
  ((range (n+1)) ×ˢ (range (n+1))).filter fun p =>
    (p.1:ℝ) ≤ (1/2-δ)*n ∧ (p.2:ℝ) ≤ (1/2-δ)*n

def compactAxisBoxLow (δ : ℝ) (n : ℕ) :=
  (compactAxisBox δ n \ compactAxisFar δ n) \ compactBrunThinSeam δ n

def compactAxisBoxThin (δ : ℝ) (n : ℕ) :=
  (compactAxisBox δ n \ compactAxisFar δ n) ∩ compactBrunThinSeam δ n

def compactAxisPiece (x : ℝ) (n : ℕ) (h : K[X]) (S : Finset (ℕ × ℕ)) : ℝ :=
  (∑ p ∈ S, s86SmoothDegreeWeight x n p.1 * s86SmoothDegreeWeight x n p.2 *
    moveCofactorCell n h p.1 p.2) / s86MovingScale n h

theorem compactAxisBoxLow_small (hu : 1 ≤ Nat.clog 2 n)
    (hn : 300*(Nat.clog 2 n)^2 ≤ n) {p : ℕ × ℕ} (hp : p ∈ compactAxisBoxLow δ n) :
    100*p.1 ≤ 11*n ∧ 100*p.2 ≤ 11*n := by
  obtain ⟨hrem,hthin⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hb,hfar⟩ := Finset.mem_sdiff.mp hrem
  obtain ⟨hidx,ha,hb'⟩ := mem_filter.mp hb
  have hleft : p.1 < 3*(Nat.clog 2 n)^2+p.2 :=
    lt_of_not_ge fun h => hfar (mem_filter.mpr ⟨hidx,ha,hb',Or.inr h⟩)
  have hright : p.2 < 3*(Nat.clog 2 n)^2+p.1 :=
    lt_of_not_ge fun h => hfar (mem_filter.mpr ⟨hidx,ha,hb',Or.inl h⟩)
  have hh : (Nat.clog 2 n)^2 ≤ (Nat.clog 2 n)^4 :=
    Nat.pow_le_pow_right hu (by decide)
  have hlow : 10*p.1 < n ∨ 10*p.2 < n := by
    by_contra! hc
    exact hthin (mem_filter.mpr ⟨hidx,hc.1,hc.2,ha,hb',by omega,by omega⟩)
  omega

private theorem compact_axis_box_vanish (hx : 0 < x) (hn : 0 < n) {i : ℕ}
    (hi : ¬(i:ℝ) ≤ (1/2-1/x)*n) : s86SmoothDegreeWeight x n i = 0 := by
  apply s86SmoothDegreeWeight_zero_of_near
  rw [← le_div_iff₀ hx]
  have hi' : 1/2-1/x < (i:ℝ)/n :=
    (lt_div_iff₀ (by positivity)).mpr (lt_of_not_ge hi)
  linarith

theorem compact_axis_box_split (hx : 0 < x) (hn : 0 < n) {h : K[X]} (hd : h.degree < n) :
    movingGatedBracket n h
      (movingSmoothCofactor n (s86SmoothDegreeWeight x n))
      (movingSmoothCofactor n (s86SmoothDegreeWeight x n)) / s86MovingScale n h =
    compactAxisPiece x n h (compactAxisBoxLow (1/x) n) +
    compactAxisPiece x n h (compactAxisBoxThin (1/x) n) +
    compactAxisPiece x n h (compactAxisFar (1/x) n) := by
  let f := fun p : ℕ × ℕ => s86SmoothDegreeWeight x n p.1 *
    s86SmoothDegreeWeight x n p.2 * moveCofactorCell n h p.1 p.2
  let B := compactAxisBox (1/x) n
  let F := compactAxisFar (1/x) n
  let T := compactBrunThinSeam (1/x) n
  have hF : F ⊆ B := by
    intro p hp
    obtain ⟨hidx,ha,hb,_⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hidx,ha,hb⟩
  have hcut : (∑ p ∈ (range (n+1)) ×ˢ (range (n+1)), f p) = ∑ p ∈ B, f p := by
    refine (sum_subset (filter_subset _ _) ?_).symm
    intro p hp hout
    by_cases hi : (p.1:ℝ) ≤ (1/2-1/x)*n
    · have hj : ¬(p.2:ℝ) ≤ (1/2-1/x)*n := fun hj => hout (mem_filter.mpr ⟨hp,hi,hj⟩)
      simp only [f,compact_axis_box_vanish hx hn hj,mul_zero,zero_mul]
    · simp only [f,compact_axis_box_vanish hx hn hi,zero_mul]
  rw [s94_cofactor_cells_expansion n hd]
  unfold compactAxisPiece
  rw [← add_div,← add_div]
  apply congrArg (fun y => y / s86MovingScale n h)
  calc
    _ = ∑ p ∈ B, f p := by rw [← hcut, sum_product]
    _ = (∑ p ∈ B \ F, f p) + ∑ p ∈ F, f p := (sum_sdiff hF).symm
    _ = _ := by
      have ht : (B \ F) ∩ T ⊆ B \ F := inter_subset_left
      have he : (B \ F) \ ((B \ F) ∩ T) = (B \ F) \ T := by ext i; simp only [Finset.mem_sdiff,Finset.mem_inter]; tauto
      have hs := sum_sdiff (f:=f) ht
      rw [he] at hs
      exact congrArg (fun y => y + ∑ p ∈ F, f p) hs.symm

/-- Direct finite estimate for the part inside the 11/100 box.
The input is a bound for actual μ cofactor cells, not for a majorant
that forgets either sign. -/
theorem compact_axis_box_low_explicit (x : ℝ) (hn : 1 ≤ n)
    (hu : 1 ≤ Nat.clog 2 n) (hl : 300*(Nat.clog 2 n)^2 ≤ n)
    {h : K[X]} (hh : MovingPrimePower.Admissible n h)
    (hcell : ∀ i j : ℕ, 100*i ≤ 11*n → 100*j ≤ 11*n →
      |moveCofactorCell n h i j / (qK K:ℝ)^n| * (n:ℝ)^5 ≤ 1) :
    |compactAxisPiece x n h (compactAxisBoxLow δ n)| ≤ 36/(n:ℝ) := by
  let S := compactAxisBoxLow δ n
  let w := s86SmoothDegreeWeight x n
  let f := fun p : ℕ × ℕ => w p.1*w p.2*(moveCofactorCell n h p.1 p.2 / (qK K:ℝ)^n)
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hsmall (p : ℕ × ℕ) (hp : p ∈ S) : |f p| ≤ (n:ℝ)^2*(1/(n:ℝ)^5) := by
    obtain ⟨hi,hj⟩ := compactAxisBoxLow_small hu hl hp
    have hw (d : ℕ) : w d ≤ n :=
      (s94_smooth_weight_le_half x n d).trans (by linarith [hn0])
    unfold f
    rw [abs_mul,abs_of_nonneg
      (mul_nonneg (s94_smooth_weight_nonneg x n p.1) (s94_smooth_weight_nonneg x n p.2)),
      pow_two]
    exact mul_le_mul (mul_le_mul (hw _) (hw _) (s94_smooth_weight_nonneg x n p.2) hn0.le)
      ((le_div_iff₀ (by positivity)).mpr (hcell _ _ hi hj)) (abs_nonneg _) (by positivity)
  have hcard : (S.card:ℝ) ≤ (2*n:ℝ)^2 := by
    have hsub : S ⊆ ((range (n+1)) ×ˢ (range (n+1))) :=
      fun _ hp => (mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).1).1
    have hc := card_le_card hsub
    rw [card_product,card_range,← sq] at hc
    exact_mod_cast hc.trans (Nat.pow_le_pow_left (by omega : n+1 ≤ 2*n) 2)
  have hl' := movingSingular_ge_ninth hh.2.2
  have hp : 0 < movingSingular h := lt_of_lt_of_le (by norm_num) hl'
  rw [compactAxisPiece,s86MovingScale,← div_div,abs_div,abs_of_pos hp,div_le_iff₀ hp,sum_div]
  simp only [mul_div_assoc (_ * _ : ℝ)]
  calc
    _ ≤ ∑ p ∈ S, |f p| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ S, (n:ℝ)^2*(1/(n:ℝ)^5) := sum_le_sum hsmall
    _ ≤ (2*n:ℝ)^2*((n:ℝ)^2*(1/(n:ℝ)^5)) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 4/(n:ℝ) := by field_simp; ring
    _ ≤ _ := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) hn0.le

/-- Reassembly on the actual cofactor terms. Only the two indicated
estimates (low box and Brun seam) are supplied separately here. -/
theorem compact_axis_box_glue
    (hlow : ∀ᶠ n : ℕ in atTop, ∀ h : K[X], h ≠ 0 → h.degree < n →
      ∀ i j : ℕ, 100*i ≤ 11*n → 100*j ≤ 11*n →
      |moveCofactorCell n h i j / (qK K:ℝ)^n| * (n:ℝ)^5 ≤ 1)
    (hthin : ∀ δ ε : ℝ, 0 < δ → 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ h : K[X], MovingPrimePower.Admissible n h →
      ∀ S ⊆ compactBrunThinSeam δ n, ∀ x : ℝ, |compactAxisPiece x n h S| < ε) :
    S94Splice.SignedBoxActualLimit K := by
  intro x hx ε hε
  have hx' : 0 < x := by linarith
  have hδ : 0 < 1/x := by positivity
  have hε' : 0 < ε/3 := by positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (36/(ε/3))
  filter_upwards [compactAxisFar_smooth_uniform (K:=K) hδ hε',hlow,hthin _ _ hδ hε',
    eventually_ge_atTop N,compactBrun_clog_budget] with n hf hl ht hn hu
  intro h hh
  obtain ⟨hn₁,hu,_,hpow⟩ := hu
  have hu' : 1 ≤ Nat.clog 2 n := by omega
  have hb : 300*(Nat.clog 2 n)^2 ≤ n := by
    have hsq := Nat.pow_le_pow_right hu' (by decide : 3 ≤ 7)
    rw [show (Nat.clog 2 n)^3 = (Nat.clog 2 n)^2 * Nat.clog 2 n from pow_succ _ _] at hsq
    have hten := Nat.mul_le_mul_left ((Nat.clog 2 n)^2) (show 10 ≤ Nat.clog 2 n by omega)
    omega
  have hlow' : |compactAxisPiece x n h (compactAxisBoxLow (1/x) n)| < ε/3 := by
    refine lt_of_le_of_lt (compact_axis_box_low_explicit x hn₁ hu' hb hh (hl h hh.1 hh.2.1)) ?_
    rw [div_lt_iff₀ (show (0:ℝ) < n by exact_mod_cast hn₁),mul_comm]
    exact (div_lt_iff₀ hε').mp (hN.trans_le (Nat.cast_le.mpr hn))
  have hthin' : |compactAxisPiece x n h (compactAxisBoxThin (1/x) n)| < ε/3 :=
    ht h hh _ inter_subset_right x
  have hfar' : |compactAxisPiece x n h (compactAxisFar (1/x) n)| < ε/3 :=
    hf h hh _ (Subset.refl _) x
  have hscale : 0 < s86MovingScale n h := by
    have hh' := movingSingular_ge_ninth hh.2.2
    have hm : 0 < movingSingular h := by linarith
    have hq : 0 < (qK K:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K))
    exact mul_pos (pow_pos hq _) hm
  rw [← abs_of_pos hscale,← abs_div,compact_axis_box_split hx' hn₁ hh.2.1]
  refine lt_of_le_of_lt (abs_add_le _ _) ?_
  refine lt_of_le_of_lt (add_le_add (abs_add_le _ _) le_rfl) ?_
  linarith only [hlow',hthin',hfar']

end
end SuperPolyChar2.Part63
