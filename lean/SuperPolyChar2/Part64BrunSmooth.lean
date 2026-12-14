import SuperPolyChar2.Part64BrunReindex
import SuperPolyChar2.Part63S94SmoothVariation
import SuperPolyChar2.Part63CompactBrunLimit

/-! Actual two smooth degree weights, with separate scales n−1 and n. -/
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter Part63 Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical Topology
noncomputable section
attribute [local instance] fintypeMonicDegK
variable {K : Type*} [Field K] [Fintype K]

private theorem goldbach_brun_ite_sum {ι : Type*} (S : Finset ι) (p : Prop) [Decidable p]
    (a : ι → ℝ) : (if p then ∑ x ∈ S,a x else 0) = ∑ x ∈ S, if p then a x else 0 := by
  by_cases hp : p <;> simp [hp]

set_option maxHeartbeats 600000 in
/-- A finite identity for arbitrary two weights. No symmetry of the
unequal-degree layers or assumption on the target is used. -/
theorem goldbach_cofactor_expansion (n : ℕ) (H : K[X]) (a b : ℕ → ℝ) :
    goldbachGatedBracket n H (movingSmoothCofactor (n-1) a) (movingSmoothCofactor n b) =
      ∑ d ∈ range (n-1+1), ∑ e ∈ range (n+1), a d*b e*goldbachCofactorCell n H d e := by
  unfold goldbachCofactorCell goldbachGatedBracket movingGatedBracket movingSmoothCofactor
  simp only [sum_mul,mul_sum,goldbach_brun_ite_sum]
  rw [sum_comm (s:=(univ : Finset (MonicDegK K (n-1)))) (t:=range (n+1))]
  simp_rw [sum_comm (s:=(univ : Finset (MonicDegK K (n-1)))) (t:=range (n-1+1))]
  rw [sum_comm (s:=range (n+1)) (t:=range (n-1+1))]
  refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => sum_congr rfl fun F _ => ?_
  by_cases h : IsCoprime H F.val
  · simp only [h,ite_true]
    ring
  · simp [h]

def goldbachSmoothCofactorBox (x : ℝ) (n : ℕ) (H : K[X]) : ℝ :=
  goldbachGatedBracket n H (movingSmoothCofactor (n-1) (s86SmoothDegreeWeight x (n-1)))
    (movingSmoothCofactor n (s86SmoothDegreeWeight x n))

def GoldbachSignedBoxLimit (K : Type*) [Field K] [Fintype K] [CharP K 2] : Prop :=
  ∀ x : ℝ, 20000 < x → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∀ H : K[X], Admissible n H → |goldbachSmoothCofactorBox x n H| / scale n H < ε

theorem goldbach_smooth_cofactor_cells (x : ℝ) (n : ℕ) (H : K[X]) :
    goldbachSmoothCofactorBox x n H =
      ∑ d ∈ range (n-1+1), ∑ e ∈ range (n+1),
        s86SmoothDegreeWeight x (n-1) d * s86SmoothDegreeWeight x n e *
          goldbachCofactorCell n H d e :=
  goldbach_cofactor_expansion n H _ _

/-- Support before choosing an orientation: each coordinate has its own
cutoff with the same margin. -/
def goldbachActiveBox (δ : ℝ) (n : ℕ) : Finset (ℕ × ℕ) :=
  ((range n) ×ˢ (range (n+1))).filter fun p =>
    (p.1:ℝ) ≤ (1/2-δ)*((n-1:ℕ):ℝ) ∧ (p.2:ℝ) ≤ (1/2-δ)*(n:ℝ)

def goldbachBoxOne (δ : ℝ) (n : ℕ) : Finset (ℕ × ℕ) :=
  (goldbachActiveBox δ n).filter fun p => p.2 + 6*(Nat.clog 2 n)^4 ≤ p.1

def goldbachBoxTwo (δ : ℝ) (n : ℕ) : Finset (ℕ × ℕ) :=
  (goldbachActiveBox δ n \ goldbachBoxOne δ n).filter fun p => p.1 + 6*(Nat.clog 2 n)^4 ≤ p.2

def goldbachBoxMiddle (δ : ℝ) (n : ℕ) : Finset (ℕ × ℕ) :=
  (goldbachActiveBox δ n \ goldbachBoxOne δ n) \ goldbachBoxTwo δ n

def goldbachBoxThin (δ : ℝ) (n : ℕ) : Finset (ℕ × ℕ) :=
  goldbachBoxMiddle δ n ∩ goldbachThinSeam δ n

def goldbachBoxLow (δ : ℝ) (n : ℕ) : Finset (ℕ × ℕ) :=
  goldbachBoxMiddle δ n \ goldbachThinSeam δ n

def goldbachBoxPiece [CharP K 2] (x : ℝ) (n : ℕ) (H : K[X]) (S : Finset (ℕ × ℕ)) : ℝ :=
  (∑ p ∈ S, s86SmoothDegreeWeight x (n-1) p.1 *
    s86SmoothDegreeWeight x n p.2 * goldbachCofactorCell n H p.1 p.2) / scale n H

theorem goldbach_boxOne_mem {δ : ℝ} {n : ℕ} {p : ℕ × ℕ} (hp : p ∈ goldbachBoxOne δ n) :
    (p.1:ℝ) ≤ (1/2-δ)*((n-1:ℕ):ℝ) ∧ p.2+6*(Nat.clog 2 n)^4 ≤ p.1 :=
  ⟨(mem_filter.mp (mem_filter.mp hp).1).2.1,(mem_filter.mp hp).2⟩

theorem goldbach_boxTwo_mem {δ : ℝ} {n : ℕ} {p : ℕ × ℕ} (hp : p ∈ goldbachBoxTwo δ n) :
    (p.2:ℝ) ≤ (1/2-δ)*(n:ℝ) ∧ p.1+6*(Nat.clog 2 n)^4 ≤ p.2 :=
  ⟨(mem_filter.mp (Finset.mem_sdiff.mp (mem_filter.mp hp).1).1).2.2,(mem_filter.mp hp).2⟩

theorem goldbach_boxLow_mem {δ : ℝ} {n : ℕ} (hn : 600*(Nat.clog 2 n)^4 ≤ n)
    {p : ℕ × ℕ} (hp : p ∈ goldbachBoxLow δ n) : 100*p.1 ≤ 11*n ∧ 100*p.2 ≤ 11*n := by
  obtain ⟨hmid,hthin⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hrem,hout₂⟩ := Finset.mem_sdiff.mp hmid
  obtain ⟨hb,hout₁⟩ := Finset.mem_sdiff.mp hrem
  obtain ⟨hidx,ha,hb'⟩ := mem_filter.mp hb
  have hleft : p.1 < p.2+6*(Nat.clog 2 n)^4 :=
    lt_of_not_ge fun h => hout₁ (mem_filter.mpr ⟨hb,h⟩)
  have hright : p.2 < p.1+6*(Nat.clog 2 n)^4 :=
    lt_of_not_ge fun h => hout₂ (mem_filter.mpr ⟨hrem,h⟩)
  have hlow : 10*p.1 < n ∨ 10*p.2 < n := by
    by_contra! hc
    exact hthin (mem_filter.mpr ⟨hidx,hc.1,hc.2,ha,hb',hleft.le,hright.le⟩)
  omega

theorem goldbach_low_width_eventually :
    ∀ᶠ n : ℕ in atTop, 600*(Nat.clog 2 n)^4 ≤ n := by
  filter_upwards [eventually_ge_atTop 1,
    (compactBrun_clog_div 4).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/600))] with n hn h
  have ht := (div_lt_iff₀ (by positivity : (0:ℝ) < n)).mp h
  exact_mod_cast (show (600:ℝ)*(Nat.clog 2 n:ℝ)^4 ≤ n by linarith)

private theorem goldbach_brun_vanish {x : ℝ} {m i : ℕ} (hx : 0 < x) (hm : 0 < m)
    (hi : ¬(i:ℝ) ≤ (1/2-1/x)*(m:ℝ)) : s86SmoothDegreeWeight x m i = 0 := by
  apply s86SmoothDegreeWeight_zero_of_near
  rw [← le_div_iff₀ hx]
  have hi' : 1/2-1/x < (i:ℝ)/m :=
    (lt_div_iff₀ (by positivity)).mpr (lt_of_not_ge hi)
  linarith

/-- Exact compact four-part identity at the normalized actual weights.
The subtractions make the interfaces disjoint even for tiny degrees. -/
theorem goldbach_box_split [CharP K 2] {x : ℝ} {n : ℕ} (hx : 0 < x)
    (hn : 2 ≤ n) (H : K[X]) :
    goldbachSmoothCofactorBox x n H / scale n H =
      goldbachBoxPiece x n H (goldbachBoxOne (1/x) n) +
      goldbachBoxPiece x n H (goldbachBoxTwo (1/x) n) +
      goldbachBoxPiece x n H (goldbachBoxThin (1/x) n) +
      goldbachBoxPiece x n H (goldbachBoxLow (1/x) n) := by
  let f := fun p : ℕ × ℕ => s86SmoothDegreeWeight x (n-1) p.1 *
    s86SmoothDegreeWeight x n p.2 * goldbachCofactorCell n H p.1 p.2
  let B := goldbachActiveBox (1/x) n
  let A₁ := goldbachBoxOne (1/x) n
  let A₂ := goldbachBoxTwo (1/x) n
  let M := goldbachBoxMiddle (1/x) n
  let T := goldbachThinSeam (1/x) n
  have hcut : (∑ p ∈ (range n) ×ˢ (range (n+1)), f p) = ∑ p ∈ B, f p := by
    refine (sum_subset (filter_subset _ _) ?_).symm
    intro p hp hout
    by_cases hi : (p.1:ℝ) ≤ (1/2-1/x)*((n-1:ℕ):ℝ)
    · have hj : ¬(p.2:ℝ) ≤ (1/2-1/x)*(n:ℝ) := fun hj => hout (mem_filter.mpr ⟨hp,hi,hj⟩)
      simp only [f,goldbach_brun_vanish hx (show 0 < n by omega) hj,mul_zero,zero_mul]
    · simp only [f,goldbach_brun_vanish hx (show 0 < n-1 by omega) hi,zero_mul]
  have h₁ : A₁ ⊆ B := filter_subset _ _
  have h₂ : A₂ ⊆ B \ A₁ := filter_subset _ _
  have hT : M ∩ T ⊆ M := inter_subset_left
  have hM : M \ (M ∩ T) = M \ T := by ext p; simp only [Finset.mem_sdiff,mem_inter]; tauto
  have h₁' := sum_sdiff (f:=f) h₁
  have h₂' := sum_sdiff (f:=f) h₂
  have hT' := sum_sdiff (f:=f) hT
  change (∑ p ∈ M, f p) + ∑ p ∈ A₂, f p = ∑ p ∈ B \ A₁, f p at h₂'
  rw [hM] at hT'
  rw [goldbach_smooth_cofactor_cells,show n-1+1=n by omega]
  unfold goldbachBoxPiece
  rw [← add_div,← add_div,← add_div]
  apply congrArg (fun a => a / scale n H)
  change (∑ d ∈ range n, ∑ e ∈ range (n+1), f (d,e)) =
    (∑ p ∈ A₁,f p)+(∑ p ∈ A₂,f p)+(∑ p ∈ M ∩ T,f p)+(∑ p ∈ M \ T,f p)
  rw [← sum_product, hcut]
  linarith only [h₁',h₂',hT']

private theorem brun_scale_pos [CharP K 2] {n : ℕ} {H : K[X]} (hH : Admissible n H) :
    0 < scale n H := by
  unfold scale
  have hS := movingSingular_ge_ninth hH.2.2
  exact mul_pos (pow_pos (by exact_mod_cast Fintype.card_pos) _) (by linarith)

/-- Transfer absolute estimates to the actual smooth product on either
layer. The factor 9 works uniformly over every admissible target. -/
theorem goldbach_box_piece_le [CharP K 2] (x : ℝ) {n : ℕ} {H : K[X]}
    (hH : Admissible n H) (S : Finset (ℕ × ℕ)) :
    |goldbachBoxPiece x n H S| ≤
      9*((n:ℝ)^2 * ∑ p ∈ S, |goldbachCofactorCell n H p.1 p.2 / (qK K:ℝ)^(n-1)|) := by
  have hl := movingSingular_ge_ninth hH.2.2
  have hp : 0 < movingSingular H := by linarith
  let f (p : ℕ × ℕ) := goldbachCofactorCell n H p.1 p.2 / (qK K:ℝ)^(n-1)
  let w := s86SmoothDegreeWeight x (n-1)
  let v := s86SmoothDegreeWeight x n
  rw [goldbachBoxPiece,scale,← div_div,abs_div,abs_of_pos hp,div_le_iff₀ hp,sum_div]
  simp only [mul_div_assoc (_ * _ : ℝ)]
  calc
    _ ≤ ∑ p ∈ S, |w p.1 * v p.2 * f p| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ S, (n:ℝ)^2 * |f p| := by
      refine sum_le_sum fun p _ => ?_
      have hw (d : ℕ) : w d ≤ n :=
        (s94_smooth_weight_le_half x (n-1) d).trans (by
          have hN : ((n-1:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
          linarith only [hN,Nat.cast_nonneg (α:=ℝ) n])
      have hv (d : ℕ) : v d ≤ n :=
        (s94_smooth_weight_le_half x n d).trans (by linarith [Nat.cast_nonneg (α:=ℝ) n])
      have hw0 := s94_smooth_weight_nonneg x (n-1) p.1
      have hv0 := s94_smooth_weight_nonneg x n p.2
      rw [abs_mul,abs_of_nonneg (mul_nonneg hw0 hv0),sq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hw _) (hv _) hv0 (by positivity)) (abs_nonneg _)
    _ = (n:ℝ)^2 * ∑ p ∈ S, |f p| := (mul_sum ..).symm
    _ ≤ _ := by
      have h0 : (1:ℝ) ≤ 9*movingSingular H := by linarith
      have h1 : 0 ≤ (n:ℝ)^2 * ∑ p ∈ S, |f p| :=
        mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)
      linarith only [mul_le_mul_of_nonneg_right h0 h1]

theorem goldbach_box_piece_power [CharP K 2] (x : ℝ) {n : ℕ} {H : K[X]}
    (hn : 1 ≤ n) (hH : Admissible n H) {S : Finset (ℕ × ℕ)}
    (hS : S ⊆ range n ×ˢ range (n+1))
    (hp : ∀ p ∈ S, |goldbachCofactorCell n H p.1 p.2 / (qK K:ℝ)^(n-1)| * (n:ℝ)^5 ≤ 1) :
    |goldbachBoxPiece x n H S| ≤ 18/(n:ℝ) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hC : (S.card:ℝ) ≤ 2*(n:ℝ)^2 := by
    have hc : S.card ≤ n*(n+1) := (card_le_card hS).trans_eq (by simp)
    have hc' : (S.card:ℝ) ≤ (n:ℝ)*(n+1) := by exact_mod_cast hc
    exact hc'.trans (by nlinarith)
  refine (goldbach_box_piece_le x hH S).trans ?_
  have h : (∑ p ∈ S, |goldbachCofactorCell n H p.1 p.2 / (qK K:ℝ)^(n-1)|) ≤
      2*(n:ℝ)^2/(n:ℝ)^5 := by
    apply (le_div_iff₀ (pow_pos hn0 _)).mpr
    rw [sum_mul]
    exact (sum_le_sum (fun p hp' => hp p hp')).trans (by simpa using hC)
  calc
    _ ≤ 9*((n:ℝ)^2*(2*(n:ℝ)^2/(n:ℝ)^5)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity)) (by norm_num)
    _ = _ := by field_simp; norm_num

end
end SuperPolyChar2.Part64

#print axioms SuperPolyChar2.Part64.goldbach_cofactor_expansion
#print axioms SuperPolyChar2.Part64.goldbach_smooth_cofactor_cells
#print axioms SuperPolyChar2.Part64.goldbach_boxOne_mem
#print axioms SuperPolyChar2.Part64.goldbach_boxTwo_mem
#print axioms SuperPolyChar2.Part64.goldbach_boxLow_mem
#print axioms SuperPolyChar2.Part64.goldbach_low_width_eventually
#print axioms SuperPolyChar2.Part64.goldbach_box_split
#print axioms SuperPolyChar2.Part64.brun_scale_pos
#print axioms SuperPolyChar2.Part64.goldbach_box_piece_le
#print axioms SuperPolyChar2.Part64.goldbach_box_piece_power
