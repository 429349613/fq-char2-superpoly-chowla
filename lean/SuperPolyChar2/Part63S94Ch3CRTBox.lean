import SuperPolyChar2.Part63S94Ch3CRTTail
import SuperPolyChar2.Part63MovingPrimePower
import SuperPolyChar2.Part63S94CompactDominance

/-! Exponential actual-to-ideal comparison on true S94 pure CRT cells,
and the exact rectangular good/bad decomposition for arbitrary weights. -/

namespace SuperPolyChar2.Part63.S94Ch3
open Polynomial Finset Part46f Part46h1 Part36b1b
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK

def rowCell (n : ℕ) (h : K[X]) (i j : ℕ) : ℝ :=
  movingGatedBracket n h (movingMuRow i) (movingMuRow j)

def errorCell (n : ℕ) (h : K[X]) (i j : ℕ) : ℝ :=
  rowCell n h i j/(qK K:ℝ)^n-fullMean h*pairMean h i j

omit [CharP K 2] in
private theorem q_gt_zero : 0<(qK K:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K))
omit [CharP K 2] in
private theorem one_le_q : 1≤(qK K:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K))

/-- No factor q^(i+j) appears in the tail; the two monic divisor caps
and the single h-divisor cap consume at most 3η of the cutoff. -/
theorem cell_error_exp {η : ℝ} (hp : 0<η) :
    ∃ C : ℝ, 0<C ∧ ∀ {n i j t : ℕ} {h : K[X]}, h ≠ 0 → h.degree<n →
      i+j+t≤n → |errorCell n h i j| ≤ C*(qK K:ℝ)^(3*η*n-t:ℝ) := by
  obtain ⟨C,c0,HC⟩ := tauK_le_const_mul_rpow (K:=K) hp
  obtain ⟨D,d0,HD⟩ := compactLow_shift_divisor_bound (K:=K) hp
  let q : ℝ := qK K
  have q0 : 0<q := q_gt_zero
  have q1 : 1≤q := one_le_q
  refine ⟨(C^2+1)*D,by positivity,?_⟩
  intro n i j t h h0 hd hb
  let p := q^(η*(n:ℝ))
  have p0 : 0<p := Real.rpow_pos_of_pos q0 _
  have p1 : 1≤p := Real.one_le_rpow q1 (by positivity)
  have hf (F : MonicDegK K n) : |legalRows h i j F.val|≤(C*p)^2 := by
    have fm := mem_monic_layer.mpr F.prop
    have gm := mem_monic_layer.mp (MovingPrimePower.shift_mem hd fm)
    have h1 := HC F.val F.prop.1
    have h2 := HC (F.val+h) gm.1
    rw [F.prop.2] at h1
    rw [gm.2] at h2
    apply (legalRows_tau h i j F.prop.1.ne_zero gm.1.ne_zero).trans
    rw [pow_two]
    exact mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
  have h_n : h.natDegree≤n := ((natDegree_lt_iff_degree_lt h0).mpr hd).le
  have hcap : ((monicDivisorsK h).card:ℝ)≤D*p :=
    (HD h h0).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le q1 (mul_le_mul_of_nonneg_left (by exact_mod_cast h_n) hp.le)) d0.le)
  have bcap : (C*p)^2+1≤(C^2+1)*p^2 := by
    have p2 : 1≤p^2 := one_le_pow₀ p1
    rw [mul_pow,add_mul,one_mul]
    exact add_le_add (le_refl _) p2
  have pc : p^3 = q^(3*η*n:ℝ) := by
    unfold p
    rw [←Real.rpow_mul_natCast q0.le]
    congr 1
    norm_num
    ring
  have exp_eq : p^3/q^t = q^(3*η*n-t:ℝ) := by
    rw [pc,Real.rpow_sub q0,Real.rpow_natCast]
  change |errorCell n h i j|≤(C^2+1)*D*q^(3*η*n-t:ℝ)
  calc
    _ ≤ ((C*p)^2+1)*((monicDivisorsK h).card:ℝ)/q^t :=
      actual_cell_compare hb h0 (by positivity) hf
    _ ≤ ((C^2+1)*p^2)*(D*p)/q^t :=
      div_le_div_of_nonneg_right (mul_le_mul bcap hcap
        (Nat.cast_nonneg _) (by positivity)) (by positivity)
    _ = (C^2+1)*D*(p^3/q^t) := by ring
    _ = _ := by rw [exp_eq]

/-- With R-degree cutoff floor(n/2500), the real-to-ideal error is
q^(−.000385n) on every pure CRT row pair, uniformly in h. -/
theorem s94_pure_cell_exp :
    ∃ C : ℝ, 0<C ∧ ∀ {n i j : ℕ} {h : K[X]}, h≠0 → h.degree<n →
      i+j+n/2500≤n → |errorCell n h i j|≤C*(qK K:ℝ)^(-(77/200000:ℝ)*n) := by
  obtain ⟨C,c0,HC⟩ := cell_error_exp (K:=K) (η:=(1/200000:ℝ)) (by norm_num)
  let q : ℝ := qK K
  have q0 : 0<q := q_gt_zero
  have q1 : 1≤q := one_le_q
  refine ⟨C*q,mul_pos c0 q0,?_⟩
  intro n i j h h0 hd hb
  have nr : (n:ℝ)<2500*((n/2500:ℕ)+1:ℝ) := by exact_mod_cast
    (show n<2500*(n/2500+1) by omega)
  have ex : 3*(1/200000:ℝ)*n-(n/2500:ℕ)≤1-(77/200000:ℝ)*n := by linarith only [nr]
  calc
    _ ≤ C*q^(3*(1/200000:ℝ)*n-(n/2500:ℕ):ℝ) := HC h0 hd hb
    _ ≤ C*q^(1-(77/200000:ℝ)*n) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le q1 ex) c0.le
    _ = _ := by rw [sub_eq_add_neg,Real.rpow_add q0,Real.rpow_one,←neg_mul,mul_assoc]

def fullBox (n : ℕ) : Finset (ℕ×ℕ) := (range (n+1)) ×ˢ (range (n+1))
def pureBox (n t : ℕ) : Finset (ℕ×ℕ) := (fullBox n).filter (fun p => p.1+p.2+t≤n)
def cornerBox (n t : ℕ) : Finset (ℕ×ℕ) := (fullBox n).filter (fun p => n<p.1+p.2+t)

def idealWeighted (n : ℕ) (h : K[X]) (w v : ℕ→ℝ) : ℝ :=
  ∑ p∈fullBox n,w p.1*v p.2*(fullMean h*pairMean h p.1 p.2)

def weightedBoxError (B : Finset (ℕ×ℕ)) (n : ℕ) (h : K[X]) (w v : ℕ→ℝ) : ℝ :=
  ∑ p∈B,w p.1*v p.2*errorCell n h p.1 p.2

theorem actual_divisor_expansion {n : ℕ} {h : K[X]} (hh : h.degree<n) (w v : ℕ→ℝ) :
    movingGatedBracket n h (movingSmoothDivisor n w) (movingSmoothDivisor n v) =
      ∑ p∈fullBox n,w p.1*v p.2*rowCell n h p.1 p.2 := by
  unfold movingSmoothDivisor fullBox rowCell
  rw [movingGatedBracket_linear_left,sum_product]
  apply sum_congr rfl
  intro i _
  rw [movingGatedBracket_linear_right n hh]
  simp only [mul_sum,mul_assoc]

theorem actual_divisor_error_split {n : ℕ} {h : K[X]} (hd : h.degree<n) (t : ℕ) (w v : ℕ→ℝ) :
    movingGatedBracket n h (movingSmoothDivisor n w) (movingSmoothDivisor n v)/(qK K:ℝ)^n -
      idealWeighted n h w v =
        weightedBoxError (pureBox n t) n h w v + weightedBoxError (cornerBox n t) n h w v := by
  rw [actual_divisor_expansion hd,sum_div]
  unfold idealWeighted weightedBoxError
  have sides : (fullBox n).filter (fun p=>¬ p.1+p.2+t≤n) = cornerBox n t := by simp [cornerBox,not_le]
  rw [pureBox,←sides,sum_filter_add_sum_filter_not,←sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  unfold errorCell
  ring

/-- Uniform pure-CRT error for an arbitrary bounded pair of weights,
with explicit (n+1)^2 cardinality cost; the signed angle is untouched. -/
theorem s94_pure_box_exp :
    ∃ C : ℝ, 0<C ∧ ∀ {n : ℕ} {h : K[X]}, h≠0 → h.degree<n →
      ∀ (w v : ℕ→ℝ) {A B : ℝ}, 0≤A → 0≤B →
       (∀ i, i≤n → |w i|≤A) → (∀ j, j≤n → |v j|≤B) →
        |weightedBoxError (pureBox n (n/2500)) n h w v| ≤
          ((n:ℝ)+1)^2*A*B*C*(qK K:ℝ)^(-(77/200000:ℝ)*n) := by
  obtain ⟨C,c0,HC⟩ := s94_pure_cell_exp (K:=K)
  refine ⟨C,c0,?_⟩
  intro n h h0 hd w v A B a0 b0 WA WB
  let q : ℝ := qK K
  let F := pureBox n (n/2500)
  let U := A*B*(C*q^(-(77/200000:ℝ)*n))
  have pU : 0≤U := by unfold U q; positivity
  have sizeN : F.card≤(n+1)^2 := by
    calc
      _ ≤ (fullBox n).card := card_le_card (filter_subset ..)
      _ = _ := by simp [fullBox,pow_two]
  have size : (F.card:ℝ)≤((n:ℝ)+1)^2 := by exact_mod_cast sizeN
  change |∑ p∈F,w p.1*v p.2*errorCell n h p.1 p.2|≤_
  calc
    _ ≤ ∑ p∈F,|w p.1*v p.2*errorCell n h p.1 p.2| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p∈F,U := by
      apply sum_le_sum
      intro p hp
      have hf := mem_filter.mp hp
      obtain ⟨hi,hj⟩ := mem_product.mp hf.1
      have iN := Nat.lt_succ_iff.mp (mem_range.mp hi)
      have jN := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have z := HC h0 hd hf.2
      rw [abs_mul,abs_mul]
      exact mul_le_mul (mul_le_mul (WA _ iN) (WB _ jN) (abs_nonneg _) a0) z
        (abs_nonneg _) (mul_nonneg a0 b0)
    _ = (F.card:ℝ)*U := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ((n:ℝ)+1)^2*U := mul_le_mul_of_nonneg_right size pU
    _ = _ := by unfold U q; ring

end
end SuperPolyChar2.Part63.S94Ch3

#print axioms SuperPolyChar2.Part63.S94Ch3.s94_pure_cell_exp
#print axioms SuperPolyChar2.Part63.S94Ch3.actual_divisor_error_split
#print axioms SuperPolyChar2.Part63.S94Ch3.s94_pure_box_exp

