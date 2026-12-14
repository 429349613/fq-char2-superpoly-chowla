import SuperPolyChar2.Part63S94Ch3GateLayer

/-! Convert a genuine fixed C corner estimate to the actual gated cell.
The only sum over C costs tau(h)=q^{o(n)}; pure C layers vanish exactly. -/

namespace SuperPolyChar2.Part63.S94Ch3
open Polynomial Finset Part46f Part46h1 Part36b1b
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeMonicDegK

def tagDeviation (n : ℕ) (h : K[X]) (i j : ℕ) (C : K[X]) : ℝ :=
  physicalTagMass n h i j C/(qK K:ℝ)^n-pairMean h i j/(qK K:ℝ)^C.natDegree

/-- Sum only the true long short-tags, those with i+j+deg C>n. -/
theorem shortTagError_le {n i j t : ℕ} {h : K[X]} (h0 : h≠0) {V : ℝ} (v0 : 0≤V)
    (H : ∀ C∈compactLowShortTags h t, n < i + j + C.natDegree → |tagDeviation n h i j C|≤V) :
    |shortTagError n h i j t|≤((monicDivisorsK h).card:ℝ)*V := by
  let U := compactLowShortTags h t
  have sub : U⊆monicDivisorsK h := (filter_subset ..).trans (filter_subset ..)
  change |∑ C∈U,(muK C:ℝ)*tagDeviation n h i j C|≤_
  calc
    _ ≤ ∑ C∈U,|(muK C:ℝ)*tagDeviation n h i j C| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _C∈U,V := by
      apply sum_le_sum
      intro C HC
      by_cases cut : i+j+C.natDegree≤n
      · obtain ⟨cm,cd⟩ := (mem_monicDivisorsK h0).mp (sub HC)
        unfold tagDeviation
        rw [physical_tag_in_crt cm cd cut,sub_self,mul_zero,abs_zero]
        exact v0
      · rw [abs_mul,←one_mul V]
        exact mul_le_mul (by exact_mod_cast abs_muK_le_one C) (H C HC (lt_of_not_ge cut))
          (abs_nonneg _) (by norm_num)
    _ = (U.card:ℝ)*V := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card sub) v0

variable [CharP K 2]

/-- Uniform truncation error on all cells, in particular the case where
the pure CRT condition for the whole cell fails. -/
theorem s94_gate_truncation_exp :
    ∃ C : ℝ, 0<C ∧ ∀ {n i j : ℕ} {h : K[X]}, h≠0 → h.degree<n →
      |errorCell n h i j-shortTagError n h i j (n/2500)| ≤ C*(qK K:ℝ)^(-(77/200000:ℝ)*n) := by
  let η : ℝ := 1/200000
  have hη : 0<η := by unfold η; norm_num
  obtain ⟨C,c0,HC⟩ := tauK_le_const_mul_rpow (K:=K) hη
  obtain ⟨D,d0,HD⟩ := compactLow_shift_divisor_bound (K:=K) hη
  let q : ℝ := qK K
  have q0 : 0<q := by dsimp [q]; exact_mod_cast (Fintype.card_pos (α:=K))
  have q1 : 1≤q := by dsimp [q]; exact_mod_cast (Fintype.card_pos (α:=K))
  refine ⟨(C^2+1)*D*q,by positivity,?_⟩
  intro n i j h h0 hd
  let p := q^(η*(n:ℝ))
  have p0 : 0<p := Real.rpow_pos_of_pos q0 _
  have p1 : 1≤p := Real.one_le_rpow q1 (by positivity)
  have W (F : MonicDegK K n) : |legalRows h i j F.val|≤(C*p)^2 := by
    have GM := mem_monic_layer.mp (MovingPrimePower.shift_mem hd (mem_monic_layer.mpr F.prop))
    have h1 := HC F.val F.prop.1
    have h2 := HC (F.val+h) GM.1
    rw [F.prop.2] at h1
    rw [GM.2] at h2
    apply (legalRows_tau h i j F.prop.1.ne_zero GM.1.ne_zero).trans
    rw [pow_two]
    exact mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
  have hn_h : h.natDegree≤n := ((natDegree_lt_iff_degree_lt h0).mpr hd).le
  have Hh : ((monicDivisorsK h).card:ℝ)≤D*p :=
    (HD h h0).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le q1 (mul_le_mul_of_nonneg_left (by exact_mod_cast hn_h) hη.le)) d0.le)
  have bound : (C*p)^2+1≤(C^2+1)*p^2 := by
    rw [mul_pow,add_mul,one_mul]
    exact add_le_add (le_refl _) (one_le_pow₀ p1)
  have pc : p^3=q^(3*η*n:ℝ) := by
    unfold p
    rw [←Real.rpow_mul_natCast q0.le]
    congr 1
    norm_num
    ring
  have nr : (n:ℝ)<2500*((n/2500:ℕ)+1:ℝ) := by exact_mod_cast
    (show n<2500*(n/2500+1) by omega)
  have el : 3*η*n-(n/2500:ℕ)≤1-(77/200000:ℝ)*n := by
    dsimp [η]
    linarith only [nr]
  change _ ≤ (C^2+1)*D*q*q^(-(77/200000:ℝ)*n)
  calc
    _ ≤ ((C*p)^2+1)*((monicDivisorsK h).card:ℝ)/q^(n/2500) :=
      actual_error_minus_short_tags (by omega) h0 (by positivity) W
    _ ≤ ((C^2+1)*p^2)*(D*p)/q^(n/2500) :=
      div_le_div_of_nonneg_right (mul_le_mul bound Hh (Nat.cast_nonneg _) (by positivity)) (by positivity)
    _ = (C^2+1)*D*(p^3/q^(n/2500)) := by ring
    _ = (C^2+1)*D*q^(3*η*n-(n/2500:ℕ):ℝ) := by
      rw [pc,Real.rpow_sub q0,Real.rpow_natCast]
    _ ≤ (C^2+1)*D*q^(1-(77/200000:ℝ)*n) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le q1 el) (by positivity)
    _ = _ := by rw [sub_eq_add_neg,Real.rpow_add q0,Real.rpow_one,←neg_mul,←mul_assoc]

/-- q^{-0.000355n} for each genuinely long short gate tag suffices
for q^{-0.00035n} on the actual cell. No unproved distribution hypothesis
is hidden in the truncation or the normalization. -/
theorem s94_cell_of_tag_exp :
    ∃ D : ℝ, 0<D ∧ ∀ {n i j : ℕ} {h : K[X]}, h≠0 → h.degree<n →
      ∀ {κ C : ℝ}, (71:ℝ)/200000≤κ → 0≤C →
        (∀ R∈compactLowShortTags h (n/2500), n < i + j + R.natDegree →
          |tagDeviation n h i j R|≤C*(qK K:ℝ)^(-κ*n:ℝ)) →
          |errorCell n h i j|≤D*(1+C)*(qK K:ℝ)^(-(7/20000:ℝ)*n) := by
  obtain ⟨D,d0,HD⟩ := s94_gate_truncation_exp (K:=K)
  obtain ⟨A,a0,HA⟩ := compactLow_shift_divisor_bound (K:=K) (η:=(1/200000:ℝ)) (by norm_num)
  let q : ℝ := qK K
  have q0 : 0<q := by dsimp [q]; exact_mod_cast (Fintype.card_pos (α:=K))
  have q1 : 1≤q := by dsimp [q]; exact_mod_cast (Fintype.card_pos (α:=K))
  refine ⟨D+A,add_pos d0 a0,?_⟩
  intro n i j h h0 hd κ C kc c0 H
  have nn : (0:ℝ)≤n := Nat.cast_nonneg _
  let d := q^(-(7/20000:ℝ)*n)
  have d0' : 0≤d := Real.rpow_nonneg q0.le _
  have tail : |errorCell n h i j-shortTagError n h i j (n/2500)|≤D*d :=
    (HD h0 hd).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le q1 (by nlinarith only [nn])) d0.le)
  have hh : h.natDegree≤n := ((natDegree_lt_iff_degree_lt h0).mpr hd).le
  have hcap : ((monicDivisorsK h).card:ℝ)≤A*q^((1/200000:ℝ)*n) :=
    (HA h h0).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le q1 (mul_le_mul_of_nonneg_left (by exact_mod_cast hh) (by norm_num))) a0.le)
  have ee : (1/200000:ℝ)*n+(-κ*n)≤-(7/20000:ℝ)*n :=
    by linarith [mul_le_mul_of_nonneg_right kc nn]
  have ht : |shortTagError n h i j (n/2500)|≤A*C*d := calc
    _ ≤ ((monicDivisorsK h).card:ℝ)*(C*q^(-κ*n:ℝ)) :=
      shortTagError_le h0 (by positivity) H
    _ ≤ (A*q^((1/200000:ℝ)*n))*(C*q^(-κ*n:ℝ)) :=
      mul_le_mul_of_nonneg_right hcap (by positivity)
    _ = A*C*q^((1/200000:ℝ)*n+(-κ*n)) := by rw [Real.rpow_add q0]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le q1 ee) (by positivity)
  let P := errorCell n h i j
  let Q := shortTagError n h i j (n/2500)
  change |P|≤(D+A)*(1+C)*d
  rw [show P=(P-Q)+Q by ring]
  calc
    _ ≤ D*d+A*C*d := (abs_add_le _ _).trans (add_le_add tail ht)
    _ = (D+A*C)*d := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith only [a0,mul_nonneg d0.le c0]) d0'

end
end SuperPolyChar2.Part63.S94Ch3

#print axioms SuperPolyChar2.Part63.S94Ch3.shortTagError_le
#print axioms SuperPolyChar2.Part63.S94Ch3.s94_gate_truncation_exp
#print axioms SuperPolyChar2.Part63.S94Ch3.s94_cell_of_tag_exp

