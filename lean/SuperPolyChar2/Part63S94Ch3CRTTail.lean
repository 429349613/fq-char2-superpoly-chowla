import SuperPolyChar2.Part63S94Ch3CRTExact

/-! Pay the two distinct long-tag tails. The true tail is paid after
summing on F, not after taking absolute values for the degree-box pairs. -/

namespace SuperPolyChar2.Part63.S94Ch3
open Polynomial Finset Part46f Part46h1 Part36b1b
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeMonicDegK

private theorem qpos : 0<(qK K:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K))
private theorem qone : 1≤(qK K:ℝ) := by
  exact_mod_cast (Fintype.card_pos (α:=K))

private theorem monics_card (n : ℕ) :
    (monics K n).card = qK K^n := by
  rw [monics,card_image_of_injective _ Subtype.val_injective,card_univ,card_monicDegK]

omit [Fintype K] in
private theorem legalWeight_abs_le (h D E : K[X]) : |legalWeight h D E|≤1 := by
  unfold legalWeight
  by_cases c : Legal h D E
  · rw [ite_eq_left c,abs_mul,←one_mul (1:ℝ)]
    exact mul_le_mul (by exact_mod_cast abs_muK_le_one D) (by exact_mod_cast abs_muK_le_one E)
      (abs_nonneg _) (by norm_num)
  · rw [ite_eq_right c,abs_zero]
    norm_num

theorem pairMean_abs_le_one (h : K[X]) (i j : ℕ) : |pairMean h i j|≤1 := by
  have z := pow_pos (qpos (K:=K)) (i+j)
  rw [pairMean,abs_div,abs_of_pos z]
  apply (div_le_iff₀ z).mpr
  rw [one_mul]
  calc
    _ ≤ ∑ D∈monics K i, |∑ E∈monics K j,legalWeight h D E| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ D∈monics K i, ∑ E∈monics K j,|legalWeight h D E| :=
      sum_le_sum (fun _ _=>abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _D∈monics K i, ∑ _E∈monics K j,(1:ℝ) :=
      sum_le_sum (fun D _=>sum_le_sum (fun E _=>legalWeight_abs_le h D E))
    _ = _ := by simp only [sum_const,nsmul_eq_mul,mul_one,monics_card,Nat.cast_pow,pow_add]

theorem legalRows_tau (h : K[X]) (i j : ℕ) {F : K[X]} (hf : F≠0) (hg : F+h≠0) :
    |legalRows h i j F| ≤ ((monicDivisorsK F).card:ℝ)*(monicDivisorsK (F+h)).card := by
  let A := (monics K i).filter (fun D => D∣F)
  let B := (monics K j).filter (fun E => E∣F+h)
  have aS : A⊆monicDivisorsK F := fun D dp =>
    (mem_monicDivisorsK hf).mpr ⟨(mem_monic_layer.mp (mem_filter.mp dp).1).1,(mem_filter.mp dp).2⟩
  have bS : B⊆monicDivisorsK (F+h) := fun E ep =>
    (mem_monicDivisorsK hg).mpr ⟨(mem_monic_layer.mp (mem_filter.mp ep).1).1,(mem_filter.mp ep).2⟩
  have eq : legalRows h i j F = ∑ D∈A, ∑ E∈B,legalWeight h D E := by
    unfold legalRows A
    rw [sum_filter]
    apply sum_congr rfl
    intro D _
    by_cases d : D∣F
    · rw [ite_eq_left d]
      simp only [d,true_and,B,sum_filter]
    · simp [d]
  rw [eq]
  calc
    _ ≤ ∑ D∈A, |∑ E∈B, legalWeight h D E| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ D∈A,∑ E∈B,|legalWeight h D E| := sum_le_sum (fun _ _=>abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _D∈A,∑ _E∈B,(1:ℝ) :=
      sum_le_sum (fun D _=>sum_le_sum (fun E _=>legalWeight_abs_le h D E))
    _ = (A.card:ℝ)*B.card := by simp only [sum_const,nsmul_eq_mul,mul_one]
    _ ≤ _ := mul_le_mul (by exact_mod_cast card_le_card aS) (by exact_mod_cast card_le_card bS)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem ideal_long_gate (h : K[X]) (t : ℕ) :
    |shortMean h t-fullMean h| ≤ ((monicDivisorsK h).card:ℝ)/(qK K:ℝ)^t := by
  let T := compactLowSquarefreeTags h
  let U := compactLowLongTags h t
  let W := fun R : K[X] => (muK R:ℝ)/(qK K:ℝ)^R.natDegree
  have q0 : 0<(qK K:ℝ) := qpos
  have q1 : 1≤(qK K:ℝ) := qone
  have full : fullMean h = ∑R∈T,W R := by
    unfold fullMean T compactLowSquarefreeTags
    symm
    apply sum_subset (filter_subset ..)
    intro R hR hnot
    have n : ¬ Squarefree R := fun z => hnot (mem_filter.mpr ⟨hR,z⟩)
    simp [W,muK_of_not_squarefree n]
  have splitF : shortMean h t + (∑ R∈U,W R) = fullMean h := by
    rw [full]
    unfold shortMean U
    have R : compactLowLongTags h t = T.filter (fun R => ¬ R.natDegree≤t) := by
      simp only [compactLowLongTags,T,not_le]
    rw [R,compactLowShortTags]
    exact sum_filter_add_sum_filter_not T (fun R => R.natDegree≤t) W
  have eq : shortMean h t-fullMean h = -(∑ R∈U,W R) := by linarith only [splitF]
  rw [eq,abs_neg]
  have sub : U⊆monicDivisorsK h := (filter_subset ..).trans (filter_subset ..)
  calc
    _ ≤ ∑ R∈U,|W R| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _R∈U,1/(qK K:ℝ)^t := by
      apply sum_le_sum
      intro R r
      have hl : t≤R.natDegree := le_of_lt (mem_filter.mp r).2
      unfold W
      rw [abs_div,abs_of_pos (pow_pos q0 _)]
      have μ : |(muK R:ℝ)|≤1 := by exact_mod_cast abs_muK_le_one R
      exact (div_le_div_of_nonneg_right μ (by positivity)).trans
        (one_div_le_one_div_of_le (pow_pos q0 _) (pow_le_pow_right₀ q1 hl))
    _ = (U.card:ℝ)/(qK K:ℝ)^t := by rw [sum_const,nsmul_eq_mul,mul_one_div]
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast card_le_card sub) (by positivity)

/-- Uniform finite comparison on every real pure-CRT cell. The input B is
a pointwise envelope for its legal row weight, paid only once on F. -/
theorem actual_cell_compare {n i j t : ℕ} (hb : i+j+t≤n) {h : K[X]} (h0 : h≠0)
    {B : ℝ} (b0 : 0≤B) (WB : ∀ F : MonicDegK K n, |legalRows h i j F.val|≤B) :
    |movingGatedBracket n h (movingMuRow i) (movingMuRow j)/(qK K:ℝ)^n -
      fullMean h * pairMean h i j| ≤ (B+1)*((monicDivisorsK h).card:ℝ)/(qK K:ℝ)^t := by
  let q : ℝ := qK K
  let p := pairMean h i j
  let a := movingGatedBracket n h (movingMuRow i) (movingMuRow j)/q^n
  let U := ((monicDivisorsK h).card:ℝ)/q^t
  let s := shortMean h t
  let f := fullMean h
  have hq : 0<q := qpos
  have A : |a-s*p|≤B*U := by
    unfold a s p U
    rw [←short_cell_exact hb h0, ←sub_div,abs_div,abs_of_pos (pow_pos hq _),
      true_cell_eq_legal,←sum_sub_distrib]
    have rt := compactLow_weighted_gate_error (D:=(1:K[X])) (M:=(1:K[X])) (b:=0)
      h0 isCoprime_one_right isCoprime_one_left (show t≤n by omega)
      (fun F : MonicDegK K n => legalRows h i j F.val) b0 WB
    simpa only [one_mul,add_zero] using rt.trans_eq (by ring)
  have I : |s*p-f*p|≤U := by
    rw [←sub_mul,abs_mul]
    exact (mul_le_mul (ideal_long_gate h t) (pairMean_abs_le_one h i j)
      (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  change |a-f*p|≤(B+1)*((monicDivisorsK h).card:ℝ)/q^t
  rw [show a-f*p = (a-s*p)+(s*p-f*p) by ring]
  exact ((abs_add_le _ _).trans (add_le_add A I)).trans_eq (by unfold U; ring)

end
end SuperPolyChar2.Part63.S94Ch3

#print axioms SuperPolyChar2.Part63.S94Ch3.legalRows_tau
#print axioms SuperPolyChar2.Part63.S94Ch3.ideal_long_gate
#print axioms SuperPolyChar2.Part63.S94Ch3.actual_cell_compare



