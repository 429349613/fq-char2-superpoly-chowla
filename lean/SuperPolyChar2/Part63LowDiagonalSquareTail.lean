
import SuperPolyChar2.Part63LowDiagonalOuter

/-! Removes the actual large-square outer rows in the original compact
low cells. At this stage there are no outer divisor weights to pay:
uniform CRT counting and the pointwise Möbius bound suffice. -/
namespace SuperPolyChar2.Part63
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical BigOperators
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK

def compactLowSquareBad (b : ℕ) (D : K[X]) : Prop :=
  ∃ R : K[X], R.Monic ∧ b < R.natDegree ∧ R^2 ∣ D

/-- A large square in the actual monic short mode is rare. This
estimate includes all multiplicities, not just squarefree skeletons. -/
theorem compactLow_outer_square_tail {b i : ℕ} :
    (𝔼 D : MonicDegK K i, if compactLowSquareBad b D.val then (1:ℝ) else 0) ≤
      ((i+1:ℕ):ℝ)/(qK K:ℝ)^(b+1) := by
  let T := (univ : Finset (MonicDegK K i)).filter (fun D => compactLowSquareBad b D.val)
  have eq : (𝔼 D : MonicDegK K i, if compactLowSquareBad b D.val then (1:ℝ) else 0) =
      (T.card:ℝ)/(qK K:ℝ)^i := by
    rw [expect_eq_sum_div_card,← sum_filter,sum_const,nsmul_eq_mul,mul_one,card_univ,
      card_monicDegK,Nat.cast_pow]
  have hi (D : MonicDegK K i) {R : K[X]} (hd : R^2 ∣ D.val) : 2*R.natDegree ≤ i := by
    have hb := natDegree_le_of_dvd hd D.property.1.ne_zero
    rwa [natDegree_pow,D.property.2] at hb
  rw [eq]
  by_cases hbi : b+1 ≤ i
  · let W (d : ℕ) (S : MonicDegK K d) :=
      (univ : Finset (MonicDegK K i)).filter (fun D => S.val^2 ∣ D.val)
    let A (d : ℕ) := (univ : Finset (MonicDegK K d)).biUnion (W d)
    have hCov : T ⊆ (Icc (b+1) (i/2)).biUnion A := by
      intro D hd
      obtain ⟨R,hr,hR,hd⟩ := (mem_filter.mp hd).2
      exact mem_biUnion.mpr ⟨R.natDegree,mem_Icc.mpr ⟨by omega,by have h := hi D hd; omega⟩,
        mem_biUnion.mpr ⟨⟨R,hr,rfl⟩,mem_univ _,mem_filter.mpr ⟨mem_univ _,hd⟩⟩⟩
    have hA (d : ℕ) (hd : d ∈ Icc (b+1) (i/2)) : (A d).card ≤ qK K^(i-(b+1)) := by
      have hd' := mem_Icc.mp hd
      have h2d : 2*d ≤ i := by omega
      unfold A
      refine card_biUnion_le.trans ?_
      have hW (S : MonicDegK K d) : (W d S).card = qK K^(i-2*d) := by
        have ht : (S.val^2).natDegree = 2*d := by rw [natDegree_pow,S.property.2]
        have h := Part33a.card_monicDegK_ap_dvd (N := i) (Q := 1) (C := (0:K[X]))
          (S.property.1.pow 2) isCoprime_one_left (by rwa [ht])
        simp only [one_mul,add_zero,ht] at h
        exact h
      simp only [hW,sum_const,card_univ,card_monicDegK,nsmul_eq_mul]
      change qK K^d*qK K^(i-2*d) ≤ qK K^(i-(b+1))
      rw [←pow_add]
      exact pow_le_pow_right₀ ((by decide : 1 ≤ 2).trans (two_le_qK (K := K))) (by omega)
    have hCard : T.card ≤ (i+1)*qK K^(i-(b+1)) := by
      refine ((card_le_card hCov).trans card_biUnion_le).trans ?_
      refine (sum_le_sum hA).trans ?_
      simp only [sum_const,nsmul_eq_mul,Nat.card_Icc]
      change (i/2+1-(b+1))*qK K^(i-(b+1)) ≤ (i+1)*qK K^(i-(b+1))
      exact Nat.mul_le_mul_right _ (by omega)
    have hr : (0:ℝ) < (qK K:ℝ)^i := by exact pow_pos (qK_cast_pos (K := K)) _
    rw [div_le_iff₀ hr]
    have he : ((i+1:ℕ):ℝ)/(qK K:ℝ)^(b+1)*(qK K:ℝ)^i =
        ((i+1:ℕ):ℝ)*(qK K:ℝ)^(i-(b+1)) := by
      rw [show (qK K:ℝ)^i=(qK K:ℝ)^(i-(b+1))*(qK K:ℝ)^(b+1) by
        rw [← pow_add,Nat.sub_add_cancel hbi]]
      field_simp [ne_of_gt (qK_cast_pos (K := K))]
    rw [he]
    exact_mod_cast hCard
  · have hT : T = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro D hD
      obtain ⟨R,_,hR,hDR⟩ := (mem_filter.mp hD).2
      have hh := hi D hDR
      omega
    rw [hT,card_empty,Nat.cast_zero,zero_div]
    positivity

omit [CharP K 2] in
private theorem compactLow_crt_unit_abs {n i j : ℕ} {h : K[X]}
    (hij : i+j ≤ n) (D : MonicDegK K i) (M : MonicDegK K j) (hc : IsCoprime D.val M.val) :
    |∑ F ∈ compactCRTLayer n D.val M.val h, if IsCoprime h (F.val /ₘ D.val) then
        (muK (F.val /ₘ D.val):ℝ)*(muK ((F.val+h) /ₘ M.val):ℝ) else 0| ≤
      (qK K:ℝ)^(n-i-j) := by
  calc
    _ ≤ ∑ F ∈ compactCRTLayer n D.val M.val h,
        |if IsCoprime h (F.val /ₘ D.val) then (muK (F.val /ₘ D.val):ℝ)*
          (muK ((F.val+h) /ₘ M.val):ℝ) else 0| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _F ∈ compactCRTLayer n D.val M.val h,(1:ℝ) := by
      apply sum_le_sum
      intro F _
      split_ifs
      · rw [abs_mul]
        exact (mul_le_mul (by exact_mod_cast abs_muK_le_one (F.val /ₘ D.val))
          (by exact_mod_cast abs_muK_le_one ((F.val+h) /ₘ M.val)) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      · norm_num
    _ = _ := by
      simp only [sum_const,nsmul_eq_mul,mul_one]
      have he := card_compactCRTLayer_coprime (n := n) h D.property.1 M.property.1 hc
        (by rwa [D.property.2,M.property.2])
      rw [he,D.property.2,M.property.2,Nat.cast_pow,show n-(i+j)=n-i-j by omega]

set_option maxHeartbeats 1800000 in
/-- Actual low cells are controlled by the thin-square per-pair bound
plus a uniformly rare outer-square error in the two original modes. -/
theorem compactLow_cell_remove_outer_square {n i j b : ℕ} {h : K[X]}
    (hij : i+j ≤ n) (hh : h.degree < (n:WithBot ℕ)) (R : ℝ) (hR : 0 ≤ R)
    (hlocal : ∀ (D : MonicDegK K i) (M : MonicDegK K j),
      IsCoprime D.val M.val → IsCoprime (D.val*M.val) h →
      ¬ compactLowSquareBad b D.val → ¬ compactLowSquareBad b M.val →
      |∑ F ∈ compactCRTLayer n D.val M.val h, if IsCoprime h (F.val /ₘ D.val) then
          (muK (F.val /ₘ D.val):ℝ)*(muK ((F.val+h) /ₘ M.val):ℝ) else 0|
        / (qK K:ℝ)^(n-i-j) ≤ R) :
    |moveCofactorCell n h i j|/(qK K:ℝ)^n ≤
      R+((i+1:ℕ):ℝ)/(qK K:ℝ)^(b+1)+((j+1:ℕ):ℝ)/(qK K:ℝ)^(b+1) := by
  have hEq : moveCofactorCell n h i j =
      movingGatedBracket n h (compactBrunRow i (fun _ => 1) compactBrunMu)
        (compactBrunRow j (fun _ => 1) compactBrunMu) := by
    unfold moveCofactorCell movingGatedBracket
    apply sum_congr rfl
    intro F _
    have G : (F.val+h).Monic ∧ (F.val+h).natDegree=n := (monicMovingShift hh F).property
    rw [compactBrunRow_mu F.property.1 F.property.2 (by omega : i ≤ n),
      compactBrunRow_mu G.1 G.2 (by omega : j ≤ n)]
  rw [hEq,compactBrun_bracket_CRT]
  simp only [one_mul]
  let S := fun D : MonicDegK K i => fun M : MonicDegK K j =>
    if IsCoprime D.val M.val ∧ IsCoprime (D.val*M.val) h then
      ∑ F ∈ compactCRTLayer n D.val M.val h,
        if IsCoprime h (F.val /ₘ D.val) then
          (muK (F.val /ₘ D.val):ℝ)*(muK ((F.val+h) /ₘ M.val):ℝ) else 0
    else 0
  let R₁ (D : MonicDegK K i) : ℝ := if compactLowSquareBad b D.val then 1 else 0
  let R₂ (M : MonicDegK K j) : ℝ := if compactLowSquareBad b M.val then 1 else 0
  let a := n-i-j
  change |∑ D,∑ M, S D M| / (qK K:ℝ)^n ≤ _
  have hq (a : ℕ) : 0 < (qK K:ℝ)^a := pow_pos (qK_cast_pos (K := K)) _
  have hBound (D : MonicDegK K i) (M : MonicDegK K j) :
      |S D M| ≤ (R+R₁ D+R₂ M)*(qK K:ℝ)^a := by
    have hR₁ : 0 ≤ R₁ D := by unfold R₁; split_ifs <;> norm_num
    have hR₂ : 0 ≤ R₂ M := by unfold R₂; split_ifs <;> norm_num
    unfold S
    split_ifs with h
    · by_cases hD : compactLowSquareBad b D.val
      · exact (compactLow_crt_unit_abs hij D M h.1).trans
          (((one_mul ((qK K:ℝ)^a)).symm.le).trans (mul_le_mul_of_nonneg_right
            (by simp only [R₁,hD,ite_true]; linarith) (hq _).le))
      · by_cases hM : compactLowSquareBad b M.val
        · exact (compactLow_crt_unit_abs hij D M h.1).trans
            (((one_mul ((qK K:ℝ)^a)).symm.le).trans (mul_le_mul_of_nonneg_right
              (by simp only [R₂,hM,ite_true]; linarith) (hq _).le))
        · rw [show R₁ D=0 by simp [R₁,hD],show R₂ M=0 by simp [R₂,hM],add_zero,add_zero]
          exact (div_le_iff₀ (hq a)).mp (hlocal D M h.1 h.2 hD hM)
    · rw [abs_zero]
      exact mul_nonneg (by linarith) (hq a).le
  calc
    _ ≤ (∑ D,∑ M, |S D M|)/(qK K:ℝ)^n := by
      apply div_le_div_of_nonneg_right _ (hq n).le
      refine (abs_sum_le_sum_abs _ _).trans ?_
      exact sum_le_sum (fun _ _ => abs_sum_le_sum_abs _ _)
    _ ≤ (∑ D : MonicDegK K i,∑ M : MonicDegK K j,(R+R₁ D+R₂ M)*(qK K:ℝ)^a)/(qK K:ℝ)^n :=
      div_le_div_of_nonneg_right (sum_le_sum fun D _ => sum_le_sum fun M _ => hBound D M) (hq n).le
    _ = (𝔼 D : MonicDegK K i, (𝔼 M : MonicDegK K j,(R+R₁ D+R₂ M))) := by
      simp_rw [← sum_mul,expect_eq_sum_div_card,card_univ,card_monicDegK,Nat.cast_pow,←sum_div]
      rw [show (qK K:ℝ)^n = (qK K:ℝ)^i*(qK K:ℝ)^j*(qK K:ℝ)^a by
        rw [←pow_add,←pow_add,show i+j+a=n by unfold a; omega]]
      field_simp [ne_of_gt (qK_cast_pos (K := K))]
    _ ≤ _ := by
      have hi : (univ : Finset (MonicDegK K i)).Nonempty :=
        ⟨⟨Polynomial.X^i,(monic_X (R:=K)).pow _,by simp⟩,mem_univ _⟩
      have hj : (univ : Finset (MonicDegK K j)).Nonempty :=
        ⟨⟨Polynomial.X^j,(monic_X (R:=K)).pow _,by simp⟩,mem_univ _⟩
      simp only [expect_add_distrib,expect_const hi,expect_const hj]
      exact add_le_add (add_le_add le_rfl (compactLow_outer_square_tail (b:=b) (i:=i)))
        (compactLow_outer_square_tail (b:=b) (i:=j))

end
end SuperPolyChar2.Part63
