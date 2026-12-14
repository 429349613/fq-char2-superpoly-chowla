import SuperPolyChar2.Part64BrunReindex
import SuperPolyChar2.Part64AxisOneSource
import SuperPolyChar2.Part63LowDiagonalSquareTail

/-!
# Unequal-degree exact low-rectangle handoff

The same affine lift as the short row is used, but the high residual is
monic of degree d+a+1. No low-degree assumption on H is made.
-/
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter Part63 Char2Chowla.Part27a1 Char2Chowla.Part27b2A Part34
open scoped Classical BigOperators Topology
noncomputable section
attribute [local instance] fintypeMonicDegK
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {n d e a : ℕ} {D M H : K[X]}

omit [Fintype K] [CharP K 2] in
private theorem gb_brun_low_offset {V : K[X]} {j : ℕ} (hD : D.Monic)
    (hV : V.degree < (j:WithBot ℕ)) :
    (D*V).degree < ((D.natDegree+j:ℕ):WithBot ℕ) := by
  by_cases h0 : V=0
  · simp [h0]
  · rw [degree_eq_natDegree h0] at hV
    have ht : V.natDegree < j := by exact_mod_cast hV
    rw [degree_eq_natDegree (mul_ne_zero hD.ne_zero h0),natDegree_mul hD.ne_zero h0]
    exact_mod_cast (by omega : D.natDegree+V.natDegree < D.natDegree+j)

set_option maxHeartbeats 1000000 in
omit [CharP K 2] in
/-- Exact short layer lift. The A offset is small, while the B offset
has one more degree than the running B row. Both remain in the summand. -/
theorem goldbach_low_CRT_lift
    (hD : D.Monic) (hM : M.Monic) (hc : IsCoprime D M)
    (hn : D.natDegree+M.natDegree+a+1=n)
    (hh : IsMonicOfDegree H n) (g : K[X] → K[X] → ℝ) :
    (∑ F ∈ compactCRTLayer (n-1) D M H, g (F.val /ₘ D) ((F.val+H) /ₘ M)) / (qK K:ℝ)^a =
      𝔼 Z : MonicDegK K a,
        g ((compactAxisLift D H M).1+M*Z.val) (D*Z.val+(compactAxisLift D H M).2) := by
  let A := (compactAxisLift D H M).1
  let B := (compactAxisLift D H M).2
  have hDe : IsMonicOfDegree D D.natDegree := ⟨rfl,hD⟩
  have hMe : IsMonicOfDegree M M.natDegree := ⟨rfl,hM⟩
  obtain ⟨hA,hB,_⟩ := axisOne_lift_stats hDe hMe hc (hn.symm ▸ hh)
  have ha : A.degree < (M.natDegree:WithBot ℕ) :=
    hA.trans_le degree_le_natDegree
  have hsmall : (D*A).degree < ((n-1:ℕ):WithBot ℕ) :=
    (gb_brun_low_offset hD ha).trans_le (by exact_mod_cast (by omega : D.natDegree+M.natDegree ≤ n-1))
  have hB : M*B=D*A+H := hB
  have hmdeg (Z : MonicDegK K a) : ((D*M)*Z.val).natDegree = n-1 := by
    rw [(hD.mul hM).natDegree_mul Z.property.1,hD.natDegree_mul hM,Z.property.2]
    omega
  have hlt (Z : MonicDegK K a) : (D*A).degree < ((D*M)*Z.val).degree := by
    rw [degree_eq_natDegree ((hD.mul hM).mul Z.property.1).ne_zero,hmdeg]
    exact hsmall
  let lift (Z : MonicDegK K a) : MonicDegK K (n-1) :=
    ⟨(D*M)*Z.val+D*A, ((hD.mul hM).mul Z.property.1).add_of_left (hlt Z),
      by rw [natDegree_add_eq_left_of_degree_lt (hlt Z),hmdeg]⟩
  let E : MonicDegK K a ↪ MonicDegK K (n-1) :=
    ⟨lift, fun X Y hxy => by
      have hE : D*M*X.val+D*A=D*M*Y.val+D*A := congrArg Subtype.val hxy
      exact Subtype.ext (mul_left_cancel₀ (hD.mul hM).ne_zero (add_right_cancel hE))⟩
  have hFx (Z : MonicDegK K a) : (lift Z).val = D*(A+M*Z.val) := by
    change D*M*Z.val+D*A=D*(A+M*Z.val)
    ring
  have hFy (Z : MonicDegK K a) : (lift Z).val+H = M*(D*Z.val+B) := by
    change D*M*Z.val+D*A+H=M*(D*Z.val+B)
    rw [mul_add,hB]
    ring
  let T := compactCRTLayer (n-1) D M H
  have hs : univ.map E ⊆ T := by
    intro F hF
    obtain ⟨Z,_,rfl⟩ := mem_map.mp hF
    change lift Z ∈ compactCRTLayer (n-1) D M H
    exact mem_compactCRTLayer.mpr ⟨⟨_,hFx Z⟩,⟨_,hFy Z⟩⟩
  have hT : univ.map E = T := by
    apply eq_of_subset_of_card_le hs
    rw [card_map,card_univ,card_monicDegK]
    have hv := card_compactCRTLayer_coprime H hD hM hc (by omega : D.natDegree+M.natDegree ≤ n-1)
    change (compactCRTLayer (n-1) D M H).card ≤ qK K^a
    rw [hv,show n-1-(D.natDegree+M.natDegree)=a by omega]
  change (∑ F ∈ T, g (F.val /ₘ D) ((F.val+H) /ₘ M)) / (qK K:ℝ)^a = _
  rw [compactLow_full_expect,←hT,sum_map]
  congr 1
  apply sum_congr rfl
  intro Z _
  change g ((lift Z).val /ₘ D) (((lift Z).val+H) /ₘ M) = _
  rw [hFy Z,hFx Z,mul_divByMonic_cancel_left _ hD,mul_divByMonic_cancel_left _ hM]

/- Remaining low-box summation keeps the original rows and exact normalization. -/
omit [CharP K 2] in
private theorem gb_brun_low_crt_unit_abs {n i j : ℕ} {h : K[X]}
    (hij : i+j ≤ n-1) (D : MonicDegK K i) (M : MonicDegK K j) (hc : IsCoprime D.val M.val) :
    |∑ F ∈ compactCRTLayer (n-1) D.val M.val h, if IsCoprime h (F.val /ₘ D.val) then
        (muK (F.val /ₘ D.val):ℝ)*(muK ((F.val+h) /ₘ M.val):ℝ) else 0| ≤
      (qK K:ℝ)^(n-1-i-j) := by
  calc
    _ ≤ ∑ F ∈ compactCRTLayer (n-1) D.val M.val h,
        |if IsCoprime h (F.val /ₘ D.val) then (muK (F.val /ₘ D.val):ℝ)*
          (muK ((F.val+h) /ₘ M.val):ℝ) else 0| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _F ∈ compactCRTLayer (n-1) D.val M.val h,(1:ℝ) := by
      apply sum_le_sum
      intro F _
      split_ifs
      · rw [abs_mul]
        exact (mul_le_mul (by exact_mod_cast abs_muK_le_one (F.val /ₘ D.val))
          (by exact_mod_cast abs_muK_le_one ((F.val+h) /ₘ M.val)) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      · norm_num
    _ = _ := by
      simp only [sum_const,nsmul_eq_mul,mul_one]
      have he := card_compactCRTLayer_coprime (n := n-1) h D.property.1 M.property.1 hc
        (by rwa [D.property.2,M.property.2])
      rw [he,D.property.2,M.property.2,Nat.cast_pow,show n-1-(i+j)=n-1-i-j by omega]

set_option maxHeartbeats 1800000 in
/-- Actual low cells are controlled by the thin-square per-pair bound
plus a uniformly rare outer-square error in the two original modes. -/
theorem goldbach_low_cell_remove_outer_square {n i j b : ℕ} {h : K[X]}
    (hij : i+j ≤ n-1) (hn : 1 ≤ n) (hm : h.Monic) (hh : h.natDegree=n) (R : ℝ) (hR : 0 ≤ R)
    (hlocal : ∀ (D : MonicDegK K i) (M : MonicDegK K j),
      IsCoprime D.val M.val → IsCoprime (D.val*M.val) h →
      ¬ compactLowSquareBad b D.val → ¬ compactLowSquareBad b M.val →
      |∑ F ∈ compactCRTLayer (n-1) D.val M.val h, if IsCoprime h (F.val /ₘ D.val) then
          (muK (F.val /ₘ D.val):ℝ)*(muK ((F.val+h) /ₘ M.val):ℝ) else 0|
        / (qK K:ℝ)^(n-1-i-j) ≤ R) :
    |goldbachCofactorCell n h i j|/(qK K:ℝ)^(n-1) ≤
      R+((i+1:ℕ):ℝ)/(qK K:ℝ)^(b+1)+((j+1:ℕ):ℝ)/(qK K:ℝ)^(b+1) := by
  rw [goldbach_cofactor_plain hn hm hh (show i ≤ n-1 by omega) (show j ≤ n by omega),
    goldbachGatedBracket,compactBrun_bracket_CRT]
  simp only [one_mul]
  let S := fun D : MonicDegK K i => fun M : MonicDegK K j =>
    if IsCoprime D.val M.val ∧ IsCoprime (D.val*M.val) h then
      ∑ F ∈ compactCRTLayer (n-1) D.val M.val h,
        if IsCoprime h (F.val /ₘ D.val) then
          (muK (F.val /ₘ D.val):ℝ)*(muK ((F.val+h) /ₘ M.val):ℝ) else 0
    else 0
  let R₁ (D : MonicDegK K i) : ℝ := if compactLowSquareBad b D.val then 1 else 0
  let R₂ (M : MonicDegK K j) : ℝ := if compactLowSquareBad b M.val then 1 else 0
  let a := n-1-i-j
  change |∑ D,∑ M, S D M| / (qK K:ℝ)^(n-1) ≤ _
  have hq (a : ℕ) : 0 < (qK K:ℝ)^a := pow_pos (qK_cast_pos (K := K)) _
  have hBound (D : MonicDegK K i) (M : MonicDegK K j) :
      |S D M| ≤ (R+R₁ D+R₂ M)*(qK K:ℝ)^a := by
    have hR₁ : 0 ≤ R₁ D := by unfold R₁; split_ifs <;> norm_num
    have hR₂ : 0 ≤ R₂ M := by unfold R₂; split_ifs <;> norm_num
    unfold S
    split_ifs with h
    · by_cases hD : compactLowSquareBad b D.val
      · exact (gb_brun_low_crt_unit_abs hij D M h.1).trans
          (((one_mul ((qK K:ℝ)^a)).symm.le).trans (mul_le_mul_of_nonneg_right
            (by simp only [R₁,hD,ite_true]; linarith) (hq _).le))
      · by_cases hM : compactLowSquareBad b M.val
        · exact (gb_brun_low_crt_unit_abs hij D M h.1).trans
            (((one_mul ((qK K:ℝ)^a)).symm.le).trans (mul_le_mul_of_nonneg_right
              (by simp only [R₂,hM,ite_true]; linarith) (hq _).le))
        · rw [show R₁ D=0 by simp [R₁,hD],show R₂ M=0 by simp [R₂,hM],add_zero,add_zero]
          exact (div_le_iff₀ (hq a)).mp (hlocal D M h.1 h.2 hD hM)
    · rw [abs_zero]
      exact mul_nonneg (by linarith) (hq a).le
  calc
    _ ≤ (∑ D,∑ M, |S D M|)/(qK K:ℝ)^(n-1) := by
      apply div_le_div_of_nonneg_right _ (hq (n-1)).le
      refine (abs_sum_le_sum_abs _ _).trans ?_
      exact sum_le_sum (fun _ _ => abs_sum_le_sum_abs _ _)
    _ ≤ (∑ D : MonicDegK K i,∑ M : MonicDegK K j,(R+R₁ D+R₂ M)*(qK K:ℝ)^a)/(qK K:ℝ)^(n-1) :=
      div_le_div_of_nonneg_right (sum_le_sum fun D _ => sum_le_sum fun M _ => hBound D M) (hq (n-1)).le
    _ = (𝔼 D : MonicDegK K i, (𝔼 M : MonicDegK K j,(R+R₁ D+R₂ M))) := by
      simp_rw [← sum_mul,expect_eq_sum_div_card,card_univ,card_monicDegK,Nat.cast_pow,←sum_div]
      rw [show (qK K:ℝ)^(n-1) = (qK K:ℝ)^i*(qK K:ℝ)^j*(qK K:ℝ)^a by
        rw [←pow_add,←pow_add,show i+j+a=n-1 by unfold a; omega]]
      field_simp [ne_of_gt (qK_cast_pos (K := K))]
    _ ≤ _ := by
      have hi : (univ : Finset (MonicDegK K i)).Nonempty :=
        ⟨⟨Polynomial.X^i,(monic_X (R:=K)).pow _,by simp⟩,mem_univ _⟩
      have hj : (univ : Finset (MonicDegK K j)).Nonempty :=
        ⟨⟨Polynomial.X^j,(monic_X (R:=K)).pow _,by simp⟩,mem_univ _⟩
      simp only [expect_add_distrib,expect_const hi,expect_const hj]
      exact add_le_add (add_le_add le_rfl (compactLow_outer_square_tail (b:=b) (i:=i)))
        (compactLow_outer_square_tail (b:=b) (i:=j))


/-- A direct consumer of per-pair affine Möbius estimates on the square-kept
modes. The two normalization exponents cancel independently. -/
theorem goldbach_low_affine_bound {i j b : ℕ} (hij : i+j ≤ n-1) (hn : 1 ≤ n)
    (hm : H.Monic) (hh : H.natDegree=n) (R : ℝ) (hR : 0 ≤ R)
    (hlocal : ∀ (D : MonicDegK K i) (M : MonicDegK K j),
      IsCoprime D.val M.val → IsCoprime (D.val*M.val) H →
      ¬ compactLowSquareBad b D.val → ¬ compactLowSquareBad b M.val →
      |𝔼 Z : MonicDegK K (n-1-i-j),
        let A := (compactAxisLift D.val H M.val).1+M.val*Z.val
        let B := D.val*Z.val+(compactAxisLift D.val H M.val).2
        if IsCoprime H A then (muK A:ℝ)*(muK B:ℝ) else 0| ≤ R) :
    |goldbachCofactorCell n H i j / (qK K:ℝ)^(n-1)| ≤
      R+((i+1:ℕ):ℝ)/(qK K:ℝ)^(b+1)+((j+1:ℕ):ℝ)/(qK K:ℝ)^(b+1) := by
  rw [abs_div,abs_of_pos (pow_pos (qK_cast_pos (K:=K)) _)]
  apply goldbach_low_cell_remove_outer_square hij hn hm hh R hR
  intro D M hc hu hD hM
  rw [← abs_of_pos (pow_pos (qK_cast_pos (K:=K)) _),← abs_div]
  let g (A B : K[X]) : ℝ := if IsCoprime H A then (muK A:ℝ)*(muK B:ℝ) else 0
  change |(∑ F ∈ compactCRTLayer (n-1) D.val M.val H, g (F.val/ₘD.val) ((F.val+H)/ₘM.val)) /
    (qK K:ℝ)^(n-1-i-j)| ≤ R
  have hdim : D.val.natDegree+M.val.natDegree+(n-1-i-j)+1=n := by
    rw [D.property.2,M.property.2]; omega
  rw [goldbach_low_CRT_lift D.property.1 M.property.1 hc hdim ⟨hh,hm⟩ g]
  exact hlocal D M hc hu hD hM

omit [Fintype K] [CharP K 2] in
theorem goldbach_low_sqPart_le {F : K[X]} {b : ℕ}
    (hf : F.Monic) (hkeep : ¬ compactLowSquareBad b F) : (sqPartK F).natDegree ≤ b := by
  by_contra! hb
  obtain ⟨hm,_,_,he⟩ := sqPartK_props hf
  exact hkeep ⟨sqPartK F,hm,hb,⟨sqfCoreK F,he⟩⟩

end
end SuperPolyChar2.Part64

#print axioms SuperPolyChar2.Part64.goldbach_low_CRT_lift
#print axioms SuperPolyChar2.Part64.goldbach_low_cell_remove_outer_square
#print axioms SuperPolyChar2.Part64.goldbach_low_affine_bound
#print axioms SuperPolyChar2.Part64.goldbach_low_sqPart_le
