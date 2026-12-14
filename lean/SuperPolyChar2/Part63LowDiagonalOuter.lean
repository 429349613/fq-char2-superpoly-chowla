
import SuperPolyChar2.Part63CompactBrunReindex
import SuperPolyChar2.Part63LowDiagonalWitnessCRT

/-! The original compact cofactor cell, without conditioning on h. The
CRT parametrization and its normalization remain valid for arbitrarily
large degree of h below n, with either of the outer factors equal to 1. -/
namespace SuperPolyChar2.Part63
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical BigOperators
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK

omit [Fintype K] [CharP K 2] in
private theorem compactLow_mul_offset_degree {D e : K[X]} {j : ℕ} (hh : D.Monic)
    (he : e.degree < (j:WithBot ℕ)) :
    (D*e).degree < ((D.natDegree+j:ℕ):WithBot ℕ) := by
  by_cases h0 : e = 0
  · simp [h0]
  · rw [degree_eq_natDegree h0] at he
    have ht : e.natDegree < j := by exact_mod_cast he
    rw [degree_eq_natDegree (mul_ne_zero hh.ne_zero h0),natDegree_mul hh.ne_zero h0]
    exact_mod_cast (by omega : D.natDegree+e.natDegree < D.natDegree+j)

set_option maxHeartbeats 1700000 in
/-- Physical long cofactors A=MZ+e, B=DZ+f with the exact original
sampling measure. The degree bound on f uses h<n, not h fixed. -/
theorem compactLow_CRT_lift {n a : ℕ} {D M h : K[X]}
    (hD : D.Monic) (hM : M.Monic) (hDM : IsCoprime D M)
    (hn : D.natDegree+M.natDegree+a=n) (hh : h.degree < (n:WithBot ℕ)) :
    ∃ e f : K[X], M*f=D*e+h ∧
      e.degree < ((M.natDegree+a:ℕ):WithBot ℕ) ∧
      f.degree < ((D.natDegree+a:ℕ):WithBot ℕ) ∧
      ∀ g : K[X] → K[X] → ℝ,
        (∑ F ∈ compactCRTLayer n D M h, g (F.val /ₘ D) ((F.val+h) /ₘ M)) / (qK K:ℝ)^a =
          𝔼 Z : MonicDegK K a, g (M*Z.val+e) (D*Z.val+f) := by
  have hc := hDM
  obtain ⟨u,v,huv⟩ := hc
  let e := (u*h) %ₘ M
  let f := D*((u*h) /ₘ M)+v*h
  have hef₁ : D*e+M*f = h := by
    calc
      _ = D*(e+M*((u*h) /ₘ M))+M*(v*h) := by unfold f; ring
      _ = D*(u*h)+M*(v*h) := by rw [show e+M*((u*h) /ₘ M)=u*h from modByMonic_add_div _ _]
      _ = _ := by linear_combination h*huv
  have hef : M*f = D*e+h := by
    rw [← hef₁, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  have he : e.degree < (M.natDegree:WithBot ℕ) :=
    (degree_modByMonic_lt _ hM).trans_le degree_le_natDegree
  have he' : e.degree < ((M.natDegree+a:ℕ):WithBot ℕ) :=
    he.trans_le (by exact_mod_cast Nat.le_add_right _ _)
  have heg : (D*e).degree < (n:WithBot ℕ) :=
    (compactLow_mul_offset_degree hD he).trans_le (by exact_mod_cast (by omega : D.natDegree+M.natDegree ≤ n))
  have hfg : (M*f).degree < (n:WithBot ℕ) := by
    rw [hef]
    exact (degree_add_le _ _).trans_lt (max_lt heg hh)
  have hf' : f.degree < ((D.natDegree+a:ℕ):WithBot ℕ) := by
    by_cases h0 : f = 0
    · simp [h0]
    · rw [degree_eq_natDegree (mul_ne_zero hM.ne_zero h0), natDegree_mul hM.ne_zero h0] at hfg
      have ht : M.natDegree+f.natDegree < n := by exact_mod_cast hfg
      rw [degree_eq_natDegree h0]
      exact_mod_cast (by omega : f.natDegree < D.natDegree+a)
  refine ⟨e,f,hef,he',hf',?_⟩
  have hmdeg (Z : MonicDegK K a) : ((D*M)*Z.val).natDegree = n := by
    rw [(hD.mul hM).natDegree_mul Z.property.1,hD.natDegree_mul hM,Z.property.2,hn]
  have hlt (Z : MonicDegK K a) : (D*e).degree < ((D*M)*Z.val).degree := by
    rw [degree_eq_natDegree ((hD.mul hM).mul Z.property.1).ne_zero,hmdeg]
    exact heg
  let lift (Z : MonicDegK K a) : MonicDegK K n :=
    ⟨(D*M)*Z.val+D*e, ((hD.mul hM).mul Z.property.1).add_of_left (hlt Z),
      by rw [natDegree_add_eq_left_of_degree_lt (hlt Z),hmdeg]⟩
  let E : MonicDegK K a ↪ MonicDegK K n :=
    ⟨lift, fun X Y hxy => by
      have hE : D*M*X.val+D*e = D*M*Y.val+D*e := congrArg Subtype.val hxy
      exact Subtype.ext (mul_left_cancel₀ (hD.mul hM).ne_zero (add_right_cancel hE))⟩
  have hFx (Z : MonicDegK K a) : (lift Z).val = D*(M*Z.val+e) := by
    change D*M*Z.val+D*e = D*(M*Z.val+e)
    ring
  have hFy (Z : MonicDegK K a) : (lift Z).val+h = M*(D*Z.val+f) := by
    change D*M*Z.val+D*e+h = M*(D*Z.val+f)
    rw [mul_add,hef]
    ring
  let T := compactCRTLayer n D M h
  have hs : univ.map E ⊆ T := by
    intro F hF
    obtain ⟨Z,_,rfl⟩ := mem_map.mp hF
    change lift Z ∈ compactCRTLayer n D M h
    exact mem_compactCRTLayer.mpr ⟨⟨_,hFx Z⟩,⟨_,hFy Z⟩⟩
  have hT : univ.map E = T := by
    apply eq_of_subset_of_card_le hs
    rw [card_map,card_univ,card_monicDegK]
    have hv := card_compactCRTLayer_coprime h hD hM hDM (by omega : D.natDegree+M.natDegree ≤ n)
    change (compactCRTLayer n D M h).card ≤ qK K^a
    rw [hv,← hn,show D.natDegree+M.natDegree+a-(D.natDegree+M.natDegree)=a by omega]
  intro g
  change (∑ F ∈ T, g (F.val /ₘ D) ((F.val+h) /ₘ M)) / (qK K:ℝ)^a = _
  rw [compactLow_full_expect,←hT,sum_map]
  congr 1
  apply sum_congr rfl
  intro Z _
  change g ((lift Z).val /ₘ D) (((lift Z).val+h) /ₘ M) = _
  rw [hFy Z,hFx Z,mul_divByMonic_cancel_left _ hD,mul_divByMonic_cancel_left _ hM]

/-- The actual normalized S94 cofactor cell is an average of true
CRT-layer correlations. Uniform per-pair bounds can therefore be
summed with no modulus count or leading-coefficient loss. -/
theorem compactLow_cell_normalized_bound {n i j : ℕ} {h : K[X]}
    (hij : i+j ≤ n) (hh : h.degree < (n:WithBot ℕ)) (R : ℝ) (hR : 0 ≤ R)
    (hlocal : ∀ (D : MonicDegK K i) (M : MonicDegK K j),
      IsCoprime D.val M.val → IsCoprime (D.val*M.val) h →
      |∑ F ∈ compactCRTLayer n D.val M.val h, if IsCoprime h (F.val /ₘ D.val) then
          (muK (F.val /ₘ D.val):ℝ)*(muK ((F.val+h) /ₘ M.val):ℝ) else 0|
        / (qK K:ℝ)^(n-i-j) ≤ R) :
    |moveCofactorCell n h i j|/(qK K:ℝ)^n ≤ R := by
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
  change |∑ D,∑ M, S D M| / (qK K:ℝ)^n ≤ R
  have hq (a : ℕ) : 0 < (qK K:ℝ)^a := by exact pow_pos (qK_cast_pos (K := K)) _
  rw [div_le_iff₀ (hq n)]
  calc
    _ ≤ ∑ D,∑ M, |S D M| := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      exact sum_le_sum (fun _ _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _D : MonicDegK K i, ∑ _M : MonicDegK K j,R*(qK K:ℝ)^(n-i-j) := by
      apply sum_le_sum
      intro D _
      apply sum_le_sum
      intro M _
      unfold S
      split_ifs with h
      · exact (div_le_iff₀ (hq _)).mp (hlocal D M h.1 h.2)
      · rw [abs_zero]
        exact mul_nonneg hR (hq _).le
    _ = _ := by
      simp only [sum_const,nsmul_eq_mul,card_univ,card_monicDegK,Nat.cast_pow]
      have hp : (qK K:ℝ)^n = (qK K:ℝ)^i*(qK K:ℝ)^j*(qK K:ℝ)^(n-i-j) := by
        rw [← pow_add,← pow_add,show i+j+(n-i-j)=n by omega]
      rw [hp]
      ring

end
end SuperPolyChar2.Part63
