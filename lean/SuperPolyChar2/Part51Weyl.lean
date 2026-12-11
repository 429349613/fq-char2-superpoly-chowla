import SuperPolyChar2.Part45bIncompleteWeyl
import SuperPolyChar2.Part51

/-! The index-sensitive incomplete Weyl step for affine linearized residue maps. -/
namespace SuperPolyChar2.Part51Weyl

open Finset Polynomial
open Char2Chowla.Part27a1 Char2Chowla.Part22a1 Char2Chowla.Part22a2
open scoped BigOperators Classical

variable {E : Type*} [Field E] [Fintype E] [CharP E 2]

noncomputable def linearizedRow (d : ℕ) (e b : E) (c : ℕ → E) : E[X] :=
  C e + C b * X + ∑ j ∈ range d, C (c j) * X ^ (2 ^ (j+1))

omit [Fintype E] [CharP E 2] in
theorem linearizedRow_coeff_top {d : ℕ} (hd : 0 < d) (e b : E) (c : ℕ → E) :
    (linearizedRow d e b c).coeff (2 ^ d) = c (d-1) := by
  have hp : 1 < (2:ℕ)^d := one_lt_pow₀ (by decide) (Nat.ne_of_gt hd)
  rw [linearizedRow, coeff_add, coeff_add, coeff_C, coeff_C_mul_X, finsetSum_coeff]
  have hz : (2:ℕ)^d ≠ 0 := by positivity
  simp only [hz, Nat.ne_of_gt hp, ite_false, zero_add, coeff_C_mul, coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (d-1)]
  · have he : d-1+1 = d := by omega
    simp [he]
  · intro j hj hjd
    have hlt : j+1 < d := by have := mem_range.mp hj; omega
    have hne : (2:ℕ)^d ≠ 2^(j+1) := ne_of_gt (Nat.pow_lt_pow_right (by decide) hlt)
    simp [hne]
  · intro hh
    exfalso
    apply hh
    exact mem_range.mpr (by omega)

omit [Fintype E] [CharP E 2] in
theorem linearizedRow_natDegree_le (d : ℕ) (e b : E) (c : ℕ → E) :
    (linearizedRow d e b c).natDegree ≤ 2 ^ d := by
  unfold linearizedRow
  apply natDegree_add_le_of_degree_le
  · exact natDegree_add_le_of_degree_le (by simp) ((natDegree_mul_le.trans (by simp)).trans (Nat.one_le_pow _ _ (by decide)))
  · apply natDegree_sum_le_of_forall_le
    intro j hj
    exact (natDegree_mul_le.trans (by simp)).trans
      (Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt (mem_range.mp hj)))

theorem linearizedRow_sqrt_fibre_le {d : ℕ} (hd : 0 < d) (e b : E) (c : ℕ → E)
    (hc : c (d-1) ≠ 0) (t : E) :
    (univ.filter fun z : E => sqrtK ((linearizedRow d e b c).eval z) = t).card ≤ 2 ^ d := by
  classical
  let p := linearizedRow d e b c - C (t^2)
  have hp : p ≠ 0 := by
    intro h
    have h' := congrArg (fun P : E[X] => P.coeff (2^d)) h
    have hpos : (2:ℕ)^d ≠ 0 := by positivity
    exact hc (by simpa only [p, coeff_sub, coeff_zero, coeff_C, hpos, ite_false, sub_zero,
      linearizedRow_coeff_top hd] using h')
  have hsub : (univ.filter fun z : E => sqrtK ((linearizedRow d e b c).eval z) = t)
      ⊆ p.roots.toFinset := by
    intro z hz
    have h := congrArg (fun a : E => a^2) (mem_filter.mp hz).2
    rw [Multiset.mem_toFinset, mem_roots hp, IsRoot]
    simpa [p, sq_sqrtK, sub_eq_zero] using h
  exact (card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
    (p.card_roots'.trans ((by dsimp only [p]; rw [natDegree_sub_C]; exact linearizedRow_natDegree_le d e b c))))

variable [Module (ZMod 2) E]

noncomputable def poleLead (H : Submodule (ZMod 2) E) (a x : E) : E :=
  (∑ h ∈ subspaceFinset H, (x+h)⁻¹) / a^2

noncomputable def goodRows (H : Submodule (ZMod 2) E) (η : E → E) : Finset E :=
  by classical exact univ.filter (fun x => η x ∉ H)

theorem poleLead_composed_fibre_le (H : Submodule (ZMod 2) E) {a : E} (ha : a ≠ 0)
    (η : E → E) (M : ℕ) (hη : ∀ t, (univ.filter fun x : E => η x = t).card ≤ M)
    (t : E) :
    ((goodRows H η).filter fun x => poleLead H a (η x) = t).card ≤
      (subspaceFinset H).card * M := by
  classical
  let J := (univ.filter fun z : E => z ∉ H).filter (fun z => poleLead H a z = t)
  have hsub : ((goodRows H η).filter fun x => poleLead H a (η x) = t) ⊆
      J.biUnion (fun y => univ.filter fun x : E => η x = y) := by
    intro x hx
    have h := mem_filter.mp hx
    apply mem_biUnion.mpr
    refine ⟨η x, ?_, by simp⟩
    have hy := (mem_filter.mp (by simpa only [goodRows] using h.1)).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hy⟩, h.2⟩
  calc
    _ ≤ ∑ y ∈ J, (univ.filter fun x : E => η x = y).card :=
      (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _ ∈ J, M := sum_le_sum (fun _ _ => hη _)
    _ = J.card * M := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (Part45b.reciprocal_pole_fibre_le H ha t)

omit [CharP E 2] in
theorem badRows_card_le (H : Submodule (ZMod 2) E) (η : E → E) (M : ℕ)
    (hη : ∀ t, (univ.filter fun x : E => η x = t).card ≤ M) :
    (univ.filter fun x : E => η x ∈ H).card ≤ (subspaceFinset H).card * M := by
  classical
  have hsub : (univ.filter fun x : E => η x ∈ H) ⊆
      (subspaceFinset H).biUnion (fun y => univ.filter fun x : E => η x = y) := by
    intro x hx
    exact mem_biUnion.mpr ⟨η x, (mem_subspaceFinset H _).mpr (mem_filter.mp hx).2, by simp⟩
  exact ((card_le_card hsub).trans card_biUnion_le).trans
    ((sum_le_sum (fun y _ => hη y)).trans_eq (by simp))


/-- Injective changes of the leading coefficient preserve the fibre bound.
In particular this includes the nonzero common slope times Frobenius-square
that converts sums of 1/√E to sums of 1/E. -/
theorem poleLead_postcomp_fibre_le (H : Submodule (ZMod 2) E) {a : E} (ha : a ≠ 0)
    (η : E → E) (M : ℕ) (hη : ∀ t, (univ.filter fun x : E => η x = t).card ≤ M)
    (f : E → E) (hf : Function.Injective f) (t : E) :
    ((goodRows H η).filter fun x => f (poleLead H a (η x)) = t).card ≤
      (subspaceFinset H).card * M := by
  classical
  by_cases ht : ∃ u, f u = t
  · obtain ⟨u, rfl⟩ := ht
    simpa only [hf.eq_iff] using poleLead_composed_fibre_le H ha η M hη u
  · have hzero : (goodRows H η).filter (fun x => f (poleLead H a (η x)) = t) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact ht ⟨_, (mem_filter.mp hx).2⟩
    simp [hzero]

omit [Fintype E] [Module (ZMod 2) E] in
theorem scaled_square_injective {s : E} (hs : s ≠ 0) :
    Function.Injective (fun z : E => s*z^2) := by
  intro x y h
  have he : x^2 = y^2 := mul_left_cancel₀ hs h
  have hxy : (x-y)^2 = 0 := by
    rw [sub_sq, two_eq_zero_K, he]
    simp [add_self_K]
  apply sub_eq_zero.mp
  by_contra hh
  exact pow_ne_zero 2 hh hxy


/-- Frobenius converts the shifted square-root pole sum into the genuine
reciprocal sum for the arithmetic cubic coefficient. -/
theorem reciprocal_sqrt_sum_sq (H : Submodule (ZMod 2) E) (z : E) :
    (∑ h ∈ subspaceFinset H, (sqrtK z+h)⁻¹)^2 =
      ∑ h ∈ subspaceFinset H, (z+h^2)⁻¹ := by
  classical
  let f (h : E) := (sqrtK z+h)⁻¹
  have aux (s : Finset E) : (∑ h ∈ s, f h)^2 = ∑ h ∈ s, (f h)^2 := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert h t hh ih => simp [Finset.sum_insert, hh, CharTwo.add_sq, ih]
  change (∑ h ∈ subspaceFinset H, f h)^2 = _
  rw [aux]
  apply sum_congr rfl
  intro h _
  simp [f, inv_pow, CharTwo.add_sq, sq_sqrtK]

/-- Weyl estimate for the actual composed reciprocal-pole cubic coefficient.
The average is over the full outer residue field; rows at poles are zero. -/
theorem index_incomplete_weyl_sq (tr : E →+ ZMod 2) (htr : ∃ z, tr z ≠ 0)
    (hfrob : ∀ z, tr (z^2) = tr z) (V H : Submodule (ZMod 2) E)
    {a : E} (ha : a ≠ 0) {d : ℕ} (hd : 0 < d) (e b : E) (c : ℕ → E)
    (hc : c (d-1) ≠ 0) (post : E → E) (hpost : Function.Injective post)
    (B C D : E → E) :
    let η : E → E := fun x => sqrtK ((linearizedRow d e b c).eval x)
    ((∑ x ∈ goodRows H η, ∑ w ∈ subspaceFinset V,
      (Char2Chowla.Part2.signZ2
        (tr (post (poleLead H a (η x)) * w^3 + B x*w^2 + C x*w + D x)) : ℝ)) /
      ((Fintype.card E : ℝ) * (subspaceFinset V).card))^2 ≤
      (1 + 2 * (2:ℝ)^d * (subspaceFinset H).card) / (subspaceFinset V).card := by
  classical
  let η : E → E := fun x => sqrtK ((linearizedRow d e b c).eval x)
  let I := goodRows H η
  let J := subspaceFinset V
  let Q : ℝ := Fintype.card E
  let M : ℕ := (subspaceFinset H).card * 2^d
  let f (x : E) : ℝ := ∑ w ∈ J, (Char2Chowla.Part2.signZ2
    (tr (post (poleLead H a (η x))*w^3+B x*w^2+C x*w+D x)) : ℝ)
  have hη := linearizedRow_sqrt_fibre_le hd e b c hc
  have hw : (∑ x ∈ I, (f x)^2) ≤ (J.card : ℝ) * (I.card + 2*(M:ℝ)*Q) := by
    dsimp only [f, J, Q]
    exact_mod_cast (Part45b.incomplete_cubic_family_sq_le I M (fun x => post (poleLead H a (η x))) B C D
      (poleLead_postcomp_fibre_le H ha η (2^d) hη post hpost) tr htr hfrob V)
  have hcauchy : (∑ x ∈ I, f x)^2 ≤ (I.card : ℝ) * ∑ x ∈ I, (f x)^2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq I (fun _ => (1 : ℝ)) f
  have hIQ : (I.card : ℝ) ≤ Q := by
    dsimp only [Q]
    exact_mod_cast Finset.card_le_univ I
  have hQ : 0 < Q := by
    dsimp [Q]; exact_mod_cast Fintype.card_pos
  have hJ : (0:ℝ) < J.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, (mem_subspaceFinset V _).mpr V.zero_mem⟩
  have hn : (∑ x ∈ I, f x)^2 ≤ Q^2 * J.card * (1+2*(M:ℝ)) := by
    calc
      _ ≤ (I.card : ℝ) * ((J.card : ℝ) * (I.card + 2*(M:ℝ)*Q)) :=
        hcauchy.trans (mul_le_mul_of_nonneg_left hw (by positivity))
      _ ≤ Q * ((J.card : ℝ) * (Q + 2*(M:ℝ)*Q)) := by gcongr
      _ = _ := by ring
  change ((∑ x ∈ I, f x) / (Q*J.card))^2 ≤ _
  rw [div_pow, div_le_iff₀ (by positivity)]
  have he : (1 + 2 * (2:ℝ)^d * (subspaceFinset H).card) / (J.card:ℝ) *
      (Q * J.card)^2 = Q^2 * J.card * (1 + 2 * (M:ℝ)) := by
    simp only [M, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
  rwa [he]


/-- The real (2^K)-th-root step after absorbing the Weyl and collision prefactors. -/
theorem root_after_absorption {x q L : ℝ} (hq : 0 < q) (K : ℕ)
    (hx : |x| ^ ((2:ℕ)^K) ≤ 2 * q ^ (-L/4)) :
    |x| ≤ 2 * q ^ (-L / (4*(2:ℝ)^K)) := by
  let m : ℕ := (2:ℕ)^K
  have hm : (0:ℝ) < m := by positivity
  have hm1 : (1:ℝ) ≤ m := by
    exact_mod_cast Nat.one_le_pow K 2 (by decide : 0 < (2:ℕ))
  have h := Real.rpow_le_rpow (pow_nonneg (abs_nonneg x) m) hx
    (show 0 ≤ (m:ℝ)⁻¹ by positivity)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), mul_inv_cancel₀ hm.ne',
    Real.rpow_one, Real.mul_rpow (by norm_num) (Real.rpow_nonneg hq.le _),
    ← Real.rpow_mul hq.le] at h
  have h2 : (2:ℝ) ^ ((m:ℝ)⁻¹) ≤ 2 := by
    have hInv : (m:ℝ)⁻¹ ≤ 1 := by
      simpa [one_div] using ((div_le_iff₀ hm).mpr (show (1:ℝ) ≤ 1*(m:ℝ) by simpa using hm1))
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le (x := (2:ℝ)) (by norm_num) hInv)
  calc
    _ ≤ 2 ^ ((m:ℝ)⁻¹) * q ^ (-L/4 * (m:ℝ)⁻¹) := h
    _ ≤ 2 * q ^ (-L/4 * (m:ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hq.le _)
    _ = _ := by
      push_cast [m]
      congr 2
      ring

/-- Absorb the explicit collision term and the squared Weyl bound before taking the root. -/
theorem root_from_weyl {x q L err W : ℝ} (hq : 0 < q) (K : ℕ)
    (herr : err ≤ q^(-L/4)) (hsq : W^2 ≤ q^(-L/2))
    (hx : |x| ^ ((2:ℕ)^K) ≤ err + W) :
    |x| ≤ 2 * q ^ (-L / (4*(2:ℝ)^K)) := by
  apply root_after_absorption hq K
  have heq : (q ^ (-L/4))^2 = q^(-L/2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]
    congr 1
    norm_num
    ring
  have hw : W ≤ q^(-L/4) := by
    have hnon : 0 ≤ q^(-L/4) := Real.rpow_nonneg hq.le _
    rw [← heq] at hsq
    nlinarith [sq_nonneg (W - q^(-L/4))]
  linarith only [hx, herr, hw]

/-- The concrete logarithmic schedule produces the claimed real power bound. -/
theorem scheduled_root_power {x q L n : ℝ} (hq : 1 < q) (hL : 0 < L) (hn : 0 < n)
    (K : ℕ) (hK : (2:ℝ)^K ≤ 16*n/L)
    (hL2 : 144*n*(Real.log n / Real.log q) ≤ L^2)
    (hx : |x| ≤ 2*q^(-L/(4*(2:ℝ)^K))) :
    |x| ≤ 2*n^(-(9:ℝ)/4) := by
  have hqp : 0 < q := zero_lt_one.trans hq
  have hlog := Real.log_pos hq
  have hkpos : (0:ℝ) < (2:ℝ)^K := by positivity
  have hK' := (le_div_iff₀ hL).mp hK
  have h₁ : L^2/(64*n) ≤ L/(4*(2:ℝ)^K) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hK' hL.le]
  have h₂ : (9/4)*(Real.log n / Real.log q) ≤ L^2/(64*n) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [hL2]
  have he : q^(-(9/4)*(Real.log n/Real.log q)) = n^(-(9:ℝ)/4) := by
    rw [Real.rpow_def_of_pos hqp, Real.rpow_def_of_pos hn]
    congr 1
    field_simp
  calc
    _ ≤ 2*q^(-L/(4*(2:ℝ)^K)) := hx
    _ ≤ 2*q^(-(9/4)*(Real.log n/Real.log q)) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hq.le (by rw [neg_div, neg_mul]; exact neg_le_neg (h₂.trans h₁))) (by norm_num)
    _ = _ := by rw [he]


/-- Concrete collision and cubic prefactors yield the dyadic-root endpoint. -/
theorem root_from_index_moment {x q L err W : ℝ} (hq : 1 < q) (hL : 0 ≤ L) (K d : ℕ)
    (hsmall : 1 + 2 * (2:ℝ)^d * (2:ℝ)^K ≤ q^(L/2))
    (herr : err ≤ (2:ℝ)^d * (2:ℝ)^K * q^(-L))
    (hW : W^2 ≤ (1 + 2 * (2:ℝ)^d * (2:ℝ)^K) * q^(-L))
    (hx : |x|^((2:ℕ)^K) ≤ err + W) :
    |x| ≤ 2*q^(-L/(4*(2:ℝ)^K)) := by
  have hqp := zero_lt_one.trans hq
  have he : q^(L/2) * q^(-L) = q^(-L/2) := by rw [←Real.rpow_add hqp]; congr 1; ring
  have herr' : err ≤ q^(-L/2) := by
    rw [← he]
    apply herr.trans (mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hqp.le _))
    exact (by nlinarith only [show (0:ℝ) ≤ (2:ℝ)^d * (2:ℝ)^K by positivity] :
      (2:ℝ)^d * (2:ℝ)^K ≤ 1+2*(2:ℝ)^d*(2:ℝ)^K).trans hsmall
  apply root_from_weyl hqp K
  · exact herr'.trans (Real.rpow_le_rpow_of_exponent_le hq.le (by linarith))
  · rw [← he]
    exact hW.trans (mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg hqp.le _))
  · exact hx



/-- Under the same 12√ schedule the prefactor is absorbed explicitly, with
just a simple size threshold depending on the fixed polynomial degree. -/
theorem prefactor_absorbed {q L n : ℝ} (hq : 2 ≤ q) (hL : 1 ≤ L) (d K : ℕ)
    (hn : 1+32*(2:ℝ)^d ≤ n) (hK : (2:ℝ)^K ≤ 16*n/L)
    (hL2 : 144*n*(Real.log n/Real.log q) ≤ L^2) :
    1+2*(2:ℝ)^d*(2:ℝ)^K ≤ q^(L/2) := by
  have hqp : 0 < q := by linarith
  have hq1 : 1 < q := by linarith
  have hlq := Real.log_pos hq1
  have hn1 : 1 ≤ n := by have := pow_nonneg (show (0:ℝ) ≤ 2 by norm_num) d; linarith
  have hnp : 0 < n := zero_lt_one.trans_le hn1
  have hln := Real.log_nonneg hn1
  have hlogq : 1/9 ≤ Real.log q := by
    have H := Real.log_le_sub_one_of_pos (inv_pos.mpr hqp)
    rw [Real.log_inv] at H
    have H' : q⁻¹ ≤ (1:ℝ)/2 := by
      simpa [one_div] using (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) hq)
    linarith
  have hlogn : Real.log n ≤ 9*n*Real.log q := by
    have h := Real.log_le_sub_one_of_pos hnp
    nlinarith only [h, mul_le_mul_of_nonneg_right hlogq hnp.le]
  have hsquare : (4*Real.log n)^2 ≤ (L*Real.log q)^2 := by
    have h := mul_le_mul_of_nonneg_right hL2 (sq_nonneg (Real.log q))
    have heq : (144*n*(Real.log n/Real.log q))*(Real.log q)^2 =
        144*n*Real.log n*Real.log q := by field_simp
    rw [heq] at h
    nlinarith only [h, mul_le_mul_of_nonneg_right hlogn hln]
  have hmul : 4*Real.log n ≤ L*Real.log q := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp hsquare
  have hnq : n^2 ≤ q^(L/2) := by
    calc
      n^2 = Real.exp (Real.log n * 2) := by
        rw [← Real.rpow_def_of_pos hnp]
        norm_num
      _ ≤ Real.exp (Real.log q * (L/2)) := Real.exp_le_exp.mpr (by linarith)
      _ = _ := (Real.rpow_def_of_pos hqp _).symm
  have hk : (2:ℝ)^K ≤ 16*n :=
    hK.trans (div_le_self (by positivity) hL)
  calc
    _ ≤ 1+2*(2:ℝ)^d*(16*n) := by gcongr
    _ ≤ (1+32*(2:ℝ)^d)*n := by nlinarith only [hn1]
    _ ≤ n^2 := by nlinarith only [mul_le_mul_of_nonneg_right hn hnp.le]
    _ ≤ _ := hnq


/-- Size reduction for the incomplete row: only |V| ≥ q^L and |H| ≤ 2^K
matter, also when reduction of the polynomial inner box is surjective. -/
theorem index_moment_cutoff {W q L v h : ℝ} (hq : 0 < q) (d K : ℕ)
    (hv : q^L ≤ v) (hh : h ≤ (2:ℝ)^K)
    (hW : W^2 ≤ (1+2*(2:ℝ)^d*h)/v) :
    W^2 ≤ (1+2*(2:ℝ)^d*(2:ℝ)^K)*q^(-L) := by
  have hvp := (Real.rpow_pos_of_pos hq L).trans_le hv
  calc
    _ ≤ (1+2*(2:ℝ)^d*h)/v := hW
    _ ≤ (1+2*(2:ℝ)^d*(2:ℝ)^K)/v := by gcongr
    _ ≤ (1+2*(2:ℝ)^d*(2:ℝ)^K)/q^L :=
      div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hq _) hv
    _ = _ := by rw [Real.rpow_neg hq.le, div_eq_mul_inv]

/-- Complete numerical endpoint for a good fibre, including prefactor absorption. -/
theorem fibre_12sqrt_decay {x q L n err W : ℝ} (hq : 2 ≤ q) (hL : 1 ≤ L) (d K : ℕ)
    (hn : 1+32*(2:ℝ)^d ≤ n) (hK : (2:ℝ)^K ≤ 16*n/L)
    (hL2 : 144*n*(Real.log n/Real.log q) ≤ L^2)
    (herr : err ≤ (2:ℝ)^d * (2:ℝ)^K * q^(-L))
    (hW : W^2 ≤ (1+2*(2:ℝ)^d*(2:ℝ)^K)*q^(-L))
    (hx : |x|^((2:ℕ)^K) ≤ err + W) :
    |x| ≤ 2*n^(-(9:ℝ)/4) := by
  have hq1 : 1 < q := by linarith
  have hp : 0 < n := (by positivity : 0 < (1:ℝ)+32*(2:ℝ)^d).trans_le hn
  exact scheduled_root_power hq1 (by linarith) hp K hK hL2
    (root_from_index_moment hq1 (by linarith) K d (prefactor_absorbed hq hL d K hn hK hL2)
      herr hW hx)

open Part51

section ActualRow

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- The coefficient at index `j` of the actual residue row in the fixed
odd-coordinate fibre. Extending by zero outside `Fin d` makes its degree explicit. -/
noncomputable def residueRowCoeff {d : ℕ} (φ : K[X] →+* E)
    (Q R : K[X]) (c : Fin d → K[X]) (j : ℕ) : E :=
  if h : j < d then φ (c ⟨j,h⟩) * (φ Q)^(2^j) * (φ R)^(2^(j+1)) else 0

omit [Fintype E] [CharP E 2] [Module (ZMod 2) E] in
theorem even_fiber_eval_linearizedRow {d : ℕ} (φ : K[X] →+* E)
    (S Q B F U R W : K[X]) (c : Fin d → K[X]) :
    φ (split0K (linearized 1 (S^2*Q) B c (F+Q*(U+R*W)^2))) =
    (linearizedRow d (φ (split0K (linearized 1 (S^2*Q) B c (F+Q*U^2))))
      (φ (S*Q*R)) (residueRowCoeff φ Q R c)).eval (φ W) := by
  rw [show F+Q*(U+R*W)^2 = (F+Q*U^2)+Q*(R*W)^2 by rw [CharTwo.add_sq]; ring,
    even_fiber_shift]
  simp only [linearizedRow, eval_add, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
    map_add, map_sum, map_mul, frobIter_eq_pow, map_pow]
  rw [add_comm (∑ j : Fin d, φ (c j) * (φ Q * (φ R * φ W)^2) ^ 2 ^ (j:ℕ)), ← add_assoc]
  simp only [mul_assoc]
  congr 1
  apply Finset.sum_bij (fun (j : Fin d) _ => j.val)
  · intro j _
    exact mem_range.mpr j.isLt
  · intro i j _ _ h
    exact Fin.ext h
  · intro j hj
    exact ⟨⟨j,mem_range.mp hj⟩,mem_univ _,rfl⟩
  · intro j _
    simp only [residueRowCoeff, dite_eq_left j.isLt, mul_pow, ← pow_mul, pow_succ (2:ℕ)]
    ring

omit [Fintype E] [CharP E 2] [Module (ZMod 2) E] [Fintype K] [CharP K 2] in
theorem residueRowCoeff_top_ne_zero {d : ℕ} (hd : 0 < d) (φ : K[X] →+* E)
    (Q R : K[X]) (c : Fin d → K[X])
    (hQ : φ Q ≠ 0) (hR : φ R ≠ 0) (hc : φ (c ⟨d-1,by omega⟩) ≠ 0) :
    residueRowCoeff φ Q R c (d-1) ≠ 0 := by
  simp only [residueRowCoeff, dite_eq_left (show d-1 < d by omega)]
  exact mul_ne_zero (mul_ne_zero hc (pow_ne_zero _ hQ)) (pow_ne_zero _ hR)

end ActualRow

end SuperPolyChar2.Part51Weyl
