import SuperPolyChar2.Part32c1DirSelectionAndMertens

/-!
# Frontier 4A — Part 32c2: Zero-Remainder 2-Variable d-Form Selberg Sieve (Lemma 2.4 + Patch B4)

This module proves:
1. `genSelberg_optimal_form`: general-weight Selberg quadratic-form optimization.
2. `genSelberg_markov_J_ge`: 3-line Markov lower bound `J ≥ (1/2) * ∏ (1 - ν P)⁻¹`.
3. `twoVar_dform_local_nu_bounds`: level-2 Bonferroni `d/|P| - d^2/(2|P|^2) ≤ ν(P) ≤ d/|P|`.
4. `prob_eventXC_and_eventAC_and_sifted_le`: exact zero-remainder 2-variable `d`-form Selberg
   upper bound with tightened Patch B4 product `∏_{P ∣ M_C, |P| > 2d} (1 + 2d/|P|)`.
-/

namespace SuperPolyChar2.Part32c

open Polynomial Finset
open Char2Chowla.Part27a1
open SuperPolyChar2.Part32a
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable local instance (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Fintype (degreeLT F n) := fintypeDegreeLTK F n

noncomputable local instance (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Fintype (MonicDegK F n) := fintypeMonicDegK F n

omit [CharP K 2] in
theorem probMonicDegK_eq_div {n : ℕ} (P : K[X] → Prop)
    [Fintype (MonicDegK K n)] [DecidablePred (fun F : MonicDegK K n => P F.1)] :
    probMonicDegK K n P =
      (((univ : Finset (MonicDegK K n)).filter (fun F => P F.1)).card : ℝ) / (qK K : ℝ) ^ n := by
  unfold probMonicDegK
  congr 3
  ext F
  simp [Finset.mem_filter]

/-! ## Section 1: General-Weight Selberg Optimal Form & 3-Line Markov Lower Bound -/

omit [Fintype K] [CharP K 2] in
/-- General-weight Selberg optimal quadratic form for arbitrary `Pset : Finset K[X]`,
cutoff `Dsieve : ℕ`, and local densities `ν : K[X] → ℝ` satisfying `0 < ν P < 1` on `Pset`. -/
theorem genSelberg_optimal_form (Pset : Finset K[X]) (Dsieve : ℕ) (ν : K[X] → ℝ)
    (hν : ∀ P ∈ Pset, 0 < ν P ∧ ν P < 1) :
    let U := Pset.powerset.filter (fun S => (∑ P ∈ S, P.natDegree) ≤ Dsieve)
    let g : Finset K[X] → ℝ := fun S => ∏ P ∈ S, ν P
    let h : Finset K[X] → ℝ := fun S => ∏ P ∈ S, ((ν P)⁻¹ - 1)
    let J := ∑ E ∈ U, (h E)⁻¹
    0 < J ∧ ∃ lam : Finset K[X] → ℝ, lam ∅ = 1 ∧
      (∑ S₁ ∈ U, ∑ S₂ ∈ U, lam S₁ * lam S₂ * g (S₁ ∪ S₂)) = J⁻¹ := by
  intro U g h J
  have hEmpty : (∅ : Finset K[X]) ∈ U := by simp [U]
  have hgpos : ∀ S ∈ U, 0 < g S := fun S hS =>
    Finset.prod_pos (fun P hP => (hν P ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) hP)).1)
  have hhpos : ∀ E ∈ U, 0 < h E := fun E hE =>
    Finset.prod_pos (fun P hP => by
      have ⟨hp0, hp1⟩ := hν P ((Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1) hP)
      have h1 : 1 < (ν P)⁻¹ := (one_lt_inv₀ hp0).mpr hp1
      linarith)
  have hJpos : 0 < J := by
    have h1 := Finset.single_le_sum (fun E hE => inv_nonneg.mpr (hhpos E hE).le) hEmpty
    have h0 : (h ∅)⁻¹ = 1 := by simp [h]
    linarith
  have hgunion : ∀ S₁ ∈ U, ∀ S₂ ∈ U,
      g (S₁ ∪ S₂) = g S₁ * g S₂ * ∑ E ∈ (S₁ ∩ S₂).powerset, h E := by
    intro S₁ hS₁ S₂ _
    have h1 : g (S₁ ∪ S₂) * g (S₁ ∩ S₂) = g S₁ * g S₂ := Finset.prod_union_inter
    have hgi : 0 < g (S₁ ∩ S₂) := Finset.prod_pos (fun P hP =>
      (hν P ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1) (Finset.mem_of_mem_inter_left hP))).1)
    have hinv : (g (S₁ ∩ S₂))⁻¹ = ∑ E ∈ (S₁ ∩ S₂).powerset, h E := by
      dsimp only [g, h]
      rw [← Finset.prod_one_add (S₁ ∩ S₂), ← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl (fun P _ => by ring)
    rw [← hinv, ← h1, mul_inv_cancel_right₀ hgi.ne']
  let y : Finset K[X] → ℝ := fun E => (-1 : ℝ) ^ E.card / (h E * J)
  let lam : Finset K[X] → ℝ := fun S =>
    (g S)⁻¹ * ∑ E ∈ U.filter (fun E => S ⊆ E), (-1 : ℝ) ^ (E.card - S.card) * y E
  have hmob : ∀ E₀ ∈ U, (∑ S ∈ U.filter (fun S => E₀ ⊆ S), lam S * g S) = y E₀ := by
    intro E₀ hE₀
    have hrew : ∀ S ∈ U.filter (fun S => E₀ ⊆ S),
        lam S * g S = ∑ E ∈ U.filter (fun E => S ⊆ E), (-1 : ℝ) ^ (E.card - S.card) * y E := by
      intro S hS; dsimp only [lam]
      rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ (hgpos S (Finset.mem_filter.mp hS).1).ne', one_mul]
    rw [Finset.sum_congr rfl hrew]
    have hswap : (∑ S ∈ U.filter (fun S => E₀ ⊆ S), ∑ E ∈ U.filter (fun E => S ⊆ E), (-1 : ℝ) ^ (E.card - S.card) * y E) =
        ∑ E ∈ U.filter (fun E => E₀ ⊆ E),
          y E * ∑ S ∈ U.filter (fun S => E₀ ⊆ S ∧ S ⊆ E), (-1 : ℝ) ^ (E.card - S.card) := by
      calc _ = ∑ S ∈ U, if E₀ ⊆ S then ∑ E ∈ U, if S ⊆ E then (-1 : ℝ) ^ (E.card - S.card) * y E else 0 else 0 := by
            rw [Finset.sum_filter]; exact Finset.sum_congr rfl (fun S _ => by split_ifs <;> simp [Finset.sum_filter])
        _ = ∑ S ∈ U, ∑ E ∈ U, if E₀ ⊆ S ∧ S ⊆ E then (-1 : ℝ) ^ (E.card - S.card) * y E else 0 :=
            Finset.sum_congr rfl (fun S _ => by
              by_cases hE : E₀ ⊆ S
              · rw [ite_eq_left hE]; exact Finset.sum_congr rfl (fun E _ => by simp [hE])
              · rw [ite_eq_right hE]; symm; exact Finset.sum_eq_zero (fun E _ => by simp [hE]))
        _ = ∑ E ∈ U, ∑ S ∈ U, if E₀ ⊆ S ∧ S ⊆ E then (-1 : ℝ) ^ (E.card - S.card) * y E else 0 := Finset.sum_comm
        _ = _ := by
            conv_rhs => rw [Finset.sum_filter]
            refine Finset.sum_congr rfl (fun E _ => ?_)
            by_cases hE : E₀ ⊆ E
            · conv_rhs => rw [ite_eq_left hE, Finset.mul_sum, Finset.sum_filter]
              exact Finset.sum_congr rfl (fun S _ => by split_ifs <;> ring)
            · rw [ite_eq_right hE]
              exact Finset.sum_eq_zero (fun S _ => by rw [ite_eq_right (fun ⟨h1, h2⟩ => hE (h1.trans h2))])
    rw [hswap]
    have hinner : ∀ E ∈ U.filter (fun E => E₀ ⊆ E),
        (∑ S ∈ U.filter (fun S => E₀ ⊆ S ∧ S ⊆ E), (-1 : ℝ) ^ (E.card - S.card)) = if E = E₀ then 1 else 0 := by
      intro E hE; have hEU := (Finset.mem_filter.mp hE).1; have hE₀E := (Finset.mem_filter.mp hE).2
      have hdown : U.filter (fun S => E₀ ⊆ S ∧ S ⊆ E) = (E \ E₀).powerset.image (fun T => E₀ ∪ T) := by
        ext S; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_powerset]
        constructor
        · rintro ⟨_, h1, h2⟩; exact ⟨S \ E₀, Finset.sdiff_subset_sdiff h2 Subset.rfl, Finset.union_sdiff_of_subset h1⟩
        · rintro ⟨T, hT, rfl⟩
          have hsubE : E₀ ∪ T ⊆ E := Finset.union_subset hE₀E (hT.trans Finset.sdiff_subset)
          have hmE := Finset.mem_filter.mp hEU
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hsubE.trans (Finset.mem_powerset.mp hmE.1)),
            (Finset.sum_le_sum_of_subset_of_nonneg hsubE (fun _ _ _ => Nat.zero_le _)).trans hmE.2⟩,
            Finset.subset_union_left, hsubE⟩
      rw [hdown, Finset.sum_image]
      · have hcard_eq : ∀ T ∈ (E \ E₀).powerset, E.card - (E₀ ∪ T).card = (E \ E₀).card - T.card := fun T hT => by
          have hdisj : Disjoint E₀ T := Finset.disjoint_left.mpr (fun x hx1 hx2 =>
            (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hT hx2)).2 hx1)
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff, Finset.inter_eq_left.mpr hE₀E]
          have hle := Finset.card_le_card hE₀E; omega
        have hrew2 : (∑ T ∈ (E \ E₀).powerset, (-1 : ℝ) ^ (E.card - (E₀ ∪ T).card)) =
            ∏ _x ∈ E \ E₀, ((1 : ℝ) + (-1 : ℝ)) := by
          have h1 : (∑ T ∈ (E \ E₀).powerset, (-1 : ℝ) ^ (E.card - (E₀ ∪ T).card)) =
              ∑ T ∈ (E \ E₀).powerset, (-1 : ℝ) ^ T.card := by
            refine Finset.sum_bij (fun T _ => (E \ E₀) \ T) (fun _ _ => Finset.mem_powerset.mpr Finset.sdiff_subset)
              (fun T₁ hT₁ T₂ hT₂ heq => by
                rw [← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT₁),
                  ← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT₂), heq])
              (fun T hT => ⟨(E \ E₀) \ T, Finset.mem_powerset.mpr Finset.sdiff_subset,
                Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT)⟩)
              (fun T hT => by
                rw [hcard_eq T hT]; congr 1
                symm; rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hT)])
          rw [h1, Finset.prod_one_add (E \ E₀)]; exact Finset.sum_congr rfl (fun _ _ => by simp)
        rw [hrew2]; by_cases heq : E = E₀
        · subst heq; simp
        · rw [ite_eq_right heq]
          obtain ⟨x, hx⟩ := Finset.sdiff_nonempty.mpr (fun hsub => heq (Finset.Subset.antisymm hsub hE₀E))
          exact Finset.prod_eq_zero hx (by norm_num)
      · intro T₁ hT₁ T₂ hT₂ heq
        have hd1 : Disjoint E₀ T₁ := Finset.disjoint_left.mpr (fun x hx1 hx2 => (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hT₁ hx2)).2 hx1)
        have hd2 : Disjoint E₀ T₂ := Finset.disjoint_left.mpr (fun x hx1 hx2 => (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hT₂ hx2)).2 hx1)
        dsimp only at heq; rw [← Finset.union_sdiff_cancel_left hd1, ← Finset.union_sdiff_cancel_left hd2, heq]
    rw [Finset.sum_congr rfl (fun E hE => by rw [hinner E hE]), Finset.sum_eq_single E₀]
    · simp
    · intro _ _ hne; simp [hne]
    · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hE₀, Subset.rfl⟩) hnot
  refine ⟨hJpos, lam, ?_, ?_⟩
  · dsimp only [lam, y]
    rw [show g ∅ = 1 from rfl, inv_one, one_mul,
      show U.filter (fun E => ∅ ⊆ E) = U by ext E; simp]
    have hterm : ∀ E ∈ U, (-1 : ℝ) ^ (E.card - (∅ : Finset K[X]).card) *
        ((-1 : ℝ) ^ E.card / (h E * J)) = (h E)⁻¹ / J := fun E _ => by
      simp only [Finset.card_empty, Nat.sub_zero]
      have hsq : (-1 : ℝ) ^ E.card * (-1 : ℝ) ^ E.card = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc (-1 : ℝ) ^ E.card * ((-1 : ℝ) ^ E.card / (h E * J))
          = ((-1 : ℝ) ^ E.card * (-1 : ℝ) ^ E.card) / (h E * J) := by ring
        _ = (h E)⁻¹ / J := by rw [hsq]; field_simp
    rw [Finset.sum_congr rfl hterm]
    simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul, mul_inv_cancel₀ hJpos.ne']
  · have hdiag : (∑ S₁ ∈ U, ∑ S₂ ∈ U, lam S₁ * lam S₂ * g (S₁ ∪ S₂)) =
        ∑ E ∈ U, h E * (∑ S ∈ U.filter (fun S => E ⊆ S), lam S * g S) ^ 2 := by
      have hpt : ∀ S₁ ∈ U, ∀ S₂ ∈ U,
          lam S₁ * lam S₂ * g (S₁ ∪ S₂) =
          ∑ E ∈ U, if E ⊆ S₁ ∧ E ⊆ S₂ then h E * (lam S₁ * g S₁) * (lam S₂ * g S₂) else 0 := by
        intro S₁ hS₁ S₂ hS₂
        rw [hgunion S₁ hS₁ S₂ hS₂, ← mul_assoc, Finset.mul_sum, ← Finset.sum_filter]
        have hsub : (S₁ ∩ S₂).powerset ⊆ U := fun E hE => by
          have hm1 := Finset.mem_filter.mp hS₁
          have hES₁ : E ⊆ S₁ := (Finset.mem_powerset.mp hE).trans Finset.inter_subset_left
          exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hES₁.trans (Finset.mem_powerset.mp hm1.1)),
            (Finset.sum_le_sum_of_subset_of_nonneg hES₁ (fun _ _ _ => Nat.zero_le _)).trans hm1.2⟩
        have hfeq : U.filter (fun E => E ⊆ S₁ ∧ E ⊆ S₂) = (S₁ ∩ S₂).powerset := by
          ext E; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_inter_iff]
          exact ⟨fun ⟨_, h'⟩ => h', fun h' => ⟨hsub (Finset.mem_powerset.mpr (Finset.subset_inter h'.1 h'.2)), h'⟩⟩
        rw [hfeq]; exact Finset.sum_congr rfl (fun _ _ => by ring)
      calc _ = ∑ S₁ ∈ U, ∑ S₂ ∈ U, ∑ E ∈ U,
              if E ⊆ S₁ ∧ E ⊆ S₂ then h E * (lam S₁ * g S₁) * (lam S₂ * g S₂) else 0 :=
            Finset.sum_congr rfl (fun S₁ hS₁ => Finset.sum_congr rfl (fun S₂ hS₂ => hpt S₁ hS₁ S₂ hS₂))
        _ = ∑ E ∈ U, ∑ S₁ ∈ U, ∑ S₂ ∈ U,
              if E ⊆ S₁ ∧ E ⊆ S₂ then h E * (lam S₁ * g S₁) * (lam S₂ * g S₂) else 0 := by
            rw [Finset.sum_congr rfl (fun _ _ => Finset.sum_comm), Finset.sum_comm]
        _ = _ := Finset.sum_congr rfl (fun E _ => by
            conv_rhs => rw [sq, Finset.sum_mul, Finset.mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl (fun S₁ _ => ?_)
            by_cases h1 : E ⊆ S₁
            · conv_rhs => rw [ite_eq_left h1, Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
              exact Finset.sum_congr rfl (fun S₂ _ => by
                by_cases h2 : E ⊆ S₂
                · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h2]; ring
                · simp [h2])
            · simp [h1])
    rw [hdiag, Finset.sum_congr rfl (fun E hE => by rw [hmob E hE])]
    have hterm : ∀ E ∈ U, h E * y E ^ 2 = (h E)⁻¹ / J ^ 2 := fun E hE => by
      dsimp only [y]
      have hsq : ((-1 : ℝ) ^ E.card) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [div_pow, hsq, mul_pow]; field_simp [(hhpos E hE).ne', hJpos.ne']
    rw [Finset.sum_congr rfl hterm]
    simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul, sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ hJpos.ne', one_mul]

omit [Fintype K] [CharP K 2] in
/-- **3-Line Markov Lower Bound on Selberg Denominator `J`** (Lemma 2.4(2)):
Whenever `∑ P ∈ Pset, P.natDegree * ν P ≤ Dsieve / 2`, we have `(1/2) * ∏ P ∈ Pset, (1 - ν P)⁻¹ ≤ J`. -/
theorem genSelberg_markov_J_ge (Pset : Finset K[X]) (Dsieve : ℕ) (ν : K[X] → ℝ)
    (hν : ∀ P ∈ Pset, 0 < ν P ∧ ν P < 1)
    (hDpos : 1 ≤ Dsieve)
    (hmean : (∑ P ∈ Pset, (P.natDegree : ℝ) * ν P) ≤ (Dsieve : ℝ) / 2) :
    let U := Pset.powerset.filter (fun S => (∑ P ∈ S, P.natDegree) ≤ Dsieve)
    let h : Finset K[X] → ℝ := fun S => ∏ P ∈ S, ((ν P)⁻¹ - 1)
    let J := ∑ E ∈ U, (h E)⁻¹
    (1 / 2 : ℝ) * (∏ P ∈ Pset, (1 - ν P)⁻¹) ≤ J := by
  intro U h J
  let w : K[X] → ℝ := fun P => ν P / (1 - ν P)
  have hw_eq : ∀ P ∈ Pset, ((ν P)⁻¹ - 1)⁻¹ = w P := fun P hP => by
    have ⟨hp0, hp1⟩ := hν P hP; dsimp only [w]; field_simp [hp0.ne', (show 1 - ν P ≠ 0 by linarith)]
  have h1w_eq : ∀ P ∈ Pset, 1 + w P = (1 - ν P)⁻¹ := fun P hP => by
    have ⟨_, hp1⟩ := hν P hP; dsimp only [w]; field_simp [(show 1 - ν P ≠ 0 by linarith)]; ring
  have hw_nn : ∀ P ∈ Pset, 0 ≤ w P := fun P hP => by
    have ⟨hp0, hp1⟩ := hν P hP; exact div_nonneg hp0.le (by linarith)
  have hPi_eq : (∏ P ∈ Pset, (1 - ν P)⁻¹) = ∑ E ∈ Pset.powerset, ∏ P ∈ E, w P := by
    rw [Finset.prod_congr rfl (fun P hP => (h1w_eq P hP).symm), Finset.prod_one_add]
  have hJ_eq : J = ∑ E ∈ U, ∏ P ∈ E, w P := by
    refine Finset.sum_congr rfl (fun E hE => ?_)
    dsimp only [h]; rw [← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl (fun P hP => hw_eq P ((Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1) hP))
  set Pi := ∏ P ∈ Pset, (1 - ν P)⁻¹
  have hPi_pos : 0 < Pi := Finset.prod_pos (fun P hP => inv_pos.mpr (by linarith [(hν P hP).2]))
  have hexp : (∑ E ∈ Pset.powerset, ((∑ P ∈ E, P.natDegree : ℕ) : ℝ) * ∏ P ∈ E, w P) =
      Pi * ∑ P ∈ Pset, (P.natDegree : ℝ) * ν P := by
    have h1 : (∑ E ∈ Pset.powerset, ((∑ P ∈ E, P.natDegree : ℕ) : ℝ) * ∏ P ∈ E, w P) =
        ∑ P ∈ Pset, (P.natDegree : ℝ) * ∑ E ∈ Pset.powerset.filter (fun E => P ∈ E), ∏ Q ∈ E, w Q := by
      calc _ = ∑ E ∈ Pset.powerset, ∑ P ∈ Pset, if P ∈ E then (P.natDegree : ℝ) * ∏ Q ∈ E, w Q else 0 := by
            refine Finset.sum_congr rfl (fun E hE => ?_)
            rw [Nat.cast_sum, Finset.sum_mul, ← Finset.sum_filter]
            have hfeq : Pset.filter (fun P => P ∈ E) = E := by
              ext P; simp only [Finset.mem_filter]; exact ⟨fun h' => h'.2, fun h' => ⟨Finset.mem_powerset.mp hE h', h'⟩⟩
            rw [hfeq]
        _ = ∑ P ∈ Pset, ∑ E ∈ Pset.powerset, if P ∈ E then (P.natDegree : ℝ) * ∏ Q ∈ E, w Q else 0 := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl (fun P _ => by rw [← Finset.sum_filter, ← Finset.mul_sum])
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun P hP => ?_)
    have hbij : (∑ E ∈ Pset.powerset.filter (fun E => P ∈ E), ∏ Q ∈ E, w Q) =
        w P * ∏ Q ∈ Pset.erase P, (1 + w Q) := by
      rw [Finset.prod_one_add, Finset.mul_sum]
      refine Finset.sum_bij (fun E _ => E.erase P)
        (fun E hE => Finset.mem_powerset.mpr (Finset.erase_subset_erase P (Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1)))
        (fun E₁ h1 E₂ h2 heq => by
          rw [← Finset.insert_erase (Finset.mem_filter.mp h1).2, ← Finset.insert_erase (Finset.mem_filter.mp h2).2, heq])
        (fun T hT => ⟨insert P T, Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr (Finset.insert_subset hP ((Finset.mem_powerset.mp hT).trans (Finset.erase_subset P Pset))),
             Finset.mem_insert_self P T⟩,
          Finset.erase_insert (fun hPT => (Finset.notMem_erase P Pset) (Finset.mem_powerset.mp hT hPT))⟩)
        (fun E hE => (Finset.mul_prod_erase E w (Finset.mem_filter.mp hE).2).symm)
    rw [hbij]
    have hPi_split : Pi = (1 + w P) * ∏ Q ∈ Pset.erase P, (1 + w Q) := by
      dsimp only [Pi]
      rw [Finset.prod_congr rfl (fun Q hQ => (h1w_eq Q hQ).symm)]
      exact (Finset.mul_prod_erase Pset (fun Q => 1 + w Q) hP).symm
    have hratio : w P = ν P * (1 + w P) := by
      have ⟨_, hp1⟩ := hν P hP; dsimp only [w]; field_simp [(show 1 - ν P ≠ 0 by linarith)]; ring
    rw [hPi_split]
    conv_lhs => rw [hratio]
    ring
  have hDposR : (0 : ℝ) < (Dsieve : ℝ) := by exact_mod_cast (by omega : 0 < Dsieve)
  have hmarkov : (Dsieve : ℝ) * (Pi - J) ≤ Pi * ((Dsieve : ℝ) / 2) := by
    have hdiff : Pi - J = ∑ E ∈ Pset.powerset.filter (fun S => ¬ (∑ P ∈ S, P.natDegree) ≤ Dsieve), ∏ P ∈ E, w P := by
      rw [hPi_eq, hJ_eq]
      have hpart := Finset.sum_filter_add_sum_filter_not Pset.powerset
        (fun S => (∑ P ∈ S, P.natDegree) ≤ Dsieve) (fun E => ∏ P ∈ E, w P)
      linarith
    rw [hdiff, Finset.mul_sum]
    calc _ ≤ ∑ E ∈ Pset.powerset.filter (fun S => ¬ (∑ P ∈ S, P.natDegree) ≤ Dsieve),
            ((∑ P ∈ E, P.natDegree : ℕ) : ℝ) * ∏ P ∈ E, w P := by
          refine Finset.sum_le_sum (fun E hE => ?_)
          have hgt : Dsieve < ∑ P ∈ E, P.natDegree := Nat.lt_of_not_ge (Finset.mem_filter.mp hE).2
          refine mul_le_mul_of_nonneg_right (by exact_mod_cast le_of_lt hgt) ?_
          exact Finset.prod_nonneg (fun P hP => hw_nn P (Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1 hP))
      _ ≤ ∑ E ∈ Pset.powerset, ((∑ P ∈ E, P.natDegree : ℕ) : ℝ) * ∏ P ∈ E, w P :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun E hE _ => mul_nonneg (Nat.cast_nonneg _)
              (Finset.prod_nonneg (fun P hP => hw_nn P (Finset.mem_powerset.mp hE hP))))
      _ = Pi * ∑ P ∈ Pset, (P.natDegree : ℝ) * ν P := hexp
      _ ≤ Pi * ((Dsieve : ℝ) / 2) := mul_le_mul_of_nonneg_left hmean hPi_pos.le
  nlinarith

/-! ## Section 2: 2-Variable d-Form Local Density & Zero-Remainder Selberg Bound -/

/-- Exact local union density `ν(P) = P_{(F₀,F₁) mod P}(∃ j, P ∣ L_j(F₀, F₁))`. -/
noncomputable def twoVarLocalNu {d : ℕ} (L : Fin d → AffineForm2K K) (P : K[X]) : ℝ :=
  probModPairK K P (fun r => ∃ j : Fin d, P ∣ (L j).evalPair r)

/-- **Level-2 Bonferroni Bounds** on `twoVarLocalNu`:
When `P` is monic irreducible, `P ∤ (L a).det2 (L b)` for all `a ≠ b`, and each `L j` is primitive mod `P`,
we have `d / |P| - d^2 / (2 |P|^2) ≤ ν(P) ≤ d / |P|`. -/
theorem twoVar_dform_local_nu_bounds {d : ℕ} (L : Fin d → AffineForm2K K)
    {P : K[X]} (hPm : P.Monic) (hPi : Irreducible P)
    (hprim : ∀ j : Fin d, ¬ (P ∣ (L j).α₁) ∨ ¬ (P ∣ (L j).α₀))
    (hdet : ∀ a b : Fin d, a ≠ b → ¬ (P ∣ (L a).det2 (L b))) :
    (d : ℝ) / (qK K : ℝ) ^ P.natDegree -
      ((d : ℝ) ^ 2) / (2 * ((qK K : ℝ) ^ P.natDegree) ^ 2) ≤ twoVarLocalNu L P ∧
    twoVarLocalNu L P ≤ (d : ℝ) / (qK K : ℝ) ^ P.natDegree := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  set Box := (univ : Finset (degreeLT K P.natDegree × degreeLT K P.natDegree))
  set Ev : Fin d → Finset (degreeLT K P.natDegree × degreeLT K P.natDegree) :=
    fun j => Box.filter (fun r => P ∣ (L j).evalPair (r.1.1, r.2.1))
  have hU_eq : Box.filter (fun r => ∃ j : Fin d, P ∣ (L j).evalPair (r.1.1, r.2.1)) =
      (univ : Finset (Fin d)).biUnion Ev := by
    ext r; simp only [Ev, Box, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
  have hcard1 : ∀ j : Fin d, (Ev j).card = qK K ^ P.natDegree := fun j => by
    have h1 := card_affine_form_dvd_pow_eq (e := 1) (v := 1) hPm hPi le_rfl (L j) (hprim j)
    have hexp : 2 * 1 * P.natDegree - 1 * P.natDegree = P.natDegree := by omega
    rw [hexp, pow_one] at h1
    exact h1
  have hcard2 : ∀ a b : Fin d, a ≠ b → (Ev a ∩ Ev b).card = 1 := fun a b hab => by
    have h2 := card_two_affine_forms_dvd_pow_eq (e := 1) (v₁ := 1) (v₂ := 1)
      hPm hPi le_rfl le_rfl (L a) (L b) (hdet a b hab)
    have hexp : 2 * 1 * P.natDegree - 1 * P.natDegree - 1 * P.natDegree = 0 := by omega
    rw [hexp, pow_zero, pow_one] at h2
    have heq : Ev a ∩ Ev b = Box.filter (fun r => P ∣ (L a).evalPair (r.1.1, r.2.1) ∧
        P ∣ (L b).evalPair (r.1.1, r.2.1)) := by
      ext r; simp only [Ev, Box, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [heq]; exact h2
  have hpt_bonf : ∀ r ∈ Box,
      ((univ.filter (fun j : Fin d => r ∈ Ev j)).card : ℝ) -
        (((univ.filter (fun p : Fin d × Fin d => p.1 < p.2 ∧ r ∈ Ev p.1 ∧ r ∈ Ev p.2)).card : ℝ)) ≤
        (if r ∈ (univ : Finset (Fin d)).biUnion Ev then (1 : ℝ) else 0) ∧
      (if r ∈ (univ : Finset (Fin d)).biUnion Ev then (1 : ℝ) else 0) ≤
        ((univ.filter (fun j : Fin d => r ∈ Ev j)).card : ℝ) := by
    intro r _
    set Sr := univ.filter (fun j : Fin d => r ∈ Ev j)
    have hpair_card : (univ.filter (fun p : Fin d × Fin d => p.1 < p.2 ∧ r ∈ Ev p.1 ∧ r ∈ Ev p.2)).card * 2 =
        Sr.card * (Sr.card - 1) := by
      have h1 : (univ.filter (fun p : Fin d × Fin d => p.1 ≠ p.2 ∧ r ∈ Ev p.1 ∧ r ∈ Ev p.2)).card =
          Sr.card * (Sr.card - 1) := by
        have heq : univ.filter (fun p : Fin d × Fin d => p.1 ≠ p.2 ∧ r ∈ Ev p.1 ∧ r ∈ Ev p.2) =
            (Sr ×ˢ Sr).filter (fun p => p.1 ≠ p.2) := by
          ext ⟨a, b⟩; simp only [Sr, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]; tauto
        rw [heq, Finset.card_filter]
        have hdiag : (∑ p ∈ Sr ×ˢ Sr, if p.1 ≠ p.2 then 1 else 0) +
            (∑ p ∈ Sr ×ˢ Sr, if p.1 = p.2 then 1 else 0) = Sr.card * Sr.card := by
          rw [← Finset.sum_add_distrib]
          have : ∀ p ∈ Sr ×ˢ Sr, (if p.1 ≠ p.2 then 1 else 0) + (if p.1 = p.2 then 1 else 0) = 1 :=
            fun p _ => by by_cases h : p.1 = p.2 <;> simp [h]
          rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_product, smul_eq_mul, mul_one]
        have hdiag_eq : (∑ p ∈ Sr ×ˢ Sr, if p.1 = p.2 then 1 else 0) = Sr.card := by
          rw [Finset.sum_product]
          have : ∀ a ∈ Sr, (∑ b ∈ Sr, if a = b then 1 else 0) = 1 := fun a ha => by
            rw [Finset.sum_eq_single a]
            · simp
            · intro b _ hba; simp [hba.symm]
            · intro hna; exact absurd ha hna
          rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_one]
        rw [hdiag_eq] at hdiag
        cases hc : Sr.card with
        | zero => rw [hc] at hdiag; simp at hdiag ⊢; exact hdiag
        | succ n =>
          rw [hc] at hdiag
          have hmul : (n + 1) * n + (n + 1) = (n + 1) * (n + 1) := by ring
          simp only [Nat.add_sub_cancel]; omega
      have h2 : (univ.filter (fun p : Fin d × Fin d => p.1 ≠ p.2 ∧ r ∈ Ev p.1 ∧ r ∈ Ev p.2)).card =
          2 * (univ.filter (fun p : Fin d × Fin d => p.1 < p.2 ∧ r ∈ Ev p.1 ∧ r ∈ Ev p.2)).card := by
        set Alt := univ.filter (fun p : Fin d × Fin d => p.1 < p.2 ∧ r ∈ Ev p.1 ∧ r ∈ Ev p.2)
        set Agt := univ.filter (fun p : Fin d × Fin d => p.2 < p.1 ∧ r ∈ Ev p.1 ∧ r ∈ Ev p.2)
        have hunion : univ.filter (fun p : Fin d × Fin d => p.1 ≠ p.2 ∧ r ∈ Ev p.1 ∧ r ∈ Ev p.2) = Alt ∪ Agt := by
          ext ⟨a, b⟩; simp only [Alt, Agt, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hne, h1, h2⟩; rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact Or.inl ⟨hlt, h1, h2⟩
            · exact Or.inr ⟨hgt, h1, h2⟩
          · rintro (⟨hlt, h1, h2⟩ | ⟨hgt, h1, h2⟩)
            · exact ⟨ne_of_lt hlt, h1, h2⟩
            · exact ⟨ne_of_gt hgt, h1, h2⟩
        have hdisj : Disjoint Alt Agt := Finset.disjoint_left.mpr (fun p h1 h2 =>
          lt_asymm (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1)
        have hswap : Agt.card = Alt.card := by
          refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
          · intro p hp; obtain ⟨hlt, h1, h2⟩ := (Finset.mem_filter.mp hp).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, h2, h1⟩
          · intro p₁ _ p₂ _ heq; exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
          · intro p hp; obtain ⟨hlt, h1, h2⟩ := (Finset.mem_filter.mp hp).2
            exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, h2, h1⟩, rfl⟩
        rw [hunion, Finset.card_union_of_disjoint hdisj, hswap, two_mul]
      omega
    by_cases hmem : r ∈ (univ : Finset (Fin d)).biUnion Ev
    · rw [ite_eq_left hmem]
      obtain ⟨j, _, hjr⟩ := Finset.mem_biUnion.mp hmem
      have hSr_pos : 1 ≤ Sr.card := Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjr⟩⟩
      constructor
      · have hnat : Sr.card ≤ 1 + (univ.filter (fun p : Fin d × Fin d => p.1 < p.2 ∧ r ∈ Ev p.1 ∧ r ∈ Ev p.2)).card := by
          have : 2 * Sr.card ≤ 2 + Sr.card * (Sr.card - 1) := by
            cases hc : Sr.card with
            | zero => omega
            | succ n =>
              simp only [Nat.add_sub_cancel]
              have hn : n ≤ n * n := Nat.le_mul_self n
              nlinarith
          omega
        have hR : (Sr.card : ℝ) ≤ 1 + ((univ.filter (fun p : Fin d × Fin d => p.1 < p.2 ∧ r ∈ Ev p.1 ∧ r ∈ Ev p.2)).card : ℝ) := by
          exact_mod_cast hnat
        linarith
      · exact_mod_cast hSr_pos
    · rw [ite_eq_right hmem]
      have hSr0 : Sr.card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro j hj; exact hmem (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, (Finset.mem_filter.mp hj).2⟩)
      rw [hSr0] at hpair_card ⊢
      have hp0 : (univ.filter (fun p : Fin d × Fin d => p.1 < p.2 ∧ r ∈ Ev p.1 ∧ r ∈ Ev p.2)).card = 0 := by omega
      rw [hp0]; norm_num
  have hsum_single : (∑ r ∈ Box, ((univ.filter (fun j : Fin d => r ∈ Ev j)).card : ℝ)) =
      (d : ℝ) * (qK K : ℝ) ^ P.natDegree := by
    have hnat : (∑ r ∈ Box, (univ.filter (fun j : Fin d => r ∈ Ev j)).card) = d * qK K ^ P.natDegree := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      have h1 : ∀ j : Fin d, (∑ r ∈ Box, if r ∈ Ev j then 1 else 0) = qK K ^ P.natDegree := fun j => by
        rw [← Finset.card_filter]
        have : Box.filter (fun r => r ∈ Ev j) = Ev j := by
          ext r; simp only [Ev, Finset.mem_filter]; exact ⟨fun h' => h'.2, fun h' => ⟨h'.1, h'⟩⟩
        rw [this, hcard1 j]
      rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact_mod_cast hnat
  have hsum_pair : (∑ r ∈ Box, ((univ.filter (fun p : Fin d × Fin d => p.1 < p.2 ∧ r ∈ Ev p.1 ∧ r ∈ Ev p.2)).card : ℝ)) ≤
      (d : ℝ) ^ 2 / 2 := by
    have hnat : 2 * (∑ r ∈ Box, (univ.filter (fun p : Fin d × Fin d => p.1 < p.2 ∧ r ∈ Ev p.1 ∧ r ∈ Ev p.2)).card) ≤ d ^ 2 := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      have h1 : ∀ p : Fin d × Fin d, (∑ r ∈ Box, if p.1 < p.2 ∧ r ∈ Ev p.1 ∧ r ∈ Ev p.2 then 1 else 0) =
          if p.1 < p.2 then 1 else 0 := fun p => by
        by_cases hlt : p.1 < p.2
        · rw [ite_eq_left hlt]
          have : (∑ r ∈ Box, if p.1 < p.2 ∧ r ∈ Ev p.1 ∧ r ∈ Ev p.2 then 1 else 0) = (Ev p.1 ∩ Ev p.2).card := by
            rw [← Finset.card_filter]
            congr 1; ext r; simp only [Ev, Box, Finset.mem_filter, Finset.mem_inter, Finset.mem_univ, true_and, hlt]
          rw [this, hcard2 p.1 p.2 (ne_of_lt hlt)]
        · rw [ite_eq_right hlt]
          exact Finset.sum_eq_zero (fun _ _ => by simp [hlt])
      rw [Finset.sum_congr rfl (fun p _ => h1 p), ← Finset.card_filter]
      set Alt := univ.filter (fun p : Fin d × Fin d => p.1 < p.2)
      set Agt := univ.filter (fun p : Fin d × Fin d => p.2 < p.1)
      have hdisj : Disjoint Alt Agt := Finset.disjoint_left.mpr (fun p h1' h2' =>
        lt_asymm (Finset.mem_filter.mp h1').2 (Finset.mem_filter.mp h2').2)
      have hswap : Agt.card = Alt.card :=
        Finset.card_bij (fun p _ => (p.2, p.1))
          (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
          (fun _ _ _ _ heq => Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq))
          (fun p hp => ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩)
      have hle : (Alt ∪ Agt).card ≤ (univ : Finset (Fin d × Fin d)).card := Finset.card_le_card (Finset.subset_univ _)
      rw [Finset.card_union_of_disjoint hdisj, hswap, ← two_mul, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ← sq] at hle
      exact hle
    have hR : 2 * (∑ r ∈ Box, ((univ.filter (fun p : Fin d × Fin d => p.1 < p.2 ∧ r ∈ Ev p.1 ∧ r ∈ Ev p.2)).card : ℝ)) ≤ (d : ℝ) ^ 2 := by
      exact_mod_cast hnat
    linarith
  have hcard_eq : ((Box.filter (fun r => ∃ j : Fin d, P ∣ (L j).evalPair (r.1.1, r.2.1))).card : ℝ) =
      ∑ r ∈ Box, if r ∈ (univ : Finset (Fin d)).biUnion Ev then (1 : ℝ) else 0 := by
    rw [hU_eq, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2; ext r; simp only [Box, Finset.mem_filter, Finset.mem_univ, true_and]
  have hlo_sum : (d : ℝ) * (qK K : ℝ) ^ P.natDegree - (d : ℝ) ^ 2 / 2 ≤
      ((Box.filter (fun r => ∃ j : Fin d, P ∣ (L j).evalPair (r.1.1, r.2.1))).card : ℝ) := by
    rw [hcard_eq]
    have h := Finset.sum_le_sum (fun r hr => (hpt_bonf r hr).1)
    rw [Finset.sum_sub_distrib, hsum_single] at h; linarith
  have hhi_sum : ((Box.filter (fun r => ∃ j : Fin d, P ∣ (L j).evalPair (r.1.1, r.2.1))).card : ℝ) ≤
      (d : ℝ) * (qK K : ℝ) ^ P.natDegree := by
    rw [hcard_eq]
    have h := Finset.sum_le_sum (fun r hr => (hpt_bonf r hr).2)
    rwa [hsum_single] at h
  have hpow2 : (qK K : ℝ) ^ (2 * P.natDegree) = ((qK K : ℝ) ^ P.natDegree) ^ 2 := by rw [mul_comm, pow_mul]
  unfold twoVarLocalNu; rw [probModPairK_eq_div (M := P), hpow2]
  constructor
  · rw [show (d : ℝ) / (qK K : ℝ) ^ P.natDegree - (d : ℝ) ^ 2 / (2 * ((qK K : ℝ) ^ P.natDegree) ^ 2) =
        ((d : ℝ) * (qK K : ℝ) ^ P.natDegree - (d : ℝ) ^ 2 / 2) / ((qK K : ℝ) ^ P.natDegree) ^ 2 by
      field_simp [pow_ne_zero _ hqpos.ne']]
    exact div_le_div_of_nonneg_right hlo_sum (by positivity)
  · rw [show (d : ℝ) / (qK K : ℝ) ^ P.natDegree =
        ((d : ℝ) * (qK K : ℝ) ^ P.natDegree) / ((qK K : ℝ) ^ P.natDegree) ^ 2 by
      field_simp [pow_ne_zero _ hqpos.ne']]
    exact div_le_div_of_nonneg_right hhi_sum (by positivity)

private theorem exp_le_one_add_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + 2 * x := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hpos : 0 < 1 - x := by linarith
  rw [Real.exp_neg] at h1
  have h2 : Real.exp x ≤ (1 - x)⁻¹ := by
    have := inv_anti₀ hpos h1; rwa [inv_inv] at this
  have h3 : (1 - x)⁻¹ ≤ 1 + 2 * x := by
    rw [inv_le_iff_one_le_mul₀ hpos]; nlinarith
  exact h2.trans h3

/-- **Lemma 2.4 (Zero-Remainder 2-Variable d-Form Selberg Upper Bound + Patch B4)**:
Given `h`, `L`, monic `C`, nonzero `Dbad`, and sieve parameters satisfying
`2 * (deg(lcmModK C) + 2 * Dsieve) ≤ n`, `2 * d * z ≤ Dsieve`, `1 ≤ Dsieve`,
`jMin ≤ z`, where `2 * d < q^{jMin}`, the sifted joint event `X_C ∧ A_C ∧ (∀ P ∈ P', ∀ j, P ∤ L_j)`
has probability at most `P(X_C ∧ A_C)` times the exact Markov-Selberg factor with Patch B4! -/
theorem prob_eventXC_and_eventAC_and_sifted_le {n k d Dsieve z jMin : ℕ}
    (hd : 1 ≤ d) (hDpos : 1 ≤ Dsieve) (hjMin1 : 1 ≤ jMin) (hjz : jMin ≤ z)
    (hdz : 2 * d * z ≤ Dsieve)
    (h : Fin k → K[X]) (L : Fin d → AffineForm2K K) (C : Fin d → K[X])
    (hCm : ∀ j, (C j).Monic)
    {Dbad : K[X]} (hDbad0 : Dbad ≠ 0)
    (hbudget : 2 * ((lcmModK C).natDegree + 2 * Dsieve) ≤ n)
    (hjMin_gt : 2 * d < qK K ^ jMin)
    (hprim : ∀ P ∈ smoothPrimesK K z, jMin ≤ P.natDegree → ¬ (P ∣ Dbad) →
      ∀ j : Fin d, ¬ (P ∣ (L j).α₁) ∨ ¬ (P ∣ (L j).α₀))
    (hdet : ∀ P ∈ smoothPrimesK K z, jMin ≤ P.natDegree → ¬ (P ∣ Dbad) →
      ∀ a b : Fin d, a ≠ b → ¬ (P ∣ (L a).det2 (L b))) :
    let Pset := (smoothPrimesK K z).filter
      (fun P => jMin ≤ P.natDegree ∧ ¬ (P ∣ Dbad) ∧ ¬ (P ∣ lcmModK C))
    probMonicDegK K n (fun F =>
      eventXC h (lcmModK C) F ∧
      eventAC (fun j => (L j).evalPoly) C F ∧
      (∀ P ∈ Pset, ∀ j : Fin d, ¬ (P ∣ (L j).evalPoly F))) ≤
      probMonicDegK K n (fun F => eventXC h (lcmModK C) F ∧ eventAC (fun j => (L j).evalPoly) C F) *
        (2 * (Real.exp 5 * (jMin : ℝ) / ((z + 1 : ℕ) : ℝ)) ^ d *
          Real.exp (∑ P ∈ (irredSuppK Dbad).filter (fun P => jMin ≤ P.natDegree),
            (d : ℝ) / (qK K : ℝ) ^ P.natDegree) *
          ∏ P ∈ (irredSuppK (lcmModK C)).filter (fun P => jMin ≤ P.natDegree),
            (1 + 2 * (d : ℝ) / (qK K : ℝ) ^ P.natDegree)) := by
  intro Pset
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hq2 : (2 : ℝ) ≤ (qK K : ℝ) := qK_cast_ge_two (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by linarith
  set ν : K[X] → ℝ := twoVarLocalNu L
  have hPset_props : ∀ P ∈ Pset, P.Monic ∧ Irreducible P ∧ jMin ≤ P.natDegree ∧ P.natDegree ≤ z ∧
      ¬ (P ∣ Dbad) ∧ ¬ (P ∣ lcmModK C) := fun P hP => by
    have hf := Finset.mem_filter.mp hP
    have hs := mem_smoothPrimesK.mp hf.1
    exact ⟨hs.1, hs.2.2.2, hf.2.1, hs.2.2.1, hf.2.2.1, hf.2.2.2⟩
  have hν_bounds : ∀ P ∈ Pset,
      (d : ℝ) / (qK K : ℝ) ^ P.natDegree - ((d : ℝ) ^ 2) / (2 * ((qK K : ℝ) ^ P.natDegree) ^ 2) ≤ ν P ∧
      ν P ≤ (d : ℝ) / (qK K : ℝ) ^ P.natDegree ∧
      0 < ν P ∧ ν P < 1 / 2 := by
    intro P hP
    obtain ⟨hPm, hPi, hjP, _, hndD, _⟩ := hPset_props P hP
    have hsm : P ∈ smoothPrimesK K z := (Finset.mem_filter.mp hP).1
    obtain ⟨hlo, hhi⟩ := twoVar_dform_local_nu_bounds L hPm hPi (hprim P hsm hjP hndD) (hdet P hsm hjP hndD)
    have h2d_lt : (2 * d : ℝ) < (qK K : ℝ) ^ P.natDegree := by
      have h1 : 2 * d < qK K ^ P.natDegree :=
        lt_of_lt_of_le hjMin_gt (Nat.pow_le_pow_right (by exact_mod_cast (by linarith : (1 : ℝ) ≤ qK K)) hjP)
      exact_mod_cast h1
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hqP_pos : (0 : ℝ) < (qK K : ℝ) ^ P.natDegree := by positivity
    have hlt_half : (d : ℝ) / (qK K : ℝ) ^ P.natDegree < 1 / 2 := by
      rw [div_lt_div_iff₀ hqP_pos (by norm_num)]; linarith
    have hlo_pos : 0 < (d : ℝ) / (qK K : ℝ) ^ P.natDegree - ((d : ℝ) ^ 2) / (2 * ((qK K : ℝ) ^ P.natDegree) ^ 2) := by
      rw [sub_pos, div_lt_div_iff₀ (by positivity) hqP_pos]
      have hm1 : (d : ℝ) * (2 * (d : ℝ)) < (d : ℝ) * (qK K : ℝ) ^ P.natDegree :=
        mul_lt_mul_of_pos_left h2d_lt hd_pos
      have hm2 : (d : ℝ) ^ 2 * (qK K : ℝ) ^ P.natDegree < (d : ℝ) * ((qK K : ℝ) ^ P.natDegree) ^ 2 := by
        nlinarith [hqP_pos]
      nlinarith
    exact ⟨hlo, hhi, lt_of_lt_of_le hlo_pos hlo, lt_of_le_of_lt hhi hlt_half⟩
  set U := Pset.powerset.filter (fun S => (∑ P ∈ S, P.natDegree) ≤ Dsieve)
  set g : Finset K[X] → ℝ := fun S => ∏ P ∈ S, ν P
  set hsel : Finset K[X] → ℝ := fun S => ∏ P ∈ S, ((ν P)⁻¹ - 1)
  set J := ∑ E ∈ U, (hsel E)⁻¹
  obtain ⟨hJpos, lam, hlam0, hquad⟩ :=
    genSelberg_optimal_form Pset Dsieve ν (fun P hP => ⟨(hν_bounds P hP).2.2.1, by linarith [(hν_bounds P hP).2.2.2]⟩)
  set M_C := lcmModK C
  have hsel_le : probMonicDegK K n (fun F =>
      eventXC h M_C F ∧ eventAC (fun j => (L j).evalPoly) C F ∧
      (∀ P ∈ Pset, ∀ j : Fin d, ¬ (P ∣ (L j).evalPoly F))) ≤
      probMonicDegK K n (fun F => eventXC h M_C F ∧ eventAC (fun j => (L j).evalPoly) C F) * J⁻¹ := by
    let Zev : Finset K[X] → K[X] → Prop := fun S F => ∀ P ∈ S, ∃ j : Fin d, P ∣ (L j).evalPoly F
    have hZ_union : ∀ S₁ S₂ F, Zev (S₁ ∪ S₂) F ↔ (Zev S₁ F ∧ Zev S₂ F) := fun S₁ S₂ F => by
      dsimp only [Zev]; simp only [Finset.mem_union]
      exact ⟨fun h' => ⟨fun P hP => h' P (Or.inl hP), fun P hP => h' P (Or.inr hP)⟩,
        fun ⟨h1, h2⟩ P hP => hP.elim (h1 P) (h2 P)⟩
    have hZ_prob : ∀ S₁ ∈ U, ∀ S₂ ∈ U,
        probMonicDegK K n (fun F => eventXC h M_C F ∧ eventAC (fun j => (L j).evalPoly) C F ∧ Zev (S₁ ∪ S₂) F) =
        probMonicDegK K n (fun F => eventXC h M_C F ∧ eventAC (fun j => (L j).evalPoly) C F) * g (S₁ ∪ S₂) := by
      intro S₁ hS₁ S₂ hS₂
      set T := S₁ ∪ S₂
      have hTsub : T ⊆ Pset := Finset.union_subset (Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1)
        (Finset.mem_powerset.mp (Finset.mem_filter.mp hS₂).1)
      have hTmon : ∀ P ∈ T, P.Monic := fun P hP => (hPset_props P (hTsub hP)).1
      have hTirr : ∀ P ∈ T, Irreducible P := fun P hP => (hPset_props P (hTsub hP)).2.1
      have hTpr : ∀ P ∈ T, Prime P := fun P hP => UniqueFactorizationMonoid.irreducible_iff_prime.mp (hTirr P hP)
      set u := ∏ P ∈ T, P
      have hum : u.Monic := Polynomial.monic_prod_of_monic T _ hTmon
      have hudeg : u.natDegree ≤ 2 * Dsieve := by
        rw [Polynomial.natDegree_prod_of_monic T _ hTmon]
        have h1 := (Finset.mem_filter.mp hS₁).2; have h2 := (Finset.mem_filter.mp hS₂).2
        have hui := Finset.sum_union_inter (s₁ := S₁) (s₂ := S₂) (f := Polynomial.natDegree)
        have hTsum : (∑ P ∈ T, P.natDegree) = ∑ P ∈ S₁ ∪ S₂, P.natDegree := rfl
        omega
      have hcop : IsCoprime M_C u := IsCoprime.prod_right (fun P hP =>
        ((hTirr P hP).coprime_iff_not_dvd.mpr (hPset_props P (hTsub hP)).2.2.2.2.2).symm)
      have h2deg : 2 * (M_C.natDegree + u.natDegree) ≤ n := by omega
      let QT : K[X] × K[X] → Prop := fun r =>
        ∀ P ∈ T, ∃ j : Fin d, P ∣ (L j).evalPair (r.1 %ₘ P, r.2 %ₘ P)
      have hZmeas : ∀ F : K[X], Zev T F ↔ QT (split0K F %ₘ u, split1K F %ₘ u) := by
        intro F; dsimp only [Zev, QT]
        refine forall₂_congr (fun P hP => exists_congr (fun j => ?_))
        have hPu : P ∣ u := Finset.dvd_prod_of_mem id hP
        have hmodP : ∀ p : K[X], (p %ₘ u) %ₘ P = p %ₘ P := fun p =>
          modByMonic_eq_of_dvd_sub_K (hTmon P hP)
            (dvd_trans hPu (by simpa [neg_sub] using dvd_neg.mpr (dvd_sub_modByMonic_K p u)))
        rw [hmodP, hmodP]
        have hd0 : P ∣ split0K F - split0K F %ₘ P := dvd_sub_modByMonic_K (split0K F) P
        have hd1 : P ∣ split1K F - split1K F %ₘ P := dvd_sub_modByMonic_K (split1K F) P
        have hdiff : (L j).evalPoly F - (L j).evalPair (split0K F %ₘ P, split1K F %ₘ P) =
            (L j).α₁ * (split0K F - split0K F %ₘ P) + (L j).α₀ * (split1K F - split1K F %ₘ P) := by
          unfold AffineForm2K.evalPoly AffineForm2K.evalPair; ring
        have hd : P ∣ (L j).evalPoly F - (L j).evalPair (split0K F %ₘ P, split1K F %ₘ P) := by
          rw [hdiff]; exact dvd_add (dvd_mul_of_dvd_right hd0 _) (dvd_mul_of_dvd_right hd1 _)
        constructor
        · intro h1; rw [show (L j).evalPair (split0K F %ₘ P, split1K F %ₘ P) =
            (L j).evalPoly F - ((L j).evalPoly F - (L j).evalPair (split0K F %ₘ P, split1K F %ₘ P)) by ring]
          exact dvd_sub h1 hd
        · intro h1; rw [show (L j).evalPoly F =
            (L j).evalPair (split0K F %ₘ P, split1K F %ₘ P) + ((L j).evalPoly F - (L j).evalPair (split0K F %ₘ P, split1K F %ₘ P)) by ring]
          exact dvd_add h1 hd
      rw [prob_eventXC_and_eventAC_and_coprime_eq h L C hCm hum hcop h2deg (Zev T) QT hZmeas]
      congr 1
      rw [prob_monicDegK_of_modByMonic hum (by omega) (Zev T) QT hZmeas]
      have hTcop : ∀ P ∈ T, ∀ Q ∈ T, P ≠ Q → IsCoprime P Q := fun P hP Q hQ hne =>
        (hTirr P hP).coprime_iff_not_dvd.mpr (fun hd =>
          hne (monic_prime_dvd_prime_eq (hTmon P hP) (hTmon Q hQ) (hTpr P hP) (hTpr Q hQ) hd))
      exact probModPairK_finset_prod T id hTmon hTcop (fun P r => ∃ j : Fin d, P ∣ (L j).evalPair r)
    set E_sift := (univ : Finset (MonicDegK K n)).filter (fun F =>
      eventXC h M_C F.1 ∧ eventAC (fun j => (L j).evalPoly) C F.1 ∧
      (∀ P ∈ Pset, ∀ j : Fin d, ¬ (P ∣ (L j).evalPoly F.1)))
    have hcard_le : (E_sift.card : ℝ) ≤
        ∑ F : MonicDegK K n,
          (if eventXC h M_C F.1 ∧ eventAC (fun j => (L j).evalPoly) C F.1 then (1 : ℝ) else 0) *
          (∑ S ∈ U, if Zev S F.1 then lam S else 0) ^ 2 := by
      have h1 : (E_sift.card : ℝ) = ∑ _F ∈ E_sift, (1 : ℝ) := by simp
      rw [h1]
      refine (Finset.sum_le_sum (fun F hF => ?_)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E_sift)
          (fun F _ _ => mul_nonneg (by split_ifs <;> norm_num) (sq_nonneg _)))
      obtain ⟨hX, hA, hns⟩ := (Finset.mem_filter.mp hF).2
      rw [ite_eq_left ⟨hX, hA⟩, one_mul]
      have hsum1 : (∑ S ∈ U, if Zev S F.1 then lam S else 0) = 1 := by
        rw [Finset.sum_eq_single ∅]
        · simp [Zev, hlam0]
        · intro S hS hne
          rw [ite_eq_right]
          intro hZ
          obtain ⟨P, hPS⟩ := Finset.nonempty_iff_ne_empty.mpr hne
          obtain ⟨j, hPj⟩ := hZ P hPS
          exact hns P ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) hPS) j hPj
        · intro hnot; exact absurd (by simp [U]) hnot
      rw [hsum1]; norm_num
    have hEsift_prob : probMonicDegK K n (fun F =>
        eventXC h M_C F ∧ eventAC (fun j => (L j).evalPoly) C F ∧
        (∀ P ∈ Pset, ∀ j : Fin d, ¬ (P ∣ (L j).evalPoly F))) =
        (E_sift.card : ℝ) / (qK K : ℝ) ^ n := probMonicDegK_eq_div _
    rw [hEsift_prob]
    have hdiv_le : (E_sift.card : ℝ) / (qK K : ℝ) ^ n ≤
        (∑ F : MonicDegK K n,
          (if eventXC h M_C F.1 ∧ eventAC (fun j => (L j).evalPoly) C F.1 then (1 : ℝ) else 0) *
          (∑ S ∈ U, if Zev S F.1 then lam S else 0) ^ 2) / (qK K : ℝ) ^ n :=
      div_le_div_of_nonneg_right hcard_le (by positivity)
    refine hdiv_le.trans_eq ?_
    have hexp_sq : (∑ F : MonicDegK K n,
        (if eventXC h M_C F.1 ∧ eventAC (fun j => (L j).evalPoly) C F.1 then (1 : ℝ) else 0) *
        (∑ S ∈ U, if Zev S F.1 then lam S else 0) ^ 2) / (qK K : ℝ) ^ n =
        ∑ S₁ ∈ U, ∑ S₂ ∈ U, lam S₁ * lam S₂ *
          probMonicDegK K n (fun F => eventXC h M_C F ∧ eventAC (fun j => (L j).evalPoly) C F ∧ Zev (S₁ ∪ S₂) F) := by
      have hinner : ∀ F : MonicDegK K n,
          (if eventXC h M_C F.1 ∧ eventAC (fun j => (L j).evalPoly) C F.1 then (1 : ℝ) else 0) *
          (∑ S ∈ U, if Zev S F.1 then lam S else 0) ^ 2 =
          ∑ S₁ ∈ U, ∑ S₂ ∈ U,
            if eventXC h M_C F.1 ∧ eventAC (fun j => (L j).evalPoly) C F.1 ∧ Zev (S₁ ∪ S₂) F.1
            then lam S₁ * lam S₂ else 0 := fun F => by
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun S₁ _ => ?_)
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun S₂ _ => ?_)
        simp only [hZ_union]
        by_cases hX : eventXC h M_C F.1 <;> by_cases hA : eventAC (fun j => (L j).evalPoly) C F.1 <;>
          by_cases h1 : Zev S₁ F.1 <;> by_cases h2 : Zev S₂ F.1 <;> simp [hX, hA, h1, h2]
      simp_rw [hinner]
      rw [Finset.sum_comm, div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun S₁ _ => ?_)
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun S₂ _ => ?_)
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hprob_eq : probMonicDegK K n (fun F => eventXC h M_C F ∧ eventAC (fun j => (L j).evalPoly) C F ∧ Zev (S₁ ∪ S₂) F) =
          (((univ : Finset (MonicDegK K n)).filter (fun F =>
            eventXC h M_C F.1 ∧ eventAC (fun j => (L j).evalPoly) C F.1 ∧ Zev (S₁ ∪ S₂) F.1)).card : ℝ) / (qK K : ℝ) ^ n :=
        probMonicDegK_eq_div _
      rw [hprob_eq]; ring
    rw [hexp_sq]
    have hrew : (∑ S₁ ∈ U, ∑ S₂ ∈ U, lam S₁ * lam S₂ *
        probMonicDegK K n (fun F => eventXC h M_C F ∧ eventAC (fun j => (L j).evalPoly) C F ∧ Zev (S₁ ∪ S₂) F)) =
        probMonicDegK K n (fun F => eventXC h M_C F ∧ eventAC (fun j => (L j).evalPoly) C F) *
        ∑ S₁ ∈ U, ∑ S₂ ∈ U, lam S₁ * lam S₂ * g (S₁ ∪ S₂) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun S₁ hS₁ => ?_)
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun S₂ hS₂ => ?_)
      rw [hZ_prob S₁ hS₁ S₂ hS₂]; ring
    rw [hrew, hquad]
  have hmean : (∑ P ∈ Pset, (P.natDegree : ℝ) * ν P) ≤ (Dsieve : ℝ) / 2 := by
    have hPsub : Pset ⊆ (Finset.Icc 1 z).biUnion (monicIrredFinsetK K) := fun P hP => by
      have hm := mem_smoothPrimesK.mp (Finset.mem_filter.mp hP).1
      exact Finset.mem_biUnion.mpr ⟨P.natDegree, Finset.mem_Icc.mpr ⟨hm.2.1, hm.2.2.1⟩,
        mem_monicIrredFinsetK.mpr ⟨hm.1, rfl, hm.2.2.2⟩⟩
    calc ∑ P ∈ Pset, (P.natDegree : ℝ) * ν P
        ≤ ∑ P ∈ Pset, (P.natDegree : ℝ) * ((d : ℝ) / (qK K : ℝ) ^ P.natDegree) :=
          Finset.sum_le_sum (fun P hP => mul_le_mul_of_nonneg_left (hν_bounds P hP).2.1 (Nat.cast_nonneg _))
      _ ≤ ∑ P ∈ (Finset.Icc 1 z).biUnion (monicIrredFinsetK K),
            (P.natDegree : ℝ) * ((d : ℝ) / (qK K : ℝ) ^ P.natDegree) :=
          Finset.sum_le_sum_of_subset_of_nonneg hPsub (fun _ _ _ => by positivity)
      _ = ∑ j ∈ Finset.Icc 1 z, ∑ P ∈ monicIrredFinsetK K j,
            (P.natDegree : ℝ) * ((d : ℝ) / (qK K : ℝ) ^ P.natDegree) := by
          rw [Finset.sum_biUnion]
          intro a _ b _ hab; rw [Function.onFun, Finset.disjoint_left]; intro P ha hb
          exact hab ((mem_monicIrredFinsetK.mp ha).2.1.symm.trans (mem_monicIrredFinsetK.mp hb).2.1)
      _ ≤ ∑ _j ∈ Finset.Icc 1 z, (d : ℝ) := by
          refine Finset.sum_le_sum (fun j hj => ?_)
          have hj1 := (Finset.mem_Icc.mp hj).1
          have hcongr : (∑ P ∈ monicIrredFinsetK K j, (P.natDegree : ℝ) * ((d : ℝ) / (qK K : ℝ) ^ P.natDegree)) =
              ((j * Iq K j : ℕ) : ℝ) / (qK K : ℝ) ^ j * (d : ℝ) := by
            rw [Finset.sum_congr rfl (fun P hP => by rw [(mem_monicIrredFinsetK.mp hP).2.1]),
              Finset.sum_const, nsmul_eq_mul]
            change (Iq K j : ℝ) * ((j : ℝ) * ((d : ℝ) / (qK K : ℝ) ^ j)) = _
            push_cast; ring
          rw [hcongr]
          have hup : ((j * Iq K j : ℕ) : ℝ) / (qK K : ℝ) ^ j ≤ 1 := by
            rw [div_le_one (by positivity)]; exact_mod_cast Iq_upper_bound (K := K) hj1
          nlinarith [show (0 : ℝ) ≤ (d : ℝ) by positivity]
      _ = (z : ℝ) * (d : ℝ) := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
      _ ≤ (Dsieve : ℝ) / 2 := by
          have hR : (2 : ℝ) * (d : ℝ) * (z : ℝ) ≤ (Dsieve : ℝ) := by exact_mod_cast hdz
          linarith
  have hmarkov := genSelberg_markov_J_ge Pset Dsieve ν
    (fun P hP => ⟨(hν_bounds P hP).2.2.1, by linarith [(hν_bounds P hP).2.2.2]⟩) hDpos hmean
  set Pi := ∏ P ∈ Pset, (1 - ν P)⁻¹
  have hPi_pos : 0 < Pi := Finset.prod_pos (fun P hP => inv_pos.mpr (by linarith [(hν_bounds P hP).2.2.2]))
  have hJinv_le : J⁻¹ ≤ 2 / Pi := by
    rw [inv_eq_one_div, div_le_div_iff₀ hJpos hPi_pos]; linarith
  have hlogPi_ge : Real.log Pi ≥
      (d : ℝ) * Real.log (((z + 1 : ℕ) : ℝ) / (jMin : ℝ)) - 5 * (d : ℝ) -
        (∑ P ∈ (irredSuppK Dbad).filter (fun P => jMin ≤ P.natDegree), (d : ℝ) / (qK K : ℝ) ^ P.natDegree) -
        (∑ P ∈ (irredSuppK M_C).filter (fun P => jMin ≤ P.natDegree), (d : ℝ) / (qK K : ℝ) ^ P.natDegree) := by
    have hlog_eq : Real.log Pi = ∑ P ∈ Pset, (-Real.log (1 - ν P)) := by
      dsimp only [Pi]
      rw [Real.log_prod (fun P hP => (inv_pos.mpr (by linarith [(hν_bounds P hP).2.2.2])).ne')]
      exact Finset.sum_congr rfl (fun P _ => Real.log_inv _)
    have hlog_ge_sum : ∑ P ∈ Pset, ν P ≤ Real.log Pi := by
      rw [hlog_eq]
      refine Finset.sum_le_sum (fun P hP => ?_)
      have h1 := Real.log_le_sub_one_of_pos (by linarith [(hν_bounds P hP).2.2.2] : 0 < 1 - ν P)
      linarith
    set AllP := (Finset.Icc jMin z).biUnion (monicIrredFinsetK K)
    have hAllP_split : ∑ P ∈ AllP, (d : ℝ) / (qK K : ℝ) ^ P.natDegree ≤
        (∑ P ∈ Pset, (d : ℝ) / (qK K : ℝ) ^ P.natDegree) +
        (∑ P ∈ (irredSuppK Dbad).filter (fun P => jMin ≤ P.natDegree), (d : ℝ) / (qK K : ℝ) ^ P.natDegree) +
        (∑ P ∈ (irredSuppK M_C).filter (fun P => jMin ≤ P.natDegree), (d : ℝ) / (qK K : ℝ) ^ P.natDegree) := by
      have hcov : AllP ⊆ Pset ∪ (irredSuppK Dbad).filter (fun P => jMin ≤ P.natDegree) ∪
          (irredSuppK M_C).filter (fun P => jMin ≤ P.natDegree) := by
        intro P hP
        obtain ⟨j, hj, hPj⟩ := Finset.mem_biUnion.mp hP
        obtain ⟨hPm, rfl, hPi⟩ := mem_monicIrredFinsetK.mp hPj
        obtain ⟨hjlo, hjhi⟩ := Finset.mem_Icc.mp hj
        by_cases hD : P ∣ Dbad
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨(mem_irredSuppK_iff hDbad0).mpr ⟨hPm, hPi, hD⟩, hjlo⟩))
        · by_cases hM : P ∣ M_C
          · exact Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨(mem_irredSuppK_iff (lcmModK_monic C).ne_zero).mpr ⟨hPm, hPi, hM⟩, hjlo⟩)
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨mem_smoothPrimesK.mpr ⟨hPm, le_trans hjMin1 hjlo, hjhi, hPi⟩, hjlo, hD, hM⟩))
      calc ∑ P ∈ AllP, (d : ℝ) / (qK K : ℝ) ^ P.natDegree
          ≤ ∑ P ∈ Pset ∪ (irredSuppK Dbad).filter (fun P => jMin ≤ P.natDegree) ∪
              (irredSuppK M_C).filter (fun P => jMin ≤ P.natDegree), (d : ℝ) / (qK K : ℝ) ^ P.natDegree :=
            Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => by positivity)
        _ ≤ _ := by
            have h1 := sum_union_le_of_nonneg (s₁ := Pset ∪ (irredSuppK Dbad).filter (fun P => jMin ≤ P.natDegree))
              (s₂ := (irredSuppK M_C).filter (fun P => jMin ≤ P.natDegree))
              (f := fun P => (d : ℝ) / (qK K : ℝ) ^ P.natDegree) (fun _ _ => by positivity)
            have h2 := sum_union_le_of_nonneg (s₁ := Pset)
              (s₂ := (irredSuppK Dbad).filter (fun P => jMin ≤ P.natDegree))
              (f := fun P => (d : ℝ) / (qK K : ℝ) ^ P.natDegree) (fun _ _ => by positivity)
            linarith
    have hAllP_eq : ∑ P ∈ AllP, (d : ℝ) / (qK K : ℝ) ^ P.natDegree =
        (d : ℝ) * ∑ j ∈ Finset.Icc jMin z, (Iq K j : ℝ) / (qK K : ℝ) ^ j := by
      dsimp only [AllP]; rw [Finset.sum_biUnion, Finset.mul_sum]
      · refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Finset.sum_congr rfl (fun P hP => by rw [(mem_monicIrredFinsetK.mp hP).2.1]),
          Finset.sum_const, nsmul_eq_mul]; change (Iq K j : ℝ) * _ = _; ring
      · intro a _ b _ hab; rw [Function.onFun, Finset.disjoint_left]; intro P ha hb
        exact hab ((mem_monicIrredFinsetK.mp ha).2.1.symm.trans (mem_monicIrredFinsetK.mp hb).2.1)
    have hquad_tail : ∑ P ∈ Pset, ((d : ℝ) ^ 2) / (2 * ((qK K : ℝ) ^ P.natDegree) ^ 2) ≤ (d : ℝ) := by
      have hPsubAll : Pset ⊆ AllP := fun P hP => by
        obtain ⟨hPm, hPi, hjlo, hjhi, _, _⟩ := hPset_props P hP
        exact Finset.mem_biUnion.mpr ⟨P.natDegree, Finset.mem_Icc.mpr ⟨hjlo, hjhi⟩,
          mem_monicIrredFinsetK.mpr ⟨hPm, rfl, hPi⟩⟩
      calc ∑ P ∈ Pset, ((d : ℝ) ^ 2) / (2 * ((qK K : ℝ) ^ P.natDegree) ^ 2)
          ≤ ∑ P ∈ AllP, ((d : ℝ) ^ 2) / (2 * ((qK K : ℝ) ^ P.natDegree) ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hPsubAll (fun _ _ _ => by positivity)
        _ = ((d : ℝ) ^ 2 / 2) * ∑ j ∈ Finset.Icc jMin z, (Iq K j : ℝ) / ((qK K : ℝ) ^ j) ^ 2 := by
            dsimp only [AllP]; rw [Finset.sum_biUnion, Finset.mul_sum]
            · refine Finset.sum_congr rfl (fun j _ => ?_)
              rw [Finset.sum_congr rfl (fun P hP => by rw [(mem_monicIrredFinsetK.mp hP).2.1]),
                Finset.sum_const, nsmul_eq_mul]; change (Iq K j : ℝ) * _ = _; ring
            · intro a _ b _ hab; rw [Function.onFun, Finset.disjoint_left]; intro P ha hb
              exact hab ((mem_monicIrredFinsetK.mp ha).2.1.symm.trans (mem_monicIrredFinsetK.mp hb).2.1)
        _ ≤ ((d : ℝ) ^ 2 / 2) * (2 / ((jMin : ℝ) * (qK K : ℝ) ^ jMin)) :=
            mul_le_mul_of_nonneg_left (sum_Iq_div_qpow_sq_le hjMin1) (by positivity)
        _ ≤ (d : ℝ) := by
            have h2dR : (2 : ℝ) * (d : ℝ) ≤ (qK K : ℝ) ^ jMin := by exact_mod_cast le_of_lt hjMin_gt
            have hj1R : (1 : ℝ) ≤ (jMin : ℝ) := by exact_mod_cast hjMin1
            have hden : (d : ℝ) ≤ (jMin : ℝ) * (qK K : ℝ) ^ jMin := by
              nlinarith [show (0 : ℝ) < (qK K : ℝ) ^ jMin by positivity]
            rw [show ((d : ℝ) ^ 2 / 2) * (2 / ((jMin : ℝ) * (qK K : ℝ) ^ jMin)) =
              (d : ℝ) * ((d : ℝ) / ((jMin : ℝ) * (qK K : ℝ) ^ jMin)) by ring]
            have hdiv1 : (d : ℝ) / ((jMin : ℝ) * (qK K : ℝ) ^ jMin) ≤ 1 :=
              (div_le_one (by positivity)).mpr hden
            nlinarith [show (0 : ℝ) ≤ (d : ℝ) by positivity]
    have hsum_nu : ∑ P ∈ Pset, ((d : ℝ) / (qK K : ℝ) ^ P.natDegree) -
        ∑ P ∈ Pset, ((d : ℝ) ^ 2) / (2 * ((qK K : ℝ) ^ P.natDegree) ^ 2) ≤ ∑ P ∈ Pset, ν P := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum (fun P hP => (hν_bounds P hP).1)
    have hmert := mul_le_mul_of_nonneg_left (sum_Iq_div_qpow_ge (K := K) hjMin1 hjz) (Nat.cast_nonneg d)
    linarith
  have hPi_inv_le : 2 / Pi ≤
      2 * (Real.exp 5 * (jMin : ℝ) / ((z + 1 : ℕ) : ℝ)) ^ d *
        Real.exp (∑ P ∈ (irredSuppK Dbad).filter (fun P => jMin ≤ P.natDegree),
          (d : ℝ) / (qK K : ℝ) ^ P.natDegree) *
        ∏ P ∈ (irredSuppK M_C).filter (fun P => jMin ≤ P.natDegree),
          (1 + 2 * (d : ℝ) / (qK K : ℝ) ^ P.natDegree) := by
    have hMC_prod : Real.exp (∑ P ∈ (irredSuppK M_C).filter (fun P => jMin ≤ P.natDegree),
          (d : ℝ) / (qK K : ℝ) ^ P.natDegree) ≤
        ∏ P ∈ (irredSuppK M_C).filter (fun P => jMin ≤ P.natDegree),
          (1 + 2 * (d : ℝ) / (qK K : ℝ) ^ P.natDegree) := by
      rw [Real.exp_sum]
      refine Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) (fun P hP => ?_)
      have hjP : jMin ≤ P.natDegree := (Finset.mem_filter.mp hP).2
      have h2d_le : (2 * d : ℝ) ≤ (qK K : ℝ) ^ P.natDegree := by
        exact_mod_cast le_of_lt (lt_of_lt_of_le hjMin_gt (Nat.pow_le_pow_right (by exact_mod_cast (by linarith : (1 : ℝ) ≤ qK K)) hjP))
      have hx_le : (d : ℝ) / (qK K : ℝ) ^ P.natDegree ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have := exp_le_one_add_two_mul (by positivity : 0 ≤ (d : ℝ) / (qK K : ℝ) ^ P.natDegree) hx_le
      simpa only [mul_div_assoc] using this
    have hexp_main : Real.exp (-((d : ℝ) * Real.log (((z + 1 : ℕ) : ℝ) / (jMin : ℝ)) - 5 * (d : ℝ))) =
        (Real.exp 5 * (jMin : ℝ) / ((z + 1 : ℕ) : ℝ)) ^ d := by
      have hjpos : (0 : ℝ) < (jMin : ℝ) := by exact_mod_cast (by omega : 0 < jMin)
      have hzpos : (0 : ℝ) < ((z + 1 : ℕ) : ℝ) := by positivity
      rw [show -((d : ℝ) * Real.log (((z + 1 : ℕ) : ℝ) / (jMin : ℝ)) - 5 * (d : ℝ)) =
        (d : ℝ) * (5 - Real.log (((z + 1 : ℕ) : ℝ) / (jMin : ℝ))) by ring]
      rw [Real.exp_nat_mul, Real.exp_sub, Real.exp_log (div_pos hzpos hjpos)]
      congr 1; field_simp
    have h1 : Pi⁻¹ ≤ Real.exp (-((d : ℝ) * Real.log (((z + 1 : ℕ) : ℝ) / (jMin : ℝ)) - 5 * (d : ℝ))) *
        Real.exp (∑ P ∈ (irredSuppK Dbad).filter (fun P => jMin ≤ P.natDegree),
          (d : ℝ) / (qK K : ℝ) ^ P.natDegree) *
        Real.exp (∑ P ∈ (irredSuppK M_C).filter (fun P => jMin ≤ P.natDegree),
          (d : ℝ) / (qK K : ℝ) ^ P.natDegree) := by
      rw [← Real.exp_add, ← Real.exp_add,
        show Pi⁻¹ = Real.exp (-Real.log Pi) by rw [Real.exp_neg, Real.exp_log hPi_pos]]
      exact Real.exp_le_exp.mpr (by linarith)
    rw [hexp_main] at h1
    rw [div_eq_mul_inv]
    calc 2 * Pi⁻¹
        ≤ 2 * ((Real.exp 5 * (jMin : ℝ) / ((z + 1 : ℕ) : ℝ)) ^ d *
            Real.exp (∑ P ∈ (irredSuppK Dbad).filter (fun P => jMin ≤ P.natDegree),
              (d : ℝ) / (qK K : ℝ) ^ P.natDegree) *
            Real.exp (∑ P ∈ (irredSuppK M_C).filter (fun P => jMin ≤ P.natDegree),
              (d : ℝ) / (qK K : ℝ) ^ P.natDegree)) := mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ ≤ 2 * ((Real.exp 5 * (jMin : ℝ) / ((z + 1 : ℕ) : ℝ)) ^ d *
            Real.exp (∑ P ∈ (irredSuppK Dbad).filter (fun P => jMin ≤ P.natDegree),
              (d : ℝ) / (qK K : ℝ) ^ P.natDegree) *
            ∏ P ∈ (irredSuppK M_C).filter (fun P => jMin ≤ P.natDegree),
              (1 + 2 * (d : ℝ) / (qK K : ℝ) ^ P.natDegree)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMC_prod (by positivity)) (by norm_num)
      _ = _ := by ring
  have hprob_nn : 0 ≤ probMonicDegK K n (fun F => eventXC h M_C F ∧ eventAC (fun j => (L j).evalPoly) C F) := by
    unfold probMonicDegK; exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg hqpos.le n)
  exact hsel_le.trans (mul_le_mul_of_nonneg_left (hJinv_le.trans hPi_inv_le) hprob_nn)

end SuperPolyChar2.Part32c
