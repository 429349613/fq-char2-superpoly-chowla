import SuperPolyChar2.ExtensionThreshold

/-! # Affine restrictions of moving-shift Walsh estimates

Orthogonality on the subgroup selects the extensions of a given character.
Their total weight is computed on the dual group, so no complement of the
subgroup has to be chosen.
-/

namespace SuperPolyChar2.ExtensionAffine

open Polynomial Filter Finset
open Char2Chowla.Part25d1 Char2Chowla.Part27a1 Char2Chowla.Part30a
open SuperPolyChar2.Part35 SuperPolyChar2.Part41p
open scoped Classical

section Restriction

variable {G : Type*} [AddCommGroup G] [Fintype G]

private theorem dual_diagonal (h₂ : ∀ x : G, x + x = 0) (x : G) :
    ∑ γ : G →+ ZMod 2, walshSign (γ x) =
      if x = 0 then (Fintype.card G : ℝ) else 0 := by
  let _ : Module (ZMod 2) G := AddCommGroup.zmodModule (fun y => by rw [two_nsmul, h₂])
  let e : (G →+ ZMod 2) →+ ZMod 2 := AddMonoidHom.eval x
  change (∑ γ, walshSign (e γ)) = _
  rw [sum_primal_walshSign, card_dual_eq_card h₂]
  have he : e = 0 ↔ x = 0 := by
    constructor
    · intro h
      by_contra hn
      obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) hn
      have hz : l x = 0 := DFunLike.congr_fun h l.toAddMonoidHom
      exact one_ne_zero (hl.symm.trans hz)
    · intro hx
      ext γ
      change γ x = 0
      rw [hx, map_zero]
  simp only [he]

/-- Inversion for the normalized real Walsh transform. -/
theorem walsh_inversion (h₂ : ∀ x : G, x + x = 0) (f : G → ℝ) (x : G) :
    (∑ γ : G →+ ZMod 2, walshSign (γ x) * walshHat f γ) = f x := by
  have hp : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold walshHat
  simp_rw [mul_left_comm (walshSign _) (1 / (Fintype.card G : ℝ)) _, ← Finset.mul_sum]
  have expn : ∀ γ : G →+ ZMod 2,
      walshSign (γ x) * (∑ y, walshSign (γ y) * f y) =
        ∑ y, walshSign (γ (x + y)) * f y := by
    intro γ
    rw [Finset.mul_sum]
    simp only [map_add, walshSign_add, mul_assoc]
  simp_rw [expn]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, dual_diagonal h₂]
  rw [Finset.sum_eq_single x]
  · rw [ite_eq_left (h₂ x)]
    field_simp
  · intro y _ hy
    have hn : x + y ≠ 0 := fun h => hy (add_left_cancel (h.trans (h₂ x).symm))
    rw [ite_eq_right hn, zero_mul]
  · exact fun h => (h (Finset.mem_univ x)).elim

/-- The unnormalized overlap of a restricted character with a character of H. -/
noncomputable def extensionWeight (H : AddSubgroup G) (ξ : H →+ ZMod 2) (γ : G →+ ZMod 2) : ℝ :=
  ∑ x : H, walshSign (ξ x) * walshSign (γ x.1)

theorem extensionWeight_eq (H : AddSubgroup G) (ξ : H →+ ZMod 2) (γ : G →+ ZMod 2) :
    extensionWeight H ξ γ =
      if ξ + γ.comp H.subtype = 0 then (Fintype.card H : ℝ) else 0 := by
  have h := sum_primal_walshSign (ξ + γ.comp H.subtype)
  simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddSubgroup.coe_subtype,
    walshSign_add] at h
  by_cases hd : ξ + γ.comp H.subtype = 0 <;>
    simpa only [hd, ↓reduceIte, extensionWeight] using h

theorem extensionWeight_sum (h₂ : ∀ x : G, x + x = 0) (H : AddSubgroup G)
    (ξ : H →+ ZMod 2) : ∑ γ : G →+ ZMod 2, extensionWeight H ξ γ = Fintype.card G := by
  unfold extensionWeight
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, dual_diagonal h₂]
  rw [Finset.sum_eq_single (0 : H)]
  · simp [walshSign_zero]
  · intro x _ hx
    rw [ite_eq_right (show x.1 ≠ (0 : G) from fun he => hx (Subtype.ext he)), mul_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- An affine character sum as a sum over all compatible characters. -/
theorem affine_walsh_formula (h₂ : ∀ x : G, x + x = 0) (H : AddSubgroup G)
    (a : G) (ξ : H →+ ZMod 2) (f : G → ℝ) :
    (∑ x : H, walshSign (ξ x) * f (a + x.1)) =
      ∑ γ : G →+ ZMod 2, extensionWeight H ξ γ * (walshSign (γ a) * walshHat f γ) := by
  unfold extensionWeight
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← walsh_inversion h₂ f (a + x.1), Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [map_add, walshSign_add]
  ring

/-- The normalized restriction to a coset loses exactly the subgroup index. -/
theorem affine_walsh_le (h₂ : ∀ x : G, x + x = 0) (H : AddSubgroup G)
    (a : G) (ξ : H →+ ZMod 2) (f : G → ℝ) {E : ℝ}
    (hw : ∀ γ, |walshHat f γ| ≤ E) :
    |walshHat (fun x : H => f (a + x.1)) ξ| ≤ (H.index : ℝ) * E := by
  have hp : 0 < (Fintype.card H : ℝ) := by exact_mod_cast Fintype.card_pos
  have hc : (H.index : ℝ) * (Fintype.card H : ℝ) = (Fintype.card G : ℝ) := by
    exact_mod_cast (show H.index * Fintype.card H = Fintype.card G by
      simpa only [Nat.card_eq_fintype_card] using H.index_mul_card)
  unfold walshHat
  rw [one_div_mul_eq_div, abs_div, abs_of_pos hp, div_le_iff₀ hp,
    affine_walsh_formula h₂ H a ξ f]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ γ : G →+ ZMod 2, extensionWeight H ξ γ * E := by
      refine Finset.sum_le_sum fun γ _ => ?_
      have hw0 : 0 ≤ extensionWeight H ξ γ := by
        rw [extensionWeight_eq]
        split <;> positivity
      have hs : |walshSign (γ a)| = 1 := by unfold walshSign; split <;> norm_num
      rw [abs_mul, abs_of_nonneg hw0, abs_mul, hs, one_mul]
      exact mul_le_mul_of_nonneg_left (hw γ) hw0
    _ = _ := by rw [← Finset.sum_mul, extensionWeight_sum h₂, ← hc]; ring

end Restriction

section Applications

attribute [local instance] fintypeDegreeLTK
variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {k n : ℕ}

/-- Convert the normalized polynomial correlation to the spectrum on lower coefficients. -/
theorem mobius_spectrum (h : Fin k → K[X]) (γ : degreeLT K n →+ ZMod 2) :
    walshHat (prodMuOnVnK K h n) γ = fullSpaceWalshCorrK K h n (γ.comp (truncDegLTHom K n)) := by
  have hs : ∀ z, walshSign z = (Char2Chowla.Part1.signZ2 z : ℝ) := by
    intro z
    unfold walshSign Char2Chowla.Part1.signZ2
    split <;> norm_num
  unfold walshHat
  rw [card_degreeLTK, Nat.cast_pow]
  simp_rw [hs]
  exact walshHat_chowlaShiftFnK_eq h n γ

/-- A numerical index bound trades part of an exponent for an arbitrary affine restriction. -/
theorem affine_exponent (H : AddSubgroup (degreeLT K n)) (a : degreeLT K n)
    (ξ : H →+ ZMod 2) (f : degreeLT K n → ℝ) {δ ε : ℝ}
    (hw : ∀ γ, |walshHat f γ| ≤ (qK K : ℝ) ^ (-δ * n))
    (hindex : (H.index : ℝ) ≤ (qK K : ℝ) ^ ((δ - ε) * n)) :
    |walshHat (fun x : H => f (a + x.1)) ξ| ≤ (qK K : ℝ) ^ (-ε * n) := by
  have hq : 0 < (qK K : ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K))
  apply (affine_walsh_le (degreeLT_add_self_K n) H a ξ f hw).trans
  apply (mul_le_mul_of_nonneg_right hindex (Real.rpow_pos_of_pos hq _).le).trans_eq
  rw [← Real.rpow_add hq]
  congr 1
  ring

omit [CharP K 2] in
/-- For a linear subspace the additive index is the field size raised to its codimension. -/
theorem subspace_index (S : Submodule K (degreeLT K n)) :
    S.toAddSubgroup.index = qK K ^ Module.finrank K (degreeLT K n ⧸ S) := by
  rw [AddSubgroup.index_eq_card]
  have hc : Nat.card K = qK K := Nat.card_eq_fintype_card
  rw [← hc]
  exact Module.natCard_eq_pow_finrank (K := K) (V := degreeLT K n ⧸ S)

/-- The codimension formulation, with no loss beyond the normalized subgroup index. -/
theorem subspace_exponent (S : Submodule K (degreeLT K n)) (a : degreeLT K n)
    (ξ : S.toAddSubgroup →+ ZMod 2) (f : degreeLT K n → ℝ) {δ ε : ℝ}
    (hw : ∀ γ, |walshHat f γ| ≤ (qK K : ℝ) ^ (-δ * n))
    (hdim : (Module.finrank K (degreeLT K n ⧸ S) : ℝ) ≤ (δ - ε) * n) :
    |walshHat (fun x : S.toAddSubgroup => f (a + x.1)) ξ| ≤ (qK K : ℝ) ^ (-ε * n) := by
  apply affine_exponent S.toAddSubgroup a ξ f hw
  rw [subspace_index, Nat.cast_pow, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (Fintype.card_pos (α:=K))) hdim

/-- A common exponent on the full polynomial box, obtained from both moving-shift results. -/
theorem moving_spectra (k : ℕ) (hk : 1 ≤ k) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ h : Fin k → K[X],
      Function.Injective h → (∀ i, (h i).natDegree < n) → ∀ γ : degreeLT K n →+ ZMod 2,
      |walshHat (prodMuOnVnK K h n) γ| ≤ (qK K : ℝ) ^ (-δ * n) ∧
      |walshHat (prodLiouvilleOnVnK h n) γ| ≤ (qK K : ℝ) ^ (-δ * n) := by
  obtain ⟨c, C, hc, hC, hL⟩ := moving_liouville_walsh_spectrum (K:=K) k hk
  let δ := min (Part41k.interior k / 2) (c / 2)
  have hq : 1 < (qK K : ℝ) := by exact_mod_cast (Fintype.one_lt_card (α:=K))
  have hδ : δ < c := (min_le_right _ _).trans_lt (by linarith)
  refine ⟨δ, lt_min (half_pos (Part41k.interior_pos k)) (half_pos hc), ?_⟩
  filter_upwards [Part41k.moving_walsh_exponential (K:=K) k hk, hL,
    Part41k.absorb_q_polynomial hq hδ hC 0] with n hm hl ha h hi hd γ
  refine ⟨?_, (hl h hi hd γ).trans (by simpa only [pow_zero, mul_one] using ha)⟩
  rw [mobius_spectrum]
  exact (hm h hi hd _).trans (Real.rpow_le_rpow_of_exponent_le hq.le
    (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (Nat.cast_nonneg _)))

/-- Arbitrary binary subgroups and characters, jointly for the two arithmetic functions. -/
theorem moving_affine_walsh (k : ℕ) (hk : 1 ≤ k) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ h : Fin k → K[X],
      Function.Injective h → (∀ i, (h i).natDegree < n) →
      ∀ (H : AddSubgroup (degreeLT K n)) (a : degreeLT K n) (ξ : H →+ ZMod 2),
      |walshHat (fun x : H => prodMuOnVnK K h n (a+x.1)) ξ| ≤
        (H.index : ℝ) * (qK K : ℝ) ^ (-δ * n) ∧
      |walshHat (fun x : H => prodLiouvilleOnVnK h n (a+x.1)) ξ| ≤
        (H.index : ℝ) * (qK K : ℝ) ^ (-δ * n) := by
  obtain ⟨δ, hδ, hw⟩ := moving_spectra (K:=K) k hk
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hw] with n hW h hi hd H a ξ
  exact ⟨affine_walsh_le (degreeLT_add_self_K n) H a ξ _ (fun γ => (hW h hi hd γ).1),
    affine_walsh_le (degreeLT_add_self_K n) H a ξ _ (fun γ => (hW h hi hd γ).2)⟩

/-- Every affine subspace of sufficiently small linear codimension enjoys exponential decay. -/
theorem moving_subspace_exponential (k : ℕ) (hk : 1 ≤ k) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ h : Fin k → K[X],
      Function.Injective h → (∀ i, (h i).natDegree < n) →
      ∀ (S : Submodule K (degreeLT K n)) (a : degreeLT K n) (ξ : S.toAddSubgroup →+ ZMod 2)
        (ε : ℝ), 0 < ε → ε < δ →
      (Module.finrank K (degreeLT K n ⧸ S) : ℝ) ≤ (δ - ε) * n →
      |walshHat (fun x : S.toAddSubgroup => prodMuOnVnK K h n (a+x.1)) ξ| ≤
        (qK K : ℝ) ^ (-ε * n) ∧
      |walshHat (fun x : S.toAddSubgroup => prodLiouvilleOnVnK h n (a+x.1)) ξ| ≤
        (qK K : ℝ) ^ (-ε * n) := by
  obtain ⟨δ, hδ, hw⟩ := moving_spectra (K:=K) k hk
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hw] with n hW h hi hd S a ξ ε _ _ hdim
  exact ⟨subspace_exponent S a ξ _ (fun γ => (hW h hi hd γ).1) hdim,
    subspace_exponent S a ξ _ (fun γ => (hW h hi hd γ).2) hdim⟩

end Applications

section Cubes

open Char2Chowla.Part25b1 Char2Chowla.Part25d3 Char2Chowla.Part27b2D
open SuperPolyChar2.Part39a

private theorem walsh_prod {ι : Type*} (A : Finset ι) (g : ι → ZMod 2) :
    (∏ i ∈ A, walshSign (g i)) = walshSign (∑ i ∈ A, g i) := by
  induction A using Finset.induction_on with
  | empty => simp [walshSign_zero]
  | insert x A hx ih => rw [prod_insert hx, sum_insert hx, walshSign_add, ih]

/-- A phase of Boolean degree at most d disappears on every (d+1)-cube. -/
theorem phase_cube_le {G : Type*} [AddCommGroup G] [Fintype G] (d : ℕ)
    (f : G → ℝ) (P : G → ZMod 2) (hp : ANFDegreeLe d P) :
    |(1 / (Fintype.card G : ℝ)) * ∑ x, walshSign (P x) * f x| ^ (2 ^ (d+1)) ≤
      gowersNormPow (d+1) f := by
  let s := d + 1
  let z : Fin s → Bool := fun _ => false
  let g : G → ℝ := fun x => walshSign (P x) * f x
  let fs : (Fin s → Bool) → G → ℝ := fun ω => if ω = z then g else fun _ => 1
  have hc : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have hn : gowersNormPow s (fun _ : G => 1) = 1 := by
    simp only [gowersNormPow, prod_const_one, sum_const, card_univ, Fintype.card_fun,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, pow_succ, mul_one]
    field_simp
  have hleft : gowersInner s fs = (1 / (Fintype.card G : ℝ)) * ∑ x, g x := by
    have point (x : G) (H : Fin s → G) :
        (∏ ω : Fin s → Bool, fs ω (x + ∑ i, if ω i then H i else 0)) = g x := by
      rw [prod_eq_single z]
      · simp [fs, z]
      · intro ω _ hω
        simp [fs, hω]
      · exact fun h => (h (mem_univ _)).elim
    unfold gowersInner
    simp_rw [point, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, ← Finset.mul_sum]
    rw [pow_succ]
    field_simp
  have hright : (∏ ω, gowersNormPow s (fs ω)) = gowersNormPow s g := by
    rw [prod_eq_single z]
    · simp [fs]
    · intro ω _ hω
      simpa only [fs, ite_eq_right hω] using hn
    · exact fun h => (h (mem_univ _)).elim
  have hphase : gowersNormPow s g = gowersNormPow s f := by
    unfold gowersNormPow
    congr 1
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun H _ => ?_
    dsimp only [g]
    rw [Finset.prod_mul_distrib, walsh_prod, hp H x, walshSign_zero, one_mul]
  have hcs := gowers_cauchy_schwarz s (by unfold s; omega) fs
  rw [hleft, hright, hphase] at hcs
  exact hcs

attribute [local instance] fintypeDegreeLTK
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- Direct cube expansion at order k times 2^s, including the exceptional tuples. -/
theorem mobius_cube_le {s k n : ℕ} (hn : 1 ≤ n) (h : Fin k → K[X])
    (hi : Function.Injective h) (hd : ∀ i, (h i).natDegree < n) {E : ℝ} (hE : 0 ≤ E)
    (H : ∀ z : Fin (k*2^s) → K[X], Function.Injective z → (∀ i, (z i).natDegree < n) →
      |fullSpaceCorrK K z n| ≤ E) :
    gowersNormPow s (prodMuOnVnK K h n) ≤ ((k*k*2^s : ℕ) : ℝ)/(qK K : ℝ)^n + E := by
  let f := prodMuOnVnK K h n
  let C (u : Fin s → degreeLT K n) := fullSpaceCorrK K (flatShiftsK h u) n
  have row (u : Fin s → degreeLT K n) :
      (∑ x, iterDelta u f x) / (qK K : ℝ)^n = C u := by
    have he := walshHat_iterDelta_eq_fullSpaceWalshCorrK (h:=h) u 0
    have hz : extendCharFromDegreeLTK (K:=K) n 0 = 0 := by ext; rfl
    rw [hz, Part41k.walsh_zero_eq_corr] at he
    simpa only [walshHat, card_degreeLTK, Nat.cast_pow, AddMonoidHom.zero_apply,
      walshSign_zero, one_mul, one_div_mul_eq_div] using he
  have hcube : gowersNormPow s f = wAvg C := by
    unfold wAvg
    simp_rw [← row]
    change (1/((Fintype.card (degreeLT K n):ℝ)^(s+1)))*
      ∑ x, ∑ u : Fin s → degreeLT K n, iterDelta u f x = _
    rw [Finset.sum_comm, ← Finset.sum_div, Fintype.card_fun, Fintype.card_fin, card_degreeLTK]
    push_cast
    rw [one_div_mul_eq_div, div_div, pow_succ, mul_comm ((qK K:ℝ)^n)]
  let Bad (u : Fin s → degreeLT K n) := ¬ Function.Injective (flatShiftsK h u)
  have point (u : Fin s → degreeLT K n) : C u ≤ (if Bad u then 1 else 0) + E := by
    by_cases hb : Bad u
    · rw [ite_eq_left hb]
      exact (le_abs_self _).trans ((Part32d.abs_fullSpaceCorrK_le_one _ n).trans
        (le_add_of_nonneg_right hE))
    · rw [ite_eq_right hb, zero_add]
      exact (le_abs_self _).trans (H _ (Classical.not_not.mp hb) (flatShiftsK_natDegree_lt hn hd u))
  rw [hcube]
  apply (Part41a.mean_mono point).trans
  have den : 0 < ((qK K : ℝ)^n)^s := pow_pos (pow_pos (by exact_mod_cast
    (Fintype.card_pos (α:=K))) _) _
  simp only [wAvg, sum_add_distrib, add_div, sum_boole, sum_const, card_univ,
    nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin, card_degreeLTK, Nat.cast_pow,
    mul_div_cancel_left₀ _ den.ne']
  exact add_le_add (bad_shift_tuple_density_le_K (r:=s) (n:=n) hi) le_rfl

end Cubes

section Uniform

open ExtensionThreshold Char2Chowla.Part27b2D
attribute [local instance] fintypeDegreeLTK

universe u

/-- One exponent and threshold independent of the field for both spectra. -/
noncomputable def jointRate (k : ℕ) := min (Part41k.interior k / 2) (walshRate k)

theorem jointRate_pos (k : ℕ) (hk : 1 ≤ k) : 0 < jointRate k :=
  lt_min (half_pos (Part41k.interior_pos _)) (walshRate_pos _ hk)

theorem uniform_spectra (k : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ n : ℕ in atTop, ∀ (K : Type u) [Field K] [Fintype K] [CharP K 2],
      ∀ h : Fin k → K[X], Function.Injective h → (∀ i, (h i).natDegree < n) →
      ∀ γ : degreeLT K n →+ ZMod 2,
      |walshHat (prodMuOnVnK K h n) γ| ≤ (qK K : ℝ) ^ (-jointRate k * n) ∧
      |walshHat (prodLiouvilleOnVnK h n) γ| ≤ (qK K : ℝ) ^ (-jointRate k * n) := by
  filter_upwards [uniform_mobius_walsh.{u} k hk, uniform_liouville_walsh.{u} k hk]
    with n hm hl K _ _ _ h hi hd γ
  have hq : 1 ≤ (qK K : ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K))
  rw [mobius_spectrum]
  exact ⟨(hm K h hi hd _).trans (Real.rpow_le_rpow_of_exponent_le hq
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (Nat.cast_nonneg _))),
    (hl K h hi hd γ).trans (Real.rpow_le_rpow_of_exponent_le hq
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (Nat.cast_nonneg _)))⟩

/-- Uniform in the field, moving shifts, coset, and the character of the subgroup. -/
theorem uniform_affine_walsh (k : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ n : ℕ in atTop, ∀ (K : Type u) [Field K] [Fintype K] [CharP K 2],
      ∀ h : Fin k → K[X], Function.Injective h → (∀ i, (h i).natDegree < n) →
      ∀ (H : AddSubgroup (degreeLT K n)) (a : degreeLT K n) (ξ : H →+ ZMod 2),
      |walshHat (fun x : H => prodMuOnVnK K h n (a+x.1)) ξ| ≤
        (H.index : ℝ) * (qK K : ℝ) ^ (-jointRate k * n) ∧
      |walshHat (fun x : H => prodLiouvilleOnVnK h n (a+x.1)) ξ| ≤
        (H.index : ℝ) * (qK K : ℝ) ^ (-jointRate k * n) := by
  filter_upwards [uniform_spectra.{u} k hk] with n hW K _ _ _ h hi hd H a ξ
  exact ⟨affine_walsh_le (degreeLT_add_self_K n) H a ξ _ (fun γ => (hW K h hi hd γ).1),
    affine_walsh_le (degreeLT_add_self_K n) H a ξ _ (fun γ => (hW K h hi hd γ).2)⟩

/-- Uniform exponential savings up to the linear codimension threshold. -/
theorem uniform_subspace_exponential (k : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ n : ℕ in atTop, ∀ (K : Type u) [Field K] [Fintype K] [CharP K 2],
      ∀ h : Fin k → K[X], Function.Injective h → (∀ i, (h i).natDegree < n) →
      ∀ (S : Submodule K (degreeLT K n)) (a : degreeLT K n) (ξ : S.toAddSubgroup →+ ZMod 2)
        (ε : ℝ), 0 < ε → ε < jointRate k →
      (Module.finrank K (degreeLT K n ⧸ S) : ℝ) ≤ (jointRate k - ε) * n →
      |walshHat (fun x : S.toAddSubgroup => prodMuOnVnK K h n (a+x.1)) ξ| ≤
        (qK K : ℝ) ^ (-ε * n) ∧
      |walshHat (fun x : S.toAddSubgroup => prodLiouvilleOnVnK h n (a+x.1)) ξ| ≤
        (qK K : ℝ) ^ (-ε * n) := by
  filter_upwards [uniform_spectra.{u} k hk] with n hW K _ _ _ h hi hd S a ξ ε _ _ hdim
  exact ⟨subspace_exponent S a ξ _ (fun γ => (hW K h hi hd γ).1) hdim,
    subspace_exponent S a ξ _ (fun γ => (hW K h hi hd γ).2) hdim⟩

/-- Uniform cube power estimate for both products, with the explicit collision term. -/
theorem uniform_cube_power (k s : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ n : ℕ in atTop, ∀ (K : Type u) [Field K] [Fintype K] [CharP K 2],
      ∀ h : Fin k → K[X], Function.Injective h → (∀ i, (h i).natDegree < n) →
      let E := ((k*k*2^s : ℕ) : ℝ)/(qK K : ℝ)^n + (qK K : ℝ)^(-min (Part41k.interior (k*2^s)/2) (chowlaRate (k*2^s))*n)
      gowersNormPow s (prodMuOnVnK K h n) ≤ E ∧
      gowersNormPow s (prodLiouvilleOnVnK h n) ≤ E := by
  have hk' : 1 ≤ k*2^s := Nat.mul_pos hk (by positivity)
  filter_upwards [uniform_mobius_chowla.{u} _ hk', uniform_liouville_chowla.{u} _ hk',
    eventually_ge_atTop 1] with n hm hl hn K _ _ _ h hi hd
  have hq : 1 ≤ (qK K : ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K))
  let l := k*2^s
  let u := min (Part41k.interior l / 2) (chowlaRate l)
  have hE : 0 ≤ (qK K : ℝ)^(-u*n) := Real.rpow_nonneg (by positivity) _
  refine ⟨mobius_cube_le hn h hi hd hE ?_, liouville_gowers_power_le hn h hi hd hE ?_⟩
  · intro z zi zd
    exact (hm K z zi zd).trans (Real.rpow_le_rpow_of_exponent_le hq
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (Nat.cast_nonneg _)))
  · intro z zi zd
    exact (hl K z zi zd).trans (Real.rpow_le_rpow_of_exponent_le hq
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (Nat.cast_nonneg _)))

end Uniform

end SuperPolyChar2.ExtensionAffine
