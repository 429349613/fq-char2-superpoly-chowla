import SuperPolyChar2.Part32b1GenLamLocalFactors

namespace SuperPolyChar2.Part32b

open Polynomial Finset
open Char2Chowla.Part27a1
open Char2Chowla.Part27a2A
open Char2Chowla.Part27a2B
open Char2Chowla.Part27a3A
open Char2Chowla.Part27a3B
open Char2Chowla.Part27b1A
open Char2Chowla.Part27b1
open Char2Chowla.Part27b2A
open Char2Chowla.Part29a
open Char2Chowla.Part29c1
open SuperPolyChar2.Part32a
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-! ## Section 2: General-Λ Multi-Fibre VdC Engine & Patched Lemma 2.3 (Bugs B1 + B2) -/

/-- General-Λ multi-fibre VdC input data (generalizes `TDualFibreSplitDataK` to arbitrary
multipliers `compLam P` coprime to `P`, e.g., `compLam P ∈ {1, π}`). -/
structure GenLamFibreSplitDataK (K : Type*) [Field K] [Fintype K] [CharP K 2] where
  α : ℕ
  β : ℕ
  hbal : α = β ∨ α = β + 1
  x₀ : K[X] × K[X]
  L : ℕ
  t : ℕ
  j₀ : ℕ
  R : K[X]
  B : Fin t → K[X]
  Qstar : K[X]
  fR : (K[X] × K[X]) → ℤ
  compLam : K[X] → K[X]
  compCaff : K[X] → K[X] × K[X]
  compM : K[X] → K[X]
  compU : K[X] → Finset K[X]
  hRm : R.Monic
  hRdegA : R.natDegree ≤ α
  hRdegB : R.natDegree ≤ β
  hfR_abs : ∀ x, |fR x| ≤ 1
  hfR_inv : ∀ x t₁ t₂, fR (x.1 + R * t₁, x.2 + R * t₂) = fR x
  hBm : ∀ r, (B r).Monic
  hBdeg : ∀ r, (B r).natDegree + j₀ ≤ α + β
  hQmon : Qstar.Monic
  hQsqf : Squarefree Qstar
  hQdegA : α ≤ Qstar.natDegree
  hQdegB : β ≤ Qstar.natDegree
  hQdeg_lt : Qstar.natDegree < α + β
  hQdeg1 : 1 ≤ Qstar.natDegree
  hcopRQ : IsCoprime R Qstar
  hcopBQ : ∀ r, IsCoprime (B r) Qstar
  hQ_lam : ∀ P ∈ irredSuppK Qstar, ¬ (P ∣ compLam P)
  hB_lam : ∀ r, ∀ P ∈ irredSuppK (B r), ¬ (P ∣ compLam P)
  hQ_good : ∀ P ∈ irredSuppK Qstar,
    P ∣ compM P ∧ ¬ (P ^ 2 ∣ compM P) ∧ j₀ < P.natDegree ∧
    (compU P).Nonempty ∧ (compU P).card ≤ L ∧
    (∀ u₁ ∈ compU P, ∀ u₂ ∈ compU P, u₁ ≠ u₂ → ¬ (P ∣ u₁ + u₂))
  hB_U : ∀ r, ∀ P ∈ irredSuppK (B r), (compU P).card ≤ L

namespace GenLamFibreSplitDataK

def mBox (data : GenLamFibreSplitDataK K) : ℕ := data.α + data.β
def kSteps (data : GenLamFibreSplitDataK K) : ℕ := 3 * data.t + 1
noncomputable def omegaStar (data : GenLamFibreSplitDataK K) : ℕ := (irredSuppK data.Qstar).card

noncomputable def E_ind (data : GenLamFibreSplitDataK K) : ℝ :=
  (2 : ℝ) ^ (data.kSteps - 3) * (data.L : ℝ) *
    ∑ r : Fin data.t, ∑ P ∈ irredSuppK (data.B r), (qK K : ℝ) ^ (-(P.natDegree : ℤ))

noncomputable def diagTerm (data : GenLamFibreSplitDataK K) : ℝ :=
  (qK K : ℝ) ^ (-(data.mBox - data.Qstar.natDegree : ℤ))

noncomputable def divTerm (data : GenLamFibreSplitDataK K) : ℝ :=
  (data.omegaStar : ℝ) * (qK K : ℝ) ^ (-(data.j₀ : ℤ))

noncomputable def maxBinInv (data : GenLamFibreSplitDataK K) : ℝ :=
  (Finset.univ : Finset (Fin data.t)).fold max (0 : ℝ)
    (fun r => (qK K : ℝ) ^ (-(data.mBox - (data.B r).natDegree : ℤ)))

noncomputable def stabTerm (data : GenLamFibreSplitDataK K) : ℝ :=
  (data.omegaStar : ℝ) * (2 : ℝ) ^ data.kSteps * (data.L : ℝ) *
    ((qK K : ℝ) ^ (-(data.j₀ : ℤ)) +
      (qK K : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) +
      data.maxBinInv)

noncomputable def walshTerm (data : GenLamFibreSplitDataK K) : ℝ :=
  ((2 : ℝ) ^ (data.kSteps + 1) * (data.L : ℝ)) ^ data.omegaStar *
    (qK K : ℝ) ^ (-(data.mBox - data.Qstar.natDegree : ℤ))

theorem le_maxBinInv (data : GenLamFibreSplitDataK K) (r : Fin data.t) :
    (qK K : ℝ) ^ (-(data.mBox - (data.B r).natDegree : ℤ)) ≤ data.maxBinInv := by
  unfold maxBinInv
  have h1 : ∀ s : Finset (Fin data.t), r ∈ s →
      (qK K : ℝ) ^ (-(data.mBox - (data.B r).natDegree : ℤ)) ≤
        s.fold max (0 : ℝ) (fun i => (qK K : ℝ) ^ (-(data.mBox - (data.B i).natDegree : ℤ))) := by
    intro s hs; induction s using Finset.induction_on with
    | empty => exact absurd hs (Finset.notMem_empty r)
    | insert a s ha ih =>
      rw [Finset.fold_insert ha]
      rcases Finset.mem_insert.mp hs with rfl | hsr
      · exact le_max_left _ _
      · exact (ih hsr).trans (le_max_right _ _)
  exact h1 Finset.univ (Finset.mem_univ r)

theorem maxBinInv_nonneg (data : GenLamFibreSplitDataK K) : 0 ≤ data.maxBinInv := by
  unfold maxBinInv
  have h1 : ∀ s : Finset (Fin data.t),
      (0 : ℝ) ≤ s.fold max (0 : ℝ) (fun i => (qK K : ℝ) ^ (-(data.mBox - (data.B i).natDegree : ℤ))) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.fold_insert ha]; exact ih.trans (le_max_right _ _)
  exact h1 Finset.univ

end GenLamFibreSplitDataK

noncomputable def subBoxSumK_genLam (data : GenLamFibreSplitDataK K) : ℤ :=
  ∑ x ∈ subBoxK data.α data.β data.x₀,
    data.fR x *
      (∏ r : Fin data.t,
        chiProdK_genLam data.compLam data.compCaff data.compM data.compU (data.B r) x) *
      chiProdK_genLam data.compLam data.compCaff data.compM data.compU data.Qstar x

noncomputable def binSubgroupListK_genLam (data : GenLamFibreSplitDataK K) :
    List (AddSubgroup (GBoxK K data.α data.β)) :=
  (List.finRange data.t).flatMap (fun r =>
    [subgroupFNK data.α data.β (data.B r),
     subgroupFNK data.α data.β (data.B r),
     subgroupFNK data.α data.β (data.B r)])

private theorem binSubgroupListK_genLam_length (data : GenLamFibreSplitDataK K) :
    (binSubgroupListK_genLam data).length = 3 * data.t := by
  unfold binSubgroupListK_genLam; rw [List.length_flatMap]
  simp only [List.length_cons, List.length_nil, List.map_const', List.length_finRange,
    List.sum_replicate, smul_eq_mul]; ring

private theorem binSubgroupListK_genLam_getElem (data : GenLamFibreSplitDataK K)
    (r : Fin data.t) (q : Fin 3) :
    (binSubgroupListK_genLam data)[3 * r.1 + q.1]'(by rw [binSubgroupListK_genLam_length]; omega) =
      subgroupFNK data.α data.β (data.B r) := by
  unfold binSubgroupListK_genLam
  have hgen : ∀ (l : List (Fin data.t)) (f : Fin data.t → AddSubgroup (GBoxK K data.α data.β))
      (i : ℕ) (hi : i < l.length) (q : ℕ) (hq : q < 3),
      (l.flatMap (fun a => [f a, f a, f a]))[3 * i + q]'(by
        rw [List.length_flatMap]; simp only [List.length_cons, List.length_nil, List.map_const',
          List.sum_replicate, smul_eq_mul]; omega) = f l[i] := by
    intro l f; induction l with
    | nil => intro i hi; simp at hi
    | cons a l ih =>
      intro i hi q hq; cases i with
      | zero =>
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, mul_zero, zero_add]
        interval_cases q <;> rfl
      | succ i' =>
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.getElem_cons_succ]
        have hidx : 3 * (i' + 1) + q = (3 * i' + q) + 3 := by omega
        simpa [hidx] using ih i' (by simp at hi; omega) q hq
  simpa using hgen (List.finRange data.t) (fun r => subgroupFNK data.α data.β (data.B r)) r.1
    (by simp [r.2]) q.1 q.2

private theorem listProd_weight_mul_card_genLam {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (Ys : List (AddSubgroup G)) :
    (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod * ((listProd Ys).card : ℝ) = 1 := by
  rw [card_listProd]
  induction Ys with
  | nil => simp
  | cons Z Zs ih =>
    simp only [List.map_cons, List.prod_cons]
    have hZ : (0 : ℝ) < (subgroupCard Z : ℝ) := by exact_mod_cast subgroupCard_pos Z
    calc (1 / (subgroupCard Z : ℝ) * (Zs.map (fun Y => 1 / (subgroupCard Y : ℝ))).prod) *
          ((subgroupCard Z : ℝ) * (Zs.map (fun Y => (subgroupCard Y : ℝ))).prod)
        = (1 / (subgroupCard Z : ℝ) * (subgroupCard Z : ℝ)) *
          ((Zs.map (fun Y => 1 / (subgroupCard Y : ℝ))).prod *
            (Zs.map (fun Y => (subgroupCard Y : ℝ))).prod) := by ring
      _ = 1 := by rw [one_div_mul_cancel hZ.ne', ih, mul_one]

private def isStabDegAtK_genLam (data : GenLamFibreSplitDataK K)
    (ds : List (GBoxK K data.α data.β)) : Prop :=
  ∃ P ∈ irredSuppK data.Qstar, ∃ (hIrr : Irreducible P),
    let _ : Fact (Irreducible P) := ⟨hIrr⟩
    let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
    let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
    iterSymmDiff ((ds.map gboxValK).map (genLamPoleCoordK P (data.compLam P)))
      (poleSetK P (data.compU P)) = ∅

private def isBadStabStepK_genLam (data : GenLamFibreSplitDataK K) (P : K[X])
    (pre : List (GBoxK K data.α data.β)) (y : GBoxK K data.α data.β) : Prop :=
  ∀ (hIrr : Irreducible P),
    let _ : Fact (Irreducible P) := ⟨hIrr⟩
    let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
    let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
    let Sprev := iterSymmDiff
      ((pre.map gboxValK).map (genLamPoleCoordK P (data.compLam P)))
      (poleSetK P (data.compU P))
    Sprev.Nonempty ∧ genLamPoleCoordK P (data.compLam P) (gboxValK y) ∈ poleStab Sprev

private theorem vdc_phase_vaporization_genLam_K (data : GenLamFibreSplitDataK K)
    [Fintype (GBoxK K data.α data.β)] :
    let Ys := subgroupRK data.α data.β data.R :: binSubgroupListK_genLam data
    (|(subBoxSumK_genLam data : ℝ)| / (qK K : ℝ) ^ data.mBox) ^ (2 ^ data.kSteps) ≤
      data.E_ind +
        (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
          ∑ ds ∈ listProd Ys,
            |(∑ x ∈ subBoxK data.α data.β data.x₀,
                (deltaList (ds.map gboxValK)
                  (chiProdK_genLam data.compLam data.compCaff data.compM data.compU data.Qstar) x : ℝ)) /
              (qK K : ℝ) ^ data.mBox| := by
  intro Ys
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hGcard : (Fintype.card (GBoxK K data.α data.β) : ℝ) = (qK K : ℝ) ^ data.mBox := by
    cases Subsingleton.elim (fintypeGBoxK K data.α data.β) ‹Fintype (GBoxK K data.α data.β)›
    unfold fintypeGBoxK GenLamFibreSplitDataK.mBox
    rw [Fintype.card_prod, card_degreeLTK, card_degreeLTK, ← pow_add]; exact_mod_cast rfl
  have hk_eq : (binSubgroupListK_genLam data).length + 1 = data.kSteps := by
    rw [binSubgroupListK_genLam_length]; rfl
  let fB : (K[X] × K[X]) → ℤ := fun x =>
    ∏ r : Fin data.t, chiProdK_genLam data.compLam data.compCaff data.compM data.compU (data.B r) x
  let fQ : (K[X] × K[X]) → ℤ :=
    chiProdK_genLam data.compLam data.compCaff data.compM data.compU data.Qstar
  let gR : GBoxK K data.α data.β → ℝ := fun g => (data.fR (data.x₀ + gboxValK g) : ℝ)
  let fBQ : GBoxK K data.α data.β → ℝ := fun g => ((fB (data.x₀ + gboxValK g) * fQ (data.x₀ + gboxValK g) : ℤ) : ℝ)
  have hsum_box : ∀ h : (K[X] × K[X]) → ℝ,
      (∑ g : GBoxK K data.α data.β, h (data.x₀ + gboxValK g)) = ∑ x ∈ subBoxK data.α data.β data.x₀, h x := by
    intro h; unfold subBoxK
    cases Subsingleton.elim (fintypeGBoxK K data.α data.β) ‹Fintype (GBoxK K data.α data.β)›
    rw [Finset.sum_image]
    · exact Finset.sum_congr rfl (fun _ _ => rfl)
    · intro _ _ _ _ hpq
      exact Prod.ext (Subtype.ext (add_left_cancel (congrArg Prod.fst hpq)))
        (Subtype.ext (add_left_cancel (congrArg Prod.snd hpq)))
  have hsum_eq : (subBoxSumK_genLam data : ℝ) = ∑ g : GBoxK K data.α data.β, gR g * fBQ g := by
    rw [hsum_box (fun x => (data.fR x : ℝ) * ((fB x * fQ x : ℤ) : ℝ))]
    unfold subBoxSumK_genLam; push_cast
    refine Finset.sum_congr rfl (fun x _ => ?_)
    dsimp only [fB, fQ]; push_cast; ring
  have hgR_inv : ∀ g y, y ∈ subgroupRK data.α data.β data.R → gR (g + y) = gR g := by
    intro g y ⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩; dsimp only [gR]; congr 1
    have hxy : data.x₀ + gboxValK (g + y) =
        ((data.x₀ + gboxValK g).1 + data.R * t₁, (data.x₀ + gboxValK g).2 + data.R * t₂) := by
      ext <;> simp [gboxValK, ht₁, ht₂, add_assoc]
    rw [hxy, data.hfR_inv]
  have hCS := weightedIteratedSubgroupCS (subgroupRK data.α data.β data.R) (binSubgroupListK_genLam data)
    gR fBQ (fun g => by dsimp only [gR]; exact_mod_cast data.hfR_abs _) hgR_inv
  rw [← hsum_eq, hGcard, hk_eq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (qK K : ℝ) ^ data.mBox)] at hCS
  have hdl_shift : ∀ (l : List (GBoxK K data.α data.β)) (h : (K[X] × K[X]) → ℤ) (g : GBoxK K data.α data.β),
      deltaListR l (fun u => (h (data.x₀ + gboxValK u) : ℝ)) g =
        (deltaList (l.map gboxValK) h (data.x₀ + gboxValK g) : ℝ) := by
    intro l; induction l with
    | nil => intro _ _; rfl
    | cons d l ih =>
      intro h g; simp only [List.map_cons, deltaListR, deltaList_cons]
      have h1 : deltaOneR d (fun u => (h (data.x₀ + gboxValK u) : ℝ)) =
          fun u => (deltaOne (gboxValK d) h (data.x₀ + gboxValK u) : ℝ) := by
        ext u; dsimp only [deltaOneR, deltaOne]; rw [gboxValK_add, ← add_assoc]; push_cast; rfl
      rw [h1]; exact ih (deltaOne (gboxValK d) h) g
  have hpt : ∀ ds ∈ listProd Ys,
      |(∑ g : GBoxK K data.α data.β, deltaListR ds fBQ g) / (qK K : ℝ) ^ data.mBox| ≤
        data.E_ind + |(∑ x ∈ subBoxK data.α data.β data.x₀,
          (deltaList (ds.map gboxValK) fQ x : ℝ)) / (qK K : ℝ) ^ data.mBox| := by
    intro ds hds
    have hfBQ_eq : (∑ g : GBoxK K data.α data.β, deltaListR ds fBQ g) =
        ∑ x ∈ subBoxK data.α data.β data.x₀,
          (deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQ x : ℝ) := by
      have h1 : ∀ g, deltaListR ds fBQ g =
          (deltaList (ds.map gboxValK) fB (data.x₀ + gboxValK g) : ℝ) *
            (deltaList (ds.map gboxValK) fQ (data.x₀ + gboxValK g) : ℝ) := fun g => by
        change deltaListR ds (fun u => ((fB (data.x₀ + gboxValK u) * fQ (data.x₀ + gboxValK u) : ℤ) : ℝ)) g = _
        rw [hdl_shift ds (fun x => fB x * fQ x) g, deltaList_mul]; push_cast; rfl
      simp_rw [h1]
      exact hsum_box (fun x => (deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQ x : ℝ))
    rw [hfBQ_eq]
    have hlen_ds : ds.length = data.kSteps := by
      rw [mem_listProd_length hds]; simp [Ys, binSubgroupListK_genLam_length, GenLamFibreSplitDataK.kSteps]
    have h3 : ∀ r : Fin data.t, ∃ (ds_other : List (K[X] × K[X])) (δ₁ δ₂ δ₃ : K[X] × K[X]),
        (ds.map gboxValK).Perm (ds_other ++ [δ₁, δ₂, δ₃]) ∧
        δ₁ ∈ frobNormSubspaceK data.α data.β (data.B r) ∧
        δ₂ ∈ frobNormSubspaceK data.α data.β (data.B r) ∧
        δ₃ ∈ frobNormSubspaceK data.α data.β (data.B r) := by
      intro r
      have hlen_Ys : Ys.length = 3 * data.t + 1 := by simp [Ys, binSubgroupListK_genLam_length]
      have hlen_ds' : ds.length = 3 * data.t + 1 := hlen_ds
      have hmem_fn : ∀ q : Fin 3, gboxValK (ds[1 + (3 * r.1 + q.1)]'(by omega)) ∈
          frobNormSubspaceK data.α data.β (data.B r) := fun q => by
        have hg := mem_listProd_getElem hds (1 + (3 * r.1 + q.1)) (by omega)
        have hYg : Ys[1 + (3 * r.1 + q.1)]'(by omega) = subgroupFNK data.α data.β (data.B r) := by
          simpa [Ys, show 1 + (3 * r.1 + q.1) = (3 * r.1 + q.1) + 1 by omega] using
            binSubgroupListK_genLam_getElem data r q
        rw [hYg] at hg
        exact (mem_frobNormSubspaceK_iff data.hbal (data.hBm r) (by have := data.hBdeg r; omega) _).mpr
          ⟨mem_subBoxK_iff.mpr ⟨by simp [gboxValK], by simp [gboxValK]⟩, hg⟩
      set L := ds.map gboxValK
      have hLlen : L.length = 3 * data.t + 1 := by simp [L, hlen_ds, GenLamFibreSplitDataK.kSteps]
      set i0 := 1 + 3 * r.1; set pre := L.take i0; set suf := L.drop (i0 + 3)
      have hsplit : L = pre ++ [L[i0]'(by omega), L[i0 + 1]'(by omega), L[i0 + 2]'(by omega)] ++ suf := by
        have h0 := (List.take_append_drop i0 L).symm
        have h1 := List.drop_eq_getElem_cons (i := i0) (l := L) (by omega)
        have h2 := List.drop_eq_getElem_cons (i := i0 + 1) (l := L) (by omega)
        have h3' := List.drop_eq_getElem_cons (i := i0 + 2) (l := L) (by omega)
        rw [h3'] at h2; rw [h2] at h1; rw [h1] at h0
        simp only [pre, suf, List.append_assoc] at h0 ⊢; exact h0
      refine ⟨pre ++ suf, L[i0]'(by omega), L[i0 + 1]'(by omega), L[i0 + 2]'(by omega), ?_,
        by simpa [L, i0] using hmem_fn ⟨0, by omega⟩,
        by simpa [L, i0, add_assoc] using hmem_fn ⟨1, by omega⟩,
        by simpa [L, i0, add_assoc] using hmem_fn ⟨2, by omega⟩⟩
      conv_lhs => rw [hsplit, List.append_assoc]
      rw [List.append_assoc]; exact List.Perm.append_left pre List.perm_append_comm
    have hl1 := lem_3step_cubic_annihilation_genLam_l1_multi_Fq data.hbal data.x₀
      data.compLam data.compCaff data.compM data.compU data.B data.hBm
      (fun r => by have := data.hBdeg r; omega) data.hB_lam data.hB_U (ds.map gboxValK) h3
    rw [List.length_map, hlen_ds] at hl1
    have hqm_pos : (0 : ℝ) < (qK K : ℝ) ^ data.mBox := by positivity
    have hdiff_le : |(∑ x ∈ subBoxK data.α data.β data.x₀,
          (deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQ x : ℝ)) -
        (∑ x ∈ subBoxK data.α data.β data.x₀, (deltaList (ds.map gboxValK) fQ x : ℝ))| ≤
        (qK K : ℝ) ^ data.mBox * data.E_ind := by
      rw [← Finset.sum_sub_distrib]
      have htri : |∑ x ∈ subBoxK data.α data.β data.x₀,
          ((deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQ x : ℝ) -
            (deltaList (ds.map gboxValK) fQ x : ℝ))| ≤
          ∑ x ∈ subBoxK data.α data.β data.x₀,
            |(1 : ℝ) - ∏ r : Fin data.t,
              (deltaList (ds.map gboxValK)
                (chiProdK_genLam data.compLam data.compCaff data.compM data.compU (data.B r)) x : ℝ)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun x _ => ?_))
        have hQ1 : |(deltaList (ds.map gboxValK) fQ x : ℝ)| ≤ 1 := by
          exact_mod_cast deltaList_abs_le_one (ds.map gboxValK)
            (abs_chiProdK_genLam_le_one data.compLam data.compCaff data.compM data.compU data.Qstar) x
        have hfB_prod : (deltaList (ds.map gboxValK) fB x : ℝ) =
            ∏ r : Fin data.t, (deltaList (ds.map gboxValK)
              (chiProdK_genLam data.compLam data.compCaff data.compM data.compU (data.B r)) x : ℝ) := by
          unfold fB; rw [deltaList_finset_prod]; push_cast; rfl
        rw [hfB_prod, show (∏ r : Fin data.t, (deltaList (ds.map gboxValK)
            (chiProdK_genLam data.compLam data.compCaff data.compM data.compU (data.B r)) x : ℝ)) *
            (deltaList (ds.map gboxValK) fQ x : ℝ) - (deltaList (ds.map gboxValK) fQ x : ℝ) =
            -((1 : ℝ) - ∏ r : Fin data.t, (deltaList (ds.map gboxValK)
              (chiProdK_genLam data.compLam data.compCaff data.compM data.compU (data.B r)) x : ℝ)) *
              (deltaList (ds.map gboxValK) fQ x : ℝ) by ring, abs_mul, abs_neg]
        exact (mul_le_mul_of_nonneg_left hQ1 (abs_nonneg _)).trans_eq (mul_one _)
      refine htri.trans ?_
      have := mul_le_mul_of_nonneg_left hl1 hqm_pos.le
      have hcancel : (qK K : ℝ) ^ data.mBox * (1 / (qK K : ℝ) ^ (data.α + data.β)) = 1 := by
        unfold GenLamFibreSplitDataK.mBox; field_simp [hqpos.ne']
      rw [← mul_assoc, hcancel, one_mul] at this; exact this
    have htri2 : |∑ x ∈ subBoxK data.α data.β data.x₀,
          (deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQ x : ℝ)| ≤
        |(∑ x ∈ subBoxK data.α data.β data.x₀,
            (deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQ x : ℝ)) -
          (∑ x ∈ subBoxK data.α data.β data.x₀, (deltaList (ds.map gboxValK) fQ x : ℝ))| +
        |∑ x ∈ subBoxK data.α data.β data.x₀, (deltaList (ds.map gboxValK) fQ x : ℝ)| := by
      simpa using abs_add_le
        ((∑ x ∈ subBoxK data.α data.β data.x₀,
            (deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQ x : ℝ)) -
          ∑ x ∈ subBoxK data.α data.β data.x₀, (deltaList (ds.map gboxValK) fQ x : ℝ))
        (∑ x ∈ subBoxK data.α data.β data.x₀, (deltaList (ds.map gboxValK) fQ x : ℝ))
    calc _ ≤ |(∑ x ∈ subBoxK data.α data.β data.x₀,
              (deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQ x : ℝ)) -
            (∑ x ∈ subBoxK data.α data.β data.x₀, (deltaList (ds.map gboxValK) fQ x : ℝ))| / (qK K : ℝ) ^ data.mBox +
          |(∑ x ∈ subBoxK data.α data.β data.x₀, (deltaList (ds.map gboxValK) fQ x : ℝ)) / (qK K : ℝ) ^ data.mBox| := by
          rw [abs_div, abs_div, abs_of_pos hqm_pos, ← add_div]
          exact div_le_div_of_nonneg_right htri2 hqm_pos.le
      _ ≤ _ := add_le_add (by rw [div_le_iff₀ hqm_pos, mul_comm]; exact hdiff_le) (le_refl _)
  have hprod_one := listProd_weight_mul_card_genLam Ys
  have hprod_nn : 0 ≤ (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod :=
    List.prod_nonneg (fun _ hx => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; positivity)
  calc (|(subBoxSumK_genLam data : ℝ)| / (qK K : ℝ) ^ data.mBox) ^ (2 ^ data.kSteps)
      ≤ (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
          ∑ ds ∈ listProd Ys, (data.E_ind + |(∑ x ∈ subBoxK data.α data.β data.x₀,
            (deltaList (ds.map gboxValK) fQ x : ℝ)) / (qK K : ℝ) ^ data.mBox|) :=
        hCS.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) hprod_nn)
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add]
        congr 1; rw [← mul_assoc, hprod_one, one_mul]

private theorem vdc_stab_fiber_bound_genLam_K (data : GenLamFibreSplitDataK K)
    [Fintype (GBoxK K data.α data.β)]
    {P : K[X]} (hP : P ∈ irredSuppK data.Qstar)
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (j : Fin (subgroupRK data.α data.β data.R :: binSubgroupListK_genLam data).length)
    (t : AdjoinRoot P) :
    let Ys := subgroupRK data.α data.β data.R :: binSubgroupListK_genLam data
    (((Finset.univ.filter (· ∈ Ys[j.1])).filter
        (fun y => genLamPoleCoordK P (data.compLam P) (gboxValK y) = t)).card : ℝ) ≤
      ((qK K : ℝ) ^ (-(data.j₀ : ℤ)) +
        (qK K : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv) *
      (subgroupCard (Ys[j.1]) : ℝ) := by
  intro Ys
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K))
  have hPr := prime_of_mem_irredSuppK hP
  have hPm := monic_of_mem_irredSuppK hP
  have hPQ : P ∣ data.Qstar := (dvd_iff_multK_pos hPm hPr data.hQmon.ne_zero).mpr (multK_pos_of_mem_irredSuppK hP)
  have hPj0 : data.j₀ ≤ P.natDegree := le_of_lt (data.hQ_good P hP).2.2.1
  set lam : AdjoinRoot P := genLamPoleScaleK P (data.compLam P)
  have hlam : lam ≠ 0 := genLamPoleScaleK_ne_zero (data.hQ_lam P hP)
  obtain ⟨tpoly, htpoly⟩ := AdjoinRoot.mk_surjective (lam⁻¹ * t)
  have hdvd_of_eq : ∀ y : GBoxK K data.α data.β,
      genLamPoleCoordK P (data.compLam P) (gboxValK y) = t →
      P ∣ frobNormMapK (gboxValK y) - tpoly ^ 2 := fun y heq => by
    have hpc : poleCoordK P (gboxValK y) = AdjoinRoot.mk P tpoly := by
      rw [htpoly, ← heq, genLamPoleCoordK_eq_mul, ← mul_assoc, inv_mul_cancel₀ hlam, one_mul]
    rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, ← poleCoordK_sq P (gboxValK y), hpc, sub_self]
  have hqP_le : (qK K : ℝ) ^ (-(P.natDegree : ℤ)) ≤ (qK K : ℝ) ^ (-(data.j₀ : ℤ)) := by
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 hPj0)
  rcases j with ⟨jval, hjlt⟩
  cases jval with
  | zero =>
    have hcprRP : IsCoprime data.R P := by
      obtain ⟨q', hq'⟩ := hPQ; have hcop := data.hcopRQ; rw [hq'] at hcop; exact IsCoprime.of_mul_right_left hcop
    have hcardY : (subgroupCard (Ys[0]) : ℝ) = (qK K : ℝ) ^ (data.mBox - 2 * data.R.natDegree) := by
      cases Subsingleton.elim (fintypeGBoxK K data.α data.β) ‹Fintype (GBoxK K data.α data.β)›
      exact_mod_cast card_subgroupRK data.hRm data.hRdegA data.hRdegB
    have hle_nat : ((Finset.univ.filter (· ∈ Ys[0])).filter
        (fun y => genLamPoleCoordK P (data.compLam P) (gboxValK y) = t)).card ≤
        qK K ^ (data.mBox - 2 * data.R.natDegree) / qK K ^ P.natDegree + 1 := by
      have hinj : ((Finset.univ.filter (· ∈ Ys[0])).filter
          (fun y => genLamPoleCoordK P (data.compLam P) (gboxValK y) = t)).card ≤
          ((rSubspaceK data.α data.β data.R).filter (fun δ => P ∣ frobNormMapK δ - tpoly ^ 2)).card := by
        refine Finset.card_le_card_of_injOn gboxValK (fun y hy => ?_) (fun _ _ _ _ h => gboxValK_injective h)
        have hm := Finset.mem_filter.mp hy; obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := (Finset.mem_filter.mp hm.1).2
        have ham : a ∈ degreeLT K (data.α - data.R.natDegree) := by
          rw [Polynomial.mem_degreeLT]; by_cases ha0 : a = 0
          · rw [ha0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
          · have hlt := Polynomial.mem_degreeLT.mp y.1.2
            rw [ha, Polynomial.degree_eq_natDegree (mul_ne_zero data.hRm.ne_zero ha0),
              Polynomial.natDegree_mul data.hRm.ne_zero ha0] at hlt
            have hnat : data.R.natDegree + a.natDegree < data.α := WithBot.coe_lt_coe.mp hlt
            rw [Polynomial.degree_eq_natDegree ha0]; exact_mod_cast (show a.natDegree < data.α - data.R.natDegree by omega)
        have hbm : b ∈ degreeLT K (data.β - data.R.natDegree) := by
          rw [Polynomial.mem_degreeLT]; by_cases hb0 : b = 0
          · rw [hb0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
          · have hlt := Polynomial.mem_degreeLT.mp y.2.2
            rw [hb, Polynomial.degree_eq_natDegree (mul_ne_zero data.hRm.ne_zero hb0),
              Polynomial.natDegree_mul data.hRm.ne_zero hb0] at hlt
            have hnat : data.R.natDegree + b.natDegree < data.β := WithBot.coe_lt_coe.mp hlt
            rw [Polynomial.degree_eq_natDegree hb0]; exact_mod_cast (show b.natDegree < data.β - data.R.natDegree by omega)
        let _ : Fintype (degreeLT K (data.α - data.R.natDegree)) := fintypeDegreeLTK K _
        let _ : Fintype (degreeLT K (data.β - data.R.natDegree)) := fintypeDegreeLTK K _
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨(⟨a, ham⟩, ⟨b, hbm⟩), Finset.mem_univ _, Prod.ext ha.symm hb.symm⟩,
            hdvd_of_eq y hm.2⟩)
      exact hinj.trans (card_rSubspaceK_congr_le data.hbal data.hRm hPm hcprRP data.hRdegA data.hRdegB tpoly)
    have hleR : (((Finset.univ.filter (· ∈ Ys[0])).filter
        (fun y => genLamPoleCoordK P (data.compLam P) (gboxValK y) = t)).card : ℝ) ≤
        (qK K : ℝ) ^ (data.mBox - 2 * data.R.natDegree) / (qK K : ℝ) ^ P.natDegree + 1 := by
      have h1R : ((qK K ^ (data.mBox - 2 * data.R.natDegree) / qK K ^ P.natDegree : ℕ) : ℝ) ≤
          (qK K : ℝ) ^ (data.mBox - 2 * data.R.natDegree) / (qK K : ℝ) ^ P.natDegree := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self (qK K ^ (data.mBox - 2 * data.R.natDegree)) (qK K ^ P.natDegree)
      have h2R : (((Finset.univ.filter (· ∈ Ys[0])).filter
          (fun y => genLamPoleCoordK P (data.compLam P) (gboxValK y) = t)).card : ℝ) ≤
          ((qK K ^ (data.mBox - 2 * data.R.natDegree) / qK K ^ P.natDegree : ℕ) : ℝ) + 1 := by exact_mod_cast hle_nat
      linarith
    rw [hcardY]
    have h1eq : (qK K : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) *
        (qK K : ℝ) ^ (data.mBox - 2 * data.R.natDegree) = 1 := by
      have hsub : (-(↑data.mBox - 2 * ↑data.R.natDegree : ℤ)) = -((data.mBox - 2 * data.R.natDegree : ℕ) : ℤ) := by
        have := data.hRdegA; have := data.hRdegB; unfold GenLamFibreSplitDataK.mBox; omega
      rw [hsub, zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
    have hdiv_eq : (qK K : ℝ) ^ (data.mBox - 2 * data.R.natDegree) / (qK K : ℝ) ^ P.natDegree =
        (qK K : ℝ) ^ (-(P.natDegree : ℤ)) * (qK K : ℝ) ^ (data.mBox - 2 * data.R.natDegree) := by
      rw [zpow_neg, zpow_natCast]; ring
    nlinarith [hqP_le, h1eq, hdiv_eq, data.maxBinInv_nonneg,
      show (0 : ℝ) ≤ (qK K : ℝ) ^ (data.mBox - 2 * data.R.natDegree) by positivity]
  | succ j' =>
    have hj'lt : j' < 3 * data.t := by
      have hlen : (subgroupRK data.α data.β data.R :: binSubgroupListK_genLam data).length = 3 * data.t + 1 := by
        simp [binSubgroupListK_genLam_length]
      omega
    set r : Fin data.t := ⟨j' / 3, by omega⟩; set q : Fin 3 := ⟨j' % 3, Nat.mod_lt _ (by decide)⟩
    have hYeq : Ys[j' + 1] = subgroupFNK data.α data.β (data.B r) := by
      have hidx : 3 * r.1 + q.1 = j' := Nat.div_add_mod j' 3
      simpa [Ys, hidx] using binSubgroupListK_genLam_getElem data r q
    have hBd : (data.B r).natDegree ≤ data.mBox := by have := data.hBdeg r; unfold GenLamFibreSplitDataK.mBox; omega
    have hcardY : (subgroupCard (Ys[j' + 1]) : ℝ) = (qK K : ℝ) ^ (data.mBox - (data.B r).natDegree) := by
      cases Subsingleton.elim (fintypeGBoxK K data.α data.β) ‹Fintype (GBoxK K data.α data.β)›
      rw [hYeq]; exact_mod_cast card_subgroupFNK data.hbal (data.hBm r) hBd
    have hcprBP : IsCoprime (data.B r) P := by
      obtain ⟨q', hq'⟩ := hPQ; have hcop := data.hcopBQ r; rw [hq'] at hcop; exact IsCoprime.of_mul_right_left hcop
    have hle_nat : ((Finset.univ.filter (· ∈ Ys[j' + 1])).filter
        (fun y => genLamPoleCoordK P (data.compLam P) (gboxValK y) = t)).card ≤
        qK K ^ (data.mBox - (data.B r).natDegree) / qK K ^ P.natDegree + 1 := by
      have hinj : ((Finset.univ.filter (· ∈ Ys[j' + 1])).filter
          (fun y => genLamPoleCoordK P (data.compLam P) (gboxValK y) = t)).card ≤
          ((frobNormSubspaceK data.α data.β (data.B r)).filter (fun δ => P ∣ frobNormMapK δ - tpoly ^ 2)).card := by
        refine Finset.card_le_card_of_injOn gboxValK (fun y hy => ?_) (fun _ _ _ _ h => gboxValK_injective h)
        have hm := Finset.mem_filter.mp hy
        have hBmem : y ∈ subgroupFNK data.α data.β (data.B r) := by rw [← hYeq]; exact (Finset.mem_filter.mp hm.1).2
        have hfmem : gboxValK y ∈ frobNormSubspaceK data.α data.β (data.B r) :=
          (mem_frobNormSubspaceK_iff data.hbal (data.hBm r) hBd _).mpr
            ⟨mem_subBoxK_iff.mpr ⟨by simp [gboxValK], by simp [gboxValK]⟩, hBmem⟩
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hfmem, hdvd_of_eq y hm.2⟩)
      exact hinj.trans (card_frobNormK_congr_le data.hbal (data.hBm r) hPm hcprBP hBd tpoly)
    have hleR : (((Finset.univ.filter (· ∈ Ys[j' + 1])).filter
        (fun y => genLamPoleCoordK P (data.compLam P) (gboxValK y) = t)).card : ℝ) ≤
        (qK K : ℝ) ^ (data.mBox - (data.B r).natDegree) / (qK K : ℝ) ^ P.natDegree + 1 := by
      have h1R : ((qK K ^ (data.mBox - (data.B r).natDegree) / qK K ^ P.natDegree : ℕ) : ℝ) ≤
          (qK K : ℝ) ^ (data.mBox - (data.B r).natDegree) / (qK K : ℝ) ^ P.natDegree := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self (qK K ^ (data.mBox - (data.B r).natDegree)) (qK K ^ P.natDegree)
      have h2R : (((Finset.univ.filter (· ∈ Ys[j' + 1])).filter
          (fun y => genLamPoleCoordK P (data.compLam P) (gboxValK y) = t)).card : ℝ) ≤
          ((qK K ^ (data.mBox - (data.B r).natDegree) / qK K ^ P.natDegree : ℕ) : ℝ) + 1 := by exact_mod_cast hle_nat
      linarith
    rw [hcardY]
    have h1eq : (qK K : ℝ) ^ (-(data.mBox - (data.B r).natDegree : ℤ)) *
        (qK K : ℝ) ^ (data.mBox - (data.B r).natDegree) = 1 := by
      have hsub : (-(↑data.mBox - ↑(data.B r).natDegree : ℤ)) = -((data.mBox - (data.B r).natDegree : ℕ) : ℤ) := by omega
      rw [hsub, zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
    have hdiv_eq : (qK K : ℝ) ^ (data.mBox - (data.B r).natDegree) / (qK K : ℝ) ^ P.natDegree =
        (qK K : ℝ) ^ (-(P.natDegree : ℤ)) * (qK K : ℝ) ^ (data.mBox - (data.B r).natDegree) := by
      rw [zpow_neg, zpow_natCast]; ring
    nlinarith [hqP_le, h1eq, hdiv_eq, data.le_maxBinInv r,
      zpow_nonneg hqpos.le (-(data.mBox - 2 * data.R.natDegree : ℤ)),
      show (0 : ℝ) ≤ (qK K : ℝ) ^ (data.mBox - (data.B r).natDegree) by positivity]

private theorem vdc_final_Qstar_genLam_K (data : GenLamFibreSplitDataK K)
    [Fintype (GBoxK K data.α data.β)] :
    let Ys := subgroupRK data.α data.β data.R :: binSubgroupListK_genLam data
    ((Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
      ∑ ds ∈ listProd Ys,
        |(∑ x ∈ subBoxK data.α data.β data.x₀,
            (deltaList (ds.map gboxValK)
              (chiProdK_genLam data.compLam data.compCaff data.compM data.compU data.Qstar) x : ℝ)) /
          (qK K : ℝ) ^ data.mBox|) ^ 2 ≤
      data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm := by
  intro Ys
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K))
  set YQ := subgroupFNK data.α data.β data.Qstar
  have hYQ_card : (subgroupCard YQ : ℝ) = (qK K : ℝ) ^ (data.mBox - data.Qstar.natDegree) := by
    cases Subsingleton.elim (fintypeGBoxK K data.α data.β) ‹Fintype (GBoxK K data.α data.β)›
    exact_mod_cast card_subgroupFNK data.hbal data.hQmon (le_of_lt data.hQdeg_lt)
  have hYQpos : (0 : ℝ) < (subgroupCard YQ : ℝ) := by rw [hYQ_card]; positivity
  have hGcard : (Fintype.card (GBoxK K data.α data.β) : ℝ) = (qK K : ℝ) ^ data.mBox := by
    cases Subsingleton.elim (fintypeGBoxK K data.α data.β) ‹Fintype (GBoxK K data.α data.β)›
    unfold fintypeGBoxK GenLamFibreSplitDataK.mBox
    rw [Fintype.card_prod, card_degreeLTK, card_degreeLTK, ← pow_add]; exact_mod_cast rfl
  have hprod_one := listProd_weight_mul_card_genLam Ys
  have hprod_nn : 0 ≤ (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod :=
    List.prod_nonneg (fun _ hx => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; positivity)
  have hLP_pos : 0 < (listProd Ys).card := by
    have hpos : (0 : ℝ) < ((listProd Ys).card : ℝ) := by
      by_contra hle; push Not at hle
      have h0 : ((listProd Ys).card : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
      rw [h0, mul_zero] at hprod_one; exact zero_ne_one hprod_one
    exact_mod_cast hpos
  have hprod_eq_inv : (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod = 1 / ((listProd Ys).card : ℝ) := by
    have hc : ((listProd Ys).card : ℝ) ≠ 0 := by exact_mod_cast hLP_pos.ne'
    rw [eq_div_iff hc]; exact hprod_one
  have hsum_box : ∀ h : (K[X] × K[X]) → ℝ,
      (∑ g : GBoxK K data.α data.β, h (data.x₀ + gboxValK g)) = ∑ x ∈ subBoxK data.α data.β data.x₀, h x := by
    intro h; unfold subBoxK
    cases Subsingleton.elim (fintypeGBoxK K data.α data.β) ‹Fintype (GBoxK K data.α data.β)›
    rw [Finset.sum_image]
    · exact Finset.sum_congr rfl (fun _ _ => rfl)
    · intro _ _ _ _ hpq
      exact Prod.ext (Subtype.ext (add_left_cancel (congrArg Prod.fst hpq)))
        (Subtype.ext (add_left_cancel (congrArg Prod.snd hpq)))
  have hsq_le : ((Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
      ∑ ds ∈ listProd Ys,
        |(∑ x ∈ subBoxK data.α data.β data.x₀,
            (deltaList (ds.map gboxValK)
              (chiProdK_genLam data.compLam data.compCaff data.compM data.compU data.Qstar) x : ℝ)) /
          (qK K : ℝ) ^ data.mBox|) ^ 2 ≤
      (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
        ∑ ds ∈ listProd Ys, (1 / (subgroupCard YQ : ℝ)) *
          ∑ δk ∈ Finset.univ.filter (· ∈ YQ),
            |(∑ x ∈ subBoxK data.α data.β data.x₀,
                (deltaList (ds.map gboxValK ++ [gboxValK δk])
                  (chiProdK_genLam data.compLam data.compCaff data.compM data.compU data.Qstar) x : ℝ)) /
              (qK K : ℝ) ^ data.mBox| := by
    have hjen := avg_pow_two_pow_le (listProd Ys) (Finset.card_pos.mp hLP_pos) (fun ds =>
      |(∑ x ∈ subBoxK data.α data.β data.x₀,
          (deltaList (ds.map gboxValK)
            (chiProdK_genLam data.compLam data.compCaff data.compM data.compU data.Qstar) x : ℝ)) /
        (qK K : ℝ) ^ data.mBox|) (fun _ _ => abs_nonneg _) 1
    simp only [pow_one] at hjen
    rw [hprod_eq_inv, one_div_mul_eq_div]; refine hjen.trans ?_
    rw [div_eq_mul_inv, mul_comm, ← one_div]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun ds _ => ?_)) (by positivity)
    let fds : GBoxK K data.α data.β → ℝ := fun g =>
      (deltaList (ds.map gboxValK)
        (chiProdK_genLam data.compLam data.compCaff data.compM data.compU data.Qstar)
        (data.x₀ + gboxValK g) : ℝ)
    have hcs1 := weightedSubgroupCS_step YQ (fun _ => 1) fds (fun _ => by simp) (fun _ _ _ => rfl)
    simp only [one_mul, hGcard] at hcs1
    rw [hsum_box (fun x => (deltaList (ds.map gboxValK)
      (chiProdK_genLam data.compLam data.compCaff data.compM data.compU data.Qstar) x : ℝ))] at hcs1
    refine hcs1.trans_eq ?_; congr 1
    refine Finset.sum_congr rfl (fun δk _ => ?_); congr 2
    have heq_in : ∀ g, deltaOneR δk fds g =
        (deltaList (ds.map gboxValK ++ [gboxValK δk])
          (chiProdK_genLam data.compLam data.compCaff data.compM data.compU data.Qstar)
          (data.x₀ + gboxValK g) : ℝ) := fun g => by
      dsimp only [deltaOneR, fds]; rw [deltaList_append, deltaList_cons, deltaList_nil]
      unfold deltaOne; rw [gboxValK_add, ← add_assoc]; push_cast; rfl
    simp_rw [heq_in]
    exact hsum_box (fun x => (deltaList (ds.map gboxValK ++ [gboxValK δk])
      (chiProdK_genLam data.compLam data.compCaff data.compM data.compU data.Qstar) x : ℝ))
  let isDivDeg : GBoxK K data.α data.β → Prop := fun δk =>
    δk ≠ 0 ∧ ∃ P ∈ irredSuppK data.Qstar, P ∣ (gboxValK δk).2
  have hpt : ∀ {ds} (_ : ds ∈ listProd Ys) {δk} (_ : δk ∈ Finset.univ.filter (· ∈ YQ)),
      |(∑ x ∈ subBoxK data.α data.β data.x₀,
          (deltaList (ds.map gboxValK ++ [gboxValK δk])
            (chiProdK_genLam data.compLam data.compCaff data.compM data.compU data.Qstar) x : ℝ)) /
        (qK K : ℝ) ^ data.mBox| ≤
        (if δk = 0 then (1 : ℝ) else 0) + (if isDivDeg δk then (1 : ℝ) else 0) +
          (if isStabDegAtK_genLam data ds then (1 : ℝ) else 0) + data.walshTerm := by
    intro ds hds δk hδk
    have hqm_pos : (0 : ℝ) < (qK K : ℝ) ^ data.mBox := by positivity
    have htriv : |(∑ x ∈ subBoxK data.α data.β data.x₀,
        (deltaList (ds.map gboxValK ++ [gboxValK δk])
          (chiProdK_genLam data.compLam data.compCaff data.compM data.compU data.Qstar) x : ℝ)) /
        (qK K : ℝ) ^ data.mBox| ≤ 1 := by
      rw [abs_div, abs_of_pos hqm_pos, div_le_one hqm_pos]
      calc _ ≤ ∑ _x ∈ subBoxK data.α data.β data.x₀, (1 : ℝ) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun x _ => by
              exact_mod_cast deltaList_abs_le_one _
                (abs_chiProdK_genLam_le_one data.compLam data.compCaff data.compM data.compU data.Qstar) x))
        _ = (qK K : ℝ) ^ data.mBox := by simp [card_subBoxK, GenLamFibreSplitDataK.mBox]
    have hwnn : 0 ≤ data.walshTerm := by unfold GenLamFibreSplitDataK.walshTerm; positivity
    by_cases h0 : δk = 0
    · rw [ite_eq_left h0]; linarith [show (0 : ℝ) ≤ if isDivDeg δk then 1 else 0 by split_ifs <;> norm_num,
        show (0 : ℝ) ≤ if isStabDegAtK_genLam data ds then 1 else 0 by split_ifs <;> norm_num]
    · by_cases hdiv : isDivDeg δk
      · rw [ite_eq_left hdiv]; linarith [show (0 : ℝ) ≤ if δk = 0 then 1 else 0 by split_ifs; norm_num,
          show (0 : ℝ) ≤ if isStabDegAtK_genLam data ds then 1 else 0 by split_ifs <;> norm_num]
      · by_cases hst : isStabDegAtK_genLam data ds
        · rw [ite_eq_left hst]; linarith [show (0 : ℝ) ≤ if δk = 0 then 1 else 0 by split_ifs; norm_num,
            show (0 : ℝ) ≤ if isDivDeg δk then 1 else 0 by split_ifs; norm_num]
        · rw [ite_eq_right h0, ite_eq_right hdiv, ite_eq_right hst]; simp only [zero_add]
          have hku : data.Qstar ∣ frobNormMapK (gboxValK δk) := (Finset.mem_filter.mp hδk).2
          have hlen_ds : (ds.map gboxValK).length = data.kSteps := by
            rw [List.length_map, mem_listProd_length hds]
            simp [Ys, binSubgroupListK_genLam_length, GenLamFibreSplitDataK.kSteps]
          have hgood : ∀ P ∈ irredSuppK data.Qstar,
              ¬ (P ∣ data.compLam P) ∧ P ∣ data.compM P ∧ ¬ (P ^ 2 ∣ data.compM P) ∧
              (data.compU P).card ≤ data.L ∧
              (∀ u₁ ∈ data.compU P, ∀ u₂ ∈ data.compU P, u₁ ≠ u₂ → ¬ (P ∣ u₁ + u₂)) ∧
              ¬ (P ∣ (gboxValK δk).2) ∧
              ∀ (hIrr : Irreducible P),
                let _ : Fact (Irreducible P) := ⟨hIrr⟩
                let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
                let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
                (iterSymmDiff ((ds.map gboxValK).map (genLamPoleCoordK P (data.compLam P)))
                  (poleSetK P (data.compU P))).Nonempty := by
            intro P hP
            obtain ⟨hP1, hP2, _, _, hUL, hUinj⟩ := data.hQ_good P hP
            refine ⟨data.hQ_lam P hP, hP1, hP2, hUL, hUinj, fun hd2 => hdiv ⟨h0, P, hP, hd2⟩, fun hIrr => ?_⟩
            by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
            exact hst ⟨P, hP, hIrr, hemp⟩
          have hwalsh := abs_subBoxK_delta_chiProdK_genLam_le data.x₀ data.compLam data.compCaff
            data.compM data.compU data.hQmon data.hQsqf data.hQdegA data.hQdegB
            (ds.map gboxValK) (gboxValK δk) hku hgood
          rw [hlen_ds] at hwalsh
          rw [abs_div, abs_of_pos hqm_pos, div_le_iff₀ hqm_pos]
          refine hwalsh.trans_eq ?_
          unfold GenLamFibreSplitDataK.walshTerm GenLamFibreSplitDataK.omegaStar
          rw [mul_assoc]; congr 1
          have hsub : (-(↑data.mBox - ↑data.Qstar.natDegree : ℤ)) = -((data.mBox - data.Qstar.natDegree : ℕ) : ℤ) := by
            have := data.hQdeg_lt; unfold GenLamFibreSplitDataK.mBox at *; omega
          rw [hsub, zpow_neg, zpow_natCast]
          have hpow : (qK K : ℝ) ^ data.mBox = (qK K : ℝ) ^ (data.mBox - data.Qstar.natDegree) *
              (qK K : ℝ) ^ data.Qstar.natDegree := by
            rw [← pow_add]; congr 1
            unfold GenLamFibreSplitDataK.mBox; have := data.hQdeg_lt; omega
          rw [hpow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hqpos.ne'), one_mul]
  have hdiag : (1 / (subgroupCard YQ : ℝ)) *
      (∑ δk ∈ Finset.univ.filter (· ∈ YQ), if δk = 0 then (1 : ℝ) else 0) ≤ data.diagTerm := by
    have hsum1 : (∑ δk ∈ Finset.univ.filter (· ∈ YQ), if δk = 0 then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb; simp [hb]
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ 0, YQ.zero_mem⟩) hnot
    rw [hsum1, mul_one, hYQ_card]; unfold GenLamFibreSplitDataK.diagTerm
    have hsub : (-(↑data.mBox - ↑data.Qstar.natDegree : ℤ)) = -((data.mBox - data.Qstar.natDegree : ℕ) : ℤ) := by
      have := data.hQdeg_lt; unfold GenLamFibreSplitDataK.mBox at *; omega
    rw [hsub, zpow_neg, zpow_natCast, one_div]
  have hdiv_b : (1 / (subgroupCard YQ : ℝ)) *
      (∑ δk ∈ Finset.univ.filter (· ∈ YQ), if isDivDeg δk then (1 : ℝ) else 0) ≤ data.divTerm := by
    have hsum_le : (∑ δk ∈ Finset.univ.filter (· ∈ YQ), if isDivDeg δk then (1 : ℝ) else 0) ≤
        ∑ P ∈ irredSuppK data.Qstar,
          (((frobNormSubspaceK data.α data.β data.Qstar).filter (fun δ => δ ≠ 0 ∧ P ∣ δ.2)).card : ℝ) := by
      calc _ ≤ ∑ δk ∈ Finset.univ.filter (· ∈ YQ), ∑ P ∈ irredSuppK data.Qstar,
                if δk ≠ 0 ∧ P ∣ (gboxValK δk).2 then (1 : ℝ) else 0 := Finset.sum_le_sum (fun δk _ => by
            by_cases h : isDivDeg δk
            · rw [ite_eq_left h]; obtain ⟨h0, P, hP, hPd⟩ := h
              simpa [h0, hPd] using Finset.single_le_sum
                (f := fun Q => if δk ≠ 0 ∧ Q ∣ (gboxValK δk).2 then (1 : ℝ) else 0)
                (fun _ _ => by split_ifs <;> norm_num) hP
            · rw [ite_eq_right h]; exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))
        _ = ∑ P ∈ irredSuppK data.Qstar,
              (((Finset.univ.filter (· ∈ YQ)).filter (fun δk => δk ≠ 0 ∧ P ∣ (gboxValK δk).2)).card : ℝ) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun _ _ => ?_)
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ _ := Finset.sum_le_sum (fun P _ => by
            exact_mod_cast Finset.card_le_card_of_injOn gboxValK (fun δk hδk => by
              have hm := Finset.mem_filter.mp hδk
              have hQmem : gboxValK δk ∈ frobNormSubspaceK data.α data.β data.Qstar :=
                (mem_frobNormSubspaceK_iff data.hbal data.hQmon (le_of_lt data.hQdeg_lt) _).mpr
                  ⟨mem_subBoxK_iff.mpr ⟨by simp [gboxValK], by simp [gboxValK]⟩, (Finset.mem_filter.mp hm.1).2⟩
              exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
                ⟨hQmem, fun h0 => hm.2.1 (gboxValK_injective h0), hm.2.2⟩))
              (fun _ _ _ _ h => gboxValK_injective h))
    calc _ ≤ (1 / (subgroupCard YQ : ℝ)) * _ := mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ ≤ ∑ P ∈ irredSuppK data.Qstar, (qK K : ℝ) ^ (-(data.j₀ : ℤ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum (fun P hP => ?_)
          have hcard := card_frobNormK_dvd_snd_le (α := data.α) (β := data.β) data.hQmon data.hQsqf hP
          have hcardR : (((frobNormSubspaceK data.α data.β data.Qstar).filter (fun δ => δ ≠ 0 ∧ P ∣ δ.2)).card : ℝ) *
              (qK K : ℝ) ^ P.natDegree ≤ (subgroupCard YQ : ℝ) := by rw [hYQ_card]; exact_mod_cast hcard
          have hpow_le : (qK K : ℝ) ^ data.j₀ ≤ (qK K : ℝ) ^ P.natDegree :=
            pow_le_pow_right₀ hqge1 (le_of_lt (data.hQ_good P hP).2.2.1)
          rw [zpow_neg, zpow_natCast, one_div, inv_mul_le_iff₀ hYQpos, ← div_eq_mul_inv,
            le_div_iff₀ (by positivity : (0 : ℝ) < (qK K : ℝ) ^ data.j₀)]
          exact (mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _)).trans hcardR
      _ = data.divTerm := by rw [Finset.sum_const, nsmul_eq_mul]; rfl
  have hstab_b : (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
      (∑ ds ∈ listProd Ys, if isStabDegAtK_genLam data ds then (1 : ℝ) else 0) ≤ data.stabTerm := by
    have hstep_b : ∀ P ∈ irredSuppK data.Qstar, ∀ j : Fin Ys.length, ∀ pre : List (GBoxK K data.α data.β),
        pre.length = j.1 →
        (((Finset.univ.filter (· ∈ Ys[j.1])).filter (fun y => isBadStabStepK_genLam data P pre y)).card : ℝ) ≤
          ((2 : ℝ) ^ j.1 * (data.L : ℝ) *
            ((qK K : ℝ) ^ (-(data.j₀ : ℤ)) + (qK K : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv)) *
            (subgroupCard (Ys[j.1]) : ℝ) := by
      intro P hP j pre hpre
      have hIrr := irreducible_of_mem_irredSuppK hP
      let _ : Fact (Irreducible P) := ⟨hIrr⟩
      let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
      let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
      set Yj : Finset (GBoxK K data.α data.β) := Finset.univ.filter (· ∈ Ys[j.1])
      set Sprev := iterSymmDiff ((pre.map gboxValK).map (genLamPoleCoordK P (data.compLam P))) (poleSetK P (data.compU P))
      refine (Nat.cast_le.mpr (Finset.card_le_card (fun y hy => by
        have hm := Finset.mem_filter.mp hy; exact Finset.mem_filter.mpr ⟨hm.1, hm.2 hIrr⟩))).trans ?_
      by_cases hne : Sprev.Nonempty
      · have hstab_card : (poleStab Sprev).card ≤ 2 ^ j.1 * data.L := by
          calc (poleStab Sprev).card ≤ Sprev.card := card_poleStab_le hne
            _ ≤ 2 ^ ((pre.map gboxValK).map (genLamPoleCoordK P (data.compLam P))).length *
                  (poleSetK P (data.compU P)).card := card_iterSymmDiff_le _ _
            _ ≤ 2 ^ j.1 * data.L := by
                rw [List.length_map, List.length_map, hpre]
                exact Nat.mul_le_mul_left _ (Finset.card_image_le.trans (data.hQ_good P hP).2.2.2.2.1)
        have hunion : (Yj.filter (fun y =>
            Sprev.Nonempty ∧ genLamPoleCoordK P (data.compLam P) (gboxValK y) ∈ poleStab Sprev)).card ≤
            ∑ t ∈ poleStab Sprev,
              (Yj.filter (fun y => genLamPoleCoordK P (data.compLam P) (gboxValK y) = t)).card := by
          refine (Finset.card_le_card (fun y hy => ?_)).trans Finset.card_biUnion_le
          have hm := Finset.mem_filter.mp hy
          exact Finset.mem_biUnion.mpr ⟨_, hm.2.2, Finset.mem_filter.mpr ⟨hm.1, rfl⟩⟩
        have hsumR : ((Yj.filter (fun y =>
            Sprev.Nonempty ∧ genLamPoleCoordK P (data.compLam P) (gboxValK y) ∈ poleStab Sprev)).card : ℝ) ≤
            ∑ t ∈ poleStab Sprev,
              ((Yj.filter (fun y => genLamPoleCoordK P (data.compLam P) (gboxValK y) = t)).card : ℝ) :=
          (Nat.cast_le.mpr hunion).trans_eq (Nat.cast_sum _ _)
        set B := ((qK K : ℝ) ^ (-(data.j₀ : ℤ)) +
          (qK K : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv) *
          (subgroupCard (Ys[j.1]) : ℝ)
        have hBnn : 0 ≤ B := mul_nonneg
          (add_nonneg (add_nonneg (zpow_nonneg hqpos.le _) (zpow_nonneg hqpos.le _)) data.maxBinInv_nonneg)
          (Nat.cast_nonneg _)
        calc _ ≤ ∑ _t ∈ poleStab Sprev, B :=
              hsumR.trans (Finset.sum_le_sum (fun t _ => vdc_stab_fiber_bound_genLam_K data hP j t))
          _ = ((poleStab Sprev).card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((2 : ℝ) ^ j.1 * (data.L : ℝ)) * B := mul_le_mul_of_nonneg_right (by exact_mod_cast hstab_card) hBnn
          _ = _ := by dsimp only [B]; ring
      · have hemp : Yj.filter (fun y =>
            Sprev.Nonempty ∧ genLamPoleCoordK P (data.compLam P) (gboxValK y) ∈ poleStab Sprev) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro y hy; exact hne (Finset.mem_filter.mp hy).2.1
        rw [hemp, Finset.card_empty, Nat.cast_zero]
        exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _))
          (add_nonneg (add_nonneg (zpow_nonneg hqpos.le _) (zpow_nonneg hqpos.le _)) data.maxBinInv_nonneg))
          (Nat.cast_nonneg _)
    have hunion_pt : ∀ ds ∈ listProd Ys, (if isStabDegAtK_genLam data ds then (1 : ℝ) else 0) ≤
        ∑ P ∈ irredSuppK data.Qstar, ∑ j : Fin Ys.length,
          if ∃ h : j.1 < ds.length, isBadStabStepK_genLam data P (ds.take j.1) ds[j.1] then (1 : ℝ) else 0 := by
      intro ds hds; by_cases hst : isStabDegAtK_genLam data ds
      · rw [ite_eq_left hst]; obtain ⟨P, hP, hIrr, hemp⟩ := hst
        let _ : Fact (Irreducible P) := ⟨hIrr⟩
        let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
        let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
        have hUne : (poleSetK P (data.compU P)).Nonempty := Finset.Nonempty.image (data.hQ_good P hP).2.2.2.1 _
        obtain ⟨j, hjne, hjmem⟩ := exists_mem_poleStab_of_iterSymmDiff_empty _ hUne hemp
        have hlen_ds : ds.length = Ys.length := mem_listProd_length hds
        have hjlt : j.1 < Ys.length := by have := j.2; simp [hlen_ds] at this; exact this
        have hj_ok : ∃ h : j.1 < ds.length, isBadStabStepK_genLam data P (ds.take j.1) ds[j.1] := by
          refine ⟨by omega, fun _ => ?_⟩
          have h1 : (((ds.map gboxValK).map (genLamPoleCoordK P (data.compLam P))).take j.1) =
              ((ds.take j.1).map gboxValK).map (genLamPoleCoordK P (data.compLam P)) := by
            rw [List.map_take, List.map_take]
          have h2 : ((ds.map gboxValK).map (genLamPoleCoordK P (data.compLam P)))[j.1] =
              genLamPoleCoordK P (data.compLam P) (gboxValK ds[j.1]) := by simp
          rw [h1] at hjne hjmem; rw [h2] at hjmem; exact ⟨hjne, hjmem⟩
        have hle1 : (1 : ℝ) ≤ ∑ i : Fin Ys.length,
            if ∃ h : i.1 < ds.length, isBadStabStepK_genLam data P (ds.take i.1) ds[i.1] then (1 : ℝ) else 0 := by
          have hterm := Finset.single_le_sum (f := fun i : Fin Ys.length =>
            if ∃ h : i.1 < ds.length, isBadStabStepK_genLam data P (ds.take i.1) ds[i.1] then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ (⟨j.1, hjlt⟩ : Fin Ys.length))
          rwa [ite_eq_left hj_ok] at hterm
        exact hle1.trans (Finset.single_le_sum (f := fun Q => ∑ i : Fin Ys.length,
            if ∃ h : i.1 < ds.length, isBadStabStepK_genLam data Q (ds.take i.1) ds[i.1] then (1 : ℝ) else 0)
          (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)) hP)
      · rw [ite_eq_right hst]
        exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))
    have hmain : (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
        (∑ ds ∈ listProd Ys, if isStabDegAtK_genLam data ds then (1 : ℝ) else 0) ≤
        ∑ P ∈ irredSuppK data.Qstar, ∑ j : Fin Ys.length,
          ((2 : ℝ) ^ j.1 * (data.L : ℝ) *
            ((qK K : ℝ) ^ (-(data.j₀ : ℤ)) + (qK K : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv)) := by
      have hu : (∑ ds ∈ listProd Ys, if isStabDegAtK_genLam data ds then (1 : ℝ) else 0) ≤
          ∑ P ∈ irredSuppK data.Qstar, ∑ j : Fin Ys.length,
            (((listProd Ys).filter (fun ds => ∃ h : j.1 < ds.length, isBadStabStepK_genLam data P (ds.take j.1) ds[j.1])).card : ℝ) := by
        calc _ ≤ ∑ ds ∈ listProd Ys, ∑ P ∈ irredSuppK data.Qstar, ∑ j : Fin Ys.length,
                if ∃ h : j.1 < ds.length, isBadStabStepK_genLam data P (ds.take j.1) ds[j.1] then (1 : ℝ) else 0 :=
              Finset.sum_le_sum hunion_pt
          _ = ∑ P ∈ irredSuppK data.Qstar, ∑ j : Fin Ys.length, ∑ ds ∈ listProd Ys,
                if ∃ h : j.1 < ds.length, isBadStabStepK_genLam data P (ds.take j.1) ds[j.1] then (1 : ℝ) else 0 := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
          _ = _ := Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]))
      calc _ ≤ (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod * _ := mul_le_mul_of_nonneg_left hu hprod_nn
        _ = ∑ P ∈ irredSuppK data.Qstar, ∑ j : Fin Ys.length,
              (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
                (((listProd Ys).filter (fun ds => ∃ h : j.1 < ds.length, isBadStabStepK_genLam data P (ds.take j.1) ds[j.1])).card : ℝ) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => Finset.mul_sum _ _ _)
        _ ≤ _ := Finset.sum_le_sum (fun P hP => Finset.sum_le_sum (fun j _ =>
            listProd_prefix_prob_le Ys j.1 j.2 (isBadStabStepK_genLam data P) _ (hstep_b P hP j)))
    have hgeom : (∑ j : Fin Ys.length, (2 : ℝ) ^ j.1) ≤ (2 : ℝ) ^ data.kSteps := by
      have hlen : Ys.length = data.kSteps := by simp [Ys, binSubgroupListK_genLam_length, GenLamFibreSplitDataK.kSteps]
      have hsum : (∑ j : Fin Ys.length, (2 : ℝ) ^ j.1) = (2 : ℝ) ^ Ys.length - 1 := by
        rw [Fin.sum_univ_eq_sum_range (fun n => (2 : ℝ) ^ n)]
        have hg := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) Ys.length; linarith
      rw [hsum, hlen]; linarith
    have hnn : 0 ≤ (data.L : ℝ) * ((qK K : ℝ) ^ (-(data.j₀ : ℤ)) +
        (qK K : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv) :=
      mul_nonneg (Nat.cast_nonneg _)
        (add_nonneg (add_nonneg (zpow_nonneg hqpos.le _) (zpow_nonneg hqpos.le _)) data.maxBinInv_nonneg)
    have hsum_j : (∑ j : Fin Ys.length, (2 : ℝ) ^ j.1 * (data.L : ℝ) *
        ((qK K : ℝ) ^ (-(data.j₀ : ℤ)) + (qK K : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv)) =
        (∑ j : Fin Ys.length, (2 : ℝ) ^ j.1) * ((data.L : ℝ) *
          ((qK K : ℝ) ^ (-(data.j₀ : ℤ)) + (qK K : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv)) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun _ _ => by ring)
    refine hmain.trans ?_; simp_rw [hsum_j, Finset.sum_const, nsmul_eq_mul]
    unfold GenLamFibreSplitDataK.stabTerm GenLamFibreSplitDataK.omegaStar
    calc _ ≤ ((irredSuppK data.Qstar).card : ℝ) * ((2 : ℝ) ^ data.kSteps * ((data.L : ℝ) *
          ((qK K : ℝ) ^ (-(data.j₀ : ℤ)) + (qK K : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgeom hnn) (Nat.cast_nonneg _)
      _ = _ := by ring
  have havg_const : ∀ c : ℝ,
      (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod * (∑ _ds ∈ listProd Ys, c) = c := fun c => by
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, hprod_one, one_mul]
  have hYQ_card_filt : ((Finset.univ.filter (· ∈ YQ)).card : ℝ) = (subgroupCard YQ : ℝ) := rfl
  have havg_Q : ∀ c : ℝ, (1 / (subgroupCard YQ : ℝ)) * (∑ _δk ∈ Finset.univ.filter (· ∈ YQ), c) = c := fun c => by
    rw [Finset.sum_const, nsmul_eq_mul, hYQ_card_filt]; field_simp [hYQpos.ne']
  calc _ ≤ (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
          ∑ ds ∈ listProd Ys, (1 / (subgroupCard YQ : ℝ)) *
            ∑ δk ∈ Finset.univ.filter (· ∈ YQ),
              ((if δk = 0 then (1 : ℝ) else 0) + (if isDivDeg δk then (1 : ℝ) else 0) +
                (if isStabDegAtK_genLam data ds then (1 : ℝ) else 0) + data.walshTerm) :=
        hsq_le.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun ds hds =>
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun δk hδk => hpt hds hδk)) (by positivity))) hprod_nn)
    _ = (1 / (subgroupCard YQ : ℝ)) * (∑ δk ∈ Finset.univ.filter (· ∈ YQ), if δk = 0 then (1 : ℝ) else 0) +
        (1 / (subgroupCard YQ : ℝ)) * (∑ δk ∈ Finset.univ.filter (· ∈ YQ), if isDivDeg δk then (1 : ℝ) else 0) +
        (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
          (∑ ds ∈ listProd Ys, if isStabDegAtK_genLam data ds then (1 : ℝ) else 0) + data.walshTerm := by
        simp_rw [Finset.sum_add_distrib, mul_add, havg_Q]
        simp_rw [Finset.sum_add_distrib, mul_add, havg_const]
    _ ≤ data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm := by linarith

/-- **General-Λ Multi-Fibre VdC Theorem** (works for arbitrary polynomial multipliers `Λ` coprime to `B r, Qstar`). -/
theorem prop_multifibre_vdc_genLam_Fq (data : GenLamFibreSplitDataK K) :
    (|(subBoxSumK_genLam data : ℝ)| / (qK K : ℝ) ^ data.mBox) ^ (2 ^ data.kSteps) ≤
      data.E_ind + Real.sqrt (data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm) := by
  let _ : Fintype (GBoxK K data.α data.β) := fintypeGBoxK K data.α data.β
  exact (vdc_phase_vaporization_genLam_K data).trans
    (add_le_add (le_refl _) (Real.le_sqrt_of_sq_le (vdc_final_Qstar_genLam_K data)))

theorem subBoxSumK_genLam_avg_le (data : GenLamFibreSplitDataK K) :
    |(subBoxSumK_genLam data : ℝ)| / (qK K : ℝ) ^ data.mBox ≤
      (data.E_ind + Real.sqrt (data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm)) ^
        (1 / ((2 ^ data.kSteps : ℕ) : ℝ)) := by
  have hvdc := prop_multifibre_vdc_genLam_Fq data
  have hle := Real.rpow_le_rpow (by positivity) hvdc
    (by positivity : (0 : ℝ) ≤ 1 / ((2 ^ data.kSteps : ℕ) : ℝ))
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    mul_one_div_cancel (by positivity : ((2 ^ data.kSteps : ℕ) : ℝ) ≠ 0), Real.rpow_one] at hle
  exact hle

/-! ### Bug B1 Exact Patch: Extra-Bin Wrapper for Bad Modulus `R_extra` + `π`-Periodic Indicator -/

/-- Construct an augmented `GenLamFibreSplitDataK` with `t + 1` bins where bin `0` is the
non-periodic bad modulus `R_extra` (eliminated by 3 differencing steps in `subgroupFNK α β R_extra`,
NO false `R_extra`-periodicity assumption!) while `π` kills the genuinely `π`-periodic indicator
`indPi` (e.g. `1[π ∤ ...]`) via 1 CS step in `subgroupRK α β π`. -/
noncomputable def augmentWithExtraBinK (data : GenLamFibreSplitDataK K) (R_extra : K[X])
    (hRm : R_extra.Monic) (hRdeg : R_extra.natDegree + data.j₀ ≤ data.α + data.β)
    (hcopRQ : IsCoprime R_extra data.Qstar)
    (hR_lam : ∀ P ∈ irredSuppK R_extra, ¬ (P ∣ data.compLam P))
    (hR_U : ∀ P ∈ irredSuppK R_extra, (data.compU P).card ≤ data.L) :
    GenLamFibreSplitDataK K where
  α := data.α
  β := data.β
  hbal := data.hbal
  x₀ := data.x₀
  L := data.L
  t := data.t + 1
  j₀ := data.j₀
  R := data.R
  B := Fin.cons R_extra data.B
  Qstar := data.Qstar
  fR := data.fR
  compLam := data.compLam
  compCaff := data.compCaff
  compM := data.compM
  compU := data.compU
  hRm := data.hRm
  hRdegA := data.hRdegA
  hRdegB := data.hRdegB
  hfR_abs := data.hfR_abs
  hfR_inv := data.hfR_inv
  hBm := Fin.cases hRm data.hBm
  hBdeg := Fin.cases hRdeg data.hBdeg
  hQmon := data.hQmon
  hQsqf := data.hQsqf
  hQdegA := data.hQdegA
  hQdegB := data.hQdegB
  hQdeg_lt := data.hQdeg_lt
  hQdeg1 := data.hQdeg1
  hcopRQ := data.hcopRQ
  hcopBQ := Fin.cases hcopRQ data.hcopBQ
  hQ_lam := data.hQ_lam
  hB_lam := Fin.cases hR_lam data.hB_lam
  hQ_good := data.hQ_good
  hB_U := Fin.cases hR_U data.hB_U

/-- **Patched Lemma 2.3 (Bug B1 Exact Fix)**:
The subBox sum containing a genuinely `R`-periodic factor `data.fR` (such as `1[π ∤ ...]` with `R = π`)
AND a non-periodic local factor `chiProdK_genLam ... R_extra` (absorbed as extra bin `0`, requiring
ZERO `R_extra`-periodicity!) equals `subBoxSumK_genLam (augmentWithExtraBinK data R_extra ...)`
and obeys the `3*(t+1)+1`-step VdC bound! -/
theorem subBoxSumK_genLam_extraBin_avg_le (data : GenLamFibreSplitDataK K) (R_extra : K[X])
    (hRm : R_extra.Monic) (hRdeg : R_extra.natDegree + data.j₀ ≤ data.α + data.β)
    (hcopRQ : IsCoprime R_extra data.Qstar)
    (hR_lam : ∀ P ∈ irredSuppK R_extra, ¬ (P ∣ data.compLam P))
    (hR_U : ∀ P ∈ irredSuppK R_extra, (data.compU P).card ≤ data.L) :
    let dataExt := augmentWithExtraBinK data R_extra hRm hRdeg hcopRQ hR_lam hR_U
    |(∑ x ∈ subBoxK data.α data.β data.x₀,
        (data.fR x *
          chiProdK_genLam data.compLam data.compCaff data.compM data.compU R_extra x *
          (∏ r : Fin data.t,
            chiProdK_genLam data.compLam data.compCaff data.compM data.compU (data.B r) x) *
          chiProdK_genLam data.compLam data.compCaff data.compM data.compU data.Qstar x : ℤ) : ℝ)| /
      (qK K : ℝ) ^ data.mBox ≤
      (dataExt.E_ind + Real.sqrt (dataExt.diagTerm + dataExt.divTerm + dataExt.stabTerm + dataExt.walshTerm)) ^
        (1 / ((2 ^ dataExt.kSteps : ℕ) : ℝ)) := by
  intro dataExt
  have hsum_eq : (∑ x ∈ subBoxK data.α data.β data.x₀,
      (data.fR x *
        chiProdK_genLam data.compLam data.compCaff data.compM data.compU R_extra x *
        (∏ r : Fin data.t,
          chiProdK_genLam data.compLam data.compCaff data.compM data.compU (data.B r) x) *
        chiProdK_genLam data.compLam data.compCaff data.compM data.compU data.Qstar x : ℤ)) =
      subBoxSumK_genLam dataExt := by
    dsimp only [dataExt]
    unfold subBoxSumK_genLam augmentWithExtraBinK
    dsimp only
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; ring
  rw [← Int.cast_sum, hsum_eq]
  exact subBoxSumK_genLam_avg_le dataExt

/-! ### Bug B2 Exact Patch: Quantitative Power-Saving Bound & Explicit Linear Gap Condition -/

/-- **Bug B2 Exact Patch (Explicit Linear Threshold)**:
If `16 * (3 * t_max + 2 + L_eff) ≤ j₀` (for instance `j₀ ≥ 100 * K_eff` when `t_max ≤ 2 * K_eff + 3`
and `L_eff ≤ K_eff`), then `((2 : ℝ) ^ (3 * t_max + 2) * (L_eff : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₀`,
preventing Case 3 `walshTerm` blowup unconditionally! -/
theorem bugB2_walsh_condition_of_linear_gap {t_max L_eff j₀ : ℕ}
    (hgap : 16 * (3 * t_max + 2 + L_eff) ≤ j₀) :
    ((2 : ℝ) ^ (3 * t_max + 2) * (L_eff : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₀ := by
  have hL_le : (L_eff : ℝ) ≤ (2 : ℝ) ^ L_eff := by
    exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := L_eff))
  have hq2 : (2 : ℝ) ≤ (qK K : ℝ) := qK_cast_ge_two (K := K)
  calc ((2 : ℝ) ^ (3 * t_max + 2) * (L_eff : ℝ)) ^ 16
      ≤ ((2 : ℝ) ^ (3 * t_max + 2) * (2 : ℝ) ^ L_eff) ^ 16 :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hL_le (by positivity)) 16
    _ = (2 : ℝ) ^ (16 * (3 * t_max + 2 + L_eff)) := by
        rw [← pow_add, ← pow_mul, mul_comm _ 16]
    _ ≤ (2 : ℝ) ^ j₀ := pow_le_pow_right₀ (by norm_num) hgap
    _ ≤ (qK K : ℝ) ^ j₀ := pow_le_pow_left₀ (by norm_num) hq2 j₀

/-- **Single-Axis Good-Fibre Power-Saving Bound `O(m^{-A})` (Patched Lemma 2.3 B1+B2)**:
Combines `subBoxSumK_genLam_avg_le` with `vdc_rhs_split_le_pow` and `vdc_walsh_root_le_const_div_pow`
(with the patched Case 3 Walsh condition!) to give the clean bound `≤ vdcPowConst / m^A`. -/
theorem genLam_vdc_avg_le_of_params_pow {t_max M_cnt A E_A m K_gap : ℕ}
    (data : GenLamFibreSplitDataK K)
    (hL : 1 ≤ data.L) (hM : 1 ≤ M_cnt) (hm1 : 1 ≤ m)
    (ht : data.t ≤ t_max) (hE : vdcExpThreshold t_max A ≤ E_A)
    (hB_cnt : (∑ r : Fin data.t, (irredSuppK (data.B r)).card) ≤ M_cnt * m)
    (hB_gt : ∀ r : Fin data.t, ∀ P ∈ irredSuppK (data.B r), data.j₀ < P.natDegree)
    (hωm : data.omegaStar ≤ M_cnt * m)
    (h2R : 2 * data.R.natDegree ≤ data.mBox)
    (hj0 : (qK K : ℝ) ^ (-(data.j₀ : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    (hRterm : (qK K : ℝ) ^ (-((data.mBox - 2 * data.R.natDegree : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    (hbranch :
      (data.omegaStar ≤ 2 ∧ K_gap ≤ data.mBox - data.Qstar.natDegree ∧
        (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ))) ∨
      (data.omegaStar * data.j₀ ≤ data.mBox ∧ 48 ≤ data.mBox ∧
        data.mBox / 6 - 1 ≤ data.mBox - data.Qstar.natDegree ∧
        ((2 : ℝ) ^ (3 * t_max + 2) * (data.L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ data.j₀ ∧
        (qK K : ℝ) ^ (-((data.mBox / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))) :
    |(subBoxSumK_genLam data : ℝ)| / (qK K : ℝ) ^ data.mBox ≤
      vdcPowConst t_max data.L M_cnt / (m : ℝ) ^ A := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K))
  have hE1 : 2 * A * 2 ^ (3 * t_max + 1) + 1 ≤ E_A := by unfold vdcExpThreshold at hE; omega
  have hE2 : A * 2 ^ (3 * t_max + 2) ≤ E_A := by
    have : A * 2 ^ (3 * t_max + 2) = 2 * A * 2 ^ (3 * t_max + 1) := by rw [pow_succ]; ring
    unfold vdcExpThreshold at hE; omega
  have hE_le : data.E_ind ≤ (2 : ℝ) ^ (3 * t_max + 1) * (data.L : ℝ) * (M_cnt : ℝ) * (m : ℝ) *
      (m : ℝ) ^ (-(E_A : ℤ)) := by
    unfold GenLamFibreSplitDataK.E_ind
    have hpow : (2 : ℝ) ^ (data.kSteps - 3) ≤ (2 : ℝ) ^ (3 * t_max + 1) :=
      pow_le_pow_right₀ (by norm_num) (by unfold GenLamFibreSplitDataK.kSteps; omega)
    have hsum_le : (∑ r : Fin data.t, ∑ P ∈ irredSuppK (data.B r), (qK K : ℝ) ^ (-(P.natDegree : ℤ))) ≤
        ((M_cnt : ℝ) * (m : ℝ)) * (m : ℝ) ^ (-(E_A : ℤ)) := by
      calc _ ≤ ∑ r : Fin data.t, ∑ _P ∈ irredSuppK (data.B r), (qK K : ℝ) ^ (-(data.j₀ : ℤ)) :=
            Finset.sum_le_sum (fun r _ => Finset.sum_le_sum (fun P hP => by
              rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
              exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (le_of_lt (hB_gt r P hP)))))
        _ = ((∑ r : Fin data.t, (irredSuppK (data.B r)).card : ℕ) : ℝ) * (qK K : ℝ) ^ (-(data.j₀ : ℤ)) := by
            simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, Nat.cast_sum]
        _ ≤ ((M_cnt : ℝ) * (m : ℝ)) * (m : ℝ) ^ (-(E_A : ℤ)) :=
            mul_le_mul (by exact_mod_cast hB_cnt) hj0 (by positivity) (by positivity)
    calc _ ≤ (2 : ℝ) ^ (3 * t_max + 1) * (data.L : ℝ) * (((M_cnt : ℝ) * (m : ℝ)) * (m : ℝ) ^ (-(E_A : ℤ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)) hsum_le
            (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))) (by positivity)
      _ = _ := by ring
  have hmaxB_le : data.maxBinInv ≤ (m : ℝ) ^ (-(E_A : ℤ)) := by
    unfold GenLamFibreSplitDataK.maxBinInv
    have hfold : ∀ s : Finset (Fin data.t),
        s.fold max (0 : ℝ) (fun r => (qK K : ℝ) ^ (-(data.mBox - (data.B r).natDegree : ℤ))) ≤
          (m : ℝ) ^ (-(E_A : ℤ)) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.fold_insert ha]; refine max_le ?_ ih
        have hBd := data.hBdeg a
        have hsub : (-(↑data.mBox - ↑(data.B a).natDegree : ℤ)) = -((data.mBox - (data.B a).natDegree : ℕ) : ℤ) := by
          unfold GenLamFibreSplitDataK.mBox; omega
        rw [hsub]
        have hjle : data.j₀ ≤ data.mBox - (data.B a).natDegree := by unfold GenLamFibreSplitDataK.mBox; omega
        have h1 : (qK K : ℝ) ^ (-((data.mBox - (data.B a).natDegree : ℕ) : ℤ)) ≤ (qK K : ℝ) ^ (-(data.j₀ : ℤ)) := by
          rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
          exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 hjle)
        exact h1.trans hj0
    exact hfold Finset.univ
  have hEnn : 0 ≤ data.E_ind := by
    unfold GenLamFibreSplitDataK.E_ind
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity)))
  have h1 := subBoxSumK_genLam_avg_le data
  have h2 := vdc_rhs_split_le_pow (K := K) (r := data.mBox - data.Qstar.natDegree)
    hL hM hm1 ht hE1 hωm h2R hEnn
    data.maxBinInv_nonneg hE_le hmaxB_le hj0 hRterm
  have h3 := vdc_walsh_root_le_const_div_pow (K := K) (r := data.mBox - data.Qstar.natDegree)
    hL hm1 ht hE2 hbranch
  have hsubQ : (-(↑data.mBox - ↑data.Qstar.natDegree : ℤ)) = -((data.mBox - data.Qstar.natDegree : ℕ) : ℤ) := by
    have := data.hQdeg_lt; unfold GenLamFibreSplitDataK.mBox at *; omega
  have hEq : (data.E_ind + Real.sqrt (data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm)) ^
      (1 / ((2 ^ data.kSteps : ℕ) : ℝ)) =
      (data.E_ind + Real.sqrt ((qK K : ℝ) ^ (-((data.mBox - data.Qstar.natDegree : ℕ) : ℤ)) +
        (data.omegaStar : ℝ) * (qK K : ℝ) ^ (-(data.j₀ : ℤ)) +
        (data.omegaStar : ℝ) * (2 : ℝ) ^ (3 * data.t + 1) * (data.L : ℝ) *
          ((qK K : ℝ) ^ (-(data.j₀ : ℤ)) + (qK K : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv) +
        ((2 : ℝ) ^ (3 * data.t + 1 + 1) * (data.L : ℝ)) ^ data.omegaStar *
          (qK K : ℝ) ^ (-((data.mBox - data.Qstar.natDegree : ℕ) : ℤ)))) ^
      (1 / ((2 ^ (3 * data.t + 1) : ℕ) : ℝ)) := by
    unfold GenLamFibreSplitDataK.diagTerm GenLamFibreSplitDataK.divTerm
      GenLamFibreSplitDataK.stabTerm GenLamFibreSplitDataK.walshTerm GenLamFibreSplitDataK.kSteps
    rw [hsubQ]
  have hcomb : |(subBoxSumK_genLam data : ℝ)| / (qK K : ℝ) ^ data.mBox ≤
      vdcTailConst t_max data.L M_cnt / (m : ℝ) ^ A + vdcWalshConst t_max data.L / (m : ℝ) ^ A := by
    calc _ ≤ _ := h1
      _ = _ := hEq
      _ ≤ _ := h2
      _ ≤ _ := add_le_add le_rfl h3
  refine hcomb.trans_eq ?_; unfold vdcPowConst; ring

/-! ### Frontier 5A-2: Additive Walsh-Twisted General-Λ Multi-Fibre VdC Wrapper -/

/-- Additive Walsh-twisted subBox sum for `GenLamFibreSplitDataK`, inserting `(-1)^{χ(x)}`
inside the `fB * fQ` factor (leaving `fR` periodicity completely untouched). -/
noncomputable def subBoxSumK_genLam_walsh (data : GenLamFibreSplitDataK K)
    (χ : (K[X] × K[X]) →+ ZMod 2) : ℤ :=
  ∑ x ∈ subBoxK data.α data.β data.x₀,
    Char2Chowla.Part1.signZ2 (χ x) * data.fR x *
      (∏ r : Fin data.t,
        chiProdK_genLam data.compLam data.compCaff data.compM data.compU (data.B r) x) *
      chiProdK_genLam data.compLam data.compCaff data.compM data.compU data.Qstar x

private theorem deltaList_const_sign_eq {α : Type*} [AddCommMonoid α]
    (l : List α) {c : ℤ} (hc : |c| = 1) :
    ∃ c' : ℤ, |c'| = 1 ∧ ∀ x : α, deltaList l (fun _ => c) x = c' := by
  induction l generalizing c with
  | nil => exact ⟨c, hc, fun _ => rfl⟩
  | cons d l ih =>
    have hc2 : |c * c| = 1 := by rw [abs_mul, hc, mul_one]
    obtain ⟨c', hc', hconst⟩ := ih hc2
    refine ⟨c', hc', fun x => ?_⟩
    rw [deltaList_cons]
    have hstep : deltaOne d (fun _ => c) = fun _ => c * c := rfl
    rw [hstep]
    exact hconst x

private theorem deltaList_walsh_const {α : Type*} [AddCommGroup α]
    (χ : α →+ ZMod 2) {l : List α} (hl : l ≠ []) :
    ∃ c : ℤ, |c| = 1 ∧ ∀ x : α, deltaList l (fun y => Char2Chowla.Part1.signZ2 (χ y)) x = c := by
  cases l with
  | nil => exact absurd rfl hl
  | cons d l =>
    have hstep : deltaOne d (fun y => Char2Chowla.Part1.signZ2 (χ y)) =
        fun _ => Char2Chowla.Part1.signZ2 (χ d) := by
      ext y
      unfold deltaOne
      rw [← Char2Chowla.Part1.signZ2_add, map_add]
      have hadd : χ y + (χ y + χ d) = χ d := by
        rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
      rw [hadd]
    obtain ⟨c, hc, hconst⟩ := deltaList_const_sign_eq l (abs_signZ2_K (χ d))
    refine ⟨c, hc, fun x => ?_⟩
    rw [deltaList_cons, hstep]
    exact hconst x

private theorem vdc_phase_vaporization_genLam_walsh_K (data : GenLamFibreSplitDataK K)
    (χ : (K[X] × K[X]) →+ ZMod 2) [Fintype (GBoxK K data.α data.β)] :
    let Ys := subgroupRK data.α data.β data.R :: binSubgroupListK_genLam data
    (|(subBoxSumK_genLam_walsh data χ : ℝ)| / (qK K : ℝ) ^ data.mBox) ^ (2 ^ data.kSteps) ≤
      data.E_ind +
        (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
          ∑ ds ∈ listProd Ys,
            |(∑ x ∈ subBoxK data.α data.β data.x₀,
                (deltaList (ds.map gboxValK)
                  (chiProdK_genLam data.compLam data.compCaff data.compM data.compU data.Qstar) x : ℝ)) /
              (qK K : ℝ) ^ data.mBox| := by
  intro Ys
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hGcard : (Fintype.card (GBoxK K data.α data.β) : ℝ) = (qK K : ℝ) ^ data.mBox := by
    cases Subsingleton.elim (fintypeGBoxK K data.α data.β) ‹Fintype (GBoxK K data.α data.β)›
    unfold fintypeGBoxK GenLamFibreSplitDataK.mBox
    rw [Fintype.card_prod, card_degreeLTK, card_degreeLTK, ← pow_add]; exact_mod_cast rfl
  have hk_eq : (binSubgroupListK_genLam data).length + 1 = data.kSteps := by
    rw [binSubgroupListK_genLam_length]; rfl
  let fB : (K[X] × K[X]) → ℤ := fun x =>
    ∏ r : Fin data.t, chiProdK_genLam data.compLam data.compCaff data.compM data.compU (data.B r) x
  let fQ : (K[X] × K[X]) → ℤ :=
    chiProdK_genLam data.compLam data.compCaff data.compM data.compU data.Qstar
  let gR : GBoxK K data.α data.β → ℝ := fun g => (data.fR (data.x₀ + gboxValK g) : ℝ)
  let fBQw : GBoxK K data.α data.β → ℝ := fun g =>
    ((Char2Chowla.Part1.signZ2 (χ (data.x₀ + gboxValK g)) *
      (fB (data.x₀ + gboxValK g) * fQ (data.x₀ + gboxValK g)) : ℤ) : ℝ)
  have hsum_box : ∀ h : (K[X] × K[X]) → ℝ,
      (∑ g : GBoxK K data.α data.β, h (data.x₀ + gboxValK g)) = ∑ x ∈ subBoxK data.α data.β data.x₀, h x := by
    intro h; unfold subBoxK
    cases Subsingleton.elim (fintypeGBoxK K data.α data.β) ‹Fintype (GBoxK K data.α data.β)›
    rw [Finset.sum_image]
    · exact Finset.sum_congr rfl (fun _ _ => rfl)
    · intro _ _ _ _ hpq
      exact Prod.ext (Subtype.ext (add_left_cancel (congrArg Prod.fst hpq)))
        (Subtype.ext (add_left_cancel (congrArg Prod.snd hpq)))
  have hsum_eq : (subBoxSumK_genLam_walsh data χ : ℝ) = ∑ g : GBoxK K data.α data.β, gR g * fBQw g := by
    rw [hsum_box (fun x => (data.fR x : ℝ) * ((Char2Chowla.Part1.signZ2 (χ x) * (fB x * fQ x) : ℤ) : ℝ))]
    unfold subBoxSumK_genLam_walsh; push_cast
    refine Finset.sum_congr rfl (fun x _ => ?_)
    dsimp only [fB, fQ]; push_cast; ring
  have hgR_inv : ∀ g y, y ∈ subgroupRK data.α data.β data.R → gR (g + y) = gR g := by
    intro g y ⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩; dsimp only [gR]; congr 1
    have hxy : data.x₀ + gboxValK (g + y) =
        ((data.x₀ + gboxValK g).1 + data.R * t₁, (data.x₀ + gboxValK g).2 + data.R * t₂) := by
      ext <;> simp [gboxValK, ht₁, ht₂, add_assoc]
    rw [hxy, data.hfR_inv]
  have hCS := weightedIteratedSubgroupCS (subgroupRK data.α data.β data.R) (binSubgroupListK_genLam data)
    gR fBQw (fun g => by dsimp only [gR]; exact_mod_cast data.hfR_abs _) hgR_inv
  rw [← hsum_eq, hGcard, hk_eq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (qK K : ℝ) ^ data.mBox)] at hCS
  have hdl_shift : ∀ (l : List (GBoxK K data.α data.β)) (h : (K[X] × K[X]) → ℤ) (g : GBoxK K data.α data.β),
      deltaListR l (fun u => (h (data.x₀ + gboxValK u) : ℝ)) g =
        (deltaList (l.map gboxValK) h (data.x₀ + gboxValK g) : ℝ) := by
    intro l; induction l with
    | nil => intro _ _; rfl
    | cons d l ih =>
      intro h g; simp only [List.map_cons, deltaListR, deltaList_cons]
      have h1 : deltaOneR d (fun u => (h (data.x₀ + gboxValK u) : ℝ)) =
          fun u => (deltaOne (gboxValK d) h (data.x₀ + gboxValK u) : ℝ) := by
        ext u; dsimp only [deltaOneR, deltaOne]; rw [gboxValK_add, ← add_assoc]; push_cast; rfl
      rw [h1]; exact ih (deltaOne (gboxValK d) h) g
  have hpt : ∀ ds ∈ listProd Ys,
      |(∑ g : GBoxK K data.α data.β, deltaListR ds fBQw g) / (qK K : ℝ) ^ data.mBox| ≤
        data.E_ind + |(∑ x ∈ subBoxK data.α data.β data.x₀,
          (deltaList (ds.map gboxValK) fQ x : ℝ)) / (qK K : ℝ) ^ data.mBox| := by
    intro ds hds
    have hlen_ds : ds.length = data.kSteps := by
      rw [mem_listProd_length hds]; simp [Ys, binSubgroupListK_genLam_length, GenLamFibreSplitDataK.kSteps]
    have hne_map : ds.map gboxValK ≠ [] := by
      intro h0
      have := congrArg List.length h0
      simp only [List.length_map, List.length_nil, hlen_ds, GenLamFibreSplitDataK.kSteps] at this
      omega
    obtain ⟨c_ds, hc_abs, hc_eq⟩ := deltaList_walsh_const χ hne_map
    have hfBQw_eq : |(∑ g : GBoxK K data.α data.β, deltaListR ds fBQw g) / (qK K : ℝ) ^ data.mBox| =
        |(∑ x ∈ subBoxK data.α data.β data.x₀,
          (deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQ x : ℝ)) /
          (qK K : ℝ) ^ data.mBox| := by
      have h1 : ∀ g, deltaListR ds fBQw g =
          (c_ds : ℝ) * ((deltaList (ds.map gboxValK) fB (data.x₀ + gboxValK g) : ℝ) *
            (deltaList (ds.map gboxValK) fQ (data.x₀ + gboxValK g) : ℝ)) := fun g => by
        change deltaListR ds (fun u => ((Char2Chowla.Part1.signZ2 (χ (data.x₀ + gboxValK u)) *
          (fB (data.x₀ + gboxValK u) * fQ (data.x₀ + gboxValK u)) : ℤ) : ℝ)) g = _
        rw [hdl_shift ds (fun x => Char2Chowla.Part1.signZ2 (χ x) * (fB x * fQ x)) g,
          deltaList_mul, deltaList_mul, hc_eq]
        push_cast; rfl
      simp_rw [h1, ← Finset.mul_sum]
      rw [hsum_box (fun x => (deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQ x : ℝ)),
        mul_div_assoc, abs_mul]
      have hcR : |(c_ds : ℝ)| = 1 := by exact_mod_cast hc_abs
      rw [hcR, one_mul]
    rw [hfBQw_eq]
    have h3 : ∀ r : Fin data.t, ∃ (ds_other : List (K[X] × K[X])) (δ₁ δ₂ δ₃ : K[X] × K[X]),
        (ds.map gboxValK).Perm (ds_other ++ [δ₁, δ₂, δ₃]) ∧
        δ₁ ∈ frobNormSubspaceK data.α data.β (data.B r) ∧
        δ₂ ∈ frobNormSubspaceK data.α data.β (data.B r) ∧
        δ₃ ∈ frobNormSubspaceK data.α data.β (data.B r) := by
      intro r
      have hlen_Ys : Ys.length = 3 * data.t + 1 := by simp [Ys, binSubgroupListK_genLam_length]
      have hlen_ds' : ds.length = 3 * data.t + 1 := hlen_ds
      have hmem_fn : ∀ q : Fin 3, gboxValK (ds[1 + (3 * r.1 + q.1)]'(by omega)) ∈
          frobNormSubspaceK data.α data.β (data.B r) := fun q => by
        have hg := mem_listProd_getElem hds (1 + (3 * r.1 + q.1)) (by omega)
        have hYg : Ys[1 + (3 * r.1 + q.1)]'(by omega) = subgroupFNK data.α data.β (data.B r) := by
          simpa [Ys, show 1 + (3 * r.1 + q.1) = (3 * r.1 + q.1) + 1 by omega] using
            binSubgroupListK_genLam_getElem data r q
        rw [hYg] at hg
        exact (mem_frobNormSubspaceK_iff data.hbal (data.hBm r) (by have := data.hBdeg r; omega) _).mpr
          ⟨mem_subBoxK_iff.mpr ⟨by simp [gboxValK], by simp [gboxValK]⟩, hg⟩
      set L := ds.map gboxValK
      have hLlen : L.length = 3 * data.t + 1 := by simp [L, hlen_ds, GenLamFibreSplitDataK.kSteps]
      set i0 := 1 + 3 * r.1; set pre := L.take i0; set suf := L.drop (i0 + 3)
      have hsplit : L = pre ++ [L[i0]'(by omega), L[i0 + 1]'(by omega), L[i0 + 2]'(by omega)] ++ suf := by
        have h0 := (List.take_append_drop i0 L).symm
        have h1 := List.drop_eq_getElem_cons (i := i0) (l := L) (by omega)
        have h2 := List.drop_eq_getElem_cons (i := i0 + 1) (l := L) (by omega)
        have h3' := List.drop_eq_getElem_cons (i := i0 + 2) (l := L) (by omega)
        rw [h3'] at h2; rw [h2] at h1; rw [h1] at h0
        simp only [pre, suf, List.append_assoc] at h0 ⊢; exact h0
      refine ⟨pre ++ suf, L[i0]'(by omega), L[i0 + 1]'(by omega), L[i0 + 2]'(by omega), ?_,
        by simpa [L, i0] using hmem_fn ⟨0, by omega⟩,
        by simpa [L, i0, add_assoc] using hmem_fn ⟨1, by omega⟩,
        by simpa [L, i0, add_assoc] using hmem_fn ⟨2, by omega⟩⟩
      conv_lhs => rw [hsplit, List.append_assoc]
      rw [List.append_assoc]; exact List.Perm.append_left pre List.perm_append_comm
    have hl1 := lem_3step_cubic_annihilation_genLam_l1_multi_Fq data.hbal data.x₀
      data.compLam data.compCaff data.compM data.compU data.B data.hBm
      (fun r => by have := data.hBdeg r; omega) data.hB_lam data.hB_U (ds.map gboxValK) h3
    rw [List.length_map, hlen_ds] at hl1
    have hqm_pos : (0 : ℝ) < (qK K : ℝ) ^ data.mBox := by positivity
    have hdiff_le : |(∑ x ∈ subBoxK data.α data.β data.x₀,
          (deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQ x : ℝ)) -
        (∑ x ∈ subBoxK data.α data.β data.x₀, (deltaList (ds.map gboxValK) fQ x : ℝ))| ≤
        (qK K : ℝ) ^ data.mBox * data.E_ind := by
      rw [← Finset.sum_sub_distrib]
      have htri : |∑ x ∈ subBoxK data.α data.β data.x₀,
          ((deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQ x : ℝ) -
            (deltaList (ds.map gboxValK) fQ x : ℝ))| ≤
          ∑ x ∈ subBoxK data.α data.β data.x₀,
            |(1 : ℝ) - ∏ r : Fin data.t,
              (deltaList (ds.map gboxValK)
                (chiProdK_genLam data.compLam data.compCaff data.compM data.compU (data.B r)) x : ℝ)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun x _ => ?_))
        have hQ1 : |(deltaList (ds.map gboxValK) fQ x : ℝ)| ≤ 1 := by
          exact_mod_cast deltaList_abs_le_one (ds.map gboxValK)
            (abs_chiProdK_genLam_le_one data.compLam data.compCaff data.compM data.compU data.Qstar) x
        have hfB_prod : (deltaList (ds.map gboxValK) fB x : ℝ) =
            ∏ r : Fin data.t, (deltaList (ds.map gboxValK)
              (chiProdK_genLam data.compLam data.compCaff data.compM data.compU (data.B r)) x : ℝ) := by
          unfold fB; rw [deltaList_finset_prod]; push_cast; rfl
        rw [hfB_prod, show (∏ r : Fin data.t, (deltaList (ds.map gboxValK)
            (chiProdK_genLam data.compLam data.compCaff data.compM data.compU (data.B r)) x : ℝ)) *
            (deltaList (ds.map gboxValK) fQ x : ℝ) - (deltaList (ds.map gboxValK) fQ x : ℝ) =
            -((1 : ℝ) - ∏ r : Fin data.t, (deltaList (ds.map gboxValK)
              (chiProdK_genLam data.compLam data.compCaff data.compM data.compU (data.B r)) x : ℝ)) *
              (deltaList (ds.map gboxValK) fQ x : ℝ) by ring, abs_mul, abs_neg]
        exact (mul_le_mul_of_nonneg_left hQ1 (abs_nonneg _)).trans_eq (mul_one _)
      refine htri.trans ?_
      have := mul_le_mul_of_nonneg_left hl1 hqm_pos.le
      have hcancel : (qK K : ℝ) ^ data.mBox * (1 / (qK K : ℝ) ^ (data.α + data.β)) = 1 := by
        unfold GenLamFibreSplitDataK.mBox; field_simp [hqpos.ne']
      rw [← mul_assoc, hcancel, one_mul] at this; exact this
    have htri2 : |∑ x ∈ subBoxK data.α data.β data.x₀,
          (deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQ x : ℝ)| ≤
        |(∑ x ∈ subBoxK data.α data.β data.x₀,
            (deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQ x : ℝ)) -
          (∑ x ∈ subBoxK data.α data.β data.x₀, (deltaList (ds.map gboxValK) fQ x : ℝ))| +
        |∑ x ∈ subBoxK data.α data.β data.x₀, (deltaList (ds.map gboxValK) fQ x : ℝ)| := by
      simpa using abs_add_le
        ((∑ x ∈ subBoxK data.α data.β data.x₀,
            (deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQ x : ℝ)) -
          ∑ x ∈ subBoxK data.α data.β data.x₀, (deltaList (ds.map gboxValK) fQ x : ℝ))
        (∑ x ∈ subBoxK data.α data.β data.x₀, (deltaList (ds.map gboxValK) fQ x : ℝ))
    calc _ ≤ |(∑ x ∈ subBoxK data.α data.β data.x₀,
              (deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQ x : ℝ)) -
            (∑ x ∈ subBoxK data.α data.β data.x₀, (deltaList (ds.map gboxValK) fQ x : ℝ))| / (qK K : ℝ) ^ data.mBox +
          |(∑ x ∈ subBoxK data.α data.β data.x₀, (deltaList (ds.map gboxValK) fQ x : ℝ)) / (qK K : ℝ) ^ data.mBox| := by
          rw [abs_div, abs_div, abs_of_pos hqm_pos, ← add_div]
          exact div_le_div_of_nonneg_right htri2 hqm_pos.le
      _ ≤ _ := add_le_add (by rw [div_le_iff₀ hqm_pos, mul_comm]; exact hdiff_le) (le_refl _)
  have hprod_one := listProd_weight_mul_card_genLam Ys
  have hprod_nn : 0 ≤ (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod :=
    List.prod_nonneg (fun _ hx => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; positivity)
  calc (|(subBoxSumK_genLam_walsh data χ : ℝ)| / (qK K : ℝ) ^ data.mBox) ^ (2 ^ data.kSteps)
      ≤ (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
          ∑ ds ∈ listProd Ys, (data.E_ind + |(∑ x ∈ subBoxK data.α data.β data.x₀,
            (deltaList (ds.map gboxValK) fQ x : ℝ)) / (qK K : ℝ) ^ data.mBox|) :=
        hCS.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) hprod_nn)
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add]
        congr 1; rw [← mul_assoc, hprod_one, one_mul]

/-- **Walsh-Twisted General-Λ Multi-Fibre VdC Theorem**:
Exact same quantitative bound as `prop_multifibre_vdc_genLam_Fq` for any additive character `χ`. -/
theorem prop_multifibre_vdc_genLam_walsh_Fq (data : GenLamFibreSplitDataK K)
    (χ : (K[X] × K[X]) →+ ZMod 2) :
    (|(subBoxSumK_genLam_walsh data χ : ℝ)| / (qK K : ℝ) ^ data.mBox) ^ (2 ^ data.kSteps) ≤
      data.E_ind + Real.sqrt (data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm) := by
  let _ : Fintype (GBoxK K data.α data.β) := fintypeGBoxK K data.α data.β
  exact (vdc_phase_vaporization_genLam_walsh_K data χ).trans
    (add_le_add (le_refl _) (Real.le_sqrt_of_sq_le (vdc_final_Qstar_genLam_K data)))

theorem subBoxSumK_genLam_walsh_avg_le (data : GenLamFibreSplitDataK K)
    (χ : (K[X] × K[X]) →+ ZMod 2) :
    |(subBoxSumK_genLam_walsh data χ : ℝ)| / (qK K : ℝ) ^ data.mBox ≤
      (data.E_ind + Real.sqrt (data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm)) ^
        (1 / ((2 ^ data.kSteps : ℕ) : ℝ)) := by
  have hvdc := prop_multifibre_vdc_genLam_walsh_Fq data χ
  have hle := Real.rpow_le_rpow (by positivity) hvdc
    (by positivity : (0 : ℝ) ≤ 1 / ((2 ^ data.kSteps : ℕ) : ℝ))
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    mul_one_div_cancel (by positivity : ((2 ^ data.kSteps : ℕ) : ℝ) ≠ 0), Real.rpow_one] at hle
  exact hle

/-- **Walsh-Twisted Single-Axis Good-Fibre Power-Saving Bound `O(m^{-A})`**:
Identical hypotheses and bound as `genLam_vdc_avg_le_of_params_pow`, valid uniformly for every
additive character `χ : (K[X] × K[X]) →+ ZMod 2`. -/
theorem genLam_vdc_walsh_avg_le_of_params_pow {t_max M_cnt A E_A m K_gap : ℕ}
    (data : GenLamFibreSplitDataK K) (χ : (K[X] × K[X]) →+ ZMod 2)
    (hL : 1 ≤ data.L) (hM : 1 ≤ M_cnt) (hm1 : 1 ≤ m)
    (ht : data.t ≤ t_max) (hE : vdcExpThreshold t_max A ≤ E_A)
    (hB_cnt : (∑ r : Fin data.t, (irredSuppK (data.B r)).card) ≤ M_cnt * m)
    (hB_gt : ∀ r : Fin data.t, ∀ P ∈ irredSuppK (data.B r), data.j₀ < P.natDegree)
    (hωm : data.omegaStar ≤ M_cnt * m)
    (h2R : 2 * data.R.natDegree ≤ data.mBox)
    (hj0 : (qK K : ℝ) ^ (-(data.j₀ : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    (hRterm : (qK K : ℝ) ^ (-((data.mBox - 2 * data.R.natDegree : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    (hbranch :
      (data.omegaStar ≤ 2 ∧ K_gap ≤ data.mBox - data.Qstar.natDegree ∧
        (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ))) ∨
      (data.omegaStar * data.j₀ ≤ data.mBox ∧ 48 ≤ data.mBox ∧
        data.mBox / 6 - 1 ≤ data.mBox - data.Qstar.natDegree ∧
        ((2 : ℝ) ^ (3 * t_max + 2) * (data.L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ data.j₀ ∧
        (qK K : ℝ) ^ (-((data.mBox / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))) :
    |(subBoxSumK_genLam_walsh data χ : ℝ)| / (qK K : ℝ) ^ data.mBox ≤
      vdcPowConst t_max data.L M_cnt / (m : ℝ) ^ A := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K))
  have hE1 : 2 * A * 2 ^ (3 * t_max + 1) + 1 ≤ E_A := by unfold vdcExpThreshold at hE; omega
  have hE2 : A * 2 ^ (3 * t_max + 2) ≤ E_A := by
    have : A * 2 ^ (3 * t_max + 2) = 2 * A * 2 ^ (3 * t_max + 1) := by rw [pow_succ]; ring
    unfold vdcExpThreshold at hE; omega
  have hE_le : data.E_ind ≤ (2 : ℝ) ^ (3 * t_max + 1) * (data.L : ℝ) * (M_cnt : ℝ) * (m : ℝ) *
      (m : ℝ) ^ (-(E_A : ℤ)) := by
    unfold GenLamFibreSplitDataK.E_ind
    have hpow : (2 : ℝ) ^ (data.kSteps - 3) ≤ (2 : ℝ) ^ (3 * t_max + 1) :=
      pow_le_pow_right₀ (by norm_num) (by unfold GenLamFibreSplitDataK.kSteps; omega)
    have hsum_le : (∑ r : Fin data.t, ∑ P ∈ irredSuppK (data.B r), (qK K : ℝ) ^ (-(P.natDegree : ℤ))) ≤
        ((M_cnt : ℝ) * (m : ℝ)) * (m : ℝ) ^ (-(E_A : ℤ)) := by
      calc _ ≤ ∑ r : Fin data.t, ∑ _P ∈ irredSuppK (data.B r), (qK K : ℝ) ^ (-(data.j₀ : ℤ)) :=
            Finset.sum_le_sum (fun r _ => Finset.sum_le_sum (fun P hP => by
              rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
              exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (le_of_lt (hB_gt r P hP)))))
        _ = ((∑ r : Fin data.t, (irredSuppK (data.B r)).card : ℕ) : ℝ) * (qK K : ℝ) ^ (-(data.j₀ : ℤ)) := by
            simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, Nat.cast_sum]
        _ ≤ ((M_cnt : ℝ) * (m : ℝ)) * (m : ℝ) ^ (-(E_A : ℤ)) :=
            mul_le_mul (by exact_mod_cast hB_cnt) hj0 (by positivity) (by positivity)
    calc _ ≤ (2 : ℝ) ^ (3 * t_max + 1) * (data.L : ℝ) * (((M_cnt : ℝ) * (m : ℝ)) * (m : ℝ) ^ (-(E_A : ℤ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)) hsum_le
            (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))) (by positivity)
      _ = _ := by ring
  have hmaxB_le : data.maxBinInv ≤ (m : ℝ) ^ (-(E_A : ℤ)) := by
    unfold GenLamFibreSplitDataK.maxBinInv
    have hfold : ∀ s : Finset (Fin data.t),
        s.fold max (0 : ℝ) (fun r => (qK K : ℝ) ^ (-(data.mBox - (data.B r).natDegree : ℤ))) ≤
          (m : ℝ) ^ (-(E_A : ℤ)) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.fold_insert ha]; refine max_le ?_ ih
        have hBd := data.hBdeg a
        have hsub : (-(↑data.mBox - ↑(data.B a).natDegree : ℤ)) = -((data.mBox - (data.B a).natDegree : ℕ) : ℤ) := by
          unfold GenLamFibreSplitDataK.mBox; omega
        rw [hsub]
        have hjle : data.j₀ ≤ data.mBox - (data.B a).natDegree := by unfold GenLamFibreSplitDataK.mBox; omega
        have h1 : (qK K : ℝ) ^ (-((data.mBox - (data.B a).natDegree : ℕ) : ℤ)) ≤ (qK K : ℝ) ^ (-(data.j₀ : ℤ)) := by
          rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
          exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 hjle)
        exact h1.trans hj0
    exact hfold Finset.univ
  have hEnn : 0 ≤ data.E_ind := by
    unfold GenLamFibreSplitDataK.E_ind
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity)))
  have h1 := subBoxSumK_genLam_walsh_avg_le data χ
  have h2 := vdc_rhs_split_le_pow (K := K) (r := data.mBox - data.Qstar.natDegree)
    hL hM hm1 ht hE1 hωm h2R hEnn
    data.maxBinInv_nonneg hE_le hmaxB_le hj0 hRterm
  have h3 := vdc_walsh_root_le_const_div_pow (K := K) (r := data.mBox - data.Qstar.natDegree)
    hL hm1 ht hE2 hbranch
  have hsubQ : (-(↑data.mBox - ↑data.Qstar.natDegree : ℤ)) = -((data.mBox - data.Qstar.natDegree : ℕ) : ℤ) := by
    have := data.hQdeg_lt; unfold GenLamFibreSplitDataK.mBox at *; omega
  have hEq : (data.E_ind + Real.sqrt (data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm)) ^
      (1 / ((2 ^ data.kSteps : ℕ) : ℝ)) =
      (data.E_ind + Real.sqrt ((qK K : ℝ) ^ (-((data.mBox - data.Qstar.natDegree : ℕ) : ℤ)) +
        (data.omegaStar : ℝ) * (qK K : ℝ) ^ (-(data.j₀ : ℤ)) +
        (data.omegaStar : ℝ) * (2 : ℝ) ^ (3 * data.t + 1) * (data.L : ℝ) *
          ((qK K : ℝ) ^ (-(data.j₀ : ℤ)) + (qK K : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv) +
        ((2 : ℝ) ^ (3 * data.t + 1 + 1) * (data.L : ℝ)) ^ data.omegaStar *
          (qK K : ℝ) ^ (-((data.mBox - data.Qstar.natDegree : ℕ) : ℤ)))) ^
      (1 / ((2 ^ (3 * data.t + 1) : ℕ) : ℝ)) := by
    unfold GenLamFibreSplitDataK.diagTerm GenLamFibreSplitDataK.divTerm
      GenLamFibreSplitDataK.stabTerm GenLamFibreSplitDataK.walshTerm GenLamFibreSplitDataK.kSteps
    rw [hsubQ]
  have hcomb : |(subBoxSumK_genLam_walsh data χ : ℝ)| / (qK K : ℝ) ^ data.mBox ≤
      vdcTailConst t_max data.L M_cnt / (m : ℝ) ^ A + vdcWalshConst t_max data.L / (m : ℝ) ^ A := by
    calc _ ≤ _ := h1
      _ = _ := hEq
      _ ≤ _ := h2
      _ ≤ _ := add_le_add le_rfl h3
  refine hcomb.trans_eq ?_; unfold vdcPowConst; ring

end SuperPolyChar2.Part32b
