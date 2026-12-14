import SuperPolyChar2.Part63CompactAxisDelta
import SuperPolyChar2.Part63CompactAxisGcd

/-!
# Restore the Δ-witness deletion on actual compact rows

The short modulus and the ordered prime pair are counted once, before
summing over the whole label fibre.  In particular the normalization
p(s²Q)² is not replaced by the square of a pruned density.  Both axes
still have to be coprime to D, M and the moving target; the mask π ∤ F
on the original sample is handled separately.
-/

namespace SuperPolyChar2.Part63

open Polynomial Finset Char2Chowla.Part27a1
open scoped Classical
noncomputable section

attribute [local instance] fintypeDegreeLTK fintypeMonicDegK

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {s Q h : K[X]} {r l k m a J B v : ℕ} {ρ : Fin J → ℕ}

abbrev CompactTriple (Δ : K[X]) (r : ℕ) := RayAxis Δ r × K[X]

/-- The cuts common to all labels, with no condition on the gcd of a row. -/
structure CompactTripleGood (s Q h : K[X]) (l : ℕ) (Δ : degreeLT K r)
    (i : CompactTriple Δ.val r) : Prop where
  monic : IsMonicOfDegree i.2 l
  nonzero : Δ.val ≠ 0
  prime : Irreducible i.1.val.2
  distinct : i.1.val.1 ≠ i.1.val.2
  good₁ : ¬ i.1.val.1 ∣ s^2*Q*h
  good₂ : ¬ i.1.val.2 ∣ s^2*Q*h
  cop₁ : IsCoprime i.1.val.1 i.2
  cop₂ : IsCoprime i.1.val.2 i.2
  lift : IsCoprime (s^2*Q) i.2
  target : IsCoprime (s^2*Q*i.2) h

def compactTriples (s Q h : K[X]) (l : ℕ) (Δ : degreeLT K r) :
    Finset (CompactTriple Δ.val r) :=
  letI := compactRayAxisFintype Δ.val r
  ((univ : Finset (RayAxis Δ.val r)) ×ˢ
    ((univ : Finset (MonicDegK K l)).image Subtype.val)).filter (CompactTripleGood s Q h l Δ)

theorem compactTriples_mem {Δ : degreeLT K r} {i : CompactTriple Δ.val r} :
    i ∈ compactTriples s Q h l Δ ↔ CompactTripleGood s Q h l Δ i := by
  let := compactRayAxisFintype Δ.val r
  unfold compactTriples
  rw [mem_filter]
  refine and_iff_right_of_imp (fun hi => ?_)
  exact mem_product.mpr ⟨mem_univ _,
    mem_image.mpr ⟨⟨i.2,hi.monic.monic,hi.monic.natDegree_eq⟩,mem_univ _,rfl⟩⟩

/-- The admissible triples with *every* matched label. -/
def compactAllLabels (s Q h : K[X]) (l : ℕ) (Δ : degreeLT K r) :
    Finset (CompactAxisLabel Δ.val r) :=
  ((compactTriples s Q h l Δ) ×ˢ (univ : Finset (degreeLT K (r-1)))).map
    (Equiv.prodAssoc _ _ _).toEmbedding

theorem compactAllLabels_mem {Δ : degreeLT K r} {i : CompactAxisLabel Δ.val r} :
    i ∈ compactAllLabels s Q h l Δ ↔ (i.1,i.2.1) ∈ compactTriples s Q h l Δ := by
  rw [compactAllLabels,mem_map]
  constructor
  · rintro ⟨⟨j,b⟩,hj,rfl⟩
    exact (mem_product.mp hj).1
  · intro hi
    exact ⟨((i.1,i.2.1),i.2.2),mem_product.mpr ⟨hi,mem_univ _⟩,rfl⟩

theorem compact_retained_iff_small {Δ : degreeLT K r} {row : CompactAxisRows K r k m}
    {i : CompactAxisLabel Δ.val r} :
    i ∈ compactRetained s Q h l row Δ ↔ i ∈ compactAllLabels s Q h l Δ ∧
      4 * (compactAxisGcd s Q h row Δ i).natDegree ≤ m := by
  rw [compactRetained_mem,compactAllLabels_mem,compactTriples_mem]
  constructor
  · rintro ⟨hm,hi⟩
    exact ⟨⟨hm,hi.nonzero,hi.prime,hi.distinct,hi.good₁,hi.good₂,hi.cop₁,hi.cop₂,hi.lift,
      hi.target⟩,hi.small⟩
  · rintro ⟨hi,hg⟩
    exact ⟨hi.monic,⟨hi.nonzero,hi.prime,hi.distinct,hi.good₁,hi.good₂,hi.cop₁,hi.cop₂,
      hi.lift,hi.target,hg⟩⟩

/-- The denominator counts ordered prime pairs, not determinants. -/
theorem compact_triples_card (s Q h : K[X]) (l r : ℕ) :
    (∑ Δ : degreeLT K r, (compactTriples s Q h l Δ).card) ≤ (Iq K r)^2 * qK K^l := by
  let P := monicIrredFinsetK K r
  let V := (univ : Finset (MonicDegK K l)).image Subtype.val
  let S := (univ : Finset (degreeLT K r)).sigma (compactTriples s Q h l)
  let T := (P ×ˢ P) ×ˢ V
  let f : (Σ Δ : degreeLT K r, CompactTriple Δ.val r) → (K[X] × K[X]) × K[X] :=
    fun p => (p.2.1.val,p.2.2)
  have hinj : Function.Injective f := by
    rintro ⟨Δ,i⟩ ⟨Δ',i'⟩ he
    have hx : i.1.val = i'.1.val := (Prod.mk.inj he).1
    have hd : Δ = Δ' := by
      apply Subtype.ext
      rw [← i.1.property.2.2.2, ← i'.1.property.2.2.2, hx]
    subst Δ'
    exact congrArg (Sigma.mk Δ) (Prod.ext (Subtype.ext hx) (Prod.mk.inj he).2)
  have hmap : Set.MapsTo f S T := by
    rintro ⟨Δ,i⟩ hi
    have hmem : i ∈ compactTriples s Q h l Δ := (mem_sigma.mp hi).2
    have hi' := compactTriples_mem.mp hmem
    obtain ⟨hπ,hπ',hτ,_⟩ := i.1.property
    exact mem_product.mpr ⟨mem_product.mpr
      ⟨mem_monicIrredFinsetK.mpr ⟨hπ.monic,hπ.natDegree_eq,hπ'⟩,
        mem_monicIrredFinsetK.mpr ⟨hτ.monic,hτ.natDegree_eq,hi'.prime⟩⟩,
      mem_image.mpr ⟨⟨i.2,hi'.monic.monic,hi'.monic.natDegree_eq⟩,mem_univ _,rfl⟩⟩
  have hcard : S.card = ∑ Δ : degreeLT K r, (compactTriples s Q h l Δ).card := by
    unfold S
    rw [card_sigma]
  rw [← hcard]
  refine (card_le_card_of_injOn f hmap hinj.injOn).trans_eq ?_
  unfold T V
  rw [card_product,card_product,card_image_of_injective _ Subtype.val_injective,
    card_univ,card_monicDegK,sq]
  rfl

theorem compact_sum_all_labels (s Q h : K[X]) (l : ℕ) (Δ : degreeLT K r)
    (f : CompactAxisLabel Δ.val r → ℝ) :
    (∑ i ∈ compactAllLabels s Q h l Δ, f i) =
      ∑ b ∈ compactTriples s Q h l Δ, ∑ j : degreeLT K (r-1), f (b.1,b.2,j) := by
  rw [compactAllLabels,sum_map,sum_product]
  rfl

/-- A spatial, fully unpruned count on one row. Here D only records
the exclusions for the witnesses. -/
def compactRawRow (ρ : Fin J → ℕ) (D s Q c : K[X])
    (row : degreeLT K (r-1) × degreeLT K m ≃ MonicDegK K k)
    (i : degreeLT K (r-1)) : ℂ :=
  (∑ z : degreeLT K m, axisDivisorCount ρ D (s*Q*(row (i,z)).val+c)) /
    (qK K : ℂ)^m - compactWitnessDensity ρ D

private theorem compactAxis_sq (x y : ℂ) :
    ‖x-y‖^2 ≤ 2*‖x‖^2+2*‖y‖^2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) 2).trans
    (by nlinarith [sq_nonneg (‖x‖-‖y‖)])

def compactRestoreBudget (q J B r v : ℕ) : ℝ :=
  2 * ((B:ℝ)^(2*J) * r / (q:ℝ)^v) + 2 * ((J:ℝ) * r / (q:ℝ)^v)^2

/-- Pruning followed by centering, then comparison with the original
centered count. There is no factor q^m or q^r left in the relative cost. -/
theorem compact_axis_delta_row {Δ c : K[X]} {L : ℕ}
    (row : degreeLT K (r-1) × degreeLT K m ≃ MonicDegK K k)
    (hρ : ∀ i, 0 < ρ i ∧ v ≤ ρ i ∧ ρ i ≤ k)
    (hΔ : Δ ≠ 0) (hd : Δ.natDegree ≤ r) (hk : k = r-1 + m)
    (hU : ∀ U : MonicDegK K k, IsMonicOfDegree (s*Q*U.val+c) L)
    (hB : ∀ i, L/ρ i ≤ B) :
    (∑ i, ‖compactRawRow ρ (s^2*Q) s Q c row i - compactRawRow ρ (s*Q*Δ) s Q c row i‖^2)
      ≤ (qK K:ℝ)^(r-1) * compactRestoreBudget (qK K) J B r v := by
  let f (U : MonicDegK K k) := axisDivisorCount ρ (s^2*Q) (s*Q*U.val+c) -
    axisDivisorCount ρ (s*Q*Δ) (s*Q*U.val+c)
  let X (i : degreeLT K (r-1)) :=
    (∑ z : degreeLT K m, f (row (i,z))) / (qK K : ℂ)^m
  let p : ℂ := (compactWitnessDensity ρ (s^2*Q) : ℂ) - compactWitnessDensity ρ (s*Q*Δ)
  have hq := qK_cast_pos (K:=K)
  have hdp : (Δ.natDegree : ℝ) ≤ r := by exact_mod_cast hd
  have hp : ‖p‖ ≤ (J:ℝ)*r/(qK K:ℝ)^v := by
    unfold p
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    refine (compact_axis_delta_density s Q
      (fun i => ⟨(hρ i).1,(hρ i).2.1⟩) hΔ).trans ?_
    gcongr
  have hX : (∑ i, ‖X i‖^2) ≤
      (qK K : ℝ)^(r-1) * ((B:ℝ)^(2*J) * r / (qK K:ℝ)^v) := by
    refine (compact_axis_row_jensen row f).trans
      ((div_le_div_of_nonneg_right (compact_axis_delta_second_restricted hρ hΔ hU hB)
          (by positivity)).trans ?_)
    rw [hk,pow_add,div_div,div_le_iff₀ (by positivity)]
    calc
      _ ≤ (qK K:ℝ)^(r-1)*(qK K:ℝ)^m*(B:ℝ)^(2*J)*r := by gcongr
      _ = _ := by field_simp
  have hpt (i) :
      ‖compactRawRow ρ (s^2*Q) s Q c row i - compactRawRow ρ (s*Q*Δ) s Q c row i‖^2 ≤
        2*‖X i‖^2 + 2*((J:ℝ)*r/(qK K:ℝ)^v)^2 := by
    have he : compactRawRow ρ (s^2*Q) s Q c row i - compactRawRow ρ (s*Q*Δ) s Q c row i =
        X i - p := by
      unfold X p f compactRawRow
      rw [sum_sub_distrib,sub_div]
      ring
    rw [he]
    exact (compactAxis_sq _ _).trans (by gcongr)
  refine (sum_le_sum (fun i _ => hpt i)).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,card_degreeLTK,nsmul_eq_mul,Nat.cast_pow]
  unfold compactRestoreBudget
  linarith

/-- Per-triple estimates aggregate without any loss in Δ. -/
theorem compact_all_labels_bound
    (f : ∀ Δ : degreeLT K r, CompactAxisLabel Δ.val r → ℝ)
    {E : ℝ} (hE : 0 ≤ E)
    (hrow : ∀ Δ, ∀ b ∈ compactTriples s Q h l Δ,
      (∑ i : degreeLT K (r-1), f Δ (b.1,b.2,i)) ≤ (qK K:ℝ)^(r-1)*E) :
    (∑ Δ, ∑ i ∈ compactAllLabels s Q h l Δ, f Δ i) ≤
      (Iq K r:ℝ)^2 * (qK K:ℝ)^(r-1) * (qK K:ℝ)^l * E := by
  have hc : (∑ Δ : degreeLT K r, ((compactTriples s Q h l Δ).card : ℝ)) ≤
      (Iq K r:ℝ)^2 * (qK K:ℝ)^l := by exact_mod_cast compact_triples_card s Q h l r
  calc
    _ ≤ ∑ Δ : degreeLT K r, ∑ _b ∈ compactTriples s Q h l Δ, (qK K:ℝ)^(r-1) * E := by
      refine sum_le_sum (fun Δ _ => ?_)
      rw [compact_sum_all_labels]
      exact sum_le_sum (hrow Δ)
    _ = (∑ Δ : degreeLT K r, ((compactTriples s Q h l Δ).card : ℝ)) *
        ((qK K:ℝ)^(r-1)*E) := by simp only [sum_const,nsmul_eq_mul,sum_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring)

/-- The full witness count centered at the original density p(s²Q).
This quantity does not mention a ray or a gcd. -/
def compactOriginalError (s Q h : K[X]) (row : CompactAxisRows K r k m)
    (ρ : Fin J → ℕ) (Δ : degreeLT K r) (i : CompactAxisLabel Δ.val r) : ℂ :=
  compactRawRow ρ (s^2*Q) s Q
    (Part32a.axisD (i.1.val.1 * Q) (compactAxisLift (s^2*Q) h i.2.1).2)
    (row Δ i.1) i.2.2

private theorem compact_triple_conductor {Δ : degreeLT K r} {b : CompactTriple Δ.val r}
    (hb : b ∈ compactTriples s Q h l Δ)
    (hs : s.Monic) (hQ : Q.Monic)
    (hh : h.degree < (((s^2*Q).natDegree+l+a : ℕ) : WithBot ℕ))
    (hk : r+a = 2*k+1) (U : MonicDegK K k) :
    IsMonicOfDegree (s*Q*U.val +
      Part32a.axisD (b.1.val.1 * Q) (compactAxisLift (s^2*Q) h b.2).2)
        (s.natDegree + Q.natDegree + k) := by
  have hi := compactTriples_mem.mp hb
  have he := (compact_axis_lift_stats ((hs.pow 2).mul hQ) hi.monic hi.lift hh).2.2
  rw [(hs.pow 2).natDegree_mul hQ, natDegree_pow] at he
  exact compact_axis_conductor_degree hs hQ b.1.property.1 U hk he

set_option maxHeartbeats 380000 in
/-- On the *entire* joint space before removing the large gcds the cost
of replacing the pruned centered count is paid by the determinant budget. -/
theorem compact_restore_delta_total (row : CompactAxisRows K r k m)
    (hs : s.Monic) (hQ : Q.Monic)
    (hh : h.degree < (((s^2*Q).natDegree+l+a : ℕ) : WithBot ℕ))
    (hk : r+a = 2*k+1) (hkm : k = r-1 + m)
    (hρ : ∀ i, 0 < ρ i ∧ v ≤ ρ i ∧ ρ i ≤ k)
    (hB : ∀ i, (s.natDegree + Q.natDegree + k)/ρ i ≤ B) :
    (∑ Δ, ∑ i ∈ compactAllLabels s Q h l Δ,
      ‖compactOriginalError s Q h row ρ Δ i - compactCenteredError s Q h row ρ Δ i‖^2) ≤
      (Iq K r:ℝ)^2 * (qK K:ℝ)^(r-1) * (qK K:ℝ)^l *
        compactRestoreBudget (qK K) J B r v := by
  refine compact_all_labels_bound _ (by unfold compactRestoreBudget; positivity) ?_
  intro Δ i hi
  have hn := (compactTriples_mem.mp hi).nonzero
  have hU := compact_triple_conductor hi hs hQ hh hk
  have H := compact_axis_delta_row (s := s) (Q := Q)
    (c := Part32a.axisD (i.1.val.1 * Q) (compactAxisLift (s^2*Q) h i.2).2)
    (row Δ i.1) hρ hn (natDegree_lt_of_mem_degreeLTK Δ.property hn).le hkm hU hB
  simpa only [compactOriginalError, compactCenteredError, compactRawRow, longConductor] using H

private theorem compact_shift_budget {W p E x y e : ℝ}
    (hW : 0 ≤ W) (hE : 0 ≤ E) (hx : x ≤ 2*y+2*e) (he : e ≤ W*E) :
    x/(W*p^2) ≤ 2*(y/(W*p^2)) + 2*E/p^2 := by
  by_cases hw : W = 0
  · rw [hw,zero_mul,div_zero,div_zero,mul_zero,zero_add]
    positivity
  refine (div_le_div_of_nonneg_right (hx.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left he zero_le_two) _)) (by positivity)).trans_eq ?_
  rw [add_div, ← mul_div_assoc, div_mul_eq_div_div (2*(W*E)), mul_left_comm 2 W,
    mul_div_cancel_left₀ _ hw]

/-- Joint bound after restoring the witness set and reference density.
Only the large-gcd cut remains within the good triple set. -/
theorem compact_restore_delta (row : CompactAxisRows K r k m)
    (hs : s.Monic) (hQ : Q.Monic)
    (hh : h.degree < (((s^2*Q).natDegree+l+a : ℕ) : WithBot ℕ))
    (hk : r+a = 2*k+1) (hkm : k = r-1 + m)
    (hρ : ∀ i, 0 < ρ i ∧ v ≤ ρ i ∧ ρ i ≤ k)
    (hB : ∀ i, (s.natDegree + Q.natDegree + k)/ρ i ≤ B) :
    let p := compactWitnessDensity ρ (s^2*Q)
    let W := (Iq K r:ℝ)^2 * (qK K:ℝ)^(r-1) * (qK K:ℝ)^l
    (∑ Δ, ∑ i ∈ compactRetained s Q h l row Δ,
      ‖compactOriginalError s Q h row ρ Δ i‖^2) / (W*p^2) ≤
      2*((∑ Δ, ∑ i ∈ compactRetained s Q h l row Δ,
        ‖compactCenteredError s Q h row ρ Δ i‖^2) / (W*p^2)) +
      2*compactRestoreBudget (qK K) J B r v / p^2 := by
  intro p W
  refine compact_shift_budget (by unfold W; positivity) (by unfold compactRestoreBudget; positivity)
    ?_ (compact_restore_delta_total row hs hQ hh hk hkm hρ hB)
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun Δ _ => ?_
  have hsub : compactRetained s Q h l row Δ ⊆ compactAllLabels s Q h l Δ :=
    fun _ hi => (compact_retained_iff_small.mp hi).1
  refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)) zero_le_two) _)
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  let x := compactOriginalError s Q h row ρ Δ i
  let y := compactCenteredError s Q h row ρ Δ i
  have hxy := compactAxis_sq y (y-x)
  rw [sub_sub_cancel,norm_sub_rev y] at hxy
  exact hxy

/-- The excluded gcd contribution is supported only on genuine bad
labels. The original witnesses are already restored in this quantity. -/
def compactBadMass (s Q h : K[X]) (row : CompactAxisRows K r k m)
    (ρ : Fin J → ℕ) (Δ : degreeLT K r) (i : CompactAxisLabel Δ.val r) : ℝ :=
  if m < 4 * (compactAxisGcd s Q h row Δ i).natDegree then
    ‖compactOriginalError s Q h row ρ Δ i‖^2 else 0

theorem compact_original_cap {Δ : degreeLT K r} {i : CompactTriple Δ.val r}
    (hi : i ∈ compactTriples s Q h l Δ)
    (row : CompactAxisRows K r k m)
    (hs : s.Monic) (hQ : Q.Monic)
    (hh : h.degree < (((s^2*Q).natDegree+l+a : ℕ) : WithBot ℕ))
    (hk : r+a = 2*k+1) (hρ : ∀ j, 0 < ρ j)
    (hB : ∀ j, (s.natDegree + Q.natDegree + k)/ρ j ≤ B)
    (j : degreeLT K (r-1)) :
    ‖compactOriginalError s Q h row ρ Δ (i.1,i.2,j)‖ ≤ (B:ℝ)^J+1 := by
  unfold compactOriginalError compactRawRow
  dsimp only
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_div,norm_pow,Complex.norm_natCast,div_le_iff₀ (pow_pos (qK_cast_pos (K:=K)) _)]
    refine (norm_sum_le _ _).trans ?_
    have hu := compact_triple_conductor hi hs hQ hh hk
    refine (sum_le_sum (s := univ) (fun z _ =>
      compact_axis_divisor_mass (hu (row Δ i.1 (j,z))) hρ hB (s^2*Q))).trans ?_
    rw [sum_const,card_univ,card_degreeLTK,nsmul_eq_mul,Nat.cast_pow,mul_comm]
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by
      unfold compactWitnessDensity; positivity)]
    exact compact_axis_density_le_one ρ _

set_option maxHeartbeats 580000 in
/-- Every bad representative costs the same q^m lifts, so the large-gcd
tail can be added back on the actual label space. No squarefreeness or
coprimality restriction on Δ is imposed. -/
theorem compact_restore_gcd_total (row : CompactAxisRows K r k m)
    (hrow : ∀ Δ : degreeLT K r, Δ.val ≠ 0 → ∀ b i z,
      (row Δ b (i,z)).val = (row Δ b (i,0)).val + Δ.val*z.val)
    (hs : s.Monic) (hQ : Q.Monic) (hsq : Squarefree Q) (hc : IsCoprime Q h)
    (hh : h.degree < (((s^2*Q).natDegree+l+a : ℕ) : WithBot ℕ))
    (hk : r+a = 2*k+1) (hb : 8*s.natDegree ≤ m) (hk' : m/8 ≤ k)
    (hρ : ∀ j, 0 < ρ j) (hB : ∀ j, (s.natDegree + Q.natDegree + k)/ρ j ≤ B)
    {E : ℝ} (hE : 0 ≤ E)
    (hτ : ∀ Δ : degreeLT K r, Δ.val ≠ 0 →
      ((Part36b1b.monicDivisorsK (s*Δ.val)).card : ℝ) ≤ E*(qK K:ℝ)^(m/8)) :
    (∑ Δ, ∑ i ∈ compactAllLabels s Q h l Δ, compactBadMass s Q h row ρ Δ i) ≤
      (Iq K r:ℝ)^2 * (qK K:ℝ)^(r-1) * (qK K:ℝ)^l * (E*((B:ℝ)^J+1)^2) := by
  refine compact_all_labels_bound _ (by positivity) ?_
  intro Δ i hi
  have htr := compactTriples_mem.mp hi
  have hn := htr.nonzero
  have hπ : IsCoprime Q i.1.val.1 :=
    (i.1.property.2.1.coprime_iff_not_dvd.mpr htr.good₁).of_mul_right_left.of_mul_right_right.symm
  have hcount := compact_axis_gcd_bad_labels row i.1 (hrow Δ hn i.1) hs hQ hn hb hk'
    htr.monic.monic htr.lift hsq hπ hc
  let T := (univ : Finset (degreeLT K (r-1))).filter fun j =>
    m < 4 * (compactAxisGcd s Q h row Δ (i.1,i.2,j)).natDegree
  have hcard : (T.card:ℝ) ≤ (qK K:ℝ)^(r-1) * E := by
    have hcount' : (T.card:ℝ) * (qK K:ℝ)^(m/8) ≤
        ((Part36b1b.monicDivisorsK (s*Δ.val)).card:ℝ) * (qK K:ℝ)^(r-1) := by
      exact_mod_cast hcount
    apply le_of_mul_le_mul_right _ (pow_pos (qK_cast_pos (K:=K)) (m/8))
    exact (hcount'.trans (mul_le_mul_of_nonneg_right (hτ Δ hn) (by positivity))).trans_eq
      (by ring)
  unfold compactBadMass
  rw [← sum_filter]
  refine (sum_le_sum (s := T) (fun j _ => pow_le_pow_left₀ (norm_nonneg _)
    (compact_original_cap hi row hs hQ hh hk hρ hB j) 2)).trans ?_
  rw [sum_const,nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hcard (sq_nonneg _)

theorem compact_original_split (s Q h : K[X]) (l : ℕ)
    (row : CompactAxisRows K r k m) (ρ : Fin J → ℕ) (Δ : degreeLT K r) :
    (∑ i ∈ compactAllLabels s Q h l Δ, ‖compactOriginalError s Q h row ρ Δ i‖^2) =
      (∑ i ∈ compactRetained s Q h l row Δ, ‖compactOriginalError s Q h row ρ Δ i‖^2) +
      ∑ i ∈ compactAllLabels s Q h l Δ, compactBadMass s Q h row ρ Δ i := by
  have he : compactRetained s Q h l row Δ = (compactAllLabels s Q h l Δ).filter
      (fun i => 4 * (compactAxisGcd s Q h row Δ i).natDegree ≤ m) := by
    ext i
    rw [compact_retained_iff_small,mem_filter]
  rw [he,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold compactBadMass
  by_cases hsmall : 4*(compactAxisGcd s Q h row Δ i).natDegree ≤ m
  · rw [ite_eq_left hsmall,ite_eq_right (not_lt.mpr hsmall),add_zero]
  · rw [ite_eq_right hsmall,ite_eq_left (lt_of_not_ge hsmall),zero_add]

private theorem compact_cost_drop {W E x p : ℝ} (hW : 0 ≤ W) (hE : 0 ≤ E)
    (hx : x ≤ W*E) : x/(W*p^2) ≤ E/p^2 := by
  refine (div_le_div_of_nonneg_right hx (by positivity)).trans ?_
  by_cases hw : W = 0
  · rw [hw,zero_mul,zero_div]
    positivity
  rw [mul_div_mul_left _ _ hw]

set_option maxHeartbeats 580000 in
/-- Restoration of both cuts. The left side is a sum of the squared
original row means on the full set of good ordered triples. Both
bad-label costs are normalized by the original p(D)^2. -/
theorem compact_restore_all (row : CompactAxisRows K r k m)
    (hrow : ∀ Δ : degreeLT K r, Δ.val ≠ 0 → ∀ b i z,
      (row Δ b (i,z)).val = (row Δ b (i,0)).val + Δ.val*z.val)
    (hs : s.Monic) (hQ : Q.Monic) (hsq : Squarefree Q) (hc : IsCoprime Q h)
    (hh : h.degree < (((s^2*Q).natDegree+l+a : ℕ) : WithBot ℕ))
    (hk : r+a = 2*k+1) (hb : 8*s.natDegree ≤ m) (hkm : k = r-1 + m)
    (hρ : ∀ i, 0 < ρ i ∧ v ≤ ρ i ∧ ρ i ≤ k)
    (hB : ∀ i, (s.natDegree + Q.natDegree + k)/ρ i ≤ B)
    {E : ℝ} (hE : 0 ≤ E)
    (hτ : ∀ Δ : degreeLT K r, Δ.val ≠ 0 →
      ((Part36b1b.monicDivisorsK (s*Δ.val)).card : ℝ) ≤ E*(qK K:ℝ)^(m/8)) :
    let p := compactWitnessDensity ρ (s^2*Q)
    let W := (Iq K r:ℝ)^2 * (qK K:ℝ)^(r-1) * (qK K:ℝ)^l
    (∑ Δ, ∑ i ∈ compactAllLabels s Q h l Δ,
      ‖compactOriginalError s Q h row ρ Δ i‖^2) / (W*p^2) ≤
      2*((∑ Δ, ∑ i ∈ compactRetained s Q h l row Δ,
        ‖compactCenteredError s Q h row ρ Δ i‖^2) / (W*p^2)) +
      (2*compactRestoreBudget (qK K) J B r v + E*((B:ℝ)^J+1)^2)/p^2 := by
  intro p W
  simp_rw [compact_original_split s Q h l row ρ]
  rw [sum_add_distrib,add_div, add_div _ (E*_ ^2),← add_assoc]
  exact add_le_add (compact_restore_delta row hs hQ hh hk hkm hρ hB)
    (compact_cost_drop (by unfold W; positivity) (by positivity)
      (compact_restore_gcd_total row hrow hs hQ hsq hc hh hk hb (by omega)
        (fun i => (hρ i).1) hB hE hτ))

/-- Divide the count bound by the row length. The determinant is not
assumed monic: only its associate is used for the divisor estimate. -/
theorem compact_gcd_decay (K : Type*) [Field K] [Fintype K] [CharP K 2]
    {J : ℕ} (hJ : 0 < J) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {n r m z : ℕ}, 9*n ≤ J*z → 16 ≤ z → z ≤ m →
      ∀ s : K[X], s.Monic → s.natDegree+r ≤ n →
      ∀ Δ : degreeLT K r, Δ.val ≠ 0 →
        ((Part36b1b.monicDivisorsK (s*Δ.val)).card : ℝ) ≤
          C₀^2 / (qK K:ℝ)^(z/32) * (qK K:ℝ)^(m/8) := by
  obtain ⟨C₀,hpos,hτ⟩ := compact_axis_tau_decay K (show 0 < J*3 by omega)
  refine ⟨C₀,hpos,?_⟩
  intro n r m z hJn hz hm s hs hsn Δ hΔ
  let T := s*Δ.val
  let u := C T.leadingCoeff⁻¹
  let R := T*u
  have hT : T ≠ 0 := mul_ne_zero hs.ne_zero hΔ
  have hR : R.Monic := monic_mul_leadingCoeff_inv hT
  have hu : IsUnit u := (isUnit_iff_ne_zero.mpr
    (inv_ne_zero (leadingCoeff_ne_zero.mpr hT))).map C
  have he : Part36b1b.monicDivisorsK T = Part36b1b.monicDivisorsK R := by
    ext f
    rw [Part36b1b.mem_monicDivisorsK hT, Part36b1b.mem_monicDivisorsK hR.ne_zero]
    exact and_congr_right fun _ => hu.dvd_mul_right.symm
  have hdeg : R.natDegree ≤ n := by
    have hd := natDegree_lt_of_mem_degreeLTK Δ.property hΔ
    unfold R u T
    rw [natDegree_mul hT hu.ne_zero, natDegree_C, natDegree_mul hs.ne_zero hΔ]
    omega
  have hJn' : 9*n ≤ J*3*(z/2) := by
    rw [Nat.mul_assoc]
    exact hJn.trans (Nat.mul_le_mul_left J (by omega))
  have hval := hτ R n (z/2) (m/8) hR hdeg hJn' (by omega)
  rw [Nat.div_div_eq_div_mul,show 2*16 = (32:ℕ) by decide] at hval
  rw [he]
  have hq := qK_cast_pos (K := K)
  refine le_trans ?_ ((div_le_iff₀ (pow_pos hq _)).mp hval)
  exact_mod_cast (show (Part36b1b.monicDivisorsK R).card ≤
      (Part36b1b.monicDivisorsK R).card^2 by nlinarith)

private theorem compact_poly_budget {n q z A : ℕ} {p C₀ : ℝ} (hq : 2 ≤ q)
    (hn : 1 ≤ n) (hJn : J ≤ n) (hr : r ≤ n)
    (hp : 1 ≤ p * (n:ℝ)^(2*J))
    (hpow : (n:ℝ)^(6*J+4+A) ≤ (q:ℝ)^v) (hz : v ≤ z/32) :
    (2 * compactRestoreBudget q J n r v + (C₀^2 / (q:ℝ)^(z/32))*((n:ℝ)^J+1)^2) / p^2 ≤
      (8+4*C₀^2) / (n:ℝ)^A := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hnr : (r:ℝ) ≤ n := by exact_mod_cast hr
  have hnj : (J:ℝ) ≤ n := by exact_mod_cast hJn
  have hp' : 0 < p := pos_of_mul_pos_left (zero_lt_one.trans_le hp) (by positivity)
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have hqv : 1 ≤ (q:ℝ)^v := one_le_pow₀ hq'
  have hQ : 0 < (q:ℝ)^v := zero_lt_one.trans_le hqv
  have hnormal : 1/p ≤ (n:ℝ)^(2*J) := (div_le_iff₀ hp').mpr (by rwa [mul_comm _ p])
  have hD : compactRestoreBudget q J n r v ≤ 4*((n:ℝ)^(2*J+4) / (q:ℝ)^v) := by
    have h₁ : (n:ℝ)^(2*J)*r/(q:ℝ)^v ≤ (n:ℝ)^(2*J+4)/(q:ℝ)^v := by
      rw [pow_add]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hnr.trans (le_self_pow₀ hn' (by decide : (4:ℕ) ≠ 0))) (by positivity)) hQ.le
    have h₂ : ((J:ℝ)*r/(q:ℝ)^v)^2 ≤ (n:ℝ)^(2*J+4)/(q:ℝ)^v := by
      rw [div_pow]
      have hle : ((J:ℝ)*r)^2 ≤ (n:ℝ)^4 := by
        calc
          _ ≤ ((n:ℝ)*n)^2 := by gcongr
          _ = (n:ℝ)^4 := by ring
      exact div_le_div₀ (by positivity) (hle.trans (pow_le_pow_right₀ hn' (by omega)))
        hQ (le_self_pow₀ hqv (by decide : (2:ℕ) ≠ 0))
    unfold compactRestoreBudget
    linarith
  have hC : C₀^2/(q:ℝ)^(z/32)*((n:ℝ)^J+1)^2 ≤
      4*C₀^2*((n:ℝ)^(2*J+4)/(q:ℝ)^v) := by
    have h1 : (n:ℝ)^J+1 ≤ 2*(n:ℝ)^J := by linarith [one_le_pow₀ (n := J) hn']
    have h2 : (n:ℝ)^(J*2) ≤ (n:ℝ)^(2*J+4) := pow_le_pow_right₀ hn' (by omega)
    calc
      _ ≤ C₀^2/(q:ℝ)^v*(2*(n:ℝ)^J)^2 := by
        exact mul_le_mul (div_le_div_of_nonneg_left (sq_nonneg _) hQ
          (pow_le_pow_right₀ hq' hz)) (pow_le_pow_left₀ (by positivity) h1 _) (by positivity)
          (by positivity)
      _ = 4*C₀^2*((n:ℝ)^(J*2)/(q:ℝ)^v) := by rw [pow_mul]; ring
      _ ≤ _ := by gcongr
  have hf : (n:ℝ)^(2*J+4) / (q:ℝ)^v * ((n:ℝ)^(2*J))^2 ≤ 1/(n:ℝ)^A := by
    have hpn := zero_lt_one.trans_le hn'
    rw [div_mul_eq_mul_div,div_le_div_iff₀ hQ (pow_pos hpn _),one_mul,← pow_mul,← pow_add,
      ← pow_add,show 2*J+4+2*J*2+A = 6*J+4+A by omega]
    exact hpow
  rw [div_eq_mul_one_div _ (p^2),show 1/p^2 = (1/p)^2 by rw [div_pow,one_pow]]
  have hE : 0 ≤ compactRestoreBudget q J n r v := by unfold compactRestoreBudget; positivity
  refine (mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left hD zero_le_two) hC)
    (pow_le_pow_left₀ (by positivity) hnormal 2) (sq_nonneg _) (by positivity)).trans ?_
  refine (le_of_eq ?_).trans ((mul_le_mul_of_nonneg_left hf
    (show 0 ≤ 8+4*C₀^2 by positivity)).trans_eq ?_)
  · ring
  · ring

private theorem compact_restore_numeric {q z n A : ℕ} (hq : 2 ≤ q) (hJ : 0 < J)
    (hn : (J*(2*J+32)*(6*J+4+A)+6)^2 ≤ n) (hJn : 9*n ≤ J*z) :
    ∃ v : ℕ, v ≤ z/32 ∧ 2*(J*v) ≤ z ∧ 4*n ≤ q^v ∧ n^(6*J+4+A) ≤ q^v := by
  let u := n.sqrt
  let v := u*(6*J+4+A)
  have hl : J*(2*J+32)*(6*J+4+A)+6 ≤ u := Nat.le_sqrt'.mpr hn
  have hb : (2*J+32)*v ≤ z := by
    apply Nat.le_of_mul_le_mul_left _ hJ
    have he : J*((2*J+32)*v) = u*(J*(2*J+32)*(6*J+4+A)) := by unfold v; ring
    rw [he]
    exact (Nat.mul_le_mul_left u (show J*(2*J+32)*(6*J+4+A) ≤ u by omega)).trans
      ((Nat.sqrt_le n).trans (by omega))
  rw [Nat.add_mul, Nat.mul_assoc] at hb
  have hsq (t : ℕ) (ht : 6 ≤ t) : (t+1)^2 ≤ 2^t := by
    induction t, ht using Nat.le_induction with
    | base => decide
    | succ t ht ih =>
      rw [pow_succ 2 t]
      nlinarith
  have hu : n ≤ q^u :=
    (show n ≤ (u+1)^2 by simpa [u,sq] using (Nat.lt_succ_sqrt n).le).trans
      ((hsq u (by omega)).trans (Nat.pow_le_pow_left hq _))
  have hp : n^(6*J+4+A) ≤ q^v := by
    unfold v
    rw [pow_mul]
    exact Nat.pow_le_pow_left hu _
  have hn₀ : 4 ≤ n := by have : u ≤ n := Nat.sqrt_le_self n; omega
  refine ⟨v,by omega,by omega, ?_,hp⟩
  exact (Nat.mul_le_mul_right n hn₀).trans
    ((sq n).symm.le.trans ((Nat.pow_le_pow_right (by omega) (show 2 ≤ 6*J+4+A by omega)).trans hp))

set_option maxHeartbeats 2000000 in
/-- True unpruned row means on the complete off-diagonal good-prime family.
Both deleted sets, including the large-gcd rows, are summed back with the
original witness density.  No sum over the shift occurs in this estimate. -/
theorem compact_axis_good_uniform (H : HayesSqrtRoots K) (hJ : 0 < J) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ A : ℕ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ d l v : ℕ, l ≤ d → 68*n ≤ J*(n-2*d) → J*v ≤ n →
    let z := 16*n/J
    ∃ r k m : ℕ, z ≤ r ∧ z ≤ m ∧ k+1 = r+m ∧ d+l+(n-d-l) = n ∧
      r+2*m = n-d-l+1 ∧ r+(n-d-l) = 2*k+1 ∧
    ∀ (s Q h : K[X]), s.Monic → Q.Monic → Squarefree Q → IsCoprime Q h →
      h.degree < (n : WithBot ℕ) → Q.natDegree+2*s.natDegree = d → 8*s.natDegree ≤ z →
    ∃ row : CompactAxisRows K r k m,
      (∀ Δ : degreeLT K r, Δ.val ≠ 0 →
        (∀ b i z, (row Δ b (i,z)).val = (row Δ b (i,0)).val + Δ.val * z.val) ∧
        ∃ E : RayAxis Δ.val r →
            (degreeLT K (r-1) × degreeLT K m × degreeLT K m ≃ MonicDegK K (n-d-l)),
          ∀ b i x y, Part32a.axisD b.val.1 (E b (i,x,y)).val = (row Δ b (i,x)).val) ∧
      (∑ Δ, ∑ i ∈ compactAllLabels s Q h l Δ,
        ‖compactOriginalError s Q h row (witnessDegree J (d+r+v)) Δ i‖^2) /
        ((Iq K r : ℝ)^2 * (qK K : ℝ)^(r-1) * (qK K : ℝ)^l *
          (compactWitnessDensity (witnessDegree J (d+r+v)) (s^2 * Q))^2) ≤ C₁ / (n:ℝ)^A := by
  obtain ⟨C₁,hC,h⟩ := compact_axis_centered_uniform H hJ
  obtain ⟨C₀,hC₀,hτ⟩ := compact_gcd_decay K hJ
  refine ⟨2*C₁+(8+4*C₀^2),by positivity,?_⟩
  intro A
  obtain ⟨N,hN⟩ := h A
  refine ⟨N + (J*(2*J+32)*(6*J+4+A)+6)^2 + (J*(16+J*J+J) + J*(16*(6*J+5+A)) + 6)^2,?_⟩
  intro n hn d l v hl hd hv z
  obtain ⟨r,k,m,hr,hm,hkr,ha,hrm,hk,hpos⟩ := hN n (by omega) d l v hl hd hv
  have hq : 2 ≤ qK K := Fintype.one_lt_card
  obtain ⟨hrm₀,hbig,hJn,_,_,_,hv'⟩ := compact_axis_schedule (A:=A) hq hJ (by omega) hd hv
  obtain ⟨v₀,hv₁,hv₂,h4,hpow⟩ := compact_restore_numeric (A:=A) hq hJ (by omega) hJn
  have htn : d+r+v ≤ n := by omega
  have hmJ := Nat.mul_le_mul_left J hm
  have hrJ := Nat.mul_le_mul_left J hr
  have hdegs := (longAxis_witnessDegrees_of_budget (J:=J) (t:=d+r+v) (m:=m) (r:=r)
    hJ (by omega) (by omega) (by omega)).2.2.2
  let ρ := witnessDegree J (d+r+v)
  have hρ (i : Fin J) : 0 < ρ i ∧ v₀ ≤ ρ i ∧ ρ i ≤ k := by
    have he := hdegs i
    have hvlt := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left
       (hv₂.trans_lt ((show z ≤ d+r+v by omega).trans_lt he.2.1)))
    unfold ρ
    omega
  refine ⟨r,k,m,hr,hm,hkr,ha,hrm,hk,?_⟩
  intro s Q h hs hQ hsq hc hh hD hsmall
  obtain ⟨row,hrow,hmain⟩ := hpos s Q h hs hQ hsq hc hh hD (by omega)
  refine ⟨row,hrow,?_⟩
  have hdD : (s^2*Q).natDegree = d := by rw [(hs.pow 2).natDegree_mul hQ,natDegree_pow]; omega
  have hhh : h.degree < (((s^2*Q).natDegree+l+(n-d-l):ℕ) : WithBot ℕ) := by rwa [hdD,ha]
  have hB (i) : (s.natDegree + Q.natDegree + k)/ρ i ≤ n := (Nat.div_le_self _ _).trans (by omega)
  have hτ' := hτ (r:=r) hJn (by omega) hm s hs (by omega)
  have hadj := compact_restore_all row (fun Δ hΔ => (hrow Δ hΔ).1) hs hQ hsq hc hhh hk
    (by omega) (by omega) hρ hB (E:=C₀^2/(qK K:ℝ)^(z/32)) (by positivity) hτ'
  have hnorm := compact_axis_density_lower ((hs.pow 2).mul hQ).ne_zero (n:=n) (by omega) ρ
    (fun i => ⟨(hρ i).1,(hρ i).2.2.trans (by omega),
      (show 4*(s^2*Q).natDegree ≤ 4*n by omega).trans (h4.trans
        (Nat.pow_le_pow_right (by omega) (hρ i).2.1))⟩)
  have hcost := compact_poly_budget (q:=qK K) (z:=z) (v:=v₀) (A:=A) (r:=r) (C₀:=C₀)
    hq (by omega) (by omega) (by omega) hnorm (by exact_mod_cast hpow) hv₁
  refine hadj.trans ((add_le_add (mul_le_mul_of_nonneg_left hmain zero_le_two) hcost).trans_eq ?_)
  ring

end
end SuperPolyChar2.Part63

#print axioms SuperPolyChar2.Part63.compact_retained_iff_small
#print axioms SuperPolyChar2.Part63.compact_triples_card
#print axioms SuperPolyChar2.Part63.compact_sum_all_labels

#print axioms SuperPolyChar2.Part63.compact_axis_delta_row

#print axioms SuperPolyChar2.Part63.compact_all_labels_bound
#print axioms SuperPolyChar2.Part63.compact_restore_delta_total
#print axioms SuperPolyChar2.Part63.compact_restore_delta

#print axioms SuperPolyChar2.Part63.compact_original_cap
#print axioms SuperPolyChar2.Part63.compact_restore_gcd_total

#print axioms SuperPolyChar2.Part63.compact_original_split
#print axioms SuperPolyChar2.Part63.compact_restore_all
#print axioms SuperPolyChar2.Part63.compact_gcd_decay

#print axioms SuperPolyChar2.Part63.compact_axis_good_uniform
