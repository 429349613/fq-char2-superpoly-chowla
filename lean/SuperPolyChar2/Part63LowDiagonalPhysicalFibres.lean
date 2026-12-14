import SuperPolyChar2.Part63AxisFibers
import SuperPolyChar2.Part63LowDiagonalGate
import SuperPolyChar2.Part63LowDiagonalWitnessCRT
import SuperPolyChar2.Part63ConductorCongruence

/-! Low diagonal: one actual original monic layer, the odd coordinate,
and the true cross-conductor collision. The auxiliary π+1 is only a
monic coordinate device, not required to be a prime or an active axis. -/
namespace SuperPolyChar2.Part63
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A Part32a
open scoped Classical BigOperators
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK

private theorem compactLow_aux_axis_det {π : K[X]} (hi : Irreducible π) :
    axisDet π (π+1) ≠ 0 := by
  have hd : IsCoprime π (derivative π) := PerfectField.separable_iff_squarefree.mpr hi.squarefree
  have hs : split1K π ≠ 0 := by
    intro h
    have hz : derivative π = 0 := by
      rw [derivative_eq_split1K_sq,h,zero_pow (by decide : 2 ≠ 0)]
    have hz' : IsCoprime π 0 := hz ▸ hd
    exact hi.not_isUnit (hz'.isUnit_of_dvd (dvd_zero π))
  have he : axisDet π (π+1) = split1K π := by
    have hΔ : axisDet π (π+1) = axisD π (π+1) := (axisD_eq ..).symm
    rw [hΔ,axisD,mul_add,mul_one,split1K_add,← pow_two]
    rw [show split1K (π^2) = 0 by simpa using split1K_frob π 0,zero_add]
  rw [he]
  exact hs

/-- Exact single-axis coordinatization with no second prime assumption. -/
theorem compactLow_axis_fibre_equiv {π : K[X]} {a r m k : ℕ}
    (hp : IsMonicOfDegree π r) (hi : Irreducible π) (hr : 0 < r)
    (hm : r+2*m = a+1) (hk : r+a = 2*k+1) :
    ∃ base : MonicDegK K k → MonicDegK K a,
    ∃ e : MonicDegK K k × degreeLT K m ≃ MonicDegK K a,
    ∀ U w, (e (U,w)).val = (base U).val+π*w.val^2 ∧
      axisD π (e (U,w)).val = U.val := by
  have hlt : (1:K[X]).degree < π.degree := by
    rw [degree_one,degree_eq_natDegree hp.monic.ne_zero,hp.natDegree_eq]
    exact_mod_cast hr
  have ht : IsMonicOfDegree (π+1) r :=
    ⟨(natDegree_add_eq_left_of_degree_lt hlt).trans hp.natDegree_eq,hp.monic.add_of_left hlt⟩
  obtain ⟨z,e,he⟩ := axisD_matched_product hp ht (compactLow_aux_axis_det hi) hr hm
  obtain ⟨row,hrow⟩ := axisD_matched_row_equiv hp hi.squarefree hr hm hk z e
    (fun g u v => (he g u v).1)
  let j : MonicDegK K k × degreeLT K m ≃ MonicDegK K a :=
    ((row.symm.prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)).trans e
  refine ⟨fun U => j (U,0),j,?_⟩
  intro U w
  let l := (row.symm U).1
  let v := (row.symm U).2
  change (e (l,v,w)).val = (e (l,v,0)).val+π*w.val^2 ∧
    axisD π (e (l,v,w)).val = U.val
  refine ⟨?_,?_⟩
  · rw [(he l v w).1,(he l v 0).1]
    change (z l).val+((π+1)*v.val^2+π*w.val^2) =
      (z l).val+((π+1)*v.val^2+π*(0:K[X])^2)+π*w.val^2
    ring
  · rw [(he l v w).2.1,← hrow]
    change (row (row.symm U)).val = U.val
    rw [row.apply_symm_apply]

/-- The original monic average equals the iterated uniform average on
the real odd row and its square fibre, not a unit-conditioned average. -/
theorem compactLow_axis_expect {π : K[X]} {a r m k : ℕ}
    (hp : IsMonicOfDegree π r) (hi : Irreducible π) (hr : 0 < r)
    (hm : r+2*m = a+1) (hk : r+a = 2*k+1) :
    ∃ base : MonicDegK K k → MonicDegK K a, ∀ f : K[X] → K[X] → ℝ,
    (𝔼 Z : MonicDegK K a, f (axisD π Z.val) Z.val) =
      𝔼 U : MonicDegK K k, 𝔼 w : degreeLT K m, f U.val ((base U).val+π*w.val^2) := by
  obtain ⟨base,e,he⟩ := compactLow_axis_fibre_equiv hp hi hr hm hk
  refine ⟨base,?_⟩
  intro f
  calc
    _ = 𝔼 p : MonicDegK K k × degreeLT K m,
        f p.1.val ((base p.1).val+π*p.2.val^2) := by
      symm
      apply Fintype.expect_equiv e
      rintro ⟨U,w⟩
      rw [(he U w).2,(he U w).1]
    _ = _ := by rw [← univ_product_univ,expect_product]

def compactLowCrossDet (π s₀ Q₀ e s₁ Q₁ f : K[X]) : K[X] :=
  s₁*Q₁*axisD (π*Q₀) e + s₀*Q₀*axisD (π*Q₁) f

def compactLowCrossCount (S : Finset K[X]) (C₀ C₁ : K[X]) : ℝ :=
  ∑ P ∈ S, if P ∣ C₀ ∧ P ∣ C₁ then 1 else 0

/-- The real low-diagonal determinant remains nonzero for an arbitrary
nonmonic, possibly square, target. -/
theorem compactLow_cross_det_ne {π s₀ Q₀ e s₁ Q₁ f h : K[X]}
    (hir : Irreducible π) (hπ : IsCoprime π ((s₁^2*Q₁)*(s₀^2*Q₀)*h))
    (he : (s₀^2*Q₀)*f = (s₁^2*Q₁)*e+h) :
    compactLowCrossDet π s₀ Q₀ e s₁ Q₁ f ≠ 0 := by
  have hl : s₁^2*Q₁*e + s₀^2*Q₀*f = h := by
    rw [he,← add_assoc,CharTwo.add_self_eq_zero,zero_add]
  exact lowConductor_det_ne hl hir
    (hπ.of_isCoprime_of_dvd_right ⟨s₁^2*s₀^2,by ring⟩)

omit [CharP K 2] in
private theorem compactLow_affine_frequency_le {k : ℕ} {P L b : K[X]}
    (hP : P.Monic) (hc : IsCoprime L P) :
    (𝔼 U : MonicDegK K k, if P ∣ L*U.val+b then (1:ℝ) else 0) ≤
      1/(qK K:ℝ)^(min k P.natDegree) := by
  let u := min k P.natDegree
  have hCount := compactLow_affine_count (a := k) (b := b) hP hc
  rw [expect_eq_sum_div_card,← sum_filter,sum_const,nsmul_eq_mul,mul_one,
    card_univ,card_monicDegK]
  have hq : (0:ℝ) < qK K := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  have hu : u ≤ k := min_le_left .. 
  have h' : (((qK K)^(k-u):ℕ):ℝ)/(qK K:ℝ)^k = 1/(qK K:ℝ)^u := by
    push_cast
    rw [show (qK K:ℝ)^k = (qK K:ℝ)^(k-u)*(qK K:ℝ)^u by
      rw [← pow_add,Nat.sub_add_cancel hu]]
    field_simp
  simp only [Nat.cast_pow]
  change (((univ : Finset (MonicDegK K k)).filter (fun U => P ∣ L*U.val+b)).card:ℝ) /
    (qK K:ℝ)^k ≤ 1/(qK K:ℝ)^u
  rw [← h']
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast hCount

/-- After restricting only by a true selected witness P₀∤DM, every
collision contributes at most q^(-min(k,ρ)) and lies over a divisor of
the fixed nonzero derivative determinant. -/
theorem compactLow_cross_witness_tail {k ρ : ℕ} {π s₀ Q₀ e s₁ Q₁ f h : K[X]}
    (hρ : 0 < ρ) (hir : Irreducible π)
    (hπ : IsCoprime π ((s₁^2*Q₁)*(s₀^2*Q₀)*h))
    (he : (s₀^2*Q₀)*f = (s₁^2*Q₁)*e+h) :
    let S := compactLowWitnessPool ρ (s₁^2*Q₁) (s₀^2*Q₀)
    let Δ := compactLowCrossDet π s₀ Q₀ e s₁ Q₁ f
    (𝔼 U : MonicDegK K k, compactLowCrossCount S
      (longConductor π s₀ Q₀ e U.val) (longConductor π s₁ Q₁ f U.val)) ≤
      ((Δ.natDegree/ρ:ℕ):ℝ)/(qK K:ℝ)^(min k ρ) := by
  intro S Δ
  have hD : Δ ≠ 0 := compactLow_cross_det_ne hir hπ he
  have hsub : S.filter (· ∣ Δ) ⊆ (monicIrredFinsetK K ρ).filter (· ∣ Δ) := by
    intro P hP
    exact mem_filter.mpr ⟨(mem_lowDiagonalWitnessSet.mp (mem_filter.mp hP).1).1,
      (mem_filter.mp hP).2⟩
  unfold compactLowCrossCount
  rw [expect_sum_comm]
  calc
    _ ≤ ∑ P ∈ S, if P ∣ Δ then 1/(qK K:ℝ)^(min k ρ) else 0 := by
      apply sum_le_sum
      intro P hP
      obtain ⟨hmP,hiP,hdP,huP⟩ := compactLowWitnessPool_spec.mp hP
      by_cases hh : P ∣ Δ
      · rw [ite_eq_left hh,← hdP]
        have hUnit : IsCoprime (s₀*Q₀) P := (hiP.coprime_iff_not_dvd.mpr fun h =>
          huP (h.trans ⟨(s₁^2*Q₁)*s₀,by ring⟩)).symm
        apply le_trans _ (compactLow_affine_frequency_le (b := axisD (π*Q₀) e) hmP hUnit)
        apply expect_le_expect
        intro U _
        change (if P ∣ longConductor π s₀ Q₀ e U.val ∧ P ∣ longConductor π s₁ Q₁ f U.val then (1:ℝ) else 0) ≤
          (if P ∣ longConductor π s₀ Q₀ e U.val then 1 else 0)
        by_cases hc : P ∣ longConductor π s₀ Q₀ e U.val <;>
          by_cases hd : P ∣ longConductor π s₁ Q₁ f U.val <;> simp [hc,hd]
      · rw [ite_eq_right hh]
        refine (expect_eq_zero fun U _ => ?_).le
        exact ite_eq_right (fun hc => hh (lowConductor_shared_dvd hc.1 hc.2))
    _ ≤ _ := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast (card_le_card hsub).trans (Part33a.card_irred_dvd_le hD hρ)

omit [Fintype K] [CharP K 2] in
/-- Bézout at the true low-diagonal offsets. This is valid for b*=0 and
for nonmonic h; no representative of h as a monic polynomial is used. -/
theorem compactLow_lift_offsets_coprime {D M h e f : K[X]}
    (hD : IsCoprime D h) (hM : IsCoprime M h) (he : M*f=D*e+h) :
    IsCoprime M e ∧ IsCoprime D f := by
  obtain ⟨a,b,hh⟩ := hM
  obtain ⟨c,d,hg⟩ := hD
  refine ⟨⟨a+b*f,-b*D,?_⟩,⟨c-d*e,d*M,?_⟩⟩
  · linear_combination hh + b*he
  · linear_combination hg + d*he

/-- Collision mass on the physical all-monic Z layer, not just inside
a label. The chosen one-axis equivalence supplies the exact qᵐ size
of every odd-coordinate fibre. -/
theorem compactLow_cross_witness_full {a r k m ρ : ℕ}
    {π s₀ Q₀ e s₁ Q₁ f h : K[X]}
    (hp : IsMonicOfDegree π r) (hir : Irreducible π) (hr : 0 < r)
    (hm : r+2*m=a+1) (hk : r+a=2*k+1) (hρ : 0 < ρ)
    (hπ : IsCoprime π ((s₁^2*Q₁)*(s₀^2*Q₀)*h))
    (he : (s₀^2*Q₀)*f = (s₁^2*Q₁)*e+h) :
    let S := compactLowWitnessPool ρ (s₁^2*Q₁) (s₀^2*Q₀)
    let Δ := compactLowCrossDet π s₀ Q₀ e s₁ Q₁ f
    (𝔼 Z : MonicDegK K a, compactLowCrossCount S
      (longConductor π s₀ Q₀ e (axisD π Z.val))
      (longConductor π s₁ Q₁ f (axisD π Z.val))) ≤
      ((Δ.natDegree/ρ:ℕ):ℝ)/(qK K:ℝ)^(min k ρ) := by
  intro S Δ
  obtain ⟨_,h⟩ := compactLow_axis_expect hp hir hr hm hk
  rw [h (fun U _ => compactLowCrossCount S (longConductor π s₀ Q₀ e U)
      (longConductor π s₁ Q₁ f U))]
  have hne : (univ : Finset (degreeLT K m)).Nonempty := ⟨0,mem_univ _⟩
  simp only [expect_const hne]
  exact compactLow_cross_witness_tail hρ hir hπ he


end
end SuperPolyChar2.Part63
