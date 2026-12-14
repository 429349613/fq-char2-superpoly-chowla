import SuperPolyChar2.Part45hResidueWeyl

/-! # From physical local differences to incomplete cubic rows

On a pole the product of the translated Möbius factors vanishes. Off the
poles, translation of the odd coordinate affects the three lower coefficients
only. The coefficient of the cubic is the reciprocal sum on the entire binary
pole space, divided by the square of the derivative coordinate.
-/

namespace SuperPolyChar2.Part45i

open Finset Polynomial Char2Chowla.Part27a1 Char2Chowla.Part27a3A
open Char2Chowla.Part22a1 SuperPolyChar2.Part32a
open scoped Classical

variable {E : Type*} [Field E] [Fintype E] [CharP E 2] [Module (ZMod 2) E]

/-- Expand the masked product including all translated numerators. -/
theorem masked_product_expansion (tr : E →+ ZMod 2) (H : Submodule (ZMod 2) E)
    (η d w : E) (b : E → E) :
    (∏ v ∈ subspaceFinset H, if η+v=0 then (0 : ℤ) else
      Char2Chowla.Part1.signZ2 (tr ((w+b v)^3 / (d^2*(η+v))))) =
    if η ∈ H then 0 else
      let k := fun v : E => (η+v)⁻¹/d^2
      Char2Chowla.Part1.signZ2 (tr
        (((∑ v ∈ subspaceFinset H, (η+v)⁻¹) / d^2)*w^3 +
          (∑ v ∈ subspaceFinset H, 3*k v*b v)*w^2 +
          (∑ v ∈ subspaceFinset H, 3*k v*(b v)^2)*w +
          ∑ v ∈ subspaceFinset H, k v*(b v)^3)) := by
  classical
  by_cases hx : η ∈ H
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hx)]
    apply Finset.prod_eq_zero ((mem_subspaceFinset H η).mpr hx)
    simp [add_self_K]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hx)]
    have hn (v : E) (hv : v ∈ subspaceFinset H) : η+v ≠ 0 := fun he =>
      hx (add_eq_zero_iff_eq_K.mp he ▸ (mem_subspaceFinset H v).mp hv)
    rw [prod_congr rfl (fun v hv => ite_eq_right_of_eq_false _ _ (eq_false (hn v hv))),prod_signZ2_K, ← map_sum]
    congr 2
    dsimp only
    rw [Finset.sum_div]
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
variable {P : K[X]} [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2]
variable [Fintype (AdjoinRoot P)] [Module (ZMod 2) (AdjoinRoot P)]

noncomputable local instance boxFintype (n : ℕ) : Fintype (degreeLT K n) := fintypeDegreeLTK K n

private def bitEquiv : ZMod 2 ≃ Bool where
  toFun z := decide (z ≠ 0)
  invFun b := if b then 1 else 0
  left_inv z := by rcases (by decide : ∀ k : ZMod 2, k=0 ∨ k=1) z with rfl | rfl <;> simp
  right_inv b := by cases b <;> simp

omit [Fintype K] [CharP K 2] in
private theorem pole_bit_sum (ds : List (K[X] × K[X])) (z : Fin ds.length → ZMod 2) :
    poleCoordK P (bitShiftSum ds (fun i => bitEquiv (z i))) =
      Fintype.linearCombination (ZMod 2) (fun i : Fin ds.length => poleCoordK P ds[i]) z := by
  classical
  let A : (K[X] × K[X]) →+ AdjoinRoot P := {
    toFun := poleCoordK P
    map_zero' := by simp [poleCoordK]
    map_add' := poleCoordK_add P }
  change A (∑ i : Fin ds.length, if bitEquiv (z i) then ds[i] else 0) = _
  rw [map_sum,Fintype.linearCombination_apply]
  apply Finset.sum_congr rfl
  intro i _
  rcases (by decide : ∀ k : ZMod 2, k=0 ∨ k=1) (z i) with hz | hz
  · simp [hz,bitEquiv]
  · simp [hz,bitEquiv,A]

/-- Every physical cube on a family of centres parametrized by its pole
coordinate is exactly a masked cubic row with an injectively indexed pole
space. The three lower coefficients may depend on the entire centre. -/
theorem physical_cube_rows {M : K[X]} (hM : P ∣ M) (n : ℕ)
    (D s : K[X]) (ds : List (K[X] × K[X]))
    (hind : LinearIndependent (ZMod 2) (fun i : Fin ds.length => poleCoordK P ds[i]))
    (W : AdjoinRoot P → K[X]) (hW : ∀ η, etaLocalK P (W η+s) = η) :
    ∃ B C G : AdjoinRoot P → AdjoinRoot P, ∀ η,
      (∑ u : degreeLT K n, deltaList ds (chiMultiPK D {s} P)
        (splitPairK (W η+M*u.1))) =
      Part45h.cubicRow P M n
        (Fintype.linearCombination (ZMod 2) (fun i : Fin ds.length => poleCoordK P ds[i])).range
        (dLocalK P D) B C G η := by
  classical
  let e : (Fin ds.length → ZMod 2) ≃ (Fin ds.length → Bool) :=
    Equiv.piCongrRight (fun _ => bitEquiv)
  let l := Fintype.linearCombination (ZMod 2) (fun i : Fin ds.length => poleCoordK P ds[i])
  let d := dLocalK P D
  let corner (η : AdjoinRoot P) (z : Fin ds.length → ZMod 2) :=
    W η+s+frobNormMapK (bitShiftSum ds (e z))
  let b (η : AdjoinRoot P) (z : Fin ds.length → ZMod 2) :=
    sigmaRootK P * d + AdjoinRoot.mk P (split1K (corner η z))
  let offset (η : AdjoinRoot P) := Function.extend l (b η) (fun _ => 0)
  let k (η v : AdjoinRoot P) := (η+v)⁻¹/d^2
  let H := subspaceFinset l.range
  refine ⟨fun η => ∑ v ∈ H, 3*k η v*offset η v,
    fun η => ∑ v ∈ H, 3*k η v*(offset η v)^2,
    fun η => ∑ v ∈ H, k η v*(offset η v)^3, ?_⟩
  intro η
  have hpole z : etaLocalK P (corner η z) = η + l z := by
    change poleCoordK P (splitPairK ((W η+s)+frobNormMapK (bitShiftSum ds (e z)))) = _
    rw [splitPairK_add, splitPairK_frobNormMapK, poleCoordK_add]
    change etaLocalK P (W η+s) + _ = _
    rw [hW,show poleCoordK P (bitShiftSum ds (e z)) = l z from pole_bit_sum ds z]
  have hpoint (u : degreeLT K n) :
      deltaList ds (chiMultiPK D {s} P) (splitPairK (W η+M*u.1)) =
        ∏ v ∈ subspaceFinset l.range, if η+v=0 then (0:ℤ) else Char2Chowla.Part1.signZ2 (trEF2 P
          ((Part45h.residueCoord P M n u + offset η v)^3 / (d^2*(η+v)))) := by
    let phase (v z : AdjoinRoot P) := if η+v=0 then (0:ℤ) else
      Char2Chowla.Part1.signZ2 (trEF2 P ((Part45h.residueCoord P M n u+z)^3 / (d^2*(η+v))))
    change _ = ∏ v ∈ subspaceFinset l.range, phase v (offset η v)
    rw [← Part41c.prod_independent_poles l hind.fintypeLinearCombination_injective (b η) phase,
      deltaList_eq_prod_bits]
    symm
    apply Fintype.prod_equiv e
    intro z
    rw [Part41c.chiMultiPK_singleton_poly, frobNormMapK_add, frobNormMapK_splitPairK]
    rw [show W η+M*u.1+frobNormMapK (bitShiftSum ds (e z))+s = corner η z+M*u.1 by
      dsimp [corner]; ring]
    rw [Part41c.target_local_factor_on_coset hM,hpole]
    dsimp [phase,b,d,Part45h.residueCoord]
    congr 4; ring
  simp_rw [hpoint]
  simp_rw [masked_product_expansion]
  change _ = Part45h.cubicRow P M n l.range d _ _ _ η
  by_cases hη : η ∈ l.range
  · simp only [hη, ite_true, Finset.sum_const_zero,Part45h.cubicRow]
  · simp only [hη, ite_false,Part45h.cubicRow]; rfl

/-- The nine-step bound on the original local Möbius phase, with its genuine
zero mask at every pole. Dependence on the degree split occurs only through
the simple-prime and independent-direction hypotheses. -/
theorem physical_nine_step_mean_bound (hP : P.Monic) {M D : K[X]}
    (hM : P ∣ M) (hM2 : ¬ P^2 ∣ M) (hD : P ∣ D) (hD2 : ¬ P^2 ∣ D)
    {n : ℕ} (hn : n ≤ P.natDegree) (ds : List (K[X] × K[X])) (hk : ds.length ≤ 9)
    (s : K[X]) (W : AdjoinRoot P → K[X]) (hW : ∀ η, etaLocalK P (W η+s) = η)
    (hind : LinearIndependent (ZMod 2) (fun i : Fin ds.length => poleCoordK P ds[i])) :
    (∑ η : AdjoinRoot P, |(((∑ u : degreeLT K n, deltaList ds (chiMultiPK D {s} P)
        (splitPairK (W η+M*u.1))) : ℤ) : ℝ)|) /
      ((Fintype.card (AdjoinRoot P) : ℝ) * (qK K : ℝ)^n) ≤ 33 / Real.sqrt ((qK K : ℝ)^n) := by
  classical
  obtain ⟨B,C,G,heq⟩ := physical_cube_rows hM n D s ds hind W hW
  simp only [heq]
  apply Part45h.nine_step_residue_cubic_bound hP hM hM2 hn _
  · rw [LinearMap.finrank_range_of_inj hind.fintypeLinearCombination_injective,
      Module.finrank_pi,Fintype.card_fin]
    exact hk
  · exact dLocalK_ne_zero hD hD2


omit [Module (ZMod 2) (AdjoinRoot P)] in
/-- A complete set of low-degree representatives indexes the pole parameter
bijectively under any affine shift with unit slope at the prime. -/
theorem affine_pole_bijective (hP : P.Monic) (W L : K[X]) (hL : ¬ P ∣ L) :
    Function.Bijective (fun t : degreeLT K P.natDegree => etaLocalK P (W+L*t.1)) := by
  classical
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro a b he
    have hs := congrArg (fun x : AdjoinRoot P => x^2) he
    simp only [etaLocalK_sq, map_add, map_mul, add_right_inj] at hs
    have heq := mul_left_cancel₀ (show AdjoinRoot.mk P L ≠ 0 from
      fun h => hL (AdjoinRoot.mk_eq_zero.mp h)) hs
    apply Subtype.ext
    have h := congrArg (AdjoinRoot.modByMonicHom hP) heq
    simpa only [AdjoinRoot.modByMonicHom_mk, modByMonic_eq_self_of_mem_degreeLTK hP a.2,
      modByMonic_eq_self_of_mem_degreeLTK hP b.2] using h
  · rw [card_degreeLTK,card_adjoinRootK]

/-- In physical coordinates `W + L (t + P u)`, the outer remainder runs
over all residues and the inner quotient runs over the incomplete box.
Both coordinates are polynomial inputs; no freely chosen pole chart remains. -/
theorem physical_nine_step_affine_box (hP : P.Monic) {D : K[X]}
    (hD : P ∣ D) (hD2 : ¬ P^2 ∣ D) {n : ℕ} (hn : n ≤ P.natDegree)
    (ds : List (K[X] × K[X])) (hk : ds.length ≤ 9) (W L s : K[X]) (hL : ¬ P ∣ L)
    (hind : LinearIndependent (ZMod 2) (fun i : Fin ds.length => poleCoordK P ds[i])) :
    (∑ t : degreeLT K P.natDegree, |(((∑ u : degreeLT K n,
      deltaList ds (chiMultiPK D {s} P) (splitPairK (W+L*(t.1+P*u.1)))) : ℤ) : ℝ)|) /
      ((qK K : ℝ)^P.natDegree * (qK K : ℝ)^n) ≤ 33 / Real.sqrt ((qK K : ℝ)^n) := by
  classical
  let e := Equiv.ofBijective (fun t : degreeLT K P.natDegree => etaLocalK P ((W+s)+L*t.1))
    (affine_pole_bijective hP (W+s) L hL)
  let W' (η : AdjoinRoot P) := W + L*(e.symm η).1
  have hW (η : AdjoinRoot P) : etaLocalK P (W' η+s) = η := by
    rw [show W' η+s = (W+s)+L*(e.symm η).1 by dsimp [W']; ring]
    exact e.apply_symm_apply η
  have hm : P ∣ L*P := dvd_mul_left _ _
  have hm2 : ¬ P^2 ∣ L*P := by
    intro h
    apply hL
    exact (mul_dvd_mul_iff_left hP.ne_zero).mp (by simpa [pow_two,mul_comm] using h)
  have bound := physical_nine_step_mean_bound hP hm hm2 hD hD2 hn ds hk s W' hW hind
  rw [card_adjoinRootK P, Nat.cast_pow] at bound
  convert bound using 2
  apply Fintype.sum_equiv e
  intro t
  simp only [W', e.symm_apply_apply]
  congr 3
  funext u
  rw [show W+L*(t.1+P*u.1) = W+L*t.1 + L*P*u.1 by ring]


/-- The same incomplete-box estimate in the general-slope coordinates used by
the bilinear fibre engine. The affine centre, slope and singleton shift enter
through the existing general-slope phase rather than an auxiliary model. -/
theorem genLam_nine_step_affine_box (hP : P.Monic) {D : K[X]}
    (hD : P ∣ D) (hD2 : ¬ P^2 ∣ D) {n : ℕ} (hn : n ≤ P.natDegree)
    (ds : List (K[X] × K[X])) (hk : ds.length ≤ 9) (W R Λ s : K[X])
    (c_aff : K[X] × K[X]) (hunit : ¬ P ∣ Λ*R)
    (hind : LinearIndependent (ZMod 2)
      (fun i : Fin ds.length => SuperPolyChar2.Part32b.genLamPoleCoordK P Λ ds[i])) :
    (∑ t : degreeLT K P.natDegree, |(((∑ u : degreeLT K n, deltaList ds
      (SuperPolyChar2.Part32b.chiMultiPK_genLam Λ c_aff D {s} P)
      (splitPairK (W+R*(t.1+P*u.1)))) : ℤ) : ℝ)|) /
      ((qK K : ℝ)^P.natDegree * (qK K : ℝ)^n) ≤ 33 / Real.sqrt ((qK K : ℝ)^n) := by
  classical
  let ds' := ds.map (SuperPolyChar2.Part32b.genLamLinearK Λ)
  have hs : ds'.length = ds.length := List.length_map _
  have hdir : LinearIndependent (ZMod 2)
      (fun i : Fin ds'.length => poleCoordK P ds'[i]) := by
    let e := finCongr hs
    have hh := hind.comp e e.injective
    convert hh using 1
    funext i
    simp [ds',e,SuperPolyChar2.Part32b.genLamPoleCoordK]
  have heq (x : K[X]) : deltaList ds (SuperPolyChar2.Part32b.chiMultiPK_genLam Λ c_aff D {s} P)
        (splitPairK (W+R*x)) =
      deltaList ds' (chiMultiPK D {s} P)
        (splitPairK ((Λ*W+frobNormMapK c_aff)+(Λ*R)*x)) := by
    have hbox : SuperPolyChar2.Part32b.genLamAffineK Λ c_aff (splitPairK (W+R*x)) =
        splitPairK ((Λ*W+frobNormMapK c_aff)+(Λ*R)*x) := by
      apply frobNormMapK_injective
      rw [SuperPolyChar2.Part32b.frobNormMapK_genLamAffineK, frobNormMapK_splitPairK,
        frobNormMapK_splitPairK]
      ring
    change deltaList ds (fun y => chiMultiPK D {s} P (SuperPolyChar2.Part32b.genLamAffineK Λ c_aff y)) _ = _
    rw [SuperPolyChar2.Part32b.deltaList_comp_genLamAffineK,hbox]
  simp_rw [heq]
  exact physical_nine_step_affine_box hP hD hD2 hn ds' (hs.trans_le hk) _ _ s hunit hdir

end SuperPolyChar2.Part45i
