import SuperPolyChar2.Part41cTargetCubic

/-! # Weyl differencing on an incomplete binary subspace

The lower-order terms of a trace cubic affect only the sign of a differenced
character sum. For a nonzero difference the polar coefficient, as a function
of the leading coefficient, has at most two preimages per value.
-/

namespace SuperPolyChar2.Part45b

open Finset Char2Chowla.Part27a1 Char2Chowla.Part22a1
open scoped Classical

variable {E : Type*} [Field E] [Fintype E] [CharP E 2]

/-- Coefficient of the linear character after one difference in direction `v`. -/
noncomputable def polarCoeff (v a : E) : E := a * v ^ 2 + sqrtK (a * v)

/-- The polar map has fibres of size at most two, including nonzero fibres. -/
theorem polarCoeff_fibre_le_two {v : E} (hv : v ≠ 0) (t : E) :
    (univ.filter fun a : E => polarCoeff v a = t).card ≤ 2 := by
  classical
  let s := univ.filter fun a : E => polarCoeff v a = t
  change s.card ≤ 2
  by_cases hs : s.Nonempty
  · obtain ⟨y, hy⟩ := hs
    have hsub : s ⊆ {y, -(1 / v^3) - y} := by
      intro x hx
      by_cases heq : x = y
      · simp [heq]
      have hpol : polarCoeff v x = polarCoeff v y :=
        ((mem_filter.mp hx).2).trans (mem_filter.mp hy).2.symm
      have hsq := congrArg (fun z : E => z ^ 2) hpol
      change (x * v^2 + sqrtK (x*v))^2 = (y * v^2 + sqrtK (y*v))^2 at hsq
      simp only [add_sq, two_eq_zero_K, zero_mul, add_zero, mul_pow, sq_sqrtK] at hsq
      have hmul : (x-y) * ((x+y)*v^3 + 1) * v = 0 := by linear_combination hsq
      have hn := (mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hv)).resolve_left
        (sub_ne_zero.mpr heq)
      have hxy : x = -(1 / v^3) - y := by
        field_simp
        linear_combination hn
      simp [hxy]
    exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by simp))
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

/-- The exceptional coefficients for an incomplete Weyl step above a set `S`. -/
theorem polarCoeff_preimage_le {v : E} (hv : v ≠ 0) (S : Finset E) :
    (univ.filter fun a : E => polarCoeff v a ∈ S).card ≤ 2 * S.card := by
  classical
  have sub : (univ.filter fun a : E => polarCoeff v a ∈ S) ⊆
      S.biUnion (fun t => univ.filter fun a : E => polarCoeff v a = t) := by
    intro a ha
    exact mem_biUnion.mpr ⟨_, (mem_filter.mp ha).2, by simp⟩
  exact (card_le_card sub).trans (Finset.card_biUnion_le.trans
    ((Finset.sum_le_sum fun t _ => polarCoeff_fibre_le_two hv t).trans_eq (by simp [Nat.mul_comm])))

variable [Module (ZMod 2) E]

/-- The unnormalized Weyl square on an arbitrary additive binary subspace.
Only directions whose polar coefficient annihilates the subspace can contribute. -/
theorem incomplete_cubic_sq_le (tr : E →+ ZMod 2) (hfrob : ∀ z, tr (z^2) = tr z)
    (V : Submodule (ZMod 2) E) (a b c e : E) :
    (∑ w ∈ subspaceFinset V, Char2Chowla.Part2.signZ2
      (tr (a*w^3 + b*w^2 + c*w + e)))^2 ≤
      ((subspaceFinset V).card : ℤ) *
        (((subspaceFinset V).filter fun v => ∀ w ∈ V, tr (polarCoeff v a * w) = 0).card : ℤ) := by
  classical
  let s := subspaceFinset V
  let p (w : E) := a*w^3 + b*w^2 + c*w + e
  let f (w : E) := Char2Chowla.Part2.signZ2 (tr (p w))
  let g (v : E) := a*v^3+b*v^2+c*v
  have hdiff (w v : E) : p (w+v) + p w = g v + (a*v^2)*w+(a*v)*w^2 := by
    dsimp [p,g]
    linear_combination (a*w^3+b*w^2+c*w+e+a*w^2*v+a*w*v^2+b*w*v) * two_eq_zero_K (K := E)
  have hlin (v w : E) : tr ((a*v)*w^2) = tr (sqrtK (a*v)*w) := by
    rw [← hfrob (sqrtK (a*v)*w), mul_pow, sq_sqrtK]
  have hchar (w v : E) : f (w+v)*f w =
      Char2Chowla.Part2.signZ2 (tr (g v)) *
        Char2Chowla.Part2.signZ2 (tr (polarCoeff v a * w)) := by
    dsimp only [f,polarCoeff]
    rw [← Char2Chowla.Part2.signZ2_add, ← map_add, hdiff,
      ← Char2Chowla.Part2.signZ2_add, add_mul, map_add, map_add, map_add, hlin, map_add]
    congr 1
    simp only [map_add]
    abel
  have hshift (w : E) (hw : w ∈ s) : ∑ v ∈ s, f (w+v) = ∑ v ∈ s, f v := by
    have hw' := (mem_subspaceFinset _ _).mp hw
    apply Finset.sum_bij (fun v _ => w+v)
    · intro v hv
      exact (mem_subspaceFinset _ _).mpr (V.add_mem hw' ((mem_subspaceFinset _ _).mp hv))
    · intro _ _ _ _ h
      exact add_left_cancel h
    · intro v hv
      refine ⟨w+v, (mem_subspaceFinset _ _).mpr (V.add_mem hw' ((mem_subspaceFinset _ _).mp hv)), ?_⟩
      rw [← add_assoc, add_self_K, zero_add]
    · intros; rfl
  have hcorr : (∑ w ∈ s, f w)^2 = ∑ v ∈ s, ∑ w ∈ s, f (w+v)*f w := by
    rw [sum_comm, sq, mul_sum]
    apply sum_congr rfl
    intro w hw
    rw [← sum_mul, hshift w hw]
  change (∑ w ∈ s, f w)^2 ≤ _
  rw [hcorr]
  calc
    _ ≤ ∑ v ∈ s, if ∀ w ∈ V, tr (polarCoeff v a * w) = 0 then (s.card : ℤ) else 0 := by
      apply sum_le_sum
      intro v _
      simp only [hchar, ← Finset.mul_sum, s, sum_signZ2_subspace]
      split_ifs
      · apply mul_le_of_le_one_left (by positivity)
        exact (le_abs_self _).trans (Char2Chowla.Part2.abs_signZ2 _).le
      · simp
    _ = _ := by rw [← Finset.sum_filter]; simp [s, mul_comm]


/-- Summing the restricted character orthogonality relation in both orders
identifies the exact size of the trace annihilator. -/
theorem card_annihilator_mul (tr : E →+ ZMod 2) (htr : ∃ z, tr z ≠ 0)
    (V : Submodule (ZMod 2) E) :
    (univ.filter fun t : E => ∀ w ∈ V, tr (t*w) = 0).card * (subspaceFinset V).card =
      Fintype.card E := by
  classical
  have hz : (0 : E) ∈ subspaceFinset V := (mem_subspaceFinset _ _).mpr V.zero_mem
  have H : (((univ.filter fun t : E => ∀ w ∈ V, tr (t*w) = 0).card : ℤ) *
      ((subspaceFinset V).card : ℤ)) = Fintype.card E := by
    calc
      _ = ∑ t : E, ∑ w ∈ subspaceFinset V, Char2Chowla.Part2.signZ2 (tr (t*w)) := by
        simp_rw [sum_signZ2_subspace]
        rw [← Finset.sum_filter]
        simp
      _ = _ := by
        rw [sum_comm]
        simp_rw [mul_comm _ _, Char2Chowla.Part2.sum_signZ2_mul tr htr]
        simp [hz]
  exact_mod_cast H

/-- An incomplete cubic, averaged over a family whose leading coefficient has
multiplicity at most `M`. The family may omit pole parameters. The quadratic,
linear and constant coefficients may vary arbitrarily with the parameter. -/
theorem incomplete_cubic_family_sq_le {ι : Type*} (I : Finset ι) (M : ℕ)
    (A B C D : ι → E)
    (hA : ∀ t : E, (I.filter fun i => A i = t).card ≤ M)
    (tr : E →+ ZMod 2) (htr : ∃ z, tr z ≠ 0) (hfrob : ∀ z, tr (z^2) = tr z)
    (V : Submodule (ZMod 2) E) :
    (∑ i ∈ I, (∑ w ∈ subspaceFinset V, Char2Chowla.Part2.signZ2
      (tr (A i*w^3 + B i*w^2 + C i*w + D i)))^2) ≤
      ((subspaceFinset V).card : ℤ) * (I.card + 2 * (M : ℤ) * Fintype.card E) := by
  classical
  let s := subspaceFinset V
  let S := univ.filter fun t : E => ∀ w ∈ V, tr (t*w) = 0
  let good (i : ι) (v : E) : Prop := polarCoeff v (A i) ∈ S
  have hgood (v : E) (hv : v ≠ 0) : (I.filter (fun i => good i v)).card ≤ 2*M*S.card := by
    let Y := univ.filter (fun a : E => polarCoeff v a ∈ S)
    have sub : I.filter (fun i => good i v) ⊆ Y.biUnion (fun t => I.filter (fun i => A i = t)) := by
      intro i hi
      obtain ⟨hiI,hiG⟩ := mem_filter.mp hi
      exact mem_biUnion.mpr ⟨A i, mem_filter.mpr ⟨mem_univ _,hiG⟩, by simp [hiI]⟩
    calc
      _ ≤ ∑ t ∈ Y, (I.filter (fun i => A i = t)).card :=
        (card_le_card sub).trans Finset.card_biUnion_le
      _ ≤ ∑ _t ∈ Y, M := Finset.sum_le_sum (fun t _ => hA t)
      _ = Y.card*M := by simp
      _ ≤ (2*S.card)*M := Nat.mul_le_mul_right _ (polarCoeff_preimage_le hv S)
      _ = _ := by ring
  have htally : (∑ i ∈ I, (s.filter (good i)).card) =
      ∑ v ∈ s, (I.filter fun i => good i v).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
  have hcount : (∑ i ∈ I, (s.filter (good i)).card) ≤ I.card + 2*M*Fintype.card E := by
    rw [htally]
    calc
      _ ≤ ∑ v ∈ s, ((if v = 0 then I.card else 0) + 2*M*S.card) := by
        apply Finset.sum_le_sum
        intro v _
        by_cases hv : v = 0
        · simpa [hv] using
            ((Finset.card_filter_le _ _).trans (Nat.le_add_right I.card (2*M*S.card)) :
              (I.filter fun i => good i v).card ≤ _)
        · simpa [hv] using hgood v hv
      _ = _ := by
        have hz : (0 : E) ∈ s := (mem_subspaceFinset _ _).mpr V.zero_mem
        have hperp : S.card * s.card = Fintype.card E := card_annihilator_mul tr htr V
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', hz, ite_true, Finset.sum_const, smul_eq_mul]
        rw [← hperp]
        ring
  calc
    _ ≤ ∑ i ∈ I, (s.card : ℤ) * ((s.filter (good i)).card : ℤ) := by
      apply Finset.sum_le_sum
      intro i _
      simpa [s,good,S] using incomplete_cubic_sq_le tr hfrob V (A i) (B i) (C i) (D i)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact_mod_cast hcount


open Char2Chowla.Part22a2

/-- The reciprocal-pole coefficient has fibres contained in single translates
of the pole space. Degree or cardinality estimates on the ambient field are
unnecessary. -/
theorem reciprocal_pole_fibre_le (H : Submodule (ZMod 2) E) {d : E} (hd : d ≠ 0) (t : E) :
    ((univ.filter fun η : E => η ∉ H).filter fun η =>
      (∑ h ∈ subspaceFinset H, (η+h)⁻¹) / d^2 = t).card ≤ (subspaceFinset H).card := by
  classical
  let I := (univ.filter fun η : E => η ∉ H).filter fun η =>
    (∑ h ∈ subspaceFinset H, (η+h)⁻¹) / d^2 = t
  change I.card ≤ _
  by_cases hI : I.Nonempty
  · obtain ⟨y, hy⟩ := hI
    have hsub : I ⊆ (subspaceFinset H).image (· + y) := by
      intro x hx
      obtain ⟨hx0,hx1⟩ := mem_filter.mp hx
      obtain ⟨hy0,hy1⟩ := mem_filter.mp hy
      have hxy := hx1.trans hy1.symm
      rw [sum_inv_subspace_coset H (mem_filter.mp hx0).2,
        sum_inv_subspace_coset H (mem_filter.mp hy0).2] at hxy
      have hxinv : ((subspacePoly H).eval x)⁻¹ = ((subspacePoly H).eval y)⁻¹ := by
        apply mul_left_cancel₀ (subspaceCoeffs_zero_ne_zero H)
        simpa only [div_eq_mul_inv] using
          (mul_right_cancel₀ (inv_ne_zero (pow_ne_zero 2 hd)) (by
            simpa only [div_eq_mul_inv] using hxy))
      have hmem : x + y ∈ H := by
        rw [← subspacePoly_eval_eq_zero_iff, subspacePoly_eval_add,
          inv_injective hxinv, add_self_K]
      exact Finset.mem_image.mpr ⟨x+y, (mem_subspaceFinset H _).mpr hmem,
        by rw [add_assoc, add_self_K, add_zero]⟩
    exact (card_le_card hsub).trans card_image_le
  · simp [Finset.not_nonempty_iff_eq_empty.mp hI]

/-- Incomplete cubic Weyl bound with the actual reciprocal-pole leading
coefficient, allowing arbitrary lower terms on every non-pole coset. For a
nine-dimensional pole space the normalized second moment is at most 1025/|V|. -/
theorem incomplete_reciprocal_cubic_sq_le (tr : E →+ ZMod 2)
    (htr : ∃ z, tr z ≠ 0) (hfrob : ∀ z, tr (z^2) = tr z)
    (V H : Submodule (ZMod 2) E) {d : E} (hd : d ≠ 0) (B C D : E → E) :
    (∑ η ∈ univ.filter (fun η : E => η ∉ H),
      (∑ w ∈ subspaceFinset V, Char2Chowla.Part2.signZ2 (tr
        (((∑ h ∈ subspaceFinset H, (η+h)⁻¹) / d^2) * w^3 +
          B η * w^2 + C η * w + D η)))^2) ≤
      ((subspaceFinset V).card : ℤ) *
        ((1 + 2 * ((subspaceFinset H).card : ℤ)) * Fintype.card E) := by
  classical
  apply (incomplete_cubic_family_sq_le _ _ _ B C D (reciprocal_pole_fibre_le H hd)
    tr htr hfrob V).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [add_mul, one_mul]
  gcongr
  exact_mod_cast (Finset.card_filter_le _ _).trans_eq Finset.card_univ

end SuperPolyChar2.Part45b
