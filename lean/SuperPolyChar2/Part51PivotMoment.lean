import SuperPolyChar2.Part51PivotBoxes

/-! The incomplete Weyl moment for physical simple-prime cube rows. -/

namespace SuperPolyChar2.Part51PivotMoment

open Finset Polynomial
open Char2Chowla.Part27a1 Char2Chowla.Part27a2A Char2Chowla.Part27a3A
open Char2Chowla.Part22a1 Char2Chowla.Part22a2
open SuperPolyChar2.Part51 SuperPolyChar2.Part51Pivot SuperPolyChar2.Part51VdC
open SuperPolyChar2.Part51Weyl SuperPolyChar2.Part51PivotBoxes
open scoped Classical

section Weyl

variable {E : Type*} [Field E] [Fintype E] [CharP E 2] [Module (ZMod 2) E]

/-- The incomplete Weyl estimate also bounds the mean of absolute row averages. -/
theorem index_incomplete_weyl_abs_sq (tr : E →+ ZMod 2) (htr : ∃ z, tr z ≠ 0)
    (hfrob : ∀ z, tr (z^2) = tr z) (V H : Submodule (ZMod 2) E)
    {a : E} (ha : a ≠ 0) {d : ℕ} (hd : 0 < d) (e b : E) (c : ℕ → E)
    (hc : c (d-1) ≠ 0) (post : E → E) (hpost : Function.Injective post)
    (B C D : E → E) :
    let η : E → E := fun x => sqrtK ((linearizedRow d e b c).eval x)
    ((∑ x ∈ goodRows H η, |∑ w ∈ subspaceFinset V,
      (Char2Chowla.Part2.signZ2
        (tr (post (poleLead H a (η x)) * w^3 + B x*w^2 + C x*w + D x)) : ℝ)|) /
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
  have hcauchy : (∑ x ∈ I, |f x|)^2 ≤ (I.card : ℝ) * ∑ x ∈ I, (f x)^2 := by
    simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq I (fun _ => (1 : ℝ)) (fun x => |f x|)
  have hIQ : (I.card : ℝ) ≤ Q := by
    dsimp only [Q]
    exact_mod_cast Finset.card_le_univ I
  have hQ : 0 < Q := by
    dsimp [Q]; exact_mod_cast Fintype.card_pos
  have hJ : (0:ℝ) < J.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, (mem_subspaceFinset V _).mpr V.zero_mem⟩
  have hn : (∑ x ∈ I, |f x|)^2 ≤ Q^2 * J.card * (1+2*(M:ℝ)) := by
    calc
      _ ≤ (I.card : ℝ) * ((J.card : ℝ) * (I.card + 2*(M:ℝ)*Q)) :=
        hcauchy.trans (mul_le_mul_of_nonneg_left hw (by positivity))
      _ ≤ Q * ((J.card : ℝ) * (Q + 2*(M:ℝ)*Q)) := by gcongr
      _ = _ := by ring
  change ((∑ x ∈ I, |f x|) / (Q*J.card))^2 ≤ _
  rw [div_pow, div_le_iff₀ (by positivity)]
  have he : (1 + 2 * (2:ℝ)^d * (subspaceFinset H).card) / (J.card:ℝ) *
      (Q * J.card)^2 = Q^2 * J.card * (1 + 2 * (M:ℝ)) := by
    simp only [M, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
  rwa [he]

end Weyl

section Physical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
variable {P : K[X]} [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
variable [Module (ZMod 2) (AdjoinRoot P)]

/-- A simple pivot contributes its genuine residue sign and is zero at a pole. -/
noncomputable def pivotSign (D P E : K[X]) : ℝ :=
  primePoleMask P E *
    (Char2Chowla.Part1.signZ2 (simpleLocalPhase P
      (∏ Q ∈ (irredSuppK D).erase P, crtFactor2K D Q) E) : ℝ)

private theorem sign_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    (∏ i ∈ s, (Char2Chowla.Part1.signZ2 (f i) : ℝ)) =
      (Char2Chowla.Part1.signZ2 (∑ i ∈ s, f i) : ℝ) := by
  induction s using Finset.induction_on with
  | empty => simp [Char2Chowla.Part1.signZ2]
  | insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,ih,Char2Chowla.Part1.signZ2_add,Int.cast_mul]

omit [Fintype K] [CharP K 2] [Fintype (AdjoinRoot P)] [Module (ZMod 2) (AdjoinRoot P)] in
private theorem eval_offset (e b : AdjoinRoot P) (c : ℕ → AdjoinRoot P) (d : ℕ)
    (x : AdjoinRoot P) : (linearizedRow d e b c).eval x = e + driverIncrement d b c x := by
  simp only [linearizedRow,driverIncrement,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
    eval_add,eval_mul,eval_C,eval_X,eval_pow,eval_finsetSum]
  abel

omit [Fintype K] [CharP K 2] [Module (ZMod 2) (AdjoinRoot P)] in
private theorem sqrt_add (x y : AdjoinRoot P) : sqrtK (x+y) = sqrtK x+sqrtK y := by
  apply (scaled_square_injective (s := (1 : AdjoinRoot P)) one_ne_zero)
  simp only [one_mul,CharTwo.add_sq,sq_sqrtK]

/-- A fixed collision-free cube has the physical incomplete Weyl bound.
The lift functions prescribe only residues; neither a choice of polynomial
representatives nor a cubic formula is postulated on the rows. -/
theorem actual_fixed_cube_abs_sq {d : ℕ} (hd : 0 < d) {ι : Type*}
    (s : Finset ι) (S Q B F U R D : K[X]) (c : Fin d → K[X]) (Z : ι → K[X])
    (V H : Submodule (ZMod 2) (AdjoinRoot P)) (T J : AdjoinRoot P → K[X])
    (hDm : D.Monic) (hPsq : P ∈ irredSuppK (sqfreePartK D)) (hPm : P.Monic)
    (hT : ∀ x, AdjoinRoot.mk P (T x) = x) (hJ : ∀ u, AdjoinRoot.mk P (J u) = u^2)
    (hS : ¬P ∣ S*Q*R) (hDloc : dLocalK P D ≠ 0)
    (hQ : ¬P ∣ Q) (hR : ¬P ∣ R) (hc : ¬P ∣ c ⟨d-1,by omega⟩)
    (hδ : let δ := fun i => sqrtK (driverIncrement d (AdjoinRoot.mk P (S*Q*R))
        (residueRowCoeff (AdjoinRoot.mk P) Q R c) (AdjoinRoot.mk P (Z i)))
      s.image δ = subspaceFinset H ∧ Set.InjOn δ ↑s) :
    let E := fun (x u : AdjoinRoot P) i => split0K (linearized 1 (S^2*Q) B c
      (F+Q*(U+R*(T x+Z i+P*J u))^2))
    ((∑ x : AdjoinRoot P, |∑ u ∈ subspaceFinset V, ∏ i ∈ s, pivotSign D P (E x u i)|) /
      ((Fintype.card (AdjoinRoot P) : ℝ) * (subspaceFinset V).card))^2 ≤
      (1+2*(2:ℝ)^d*(subspaceFinset H).card)/(subspaceFinset V).card := by
  classical
  intro E
  let φ := AdjoinRoot.mk P
  let e := φ (split0K (linearized 1 (S^2*Q) B c (F+Q*U^2)))
  let b := φ (S*Q*R)
  let C := residueRowCoeff φ Q R c
  let η := fun x => sqrtK ((linearizedRow d e b C).eval x)
  let δ := fun i => sqrtK (driverIncrement d b C (φ (Z i)))
  let E₀ := fun (x : AdjoinRoot P) i => split0K (linearized 1 (S^2*Q) B c
    (F+Q*(U+R*(T x+Z i))^2))
  let a := pivotSlope P (S*Q*R)
  let k := a^3/(dLocalK P D)^2
  have hk : k ≠ 0 := div_ne_zero (pow_ne_zero _ (pivotSlope_ne_zero (pivot_not_dvd_derivative (P := P)) hS))
    (pow_ne_zero _ hDloc)
  have hC : C (d-1) ≠ 0 := residueRowCoeff_top_ne_zero hd φ Q R c
    (fun h => hQ (AdjoinRoot.mk_eq_zero.mp h)) (fun h => hR (AdjoinRoot.mk_eq_zero.mp h))
    (fun h => hc (AdjoinRoot.mk_eq_zero.mp h))
  have hη (x : AdjoinRoot P) (i : ι) : etaLocalK P (E₀ x i) = η x+δ i := by
    rw [← sqrtK_sq (etaLocalK P (E₀ x i)),etaLocalK_sq]
    change sqrtK (φ (E₀ x i)) = η x+δ i
    have ht : φ (T x) = x := hT x
    have htz : φ (T x+Z i) = x+φ (Z i) := by rw [map_add,ht]
    rw [even_fiber_eval_linearizedRow,htz,eval_offset]
    change sqrtK (e+driverIncrement d b C (x+φ (Z i))) = _
    have ha : driverIncrement d b C (x+φ (Z i)) =
        driverIncrement d b C x+driverIncrement d b C (φ (Z i)) := map_add _ _ _
    calc
      _ = sqrtK (e+driverIncrement d b C x)+δ i := by
        rw [ha,←add_assoc]
        exact sqrt_add _ _
      _ = _ := by unfold η; rw [eval_offset]
  have hgood (x : AdjoinRoot P) : x ∈ goodRows H η ↔ ∀ i ∈ s, ¬P ∣ E₀ x i := by
    simp only [goodRows,mem_filter,mem_univ,true_and,← AdjoinRoot.mk_eq_zero,
      ← etaLocalK_sq,pow_ne_zero_iff (by decide : (2:ℕ) ≠ 0),hη]
    rw [← mem_subspaceFinset,← hδ.1]
    simp only [mem_image,not_exists,not_and]
    apply forall_congr'
    intro i
    apply imp_congr_right
    intro _
    exact not_congr (CharTwo.add_eq_zero.trans eq_comm).symm
  have hmask (x u : AdjoinRoot P) (i : ι) :
      primePoleMask P (E x u i) = primePoleMask P (E₀ x i) := by
    unfold E E₀
    rw [show U+R*(T x+Z i+P*J u) = (U+R*(T x+Z i))+R*(P*J u) by ring]
    exact actual_prime_mask_invariant S Q B F _ R P (P*J u) c (dvd_mul_right _ _)
  have hphase (x : AdjoinRoot P) (hx : x ∈ goodRows H η) :
      ∃ b₂ b₁ b₀ : AdjoinRoot P, ∀ u,
        (∏ i ∈ s, pivotSign D P (E x u i)) =
          (Char2Chowla.Part2.signZ2
            (trEF2 P ((k*(poleLead H 1 (η x)))*u^3+b₂*u^2+b₁*u+b₀)) : ℝ) := by
    obtain ⟨b₂,b₁,b₀,hh⟩ := even_fiber_pivot_trace_polynomial s S Q B F R D
      (fun i => U+R*(T x+Z i)) c J hDm hPsq hPm hJ ((hgood x).mp hx)
    refine ⟨b₂,b₁,b₀,fun u => ?_⟩
    have he (i : ι) : U+R*(T x+Z i+P*J u) = U+R*(T x+Z i)+R*P*J u := by ring
    have hs : (∑ i ∈ s, (etaLocalK P (E₀ x i))⁻¹) = (poleLead H 1 (η x)) := by
      simp_rw [hη]
      have hδ' : s.image δ = subspaceFinset H ∧ Set.InjOn δ ↑s := hδ
      calc
        _ = ∑ h ∈ subspaceFinset H, (η x + h)⁻¹ := by
          rw [← hδ'.1, Finset.sum_image hδ'.2]
        _ = _ := by
          simp [poleLead]
    calc
      _ = ∏ i ∈ s, (Char2Chowla.Part1.signZ2 (simpleLocalPhase P
          (∏ Q ∈ (irredSuppK D).erase P, crtFactor2K D Q) (E x u i)) : ℝ) := by
        apply prod_congr rfl
        intro i hi
        rw [pivotSign,hmask]
        simp [primePoleMask,(hgood x).mp hx i hi]
      _ = _ := by
        rw [sign_sum]
        have hp := hh u
        change (∑ i ∈ s, simpleLocalPhase P _ (split0K
          (linearized 1 (S^2*Q) B c (F+Q*(U+R*(T x+Z i)+R*P*J u)^2)))) =
          trEF2 P ((k*(∑ i ∈ s, (etaLocalK P (E₀ x i))⁻¹))*u^3+b₂*u^2+b₁*u+b₀) at hp
        simp_rw [← he] at hp
        rw [hp,hs]
        rfl
  have hzero (x : AdjoinRoot P) (hx : x ∉ goodRows H η) (u : AdjoinRoot P) :
      (∏ i ∈ s, pivotSign D P (E x u i)) = 0 := by
    rw [hgood] at hx
    push Not at hx
    obtain ⟨i,hi,hbad⟩ := hx
    exact prod_eq_zero hi (by rw [pivotSign,hmask]; simp [primePoleMask,hbad])
  have hall (x : AdjoinRoot P) : ∃ b₂ b₁ b₀ : AdjoinRoot P, ∀ u,
      (∏ i ∈ s, pivotSign D P (E x u i)) = if x ∈ goodRows H η then
        (Char2Chowla.Part2.signZ2
          (trEF2 P ((k*(poleLead H 1 (η x)))*u^3+b₂*u^2+b₁*u+b₀)) : ℝ) else 0 := by
    by_cases hx : x ∈ goodRows H η
    · obtain ⟨b₂,b₁,b₀,hh⟩ := hphase x hx
      exact ⟨b₂,b₁,b₀,fun u => by simpa only [ite_eq_left hx] using hh u⟩
    · exact ⟨0,0,0,fun u => by simpa only [ite_eq_right hx] using hzero x hx u⟩
  choose b₂ b₁ b₀ hh using hall
  have hsum : (∑ x : AdjoinRoot P, |∑ u ∈ subspaceFinset V, ∏ i ∈ s, pivotSign D P (E x u i)|) =
      ∑ x ∈ goodRows H η, |∑ u ∈ subspaceFinset V, (Char2Chowla.Part2.signZ2
        (trEF2 P ((k*(poleLead H 1 (η x)))*u^3+b₂ x*u^2+b₁ x*u+b₀ x)) : ℝ)| := by
    unfold goodRows
    rw [sum_filter]
    apply sum_congr rfl
    intro x _
    by_cases hx : x ∈ goodRows H η
    · have hx' : η x ∉ H := (mem_filter.mp hx).2
      simp only [hh,ite_eq_left hx,ite_eq_left hx']
    · have hx' : ¬ η x ∉ H := fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩)
      simp only [hh,ite_eq_right hx,ite_eq_right hx',sum_const_zero,abs_zero]
  rw [hsum]
  exact index_incomplete_weyl_abs_sq (trEF2 P) (trEF2_ne_zero P hPm) (trEF2_sq P hPm)
    V H one_ne_zero hd e b C hC (fun z => k*z) (fun _ _ => mul_left_cancel₀ hk) b₂ b₁ b₀

end Physical

section Offsets

variable {E : Type*} [Field E] [Fintype E] [CharP E 2] [Module (ZMod 2) E]
variable {ι : Type*} [Fintype ι]

/-- Subset sums map to a real additive subspace. Collision freedom gives its
exact size, not a bound by the number of ordered pairs of vertices. -/
theorem subset_sum_offset_subspace (g : ι → E) (A : E →+ E)
    (hinj : Function.Injective (fun s : Finset ι => A (∑ i ∈ s, g i))) :
    ∃ H : Submodule (ZMod 2) E,
      univ.image (fun s : Finset ι => A (∑ i ∈ s, g i)) =
        subspaceFinset H ∧ (subspaceFinset H).card = 2^Fintype.card ι := by
  classical
  let f := fun s : Finset ι => A (∑ i ∈ s, g i)
  let G : AddSubgroup E :=
    { carrier := Set.range f
      zero_mem' := ⟨∅,by simp [f]⟩
      add_mem' := by
        rintro _ _ ⟨s,rfl⟩ ⟨t,rfl⟩
        refine ⟨symmDiff s t,?_⟩
        change A (∑ i ∈ symmDiff s t,g i) = A (∑ i ∈ s,g i) + A (∑ i ∈ t,g i)
        rw [←map_add]
        congr 1
        have hdis : Disjoint (s\t) (t\s) := by
          rw [disjoint_left]
          intro i hs ht
          exact (mem_sdiff.mp hs).2 (mem_sdiff.mp ht).1
        have hs := Finset.sum_sdiff (f := g) (inter_subset_left : s∩t ⊆ s)
        have ht := Finset.sum_sdiff (f := g) (inter_subset_right : s∩t ⊆ t)
        rw [show s\(s∩t)=s\t by ext; simp] at hs
        rw [show t\(s∩t)=t\s by ext; simp [and_comm]] at ht
        rw [Finset.symmDiff_def,Finset.sum_union hdis,←hs,←ht]
        linear_combination -(CharTwo.add_self_eq_zero (∑ i ∈ s∩t, g i))
      neg_mem' := by
        rintro _ ⟨s,rfl⟩
        exact ⟨s, (neg_eq_of_add_eq_zero_left (CharTwo.add_self_eq_zero (f s))).symm⟩ }
  let H := AddSubgroup.toZModSubmodule 2 G
  have he : univ.image f = subspaceFinset H := by
    ext x
    rw [mem_subspaceFinset]
    change x ∈ univ.image f ↔ x ∈ Set.range f
    simp [Set.mem_range]
  refine ⟨H,he,?_⟩
  rw [← he,Finset.card_image_of_injective _ hinj,card_univ,Fintype.card_finset]

end Offsets

section PhysicalOffsets

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
variable {P : K[X]} [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
variable [Module (ZMod 2) (AdjoinRoot P)]

omit [Fintype K] [CharP K 2] in
/-- The cube's square-root pole offsets are the image of subset sums under
the actual additive residue increment. -/
theorem actual_offset_subspace {d : ℕ} {ι : Type*} [Fintype ι] (z : ι → K[X])
    (S Q R : K[X]) (c : Fin d → K[X])
    (hinj : Function.Injective (fun s : Finset ι =>
      driverIncrement d (AdjoinRoot.mk P (S*Q*R))
        (residueRowCoeff (AdjoinRoot.mk P) Q R c) (∑ i ∈ s, AdjoinRoot.mk P (z i)))) :
    ∃ H : Submodule (ZMod 2) (AdjoinRoot P),
      (univ.image (fun s : Finset ι => sqrtK (driverIncrement d (AdjoinRoot.mk P (S*Q*R))
        (residueRowCoeff (AdjoinRoot.mk P) Q R c) (AdjoinRoot.mk P (∑ i ∈ s, z i)))) =
      subspaceFinset H) ∧ (subspaceFinset H).card = 2^Fintype.card ι := by
  classical
  let r : AdjoinRoot P →+ AdjoinRoot P :=
    ⟨⟨sqrtK, sqrtK.map_zero⟩,sqrt_add⟩
  let A := driverIncrement d (AdjoinRoot.mk P (S*Q*R)) (residueRowCoeff (AdjoinRoot.mk P) Q R c)
  obtain ⟨H,hH,hcard⟩ := subset_sum_offset_subspace (fun i => AdjoinRoot.mk P (z i)) (r.comp A)
    (fun x y h => hinj (sqrtK_injective h))
  change univ.image (fun s : Finset ι => sqrtK (A (∑ i ∈ s, AdjoinRoot.mk P (z i)))) =
    subspaceFinset H at hH
  exact ⟨H, by simpa only [map_sum (AdjoinRoot.mk P),A] using hH,hcard⟩

omit [Module (ZMod 2) (AdjoinRoot P)] in
/-- Changing only the lift of the quotient coordinate leaves the physical
pivot sign unchanged. -/
theorem actual_quotient_lift_eq {d : ℕ} (S Q B F U R D W W' : K[X]) (c : Fin d → K[X])
    (hDm : D.Monic) (hPsq : P ∈ irredSuppK (sqfreePartK D)) (hPm : P.Monic)
    (hW : AdjoinRoot.mk P W' = AdjoinRoot.mk P W) :
    pivotSign D P (split0K (linearized 1 (S^2*Q) B c (F+Q*(U+R*P*W')^2))) =
      pivotSign D P (split0K (linearized 1 (S^2*Q) B c (F+Q*(U+R*P*W)^2))) := by
  obtain ⟨w, hw⟩ : P ∣ W'-W := by rw [← AdjoinRoot.mk_eq_zero,map_sub,hW,sub_self]
  let E := split0K (linearized 1 (S^2*Q) B c (F+Q*(U+R*P*W)^2))
  let E' := split0K (linearized 1 (S^2*Q) B c (F+Q*(U+R*P*W')^2))
  have hh := even_fiber_pivot_shift S Q B F (U+R*P*W) R P (P*w) c
  rw [show U+R*P*W+R*P*(P*w)=U+R*P*W' by linear_combination -(R*P)*hw] at hh
  have h₂ : P^2 ∣ E'-E := by
    have h := dvd_add hh (show P^2 ∣ P*(S*Q*R*(P*w)) by
      exact ⟨S*Q*R*w,by ring⟩)
    rwa [sub_add_cancel] at h
  have hm := primePoleMask_congr (dvd_trans (dvd_pow_self P (by decide : 2 ≠ 0)) h₂)
  have hcoords := pivot_coordinates (H := 0) (by simpa : P^2 ∣ E'-E-P*0)
  have hp : P ∣ E' ↔ P ∣ E := by
    rw [← AdjoinRoot.mk_eq_zero,← AdjoinRoot.mk_eq_zero,← etaLocalK_sq,← etaLocalK_sq,hcoords.1]
  change pivotSign D P E' = pivotSign D P E
  by_cases h : P ∣ E
  · simp [pivotSign,primePoleMask,h,hp.mpr h]
  · rw [pivotSign,pivotSign,hm, simple_local_phase_pure_cube hDm hPsq hPm (hp.not.mpr h),
      simple_local_phase_pure_cube hDm hPsq hPm h,hcoords.1,hcoords.2]
    simp

end PhysicalOffsets

section BoxCoordinates

open Char2Chowla.Part27b1A Char2Chowla.Part27b2A
open SuperPolyChar2.Part32a SuperPolyChar2.Part33a

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
variable {P : K[X]} [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
variable [Module (ZMod 2) (AdjoinRoot P)]

attribute [local instance] SuperPolyChar2.Part51PivotBoxes.boxFintype

omit [Fintype K] [CharP K 2] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
  [Module (ZMod 2) (AdjoinRoot P)] in
/-- The full remainder box gives each residue once. -/
noncomputable def fullResidueEquiv (hPm : P.Monic) : degreeLT K P.natDegree ≃ AdjoinRoot P :=
  Equiv.ofBijective (fun x => AdjoinRoot.mk P x.1)
    ⟨by
       intro x y h
       exact pivotProjection_injective (1 : K[X]) hPm (isCoprime_one_left) le_rfl
         (a₁ := x) (a₂ := y) (by simpa [pivotProjection] using h),
     by
       intro x
       obtain ⟨y,rfl⟩ := AdjoinRoot.mk_surjective x
       refine ⟨⟨y %ₘ P,modByMonic_mem_degreeLTK hPm y⟩,?_⟩
       change AdjoinRoot.mk P (y %ₘ P) = AdjoinRoot.mk P y
       conv_rhs => rw [← modByMonic_add_div y P]
       rw [map_add,map_mul,AdjoinRoot.mk_self,zero_mul,add_zero]⟩

omit [CharP K 2] in
/-- Square-root residues of a short quotient box form a subspace of the
exact size of the quotient box. -/
theorem shortBox_residue_subspace (hPm : P.Monic) {n : ℕ} (hn : n ≤ P.natDegree) :
    ∃ V : Submodule (ZMod 2) (AdjoinRoot P),
      (univ.image (fun u : degreeLT K n => sqrtK (AdjoinRoot.mk P u.1))) = subspaceFinset V ∧
      (subspaceFinset V).card = qK K^n := by
  classical
  let f : degreeLT K n →+ AdjoinRoot P :=
    { toFun := fun u => sqrtK (AdjoinRoot.mk P u.1)
      map_zero' := by simp
      map_add' := fun x y => by
        change sqrtK (AdjoinRoot.mk P (x.1+y.1)) = _
        rw [map_add,sqrt_add] }
  let V := AddSubgroup.toZModSubmodule 2 f.range
  have hV : univ.image f = subspaceFinset V := by
    ext x
    rw [mem_subspaceFinset]
    change x ∈ univ.image f ↔ x ∈ AddMonoidHom.range f
    simp [AddMonoidHom.mem_range]
  have hinj : Function.Injective f := by
    intro x y h
    have ht := sqrtK_injective h
    exact pivotProjection_injective (1 : K[X]) hPm isCoprime_one_left hn
      (a₁ := x) (a₂ := y) (by simpa [pivotProjection,f] using ht)
  exact ⟨V,hV,by rw [← hV,Finset.card_image_of_injective _ hinj,card_univ,card_degreeLTK]⟩

end BoxCoordinates

section PolynomialBox

open Char2Chowla.Part27b1A Char2Chowla.Part27b2A
open SuperPolyChar2.Part32a SuperPolyChar2.Part33a

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
variable {P : K[X]} [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
variable [Module (ZMod 2) (AdjoinRoot P)]

attribute [local instance] SuperPolyChar2.Part51PivotBoxes.boxFintype

/-- Fixed, collision-free cube estimate directly on the physical polynomial
box, for any width containing the full remainder box. -/
theorem actual_fixed_cube_box_sq {d n : ℕ} (hd : 0 < d) {ι : Type*} [Fintype ι]
    (S Q B F U R D : K[X]) (c : Fin d → K[X]) (z : ι → K[X])
    (hDm : D.Monic) (hPsq : P ∈ irredSuppK (sqfreePartK D)) (hPm : P.Monic)
    (hn : P.natDegree ≤ n) (hS : ¬P ∣ S*Q*R) (hDloc : dLocalK P D ≠ 0)
    (hQ : ¬P ∣ Q) (hR : ¬P ∣ R) (hc : ¬P ∣ c ⟨d-1,by omega⟩)
    (hinj : Function.Injective (fun s : Finset ι =>
      driverIncrement d (AdjoinRoot.mk P (S*Q*R))
        (residueRowCoeff (AdjoinRoot.mk P) Q R c) (∑ i ∈ s, AdjoinRoot.mk P (z i)))) :
    ((∑ w : degreeLT K n, ∏ s : Finset ι, pivotSign D P (split0K (linearized 1 (S^2*Q) B c
      (F+Q*(U+R*(w.1+∑ i ∈ s,z i))^2)))) / (Fintype.card (degreeLT K n) : ℝ))^2 ≤
      (1+2*(2:ℝ)^d*(2:ℝ)^Fintype.card ι)/(qK K : ℝ)^min (n-P.natDegree) P.natDegree := by
  classical
  let e := fullResidueEquiv (K := K) (P := P) hPm
  let T : AdjoinRoot P → K[X] := fun x => (e.symm x).1
  let J : AdjoinRoot P → K[X] := fun u => T (u^2)
  have hT (x : AdjoinRoot P) : AdjoinRoot.mk P (T x) = x := e.apply_symm_apply x
  have hJ (u : AdjoinRoot P) : AdjoinRoot.mk P (J u) = u^2 := hT _
  let m := n-P.natDegree
  let l := min m P.natDegree
  obtain ⟨V,hV,hVcard⟩ := shortBox_residue_subspace (K := K) hPm (n := l) (Nat.min_le_right ..)
  obtain ⟨H,hH,hHcard⟩ := actual_offset_subspace z S Q R c hinj
  let Z := fun s : Finset ι => ∑ i ∈ s,z i
  let g := fun x u : AdjoinRoot P => ∏ s : Finset ι, pivotSign D P (split0K
    (linearized 1 (S^2*Q) B c (F+Q*(U+R*(T x+Z s+P*J u))^2)))
  have hW := actual_fixed_cube_abs_sq hd univ S Q B F U R D c Z V H T J hDm hPsq hPm hT hJ
    hS hDloc hQ hR hc ⟨hH,fun x _ y _ hx => hinj (sqrtK_injective (by simpa only [Z,map_sum] using hx))⟩
  change ((∑ x : AdjoinRoot P, |∑ u ∈ subspaceFinset V, g x u|) /
    ((Fintype.card (AdjoinRoot P) : ℝ)*(subspaceFinset V).card))^2 ≤ _ at hW
  let f (w : K[X]) : ℝ := ∏ s : Finset ι, pivotSign D P
    (split0K (linearized 1 (S^2*Q) B c (F+Q*(U+R*(w+Z s))^2)))
  have hfg (x : AdjoinRoot P) (v : K[X]) : f (T x+P*v) = g x (sqrtK (AdjoinRoot.mk P v)) := by
    apply prod_congr rfl
    intro s _
    rw [show U+R*(T x+P*v+Z s) = U+R*(T x+Z s)+R*P*v by ring,
      show U+R*(T x+Z s+P*J (sqrtK (AdjoinRoot.mk P v))) =
        U+R*(T x+Z s)+R*P*J (sqrtK (AdjoinRoot.mk P v)) by ring]
    exact actual_quotient_lift_eq S Q B F (U+R*(T x+Z s)) R D
      (J (sqrtK (AdjoinRoot.mk P v))) v c hDm hPsq hPm (by rw [hJ,sq_sqrtK])
  have hinjV : Function.Injective (fun u : degreeLT K l => sqrtK (AdjoinRoot.mk P u.1)) := by
    intro x y h
    exact pivotProjection_injective (1 : K[X]) hPm isCoprime_one_left (Nat.min_le_right ..)
      (a₁ := x) (a₂ := y) (by simpa [pivotProjection] using sqrtK_injective h)
  have hrow (x : AdjoinRoot P) : (∑ v : degreeLT K m, f (T x+P*v.1)) =
      (qK K : ℝ)^(m-P.natDegree) * ∑ u ∈ subspaceFinset V, g x u := by
    simp_rw [hfg]
    have hp := pivotProjection_sum (1 : K[X]) hPm m (fun a => g x (sqrtK a))
    simp only [pivotProjection,one_mul] at hp
    rw [hp,← hV,sum_image (fun a _ b _ h => hinjV h),nsmul_eq_mul,Nat.cast_pow]
  have hsum : (∑ w : degreeLT K n, f w.1) = (qK K : ℝ)^(m-P.natDegree) *
      ∑ x : AdjoinRoot P, ∑ u ∈ subspaceFinset V,g x u := by
    rw [quotientBox_sum hPm, min_eq_right hn, mul_sum]
    apply Fintype.sum_equiv e
    intro r
    have ht : T (e r) = r.1 := congrArg Subtype.val (e.symm_apply_apply r)
    rw [← hrow,ht]
  have hcard : (Fintype.card (degreeLT K n) : ℝ) =
      (qK K : ℝ)^(m-P.natDegree) * ((Fintype.card (AdjoinRoot P) : ℝ)*(subspaceFinset V).card) := by
    have he : Fintype.card (AdjoinRoot P) = qK K^P.natDegree := by
      rw [← Fintype.card_congr e, card_degreeLTK]
    rw [card_degreeLTK,he,hVcard]
    push_cast
    rw [← pow_add,← pow_add]
    congr 1
    dsimp [l,m]
    omega
  change (((∑ w : degreeLT K n, f w.1) / (Fintype.card (degreeLT K n) : ℝ))^2 ≤ _)
  rw [hsum,hcard,mul_div_mul_left _ _ (by exact pow_ne_zero _ (by exact_mod_cast qK_pos.ne'))]
  rw [← sq_abs,abs_div,abs_of_nonneg (by positivity : 0 ≤
    (Fintype.card (AdjoinRoot P) : ℝ)*(subspaceFinset V).card)]
  have hle := div_le_div_of_nonneg_right
    (Finset.abs_sum_le_sum_abs (s := (univ : Finset (AdjoinRoot P)))
      (f := fun x => ∑ u ∈ subspaceFinset V,g x u))
    (by positivity : 0 ≤ (Fintype.card (AdjoinRoot P) : ℝ)*(subspaceFinset V).card)
  refine (pow_le_pow_left₀ (by positivity) hle _).trans ?_
  simpa only [hHcard,hVcard,Nat.cast_pow,Nat.cast_ofNat,l,m] using hW

end PolynomialBox

section AveragedCube

open Char2Chowla.Part27b1A Char2Chowla.Part27b2A
open SuperPolyChar2.Part32a SuperPolyChar2.Part33a

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
variable {P : K[X]} [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
variable [Module (ZMod 2) (AdjoinRoot P)]

attribute [local instance] SuperPolyChar2.Part51PivotBoxes.boxFintype

/-- True post-pivot cube moment for independent polynomial shift boxes:
discard the collision tuples, and apply the actual Weyl estimate to every
remaining cube. -/
theorem actual_cube_box_average_le {d n L : ℕ} (hd : 0 < d) {ι : Type*} [Fintype ι]
    (width : ι → ℕ) (M : ι → K[X]) (hM : ∀ i, IsCoprime (M i) P)
    (hw : ∀ i, L ≤ width i) (hPL : L ≤ P.natDegree) (hn : P.natDegree+L ≤ n)
    (S Q B F U R D : K[X]) (c : Fin d → K[X])
    (hDm : D.Monic) (hPsq : P ∈ irredSuppK (sqfreePartK D)) (hPm : P.Monic)
    (hS : ¬P ∣ S*Q*R) (hDloc : dLocalK P D ≠ 0)
    (hQ : ¬P ∣ Q) (hR : ¬P ∣ R) (hc : ¬P ∣ c ⟨d-1,by omega⟩) :
    let G (w : ∀ i, degreeLT K (width i)) (x : K[X]) :=
      ∏ s : Finset ι, pivotSign D P (split0K (linearized 1 (S^2*Q) B c
        (F+Q*(U+R*(x+∑ i ∈ s,M i*(w i).1))^2)))
    (∑ w, |(∑ x : degreeLT K n, G w x.1)/(Fintype.card (degreeLT K n) : ℝ)|) /
      (Fintype.card (∀ i, degreeLT K (width i)) : ℝ) ≤
      (2:ℝ)^d*2^Fintype.card ι/(qK K : ℝ)^L +
        Real.sqrt ((1+2*(2:ℝ)^d*2^Fintype.card ι)/(qK K : ℝ)^L) := by
  classical
  intro G
  let A := (fun i => degreeLT K (width i))
  let Z (w : ∀ i, A i) (i : ι) := M i*(w i).1
  let a := driverIncrement d (AdjoinRoot.mk P (S*Q*R)) (residueRowCoeff (AdjoinRoot.mk P) Q R c)
  let f (w : ∀ i, A i) := |(∑ x : degreeLT K n, G w x.1)/(Fintype.card (degreeLT K n) : ℝ)|
  let p (w : ∀ i, A i) (s : Finset ι) := etaLocalK P (split0K
    (linearized 1 (S^2*Q) B c (F+Q*(U+R*(∑ i ∈ s,Z w i))^2)))
  let bad := univ.filter (fun w : ∀ i, A i => ∃ s t, s≠t ∧ p w s=p w t)
  let W := Real.sqrt ((1+2*(2:ℝ)^d*2^Fintype.card ι)/(qK K : ℝ)^L)
  have hq : (0:ℝ) < (qK K : ℝ) := by exact_mod_cast (qK_pos (K := K))
  have hq1 : (1:ℝ) ≤ (qK K : ℝ) := by exact_mod_cast (qK_pos (K := K))
  have hW0 : 0 ≤ W := Real.sqrt_nonneg _
  have hbad := actual_cube_pole_collisions hd hPL hPm width hw M hM S Q B F U R c hQ hR hc
  change bad.card * qK K^L ≤ _ at hbad
  have hbad' : (bad.card : ℝ)*(qK K:ℝ)^L ≤
      (2:ℝ)^d*2^Fintype.card ι*(Fintype.card (∀ i, A i) : ℝ) := by
    refine (show (bad.card : ℝ)*(qK K:ℝ)^L ≤
      (((2^(Fintype.card ι)-1)*2^d*Fintype.card (∀ i, A i) : ℕ) : ℝ) from
        by exact_mod_cast hbad).trans ?_
    norm_cast
    calc
      _ ≤ 2^Fintype.card ι*2^d*Fintype.card (∀ i, A i) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.sub_le ..))
      _ = _ := by ring
  have htriv (w : ∀ i, A i) : f w ≤ 1 := by
    have hc0 : (0:ℝ) < Fintype.card (degreeLT K n) := by exact_mod_cast Fintype.card_pos
    dsimp only [f]
    rw [abs_div,abs_of_pos hc0,div_le_one hc0]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
        _ ≤ ∑ _x : degreeLT K n, (1:ℝ) := by
          apply sum_le_sum
          intro x _
          dsimp only [G]
          rw [abs_prod]
          apply prod_le_one₀ (fun _ _ => abs_nonneg _)
          intro s _
          unfold pivotSign
          rw [abs_mul,← Int.cast_abs,abs_signZ2_K,Int.cast_one,mul_one]
          exact primePoleMask_abs_le _ _
        _ = _ := by simp
  have hgood (w : ∀ i, A i) (hb : w ∉ bad) : f w ≤ W := by
    have hrow (s : Finset ι) : p w s = sqrtK
        ((AdjoinRoot.mk P) (split0K (linearized 1 (S^2*Q) B c (F+Q*U^2))) +
          a (∑ i ∈ s, AdjoinRoot.mk P (Z w i))) := by
      rw [←sqrtK_sq (p w s)]
      dsimp only [p]
      rw [etaLocalK_sq,even_fiber_eval_linearizedRow,eval_offset,map_sum]
    have hi : Function.Injective (fun s : Finset ι => a (∑ i ∈ s, AdjoinRoot.mk P (Z w i))) := by
      intro s t h
      change a (∑ i ∈ s, AdjoinRoot.mk P (Z w i)) = a (∑ i ∈ t, AdjoinRoot.mk P (Z w i)) at h
      by_contra hst
      apply hb
      exact mem_filter.mpr ⟨mem_univ _,s,t,hst,by rw [hrow,hrow,h]⟩
    have hs := actual_fixed_cube_box_sq hd S Q B F U R D c (Z w) hDm hPsq hPm
      (by omega : P.natDegree ≤ n) hS hDloc hQ hR hc hi
    have hL : L ≤ min (n-P.natDegree) P.natDegree := by omega
    have hden := pow_le_pow_right₀ hq1 hL
    have hWsq : W^2 = (1+2*(2:ℝ)^d*2^Fintype.card ι)/(qK K : ℝ)^L := Real.sq_sqrt (by positivity)
    have hf2 : (f w)^2 ≤ W^2 := by
      rw [hWsq]
      refine (by simpa only [f,G,Z,sq_abs] using hs : _ ≤ _).trans ?_
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    exact nonneg_le_nonneg_of_sq_le_sq hW0 (by simpa only [pow_two] using hf2)
  have hsum : (∑ w : ∀ i, A i, f w) ≤ (bad.card:ℝ) + (Fintype.card (∀ i, A i) : ℝ)*W := by
    calc
      _ ≤ ∑ w : ∀ i, A i, ((if w ∈ bad then 1 else 0 : ℝ)+W) := by
        apply sum_le_sum
        intro w _
        by_cases hb : w ∈ bad
        · simpa only [ite_eq_left hb] using (htriv w).trans (le_add_of_nonneg_right hW0)
        · simpa only [ite_eq_right hb,zero_add] using hgood w hb
      _ = _ := by rw [sum_add_distrib,← sum_filter]; simp
  have hcard : (0:ℝ) < Fintype.card (∀ i, A i) := by exact_mod_cast Fintype.card_pos
  change (∑ w : ∀ i, A i, f w) / _ ≤ _
  rw [div_le_iff₀ hcard,add_mul]
  have herr : (bad.card : ℝ) ≤
      ((2:ℝ)^d*2^Fintype.card ι/(qK K : ℝ)^L)*(Fintype.card (∀ i, A i) : ℝ) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact hbad'
  exact hsum.trans (add_le_add herr (le_of_eq (mul_comm _ W)))

end AveragedCube

end SuperPolyChar2.Part51PivotMoment
