import SuperPolyChar2.Part51Pivot
import SuperPolyChar2.Part33aSelberg1DApModQ
import SuperPolyChar2.Part51Weyl

/-! Exact polynomial quotient boxes and the simple-pivot collision count. -/

namespace SuperPolyChar2.Part51PivotBoxes

open Finset Polynomial
open Char2Chowla.Part27a1 Char2Chowla.Part27b1A Char2Chowla.Part27b2A Char2Chowla.Part27a3A
open SuperPolyChar2.Part32a SuperPolyChar2.Part33a SuperPolyChar2.Part51Weyl
open scoped Classical

variable {K : Type*} [Field K] [Fintype K]
noncomputable local instance boxFintype (n : ℕ) : Fintype (degreeLT K n) :=
  fintypeDegreeLTK K n

omit [Fintype K] in
private theorem degreeLT_mono_mem {x : K[X]} {m n : ℕ} (h : m ≤ n)
    (hx : x ∈ degreeLT K m) : x ∈ degreeLT K n :=
  Polynomial.mem_degreeLT.mpr ((Polynomial.mem_degreeLT.mp hx).trans_le
    (WithBot.coe_le_coe.mpr h))

/-- An exact quotient split, including the regime in which the quotient
box is zero. The first coordinate has width min(n,deg P). -/
noncomputable def quotientBox (P : K[X]) (hP : P.Monic) (n : ℕ) :
    degreeLT K n ≃ (degreeLT K (min n P.natDegree) × degreeLT K (n-P.natDegree)) where
  toFun x :=
    (⟨x.1 %ₘ P, by
        by_cases h : P.natDegree ≤ n
        · rw [min_eq_right h]
          exact modByMonic_mem_degreeLTK hP x.1
        · rw [min_eq_left (by omega)]
          rw [modByMonic_eq_self_of_mem_degreeLTK hP (degreeLT_mono_mem (by omega) x.2)]
          exact x.2⟩,
      ⟨x.1 /ₘ P, divByMonic_mem_degreeLTK_33a hP x.2⟩)
  invFun x := ⟨x.1.1 + P*x.2.1, add_mem (degreeLT_mono_mem (Nat.min_le_left ..) x.1.2) (by
    rw [Polynomial.mem_degreeLT]
    by_cases hz : x.2.1 = 0
    · simp [hz]
    · have hd := natDegree_lt_of_mem_degreeLTK x.2.2 hz
      rw [Polynomial.degree_eq_natDegree (mul_ne_zero hP.ne_zero hz),
        Polynomial.natDegree_mul hP.ne_zero hz]
      exact WithBot.coe_lt_coe.mpr (show P.natDegree+x.2.1.natDegree<n by omega))⟩
  left_inv x := Subtype.ext (Polynomial.modByMonic_add_div x.1 P)
  right_inv x := by
    have hr : (x.1.1+P*x.2.1) %ₘ P = x.1.1 := by
      conv_rhs => rw [← modByMonic_eq_self_of_mem_degreeLTK hP
        (degreeLT_mono_mem (Nat.min_le_right ..) x.1.2)]
      exact modByMonic_eq_of_dvd_sub_K hP ⟨x.2.1, by ring⟩
    have hq := Polynomial.modByMonic_add_div (x.1.1+P*x.2.1) P
    rw [hr] at hq
    exact Prod.ext (Subtype.ext hr)
      (Subtype.ext (mul_left_cancel₀ hP.ne_zero (add_left_cancel hq)))

omit [Fintype K] in
theorem quotientBox_reconstruct (P : K[X]) (hP : P.Monic) (n : ℕ)
    (x : degreeLT K n) :
    ((quotientBox P hP n x).1 : K[X]) + P*((quotientBox P hP n x).2 : K[X]) = x.1 :=
  Polynomial.modByMonic_add_div x.1 P

omit [Fintype K] in
theorem quotientBox_remainder (P : K[X]) (hP : P.Monic) (n : ℕ)
    (x : degreeLT K n) :
    ((quotientBox P hP n x).1 : K[X]) = x.1 %ₘ P := rfl

variable {P : K[X]} [Fact (Irreducible P)]

noncomputable def pivotProjection (B : K[X]) (n : ℕ) (x : degreeLT K n) : AdjoinRoot P :=
  AdjoinRoot.mk P (B*x.1)

omit [Fintype K] in
private theorem pivotProjection_factor (B : K[X]) (hP : P.Monic) (n : ℕ) (x : degreeLT K n) :
    pivotProjection (P := P) B n x = pivotProjection (P := P) B (min n P.natDegree) (quotientBox P hP n x).1 := by
  unfold pivotProjection
  rw [← quotientBox_reconstruct P hP n x, mul_add, map_add, map_mul, map_mul, map_mul,
    AdjoinRoot.mk_self, zero_mul, mul_zero, add_zero]

omit [Fintype K] in
/-- Reduction of a multiplied short box is injective up to the residue
degree, provided the multiplier is coprime to the pivot. -/
theorem pivotProjection_injective (B : K[X]) (hP : P.Monic) (hBP : IsCoprime B P)
    {n : ℕ} (hn : n ≤ P.natDegree) : Function.Injective (pivotProjection (P := P) B n) := by
  intro x y h
  change AdjoinRoot.mk P (B*x.1) = AdjoinRoot.mk P (B*y.1) at h
  have hb : P ∣ B*(x.1-y.1) := by
    rw [← AdjoinRoot.mk_eq_zero, mul_sub, map_sub, h, sub_self]
  have hd : P ∣ x.1-y.1 := hBP.symm.dvd_of_dvd_mul_left hb
  have hmod := modByMonic_eq_of_dvd_sub_K hP hd
  rw [modByMonic_eq_self_of_mem_degreeLTK hP (degreeLT_mono_mem hn x.2),
    modByMonic_eq_self_of_mem_degreeLTK hP (degreeLT_mono_mem hn y.2)] at hmod
  exact Subtype.ext hmod

/-- The actual image size of the projection, not an assumed rank. -/
theorem pivotProjection_image_card (B : K[X]) (hP : P.Monic) (hBP : IsCoprime B P)
    (n : ℕ) :
    ((univ : Finset (degreeLT K n)).image (pivotProjection (P := P) B n)).card =
      qK K ^ min n P.natDegree := by
  have he :
      (univ : Finset (degreeLT K n)).image (pivotProjection (P := P) B n) =
      (univ : Finset (degreeLT K (min n P.natDegree))).image
        (pivotProjection (P := P) B (min n P.natDegree)) := by
    ext z
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨(quotientBox P hP n x).1, (pivotProjection_factor B hP n x).symm⟩
    · rintro ⟨x,rfl⟩
      let u := (quotientBox P hP n).symm (x,0)
      exact ⟨u, by
        rw [pivotProjection_factor B hP n u]
        simp only [u, Equiv.apply_symm_apply]⟩
  rw [he,card_image_of_injective _ (pivotProjection_injective B hP hBP (Nat.min_le_right ..)),
    card_univ,card_degreeLTK]

/-- A residue in the image has exactly q^(n-min(n,deg P)) preimages. -/
theorem pivotProjection_fibre_card (B : K[X]) (hP : P.Monic) (hBP : IsCoprime B P)
    (n : ℕ) (r : degreeLT K (min n P.natDegree)) :
    ((univ : Finset (degreeLT K n)).filter
      (fun x => pivotProjection (P := P) B n x = pivotProjection (P := P) B (min n P.natDegree) r)).card =
      qK K ^ (n-min n P.natDegree) := by
  have hh : ∀ x : degreeLT K n,
      pivotProjection (P := P) B n x = pivotProjection (P := P) B (min n P.natDegree) r ↔
        (quotientBox P hP n x).1 = r := by
    intro x
    rw [pivotProjection_factor B hP n x]
    exact (pivotProjection_injective B hP hBP (Nat.min_le_right ..)).eq_iff
  calc
    _ = (univ : Finset (degreeLT K (n-P.natDegree))).card := by
      apply card_bij (fun x _ => (quotientBox P hP n x).2)
      · intros; exact mem_univ _
      · intro x hx y hy hxy
        have hx' := (hh x).mp (mem_filter.mp hx).2
        have hy' := (hh y).mp (mem_filter.mp hy).2
        exact (quotientBox P hP n).injective (Prod.ext (hx'.trans hy'.symm) hxy)
      · intro y _
        refine ⟨(quotientBox P hP n).symm (r,y),mem_filter.mpr ⟨mem_univ _,
          (hh _).mpr (by simp)⟩,by simp⟩
    _ = _ := by rw [card_univ,card_degreeLTK]; congr 1; omega

/-- Pulling a residue event back to the large box gives the actual fibre
factor, including residue events not in the short-box image. -/
theorem pivotProjection_event_card_le (B : K[X]) (hP : P.Monic) (hBP : IsCoprime B P)
    (n : ℕ) (s : Finset (AdjoinRoot P)) :
    ((univ : Finset (degreeLT K n)).filter (fun x => pivotProjection (P := P) B n x ∈ s)).card ≤
      s.card * qK K ^ (n-min n P.natDegree) := by
  let fibre (r : AdjoinRoot P) := (univ : Finset (degreeLT K n)).filter
    (fun x => pivotProjection (P := P) B n x = r)
  have hb (r : AdjoinRoot P) : (fibre r).card ≤ qK K ^ (n-min n P.natDegree) := by
    by_cases h : ∃ w : degreeLT K (min n P.natDegree),
        pivotProjection (P := P) B (min n P.natDegree) w = r
    · obtain ⟨w,rfl⟩ := h
      exact le_of_eq (pivotProjection_fibre_card B hP hBP n w)
    · have he : fibre r = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact h ⟨(quotientBox P hP n x).1,
          (pivotProjection_factor B hP n x).symm.trans (mem_filter.mp hx).2⟩
      rw [he]; simp
  calc
    _ ≤ (s.biUnion fibre).card := by
      apply card_le_card
      intro x hx
      exact mem_biUnion.mpr ⟨pivotProjection (P := P) B n x,(mem_filter.mp hx).2,by simp [fibre]⟩
    _ ≤ ∑ r ∈ s, (fibre r).card := card_biUnion_le
    _ ≤ _ := (sum_le_sum (fun r _ => hb r)).trans_eq (by simp)


variable [CharP K 2] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]

/-- The physical row on a single multiplied shift box obeys the index
bound, with the width cut derived from the quotient decomposition. -/
theorem actual_row_box_fibre_le {d n L : ℕ} (hd : 0 < d) (hLn : L ≤ n)
    (hLP : L ≤ P.natDegree) (hP : P.Monic) (Bmul : K[X]) (hBP : IsCoprime Bmul P)
    (S Q B F U R : K[X]) (c : Fin d → K[X])
    (hQ : ¬ P ∣ Q) (hR : ¬ P ∣ R) (hc : ¬ P ∣ c ⟨d-1,by omega⟩)
    (t : AdjoinRoot P) :
    let a (w : degreeLT K n) :=
      etaLocalK P (split0K (SuperPolyChar2.Part51.linearized 1 (S^2*Q) B c
        (F+Q*(U+R*(Bmul*w.1))^2)))
    ((univ.filter (fun w => a w = t)).card * qK K ^ L) ≤ 2^d * qK K ^ n := by
  intro a
  let φ := AdjoinRoot.mk P
  let e := φ (split0K (SuperPolyChar2.Part51.linearized 1 (S^2*Q) B c (F+Q*U^2)))
  let r := linearizedRow d e (φ (S*Q*R)) (residueRowCoeff φ Q R c)
  let s := (univ : Finset (AdjoinRoot P)).filter (fun z => sqrtK (r.eval z) = t)
  have hs : s.card ≤ 2^d := linearizedRow_sqrt_fibre_le hd e _ _
    (residueRowCoeff_top_ne_zero hd φ Q R c
      (fun h => hQ (AdjoinRoot.mk_eq_zero.mp h))
      (fun h => hR (AdjoinRoot.mk_eq_zero.mp h))
      (fun h => hc (AdjoinRoot.mk_eq_zero.mp h))) t
  have ha (w : degreeLT K n) : a w = sqrtK (r.eval (pivotProjection (P := P) Bmul n w)) := by
    dsimp [a,r,e,pivotProjection,φ]
    rw [← even_fiber_eval_linearizedRow]
    rw [← etaLocalK_sq]
    simp
  have he : (univ.filter (fun w => a w = t)) =
      (univ.filter (fun w => pivotProjection (P := P) Bmul n w ∈ s)) := by
    ext w
    simp [s,ha]
  rw [he]
  have hbase := (pivotProjection_event_card_le Bmul hP hBP n s).trans
    (Nat.mul_le_mul_right _ hs)
  calc
    _ ≤ (2^d * qK K ^ (n-min n P.natDegree))*qK K^L := Nat.mul_le_mul_right _ hbase
    _ = 2^d * qK K ^ (n-min n P.natDegree+L) := by rw [pow_add]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right qK_pos (by omega))

section SubsetCollisions

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [Field E] [CharP E 2]
variable (V : ι → Type*) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]


omit [CharP E 2] in
/-- Conditioning a single independent coordinate controls the entire
tuple count, without multiplying by the number of other coordinates. -/
theorem one_coordinate_subset_bound (s : Finset ι) (i : ι) (hi : i ∈ s)
    (f : ∀ j, V j → E) (A : E → E) (m Q₀ : ℕ)
    (h : ∀ z, (univ.filter (fun v : V i => A (f i v+z) = 0)).card * Q₀ ≤
      m * Fintype.card (V i)) :
    ((univ : Finset ((j : ι) → V j)).filter
      (fun w => A (∑ j ∈ s, f j (w j)) = 0)).card * Q₀ ≤
      m * Fintype.card ((j : ι) → V j) := by
  classical
  let Rest := (j : { j // j ≠ i }) → V j.1
  let e : ((j : ι) → V j) ≃ V i × Rest := Equiv.piSplitAt i V
  let v₀ : V i := Classical.choice inferInstance
  let rest (r : Rest) := ∑ j ∈ s.erase i, f j ((e.symm (v₀,r)) j)
  have hp (v : V i) (r : Rest) :
      (∑ j ∈ s, f j ((e.symm (v,r)) j)) = f i v + rest r := by
    have hh := e.apply_symm_apply (v,r)
    rw [← Finset.sum_erase_add _ _ hi, add_comm]
    congr 1
    · exact congrArg (f i) (congrArg Prod.fst hh)
    · apply sum_congr rfl
      intro j hj
      have hj' := (mem_erase.mp hj).1
      have he₁ : (e.symm (v,r)) j = r ⟨j,hj'⟩ :=
        congrFun (congrArg Prod.snd hh) ⟨j,hj'⟩
      have he₂ : (e.symm (v₀,r)) j = r ⟨j,hj'⟩ :=
        congrFun (congrArg Prod.snd (e.apply_symm_apply (v₀,r))) ⟨j,hj'⟩
      rw [he₁,he₂]
  let slice (r : Rest) := (univ.filter (fun v : V i => A (f i v+rest r)=0)).image
    (fun v => e.symm (v,r))
  have hf (r : Rest) : (slice r).card * Q₀ ≤ m * Fintype.card (V i) := by
    dsimp only [slice]
    rw [card_image_of_injective _]
    · exact h (rest r)
    · intro x y he
      exact congrArg Prod.fst (e.symm.injective he)
  have hcover : (univ.filter (fun w : (j : ι) → V j => A (∑ j ∈ s, f j (w j))=0)) ⊆
      (univ : Finset Rest).biUnion slice := by
    intro x hx
    let p := e x
    have hx' : e.symm (p.1,p.2) = x := by simp [p]
    apply mem_biUnion.mpr
    refine ⟨p.2,mem_univ _,mem_image.mpr ⟨p.1,mem_filter.mpr ⟨mem_univ _,?_⟩,hx'⟩⟩
    rw [← hp p.1 p.2,hx']
    exact (mem_filter.mp hx).2
  calc
    _ ≤ (∑ r : Rest, (slice r).card) * Q₀ :=
      Nat.mul_le_mul_right _ ((card_le_card hcover).trans card_biUnion_le)
    _ = ∑ r : Rest, (slice r).card * Q₀ := Finset.sum_mul ..
    _ ≤ ∑ _ : Rest, m * Fintype.card (V i) := sum_le_sum (fun r _ => hf r)
    _ = _ := by
      have he := Fintype.card_congr e
      rw [Fintype.card_prod] at he
      rw [he, sum_const, card_univ,smul_eq_mul]
      ring

/-- In characteristic two, one nonempty symmetric difference detects
any collision of two different cube vertices. -/
theorem cube_vertex_collision_nonempty_subset {g : ι → E} (A : E →+ E)
    {s t : Finset ι} (hst : s ≠ t) (he : A (∑ i ∈ s,g i) = A (∑ i ∈ t,g i)) :
    ∃ u : Finset ι, u.Nonempty ∧ A (∑ i ∈ u,g i) = 0 := by
  classical
  let u := symmDiff s t
  have hu : u.Nonempty := by
    by_contra h
    have hz : u = ∅ := not_nonempty_iff_eq_empty.mp h
    apply hst
    ext i
    simp only [u,Finset.symmDiff_def,eq_empty_iff_forall_notMem,mem_union,mem_sdiff,
      not_or,not_and] at hz
    exact ⟨fun hs => by simpa only [not_not] using (hz i).1 hs,
      fun ht => by simpa only [not_not] using (hz i).2 ht⟩
  have hdis : Disjoint (s\t) (t\s) := by
    rw [disjoint_left]
    intro i hs ht
    exact (mem_sdiff.mp hs).2 (mem_sdiff.mp ht).1
  have hs := Finset.sum_sdiff (f := g) (inter_subset_left : s∩t ⊆ s)
  have ht := Finset.sum_sdiff (f := g) (inter_subset_right : s∩t ⊆ t)
  rw [show s\(s∩t)=s\t by ext; simp] at hs
  rw [show t\(s∩t)=t\s by ext; simp] at ht
  have hh : (∑ i ∈ u, g i) = (∑ i ∈ s,g i) + ∑ i ∈ t,g i := by
    dsimp only [u]
    rw [Finset.symmDiff_def,Finset.sum_union hdis,←hs,←ht]
    linear_combination -(CharTwo.add_self_eq_zero (∑ i ∈ s∩t, g i))
  refine ⟨u,hu,?_⟩
  rw [hh,map_add,he,CharTwo.add_self_eq_zero]

/-- All collision tuples lie in the union of the 2^k-1 nonempty subset
events. Each clause is charged only once, not once per pair. -/
theorem all_collisions_card_le (f : ∀ j, V j → E) (A : E →+ E) (m Q₀ : ℕ)
    (h : ∀ i z, (univ.filter (fun v : V i => A (f i v+z)=0)).card * Q₀ ≤
      m * Fintype.card (V i)) :
    ((univ : Finset ((j : ι) → V j)).filter (fun w =>
      ∃ s t : Finset ι, s ≠ t ∧
        A (∑ j ∈ s, f j (w j)) = A (∑ j ∈ t, f j (w j)))).card * Q₀ ≤
        (2^(Fintype.card ι)-1)*m*Fintype.card ((j : ι) → V j) := by
  classical
  let subsets := ((univ : Finset ι).powerset).erase ∅
  let bad (s : Finset ι) := univ.filter (fun w : (j : ι) → V j =>
    A (∑ j ∈ s, f j (w j)) = 0)
  have hb : ∀ s ∈ subsets, (bad s).card * Q₀ ≤ m * Fintype.card ((j : ι) → V j) := by
    intro s hs
    have hne : s.Nonempty := nonempty_iff_ne_empty.mpr (mem_erase.mp hs).1
    obtain ⟨i,hi⟩ := hne
    exact one_coordinate_subset_bound V s i hi f A m Q₀ (h i)
  have hsub : (univ.filter (fun w : (j : ι) → V j =>
      ∃ s t : Finset ι, s ≠ t ∧ A (∑ j ∈ s, f j (w j)) = A (∑ j ∈ t, f j (w j)))) ⊆
       subsets.biUnion bad := by
    intro w hw
    obtain ⟨s,t,hst,he⟩ := (mem_filter.mp hw).2
    obtain ⟨u,hu,hzero⟩ := cube_vertex_collision_nonempty_subset A hst he
    exact mem_biUnion.mpr ⟨u,mem_erase.mpr ⟨hu.ne_empty, mem_powerset.mpr (subset_univ _)⟩,
      mem_filter.mpr ⟨mem_univ _,hzero⟩⟩
  have hcard : subsets.card = 2^(Fintype.card ι)-1 := by
    dsimp only [subsets]
    rw [card_erase_of_mem (mem_powerset.mpr (empty_subset _)),card_powerset,card_univ]
  calc
    _ ≤ (∑ s ∈ subsets, (bad s).card) * Q₀ :=
      Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)
    _ = ∑ s ∈ subsets, (bad s).card * Q₀ := Finset.sum_mul ..
    _ ≤ ∑ _ ∈ subsets, m * Fintype.card ((j : ι) → V j) := sum_le_sum hb
    _ = _ := by rw [sum_const,hcard,smul_eq_mul,mul_assoc]

end SubsetCollisions


/-- Identify a subgroup of actual polynomial multiples with the free
short box, via monic division. -/
noncomputable def multiplesBox (B : K[X]) (hB : B.Monic) (m : ℕ) :
    degreeLT K (m-B.natDegree) ≃ { x : degreeLT K m // B ∣ x.1 } where
  toFun x := ⟨⟨B*x.1,by
    rw [Polynomial.mem_degreeLT]
    by_cases hx : x.1 = 0
    · simp [hx]
    · have hlt := natDegree_lt_of_mem_degreeLTK x.2 hx
      rw [Polynomial.degree_eq_natDegree (mul_ne_zero hB.ne_zero hx),
        Polynomial.natDegree_mul hB.ne_zero hx]
      exact WithBot.coe_lt_coe.mpr (show B.natDegree+x.1.natDegree < m by omega)⟩,
    dvd_mul_right B x.1⟩
  invFun x := ⟨x.1.1 /ₘ B, divByMonic_mem_degreeLTK_33a hB x.1.2⟩
  left_inv x := by
    apply Subtype.ext
    change (B*x.1) /ₘ B = x.1
    have h := Polynomial.modByMonic_add_div (B*x.1) B
    rw [(Polynomial.modByMonic_eq_zero_iff_dvd hB).mpr (dvd_mul_right B x.1),zero_add] at h
    exact mul_left_cancel₀ hB.ne_zero h
  right_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    change B*(x.1.1 /ₘ B)=x.1.1
    have h := Polynomial.modByMonic_add_div x.1.1 B
    rwa [(Polynomial.modByMonic_eq_zero_iff_dvd hB).mpr x.2,zero_add] at h


section ActualCollisions

private theorem dyadic_pow_add {E : Type*} [Field E] [CharP E 2] (x y : E) (j : ℕ) :
    (x+y)^(2^j) = x^(2^j)+y^(2^j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ (2:ℕ),pow_mul,pow_mul,pow_mul,ih,CharTwo.add_sq]

/-- The true nonconstant part of the residue polynomial is additive. -/
noncomputable def driverIncrement {E : Type*} [Field E] [CharP E 2]
    (d : ℕ) (b : E) (c : ℕ → E) : E →+ E where
  toFun x := b*x + ∑ j ∈ range d, c j * x^(2^(j+1))
  map_zero' := by simp
  map_add' x y := by
    simp only [dyadic_pow_add, mul_add, sum_add_distrib]
    abel

private theorem linearizedRow_offset {E : Type*} [Field E] [CharP E 2]
    (d : ℕ) (e b : E) (c : ℕ → E) (x : E) :
    (linearizedRow d e b c).eval x = e + driverIncrement d b c x := by
  simp only [linearizedRow,driverIncrement,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
    eval_add,eval_mul,eval_C,eval_X,eval_pow,eval_finsetSum]
  abel

/-- A nonempty subset collision is controlled by one box coordinate,
whose actual width supplies the saving. The pole values here are the actual
square roots of the even drivers, not arbitrary assigned labels. -/
theorem actual_cube_pole_collisions {d L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hd : 0 < d) (hLP : L ≤ P.natDegree) (hP : P.Monic)
    (n : ι → ℕ) (hLn : ∀ i, L ≤ n i) (M : ι → K[X]) (hMP : ∀ i, IsCoprime (M i) P)
    (S Q B F U R : K[X]) (c : Fin d → K[X])
    (hQ : ¬P ∣ Q) (hR : ¬P ∣ R) (hc : ¬P ∣ c ⟨d-1,by omega⟩) :
    let pole (w : (i : ι) → degreeLT K (n i)) (s : Finset ι) :=
      etaLocalK P (split0K (SuperPolyChar2.Part51.linearized 1 (S^2*Q) B c
        (F+Q*(U+R*(∑ i ∈ s, M i*(w i).1))^2)))
    ((univ.filter (fun w => ∃ s t, s ≠ t ∧ pole w s = pole w t)).card * qK K^L) ≤
      (2^(Fintype.card ι)-1)*2^d*Fintype.card ((i : ι) → degreeLT K (n i)) := by
  intro pole
  let φ := AdjoinRoot.mk P
  let c' := residueRowCoeff φ Q R c
  let b := φ (S*Q*R)
  let A := driverIncrement d b c'
  let f (i : ι) (v : degreeLT K (n i)) := pivotProjection (P := P) (M i) (n i) v
  let e := φ (split0K (SuperPolyChar2.Part51.linearized 1 (S^2*Q) B c (F+Q*U^2)))
  have hc' : c' (d-1) ≠ 0 := residueRowCoeff_top_ne_zero hd φ Q R c
    (fun h => hQ (AdjoinRoot.mk_eq_zero.mp h)) (fun h => hR (AdjoinRoot.mk_eq_zero.mp h))
    (fun h => hc (AdjoinRoot.mk_eq_zero.mp h))
  have hrow (w : (i : ι) → degreeLT K (n i)) (s : Finset ι) :
      pole w s = sqrtK (e + A (∑ i ∈ s, f i (w i))) := by
    have he := even_fiber_eval_linearizedRow φ S Q B F U R (∑ i ∈ s, M i*(w i).1) c
    rw [linearizedRow_offset,map_sum] at he
    change φ _ = e + A (∑ i ∈ s, f i (w i)) at he
    rw [←he]
    simp only [pole, φ, ← etaLocalK_sq,sqrtK_sq]
  have hcond (i : ι) (z : AdjoinRoot P) :
      (univ.filter (fun v : degreeLT K (n i) => A (f i v+z)=0)).card * qK K^L ≤
        2^d * Fintype.card (degreeLT K (n i)) := by
    let T := (univ : Finset (AdjoinRoot P)).filter
      (fun x => sqrtK ((linearizedRow d (A z) b c').eval x) = 0)
    have hT : T.card ≤ 2^d := linearizedRow_sqrt_fibre_le hd (A z) b c' hc' 0
    have hset : (univ.filter (fun v : degreeLT K (n i) => A (f i v+z)=0)) =
        univ.filter (fun v => f i v ∈ T) := by
      ext v
      simp only [mem_filter,mem_univ,true_and,T,linearizedRow_offset,
        ← show A = driverIncrement d b c' by rfl,sqrtK_eq_zero_iff]
      rw [map_add,add_comm]
    rw [hset,card_degreeLTK]
    have hbase := (pivotProjection_event_card_le (M i) hP (hMP i) (n i) T).trans
      (Nat.mul_le_mul_right _ hT)
    calc
      _ ≤ (2^d*qK K^(n i-min (n i) P.natDegree))*qK K^L := Nat.mul_le_mul_right _ hbase
      _ = 2^d*qK K^(n i-min (n i) P.natDegree+L) := by rw [pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right qK_pos (by have := hLn i; omega))
  have hsame : (univ.filter (fun w => ∃ s t, s≠t ∧ pole w s=pole w t)) =
      univ.filter (fun w => ∃ s t, s≠t ∧ A (∑ i ∈ s, f i (w i)) = A (∑ i ∈ t, f i (w i))) := by
    ext w
    simp only [mem_filter,mem_univ,true_and,hrow,sqrtK_injective.eq_iff,add_right_inj]
  rw [hsame]
  exact all_collisions_card_le (fun i => degreeLT K (n i)) f A (2^d) (qK K^L) hcond

end ActualCollisions

omit [Fact (Irreducible P)] [CharP K 2] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] in
/-- Reindex a full row by its true remainder and quotient, both of which
range independently over their stated polynomial boxes. -/
theorem quotientBox_sum {A : Type*} [AddCommMonoid A] (hP : P.Monic) (n : ℕ)
    (f : K[X] → A) :
    (∑ x : degreeLT K n, f x.1) =
      ∑ r : degreeLT K (min n P.natDegree), ∑ u : degreeLT K (n-P.natDegree), f (r.1+P*u.1) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (quotientBox P hP n) _ _
    (fun x => congrArg f (quotientBox_reconstruct P hP n x).symm)

omit [CharP K 2] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] in
/-- Residue-only rows have constant preimage multiplicity after reduction. -/
theorem pivotProjection_sum {A : Type*} [AddCommMonoid A] (B : K[X]) (hP : P.Monic) (n : ℕ)
    (f : AdjoinRoot P → A) :
    (∑ x : degreeLT K n, f (pivotProjection (P := P) B n x)) =
      qK K ^ (n-P.natDegree) •
        ∑ r : degreeLT K (min n P.natDegree), f (pivotProjection (P := P) B (min n P.natDegree) r) := by
  calc
    _ = ∑ r : degreeLT K (min n P.natDegree), ∑ _ : degreeLT K (n-P.natDegree),
        f (pivotProjection (P := P) B (min n P.natDegree) r) := by
      rw [← Fintype.sum_prod_type']
      exact Fintype.sum_equiv (quotientBox P hP n) _ _
        (fun x => congrArg f (pivotProjection_factor B hP n x))
    _ = _ := by simp only [sum_const, card_univ, card_degreeLTK, Finset.smul_sum]


end SuperPolyChar2.Part51PivotBoxes
