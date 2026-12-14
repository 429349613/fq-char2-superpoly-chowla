import SuperPolyChar2.Part63CompactBrunReindex
import SuperPolyChar2.Part63CompactAxisCoupled

/-!
# S94 four-way Brun: actual short labels for the long axis

The two moving-target gates become the original short-modulus and A
conditions, not an unrestricted CRT majorant. The long Möbius sign is
never changed. The E-list is selected before looking at the long row.
-/
namespace SuperPolyChar2.Part63
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A Part36b1b Part34
open scoped Classical
noncomputable section
attribute [local instance] fintypeMonicDegK
variable {K : Type*} [Field K] [Fintype K]
  {n d t l z R e : ℕ} {D A M F h : K[X]} {I : Finset K[X]}

omit [Fintype K] in
private theorem compact_axis_bracket_gate
    (hd : D.Monic) (ha : A.Monic) (hm : M ∣ D*A+h) :
    IsCoprime h (D*A) ↔ (IsCoprime D M ∧ IsCoprime (D*M) h) ∧ IsCoprime h A := by
  simpa only [mul_divByMonic_cancel_left _ hd] using
    (compactBrun_crt_gate (hd.mul ha) hd (dvd_mul_right D A) hm)

private theorem compact_axis_inner_bracket (l : ℕ) (β γ κ : K[X] → ℝ)
    (hd : D.Monic) (ha : A.Monic) (hne : D*A+h ≠ 0) :
    ((if IsCoprime h (D*A) then β D * compactBrunMu A *
        compactBrunRow l γ (fun F => compactBrunMu F * κ F) (D*A+h) else 0 : ℝ) : ℂ) =
    ∑ M ∈ compactAxisInnerSet D A h l,
      compactAxisCoupled h (fun Z => (muK Z:ℂ)) (fun Z => (β Z:ℂ))
        (fun M F => (γ M:ℂ)*(κ F:ℂ)) D A M ((D*A+h) /ₘ M) := by
  by_cases hc : IsCoprime h (D*A)
  · have he : compactAxisInnerSet D A h l = compactBrunDivs l (D*A+h) := by
      ext P
      rw [compactAxisInnerSet,mem_filter,mem_monicDivisorsK hne,mem_compactBrunDivs]
      exact ⟨fun ht => ⟨ht.1.1,ht.2.1,ht.1.2⟩,
        fun ht => ⟨⟨ht.1,ht.2.2⟩,ht.2.1,((compact_axis_bracket_gate hd ha ht.2.2).mp hc).1.2⟩⟩
    have hA := hc.of_mul_right_right
    rw [he,ite_eq_left hc,compactBrunRow,mul_sum,Complex.ofReal_sum]
    refine sum_congr rfl fun P _ => ?_
    simp only [compactAxisCoupled,ite_eq_left hA,compactBrunMu,Complex.ofReal_mul,
      Complex.ofReal_intCast]
    ring
  · rw [ite_eq_right hc,Complex.ofReal_zero]
    symm
    apply sum_eq_zero
    intro P hP
    have ht := (mem_filter.mp hP).2.2
    have hA : ¬IsCoprime h A := fun hu => hc (ht.of_mul_left_left.symm.mul_right hu)
    simp [compactAxisCoupled,hA]

private theorem compact_axis_source_reindex (d t : ℕ) (he : d+t=n)
    (f : K[X] → K[X] → ℂ) (D : MonicDegK K d) :
    (∑ F : MonicDegK K n, if D.val ∣ F.val then f (F.val /ₘ D.val) F.val else 0) =
      ∑ A : MonicDegK K t, f A.val (D.val*A.val) := by
  rw [←sum_filter]
  symm
  apply sum_bij (fun A _ => (⟨D.val*A.val,D.property.1.mul A.property.1,
    by rw [D.property.1.natDegree_mul A.property.1,D.property.2,A.property.2,he]⟩ : MonicDegK K n))
  · intro A _
    exact mem_filter.mpr ⟨mem_univ _,dvd_mul_right ..⟩
  · intro A _ B _ hAB
    exact Subtype.ext (mul_left_cancel₀ D.property.1.ne_zero (congrArg Subtype.val hAB))
  · intro F hF
    obtain ⟨hm,hq,hdeg⟩ := compactBrun_quotient F.property.1 D.property.1 (mem_filter.mp hF).2
    rw [D.property.2,F.property.2] at hdeg
    exact ⟨⟨_,hm,by omega⟩,mem_univ _,Subtype.ext hq⟩
  · intro A _
    dsimp only
    rw [mul_divByMonic_cancel_left _ D.property.1]

/-- Factor the flagged bracket directly, with no diagonal or coprimality loss. -/
theorem compact_axis_bracket_source [CharP K 2] (d l a : ℕ) (he : d+(l+a)=n)
    (hd : h.degree < n) (β γ κ : K[X] → ℝ) :
    ((movingGatedBracket n h (compactBrunRow d β compactBrunMu)
      (compactBrunRow l γ (fun F => compactBrunMu F*κ F))) : ℂ) =
    compactAxisSourceSum h (univ : Finset (MonicDegK K d)) l a
      (compactAxisCoupled h (fun A => (muK A:ℂ)) (fun D => (β D:ℂ))
        (fun M F => (γ M:ℂ)*(κ F:ℂ))) := by
  let w := compactBrunRow l γ (fun F => compactBrunMu F*κ F)
  let g (D A F : K[X]) : ℂ :=
    ((if IsCoprime h F then β D*compactBrunMu A*w (F+h) else 0 : ℝ) : ℂ)
  have key (F : MonicDegK K n) :
      ((if IsCoprime h F.val then
        compactBrunRow d β compactBrunMu F.val * w (F.val+h) else 0 : ℝ) : ℂ) =
      ∑ D : MonicDegK K d, if D.val∣F.val then g D.val (F.val /ₘ D.val) F.val else 0 := by
    rw [compactBrunRow_univ d]
    by_cases hc : IsCoprime h F.val
    · rw [ite_eq_left hc,sum_mul,Complex.ofReal_sum]
      refine sum_congr rfl fun D _ => ?_
      by_cases hh : D.val∣F.val <;> simp [hc,hh,g]
    · simp [hc,g]
  rw [movingGatedBracket,Complex.ofReal_sum,compactAxisSourceSum]
  change (∑ F : MonicDegK K n, ((if IsCoprime h F.val then
    compactBrunRow d β compactBrunMu F.val * w (F.val+h) else 0 : ℝ) : ℂ)) = _
  simp_rw [key]
  rw [sum_comm]
  refine sum_congr rfl fun D _ => ?_
  rw [compact_axis_source_reindex d (l+a) he (g D.val) D]
  refine sum_congr rfl fun A _ => ?_
  have hm := D.property.1.mul A.property.1
  have hdeg : (D.val*A.val).natDegree = n := by
    rw [D.property.1.natDegree_mul A.property.1,D.property.2,A.property.2,he]
  have hne : D.val*A.val+h ≠ 0 := (monicMovingShift hd ⟨_,hm,hdeg⟩).property.1.ne_zero
  exact compact_axis_inner_bracket l β γ κ D.property.1 A.property.1 hne

/-- Ordinary Brun weight labels, including the empty (unit) label. -/
def compactBrunAxisAll (I : Finset K[X]) (R : ℕ) : Finset K[X] :=
  (I.powerset.filter (fun S => S.card ≤ R)).image (fun S => ∏ P ∈ S,P)

omit [Fintype K] in
theorem compactBrunAxisAll_spec
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P) {E : K[X]} (he : E ∈ compactBrunAxisAll I R) :
    E.Monic ∧ Squarefree E := by
  obtain ⟨S,hS,rfl⟩ := mem_image.mp he
  have hgood := compactBrun_tag_squarefree I hI (mem_powerset.mp (mem_filter.mp hS).1)
  exact ⟨hgood.1,hgood.2.1⟩

omit [Fintype K] in
theorem compactBrunAxisAll_degree
    (hz : ∀ P ∈ I, P.Monic ∧ P.natDegree ≤ z)
    {E : K[X]} (he : E ∈ compactBrunAxisAll I R) :
    E.natDegree ≤ R*z := by
  obtain ⟨S,hS,rfl⟩ := mem_image.mp he
  have hs := mem_powerset.mp (mem_filter.mp hS).1
  have hm (P : K[X]) (hp : P ∈ S) := (hz P (hs hp)).1
  rw [natDegree_prod_of_monic _ _ hm]
  calc
    _ ≤ ∑ _ ∈ S,z := sum_le_sum (fun P hP => (hz P (hs hP)).2)
    _ = S.card*z := by simp
    _ ≤ R*z := Nat.mul_le_mul_right _ (mem_filter.mp hS).2

omit [Fintype K] in
/-- A genuinely signed label decomposition, including repeated roots in F. -/
theorem compactBrunU_axis_labels (R : ℕ)
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P) (F : K[X]) :
    compactBrunU I R F =
      ∑ E ∈ (compactBrunAxisAll I R).filter (fun E => E ∣ F), (muK E:ℝ) := by
  rw [compactBrunU,compactBrunWeight,compactBrunAxisAll,sum_filter,
    sum_image (fun S hS T hT h => compactBrun_tag_injective I hI
      (mem_powerset.mp (mem_filter.mp hS).1) (mem_powerset.mp (mem_filter.mp hT).1) h),
    sum_filter]
  refine sum_congr rfl fun S hS => ?_
  have hμ := (compactBrun_tag_squarefree I hI (mem_powerset.mp hS)).2.2
  by_cases hc : S.card ≤ R <;> simp [one_mul,hc,hμ]

theorem compactBrunU_axis_bound (R : ℕ)
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P) (hF : F.Monic) :
    |compactBrunU I R F| ≤ compactDivisorMass F := by
  rw [compactBrunU_axis_labels R hI]
  let S := (compactBrunAxisAll I R).filter (fun E => E ∣ F)
  have hsub : S ⊆ monicDivisorsK F := by
    intro E hE
    obtain ⟨h₀,h₁⟩ := mem_filter.mp hE
    exact (mem_monicDivisorsK hF.ne_zero).mpr ⟨(compactBrunAxisAll_spec hI h₀).1,h₁⟩
  calc
    _ ≤ ∑ E ∈ S, |(muK E:ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ S,(1:ℝ) := by
      refine sum_le_sum fun E _ => ?_
      exact_mod_cast abs_muK_le_one E
    _ = S.card := by simp
    _ ≤ compactDivisorMass F := by
      unfold compactDivisorMass
      exact_mod_cast card_le_card hsub

theorem compactBrunUp_axis_bound (R e : ℕ)
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P) (hF : F.Monic) :
    |compactBrunTagsOn I R e (compactBrunU I R) F| ≤ compactDivisorMass F ^ 2 := by
  rw [sq]
  exact compactBrunTagsOn_abs_le hF R e hI (compactBrunU I R)
    (compactDivisorMass_nonneg F) (fun A hA hd =>
      (compactBrunU_axis_bound R hI hA).trans (compactDivisorMass_mono hd hF.ne_zero))

/-- One bracket displayed as an actual LA input. The E-list depends on M
only, all three coefficients meet the divisor-majorant exponent two, and
the ordered degree pair d,l is retained for the migration window. -/
def CompactBrunAxisShape (n : ℕ) (h : K[X]) (d l z : ℕ) (b : ℝ) : Prop :=
  ∃ (α β : K[X] → ℂ) (L : K[X] → Finset K[X]) (γ : K[X] → K[X] → ℂ),
    (∀ A : MonicDegK K (l+(n-d-l)), ‖α A.val‖ ≤ compactDivisorMass A.val ^ 2) ∧
    (∀ D : MonicDegK K d, ‖β D.val‖ ≤ compactDivisorMass D.val ^ 2) ∧
    (∀ M, ∀ E ∈ L M, E.Monic ∧ E.natDegree ≤ z) ∧
    (∀ M, ∀ E ∈ L M, ‖γ M E‖ ≤ compactDivisorMass M ^ 2 * compactDivisorMass E ^ 2) ∧
    (b:ℂ) = compactAxisSourceSum h (univ : Finset (MonicDegK K d)) l (n-d-l)
      (compactAxisCoupled h α β (compactAxisTag
        (fun M F => (L M).filter (fun E => E ∣ F)) γ))

private theorem compact_axis_tau_one (hF : F.Monic) : 1 ≤ compactDivisorMass F ^ 2 :=
  one_le_pow₀ (compactDivisorMass_one_le hF.ne_zero)

private theorem compact_axis_tau_short (R : ℕ)
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P) (hF : F.Monic) :
    |compactBrunU I R F| ≤ compactDivisorMass F ^ 2 := by
  rw [sq]
  exact (compactBrunU_axis_bound R hI hF).trans (le_mul_of_one_le_right
    (compactDivisorMass_nonneg F) (compactDivisorMass_one_le hF.ne_zero))

set_option maxHeartbeats 450000 in
theorem compact_axis_bracket_shape [CharP K 2] (hd : h.degree < n)
    (hle : d+l ≤ n) (β γ κ : K[X] → ℝ) (S : Finset K[X]) (c : K[X] → ℝ)
    (hβ : ∀ D : K[X], D.Monic → |β D| ≤ compactDivisorMass D ^ 2)
    (hγ : ∀ M : K[X], M.Monic → |γ M| ≤ compactDivisorMass M ^ 2)
    (hS : ∀ E ∈ S, E.Monic ∧ E.natDegree ≤ z)
    (hc : ∀ E ∈ S, |c E| ≤ 1)
    (hκ : ∀ F : K[X], κ F = ∑ E ∈ S.filter (fun E => E ∣ F), c E) :
    CompactBrunAxisShape n h d l z (movingGatedBracket n h
      (compactBrunRow d β compactBrunMu)
      (compactBrunRow l γ (fun F => compactBrunMu F*κ F))) := by
  let L (M : K[X]) := if M.Monic then S else ∅
  have hmem (M : K[X]) (E : K[X]) (he : E ∈ L M) : M.Monic ∧ E ∈ S := by
    by_cases hm : M.Monic
    · exact ⟨hm,by simpa only [L,ite_eq_left hm] using he⟩
    · simp [L,hm] at he
  refine ⟨fun A => (muK A:ℂ),fun D => (β D:ℂ),L,
    fun M E => (γ M:ℂ)*(c E:ℂ),?_,?_,?_,?_,?_⟩
  · intro A
    refine le_trans ?_ (compact_axis_tau_one A.property.1)
    rw [Complex.norm_intCast]
    exact_mod_cast abs_muK_le_one A.val
  · intro D
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact hβ D.val D.property.1
  · exact fun M E he => hS E (hmem M E he).2
  · intro M E he
    obtain ⟨hm,hs⟩ := hmem M E he
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (hγ M hm) ((hc E hs).trans (compact_axis_tau_one (hS E hs).1))
      (abs_nonneg _) (sq_nonneg _)
  · have hn : d+(l+(n-d-l)) = n := by omega
    rw [compact_axis_bracket_source d l (n-d-l) hn hd,compactAxisSourceSum,compactAxisSourceSum]
    refine sum_congr rfl fun D _ => sum_congr rfl fun A _ => sum_congr rfl fun M hM => ?_
    have hm := D.property.1.mul A.property.1
    have hdeg : (D.val*A.val).natDegree = n := by
      rw [D.property.1.natDegree_mul A.property.1,D.property.2,A.property.2,hn]
    have hne : D.val*A.val+h ≠ 0 := (monicMovingShift hd ⟨_,hm,hdeg⟩).property.1.ne_zero
    have hmon := ((mem_monicDivisorsK hne).mp (mem_filter.mp hM).1).1
    simp only [compactAxisCoupled,compactAxisTag,hκ,Complex.ofReal_sum,mul_sum,L,ite_eq_left hmon]

/-- The same conversion for the plain, unmigrated off-diagonal bracket. -/
theorem compact_axis_plain_shape [CharP K 2] (hd : h.degree < n) (hle : d+l ≤ n) :
    CompactBrunAxisShape n h d l 0
      (movingGatedBracket n h (compactBrunPlain d) (compactBrunPlain l)) := by
  simpa only [compactBrunPlain,mul_one] using
    compact_axis_bracket_shape (z:=0) hd hle (fun _ => 1) (fun _ => 1) (fun _ => 1)
      {1} (fun _ => 1)
      (fun _ hm => by simpa using compact_axis_tau_one hm)
      (fun _ hm => by simpa using compact_axis_tau_one hm)
      (by simp) (by simp) (by intro F; rw [sum_filter,sum_singleton,ite_eq_left (one_dvd _)])

private theorem compact_axis_down_shape [CharP K 2] (hd : h.degree < n)
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P) (he : e ≤ R*z)
    (hle : d+l ≤ n) (β : K[X] → ℝ)
    (hβ : ∀ D : K[X], D.Monic → |β D| ≤ compactDivisorMass D ^ 2) :
    CompactBrunAxisShape n h d l (R*z)
      (movingGatedBracket n h (compactBrunRow d β compactBrunMu)
        (compactBrunRow l (fun _ => 1)
          (fun A => compactBrunMu A * compactBrunTagsOn I R e (fun _ => 1) A))) := by
  refine compact_axis_bracket_shape hd hle β (fun _ => 1)
    (compactBrunTagsOn I R e (fun _ => 1)) (compactBrunTagPolys I R e) (fun _ => 1)
    hβ (fun _ hm => by simpa using compact_axis_tau_one hm) ?_ (by simp) ?_
  · intro E hE
    obtain ⟨hm,_,hdeg⟩ := compactBrunTagPolys_spec hI hE
    exact ⟨hm,hdeg.trans_le he⟩
  · intro F
    rw [compactBrunTagsOn_poly_sum R e hI,sum_filter]

/-- All four ordered branches use the same short-label budget, including
the double Brun branch. In that branch the long cofactor's label coefficient
is μ(E), not the original subset cardinality or an absolute-value bound. -/
theorem compact_axis_four_shapes [CharP K 2] {i j : ℕ} (hd : h.degree < n)
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P ∧ P.natDegree ≤ z)
    (he : e ≤ R*z) (hle : i+j+e ≤ n) :
    CompactBrunAxisShape n h j (i-e) (R*z)
      (movingGatedBracket n h (compactBrunPlain j) (compactBrunDown I R i e)) ∧
    CompactBrunAxisShape n h i (j-e) (R*z)
      (movingGatedBracket n h (compactBrunShort I R i) (compactBrunDown I R j e)) ∧
    CompactBrunAxisShape n h (i+e) j (R*z)
      (movingGatedBracket n h (compactBrunUp I R i e) (compactBrunShort I R j)) ∧
    CompactBrunAxisShape n h (j+e) i (R*z)
      (movingGatedBracket n h (compactBrunUp I R j e) (compactBrunDouble I R i)) := by
  have hIp (P : K[X]) (hp : P ∈ I) := And.intro (hI P hp).1 (hI P hp).2.1
  have hIz (P : K[X]) (hp : P ∈ I) := And.intro (hI P hp).1 (hI P hp).2.2
  have hU (F : K[X]) (hm : F.Monic) := compact_axis_tau_short R hIp hm
  have hT (F : K[X]) (hm : F.Monic) := compactBrunUp_axis_bound R e hIp hm
  refine ⟨compact_axis_down_shape hd hIp he (by omega) (fun _ => 1)
      (fun _ hm => by simpa using compact_axis_tau_one hm),
    compact_axis_down_shape hd hIp he (by omega) (compactBrunU I R) hU,?_,?_⟩
  · simpa only [compactBrunShort,compactBrunUp,mul_one] using
      compact_axis_bracket_shape (d:=i+e) (l:=j) (z:=R*z) hd (by omega)
        (compactBrunTagsOn I R e (compactBrunU I R)) (compactBrunU I R) (fun _ => 1)
        {1} (fun _ => 1) hT hU (by simp) (by simp) (by intro F; rw [sum_filter,sum_singleton,ite_eq_left (one_dvd _)])
  · refine compact_axis_bracket_shape hd (by omega)
      (compactBrunTagsOn I R e (compactBrunU I R)) (compactBrunU I R) (compactBrunU I R)
      (compactBrunAxisAll I R) (fun E => (muK E:ℝ)) hT hU ?_ ?_
      (compactBrunU_axis_labels R hIp)
    · exact fun E hE => ⟨(compactBrunAxisAll_spec hIp hE).1,
        compactBrunAxisAll_degree hIz hE⟩
    · intro E _
      exact_mod_cast abs_muK_le_one E

end
end SuperPolyChar2.Part63
#print axioms SuperPolyChar2.Part63.compact_axis_bracket_gate
#print axioms SuperPolyChar2.Part63.compact_axis_inner_bracket
#print axioms SuperPolyChar2.Part63.compact_axis_source_reindex
#print axioms SuperPolyChar2.Part63.compact_axis_bracket_source
#print axioms SuperPolyChar2.Part63.compactBrunAxisAll_spec
#print axioms SuperPolyChar2.Part63.compactBrunAxisAll_degree
#print axioms SuperPolyChar2.Part63.compactBrunU_axis_labels
#print axioms SuperPolyChar2.Part63.compactBrunU_axis_bound
#print axioms SuperPolyChar2.Part63.compactBrunUp_axis_bound
#print axioms SuperPolyChar2.Part63.compact_axis_tau_one
#print axioms SuperPolyChar2.Part63.compact_axis_tau_short
#print axioms SuperPolyChar2.Part63.compact_axis_bracket_shape
#print axioms SuperPolyChar2.Part63.compact_axis_plain_shape
#print axioms SuperPolyChar2.Part63.compact_axis_down_shape
#print axioms SuperPolyChar2.Part63.compact_axis_four_shapes
