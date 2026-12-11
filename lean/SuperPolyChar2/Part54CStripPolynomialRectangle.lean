import SuperPolyChar2.Part54CStripActualRectangle
import SuperPolyChar2.Part54CMixedCompletion

/-! # Relate the monic polynomial hyperbola row to the actual residue indicator -/
namespace SuperPolyChar2.Part54CStripPolynomialRectangle
open Finset Polynomial Char2Chowla.Part27a1 UniqueFactorizationMonoid
open Part54CStripRectangleSupport Part53FiniteGaussBinary Part54CMixedCompletion
open scoped Classical
noncomputable section

attribute [local instance] fintypeDegreeLTK fintypeMonicDegK
noncomputable local instance {c : F[X]} [Fintype (AdjoinRoot c)] (a : ℕ) :
    Fintype (lowGroup c a) := Fintype.ofFinite _

private def offset (c Q C : F[X]) (A : ℕ) : AdjoinRoot c :=
  AdjoinRoot.mk c (Q*X^A+C)

private theorem affine_apply {c Q C : F[X]} {A : ℕ}
    (h : (AdjoinRoot c)ˣ) (hh : (h:AdjoinRoot c) = AdjoinRoot.mk c Q)
    (x : degreeLT F A) :
    offset c Q C A + (h:AdjoinRoot c)*AdjoinRoot.mk c x.val =
      AdjoinRoot.mk c (Q*(degreeLTEquivMonicDegK F A x).val+C) := by
  change _ = AdjoinRoot.mk c (Q*(X^A+x.val)+C)
  rw [offset,hh,←map_mul,←map_add]
  congr 1
  ring

private theorem affine_injective {c Q C : F[X]} (hc : c.Monic)
    {A : ℕ} (ha : A ≤ c.natDegree)
    (h : (AdjoinRoot c)ˣ) (hh : (h:AdjoinRoot c) = AdjoinRoot.mk c Q) :
    Function.Injective (fun x : MonicDegK F A => AdjoinRoot.mk c (Q*x.val+C)) := by
  intro x y H
  let e := degreeLTEquivMonicDegK F A
  let x' := e.symm x
  let y' := e.symm y
  have Ex := affine_apply (C:=C) h hh x'
  have Ey := affine_apply (C:=C) h hh y'
  change _ = AdjoinRoot.mk c (Q*(e (e.symm x)).val+C) at Ex
  change _ = AdjoinRoot.mk c (Q*(e (e.symm y)).val+C) at Ey
  rw [e.apply_symm_apply] at Ex Ey
  have E := add_left_cancel ((Ex.trans H).trans Ey.symm)
  have X := bounded_mk_injective hc ha ((Units.mul_right_inj h).mp E)
  exact e.symm.injective X

private theorem indicator_one_iff {c Q C : F[X]} [Fintype (AdjoinRoot c)] {A : ℕ}
    (h : (AdjoinRoot c)ˣ) (hh : (h:AdjoinRoot c) = AdjoinRoot.mk c Q)
    (y : AdjoinRoot c) :
    indicator A (offset c Q C A) h y = 1 ↔
      ∃ x : MonicDegK F A, AdjoinRoot.mk c (Q*x.val+C)=y := by
  unfold indicator
  rw [ite_eq_iff]
  simp only [and_true,zero_ne_one,and_false,or_false]
  unfold Part54CStripAffine.affineImage
  rw [mem_image]
  constructor
  · rintro ⟨z,_,hz⟩
    obtain ⟨x,hx,E⟩ := z.2
    change AdjoinRoot.mk c x = (z:AdjoinRoot c) at E
    rw [←E] at hz
    exact ⟨degreeLTEquivMonicDegK F A ⟨x,hx⟩, (affine_apply h hh ⟨x,hx⟩).symm.trans hz⟩
  · rintro ⟨x,hx⟩
    let e := degreeLTEquivMonicDegK F A
    let z := e.symm x
    refine ⟨⟨AdjoinRoot.mk c z.val,⟨z.val,z.2,rfl⟩⟩,mem_univ _,?_⟩
    have E := affine_apply (C:=C) h hh z
    change _ = AdjoinRoot.mk c (Q*(e (e.symm x)).val+C) at E
    rw [e.apply_symm_apply] at E
    exact E.trans hx

set_option maxHeartbeats 800000 in
theorem hyperbola_eq_actual {c Q C J D t : F[X]} [Fintype (AdjoinRoot c)]
    [Fintype (AdjoinRoot c)ˣ] (hc : c.Monic) (A B : ℕ)
    (ha : A ≤ c.natDegree) (hb : B ≤ c.natDegree)
    (h j z : (AdjoinRoot c)ˣ)
    (hh : (h:AdjoinRoot c)=AdjoinRoot.mk c Q)
    (hj : (j:AdjoinRoot c)=AdjoinRoot.mk c J)
    (hz : (z:AdjoinRoot c)=AdjoinRoot.mk c t) :
    (hyperbolaCount A B Q C J D c t : ℝ) =
      ∑ u : (AdjoinRoot c)ˣ, indicator A (offset c Q C A) h (u:AdjoinRoot c) *
        indicator B (offset c J D B) j (↑(z*u⁻¹):AdjoinRoot c) := by
  let R := AdjoinRoot c
  let L := MonicDegK F A × MonicDegK F B
  let α (x : MonicDegK F A) := AdjoinRoot.mk c (Q*x.val+C)
  let β (y : MonicDegK F B) := AdjoinRoot.mk c (J*y.val+D)
  let S := (univ : Finset L).filter (fun x => α x.1*β x.2=(z:R))
  let f := indicator A (offset c Q C A) h
  let g := indicator B (offset c J D B) j
  let T : Finset Rˣ := (univ : Finset Rˣ).filter (fun u : Rˣ => f (u:R)=1 ∧ g (↑(z*u⁻¹):R)=1)
  have d_iff (x : L) : c ∣ (Q*x.1.val+C)*(J*x.2.val+D)-t ↔ α x.1*β x.2=(z:R) := by
    rw [←AdjoinRoot.mk_eq_mk,←hz,map_mul]
  have lhs : hyperbolaCount A B Q C J D c t = S.card := by
    unfold hyperbolaCount rowCount
    calc
      _ = (∑ x : MonicDegK F A, ∑ y : MonicDegK F B,
            if c ∣ (Q*x.val+C)*(J*y.val+D)-t then (1:ℕ) else 0) := by
        apply sum_congr
        · ext x
          simp
        intro x _
        rw [←sum_filter]
        simp only [sum_const,nsmul_eq_mul,mul_one]
        apply congrArg Finset.card
        ext y
        simp
      _ = _ := by
        rw [←Fintype.sum_prod_type
          (fun x : L => if c ∣ (Q*x.1.val+C)*(J*x.2.val+D)-t then (1:ℕ) else 0)]
        simp_rw [d_iff]
        rw [←sum_filter]
        simp only [sum_const,nsmul_eq_mul,mul_one]
        apply congrArg Finset.card
        ext x
        simp [S]
  have rhs : (∑ u : Rˣ, f (u:R)*g (↑(z*u⁻¹):R)) = (T.card:ℝ) := by
    have oneT : (∑ u ∈ T, (1:ℝ)) = (T.card:ℝ) := by simp
    rw [←oneT]
    unfold T
    rw [sum_filter]
    apply sum_congr rfl
    intro u _
    unfold f g indicator
    split <;> split <;> norm_num
  have card : S.card = T.card := by
    have good (x : L) (hx : x∈S) : α x.1*β x.2=(z:R) := (mem_filter.mp hx).2
    have unit (x : L) (hx : x∈S) : IsUnit (α x.1) :=
      isUnit_of_mul_isUnit_left ((good x hx).symm ▸ z.isUnit)
    let φ (x : L) (hx : x∈S) := (unit x hx).unit
    have φval (x : L) (hx : x∈S) : (φ x hx:R)=α x.1 := (unit x hx).unit_spec
    have φsecond (x : L) (hx : x∈S) : β x.2=(↑(z*(φ x hx)⁻¹):R) := by
      apply (Units.mul_right_inj (φ x hx)).mp
      rw [φval x hx,good x hx]
      change (z:R) = (φ x hx:R) * (↑(z*(φ x hx)⁻¹):R)
      rw [←Units.val_mul,mul_comm (φ x hx),mul_assoc,inv_mul_cancel,mul_one]
    apply card_bij φ
    · intro x hx
      refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
      · exact (indicator_one_iff h hh _).mpr ⟨x.1,(φval x hx).symm⟩
      · exact (indicator_one_iff j hj _).mpr ⟨x.2,φsecond x hx⟩
    · intro x hx y hy E
      exact Prod.ext (affine_injective hc ha h hh
        ((φval x hx).symm.trans ((congrArg Units.val E).trans (φval y hy))))
        (affine_injective hc hb j hj ((φsecond x hx).trans (E ▸ (φsecond y hy).symm)))
    · intro u hu
      obtain ⟨fu,gu⟩ := (mem_filter.mp hu).2
      obtain ⟨x,hx⟩ := (indicator_one_iff h hh _).mp fu
      obtain ⟨y,hy⟩ := (indicator_one_iff j hj _).mp gu
      have H : (x,y) ∈ S := by
        apply mem_filter.mpr
        refine ⟨mem_univ _,?_⟩
        change α x*β y=(z:R)
        change α x = (u:R) at hx
        change β y = (↑(z*u⁻¹):R) at hy
        rw [hx,hy,←Units.val_mul,mul_comm u,mul_assoc,inv_mul_cancel,mul_one]
      exact ⟨(x,y),H,Units.ext ((φval (x,y) H).trans hx)⟩
  rw [lhs,card,←rhs]

end
end SuperPolyChar2.Part54CStripPolynomialRectangle
#print axioms SuperPolyChar2.Part54CStripPolynomialRectangle.hyperbola_eq_actual
