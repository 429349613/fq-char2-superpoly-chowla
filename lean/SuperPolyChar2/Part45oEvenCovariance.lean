import SuperPolyChar2.Part45jAxisCovariance

/-! # Matched fibres on the even total-degree layer

Writing a monic input as `X^A + u` translates both odd Frobenius
coordinates. On the box `deg u < A` the even layer uses one more free
high digit than the odd layer. The joint label therefore has dimension
`r`, while each individual label fibre has dimension `d-r`.
-/
namespace SuperPolyChar2.Part45o

open Polynomial Finset Char2Chowla.Part27a1 Part32a Part45d Part45j Part39a
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK

omit [Fintype K] in
private theorem highDigits_add (n k : ℕ) (P Q : K[X]) :
    highDigits n k (P+Q) = highDigits n k P + highDigits n k Q := by
  funext i; exact coeff_add _ _ _

omit [Fintype K] in
private theorem highDigits_X (n k : ℕ) (P : K[X]) :
    highDigits (n+1) k (X*P) = highDigits n k P := by
  funext i
  simp only [highDigits, show n+1+i.val=n+i.val+1 by omega, coeff_X_mul]

/-- Linear projection on the box of polynomials of degree less than `d`. -/
noncomputable def boxLabel (D L M : K[X]) (hD : D.Monic) (d k : ℕ) (U : degreeLT K d) :
    degreeLT K D.natDegree × (Fin k → K) :=
  (⟨(L*U.1) %ₘ D, mem_degreeLT.mpr (by
    rw [←degree_eq_natDegree hD.ne_zero]
    exact degree_modByMonic_lt _ hD)⟩, highDigits (d+D.natDegree) k (M*U.1))

/-- The even box is affinely isomorphic to the odd projection with the
high coefficient multiplier shifted by one digit. This accounts for the
extra digit without changing any fibre multiplicity. -/
theorem boxLabel_uniform {D L M : K[X]} {d r k m : ℕ} (hD : D.Monic)
    (hM : M.Monic) (hL : IsCoprime D L) (dm : M.natDegree=r)
    (hk : r=D.natDegree+k) (hd : d=m+r) :
    ∀ g, Fintype.card {u : degreeLT K d // boxLabel D L M hD d k u=g} =
      Fintype.card K ^ m := by
  classical
  let e := degreeLTEquivMonicDegK K d
  let p := axisLabel D L (X*M) hD d k
  let q := boxLabel D L M hD d k
  let t := p (e 0)
  have transf (u : degreeLT K d) : p (e u) = t+q u := by
    apply Prod.ext
    · apply Subtype.ext
      change (L*(X^d + u.1)) %ₘ D = (L*(X^d + 0)) %ₘ D + (L*u.1) %ₘ D
      rw [add_zero,mul_add,add_modByMonic]
    · change highDigits (d+D.natDegree+1) k (X*M*(X^d+u.1)) =
        highDigits (d+D.natDegree+1) k (X*M*(X^d+0)) + highDigits (d+D.natDegree) k (M*u.1)
      rw [add_zero,mul_add,highDigits_add,mul_assoc X M u.1,highDigits_X]
  intro g
  let fibre := e.subtypeEquiv (p := fun u => q u=g) (q := fun v => p v=t+g)
    (fun u => by rw [transf,add_right_inj])
  calc
    _ = Fintype.card {v // p v=t+g} := Fintype.card_congr fibre
    _ = _ := axisLabel_uniform hD (monic_X.mul hM) hL
      (show (X*M).natDegree=r+1 by rw [natDegree_mul X_ne_zero hM.ne_zero,natDegree_X,dm]; omega)
      (by omega) (by omega) _

private theorem shifted_label_uniform {D L M : K[X]} {d r k m : ℕ} (hD : D.Monic)
    (hM : M.Monic) (hL : IsCoprime D L) (dm : M.natDegree=r)
    (hk : r=D.natDegree+k) (hd : d=m+r) (t : degreeLT K d) :
    ∀ g, Fintype.card {u : degreeLT K d // boxLabel D L M hD d k (u-t)=g} =
      Fintype.card K ^ m := by
  classical
  intro g
  let e : degreeLT K d ≃ degreeLT K d := Equiv.subRight t
  let e' := e.subtypeEquiv (p := fun u => boxLabel D L M hD d k (u-t)=g)
    (q := fun v => boxLabel D L M hD d k v=g) (fun _ => Iff.rfl)
  exact (Fintype.card_congr e').trans (boxLabel_uniform hD hM hL dm hk hd g)

omit [Fintype K] in
private theorem mul_lt {M W : K[X]} {r n : ℕ} (hm : M≠0) (dm : M.natDegree=r) :
    (M*W).degree < ↑(r+n) ↔ W.degree < ↑n := by
  by_cases hw : W=0
  · simp [hw]
  · rw [degree_eq_natDegree (mul_ne_zero hm hw),degree_eq_natDegree hw,
      natDegree_mul hm hw,dm]
    exact_mod_cast (Nat.add_lt_add_iff_left (k:=r))

omit [Fintype K] in
private theorem highDigits_box_eq {P Q : K[X]} {cut k : ℕ}
    (hp : P.degree < ↑(cut+k)) (hq : Q.degree < ↑(cut+k)) :
    highDigits cut k P = highDigits cut k Q ↔ (P-Q).degree < ↑cut := by
  rw [degree_lt_iff_coeff_zero]
  constructor
  · intro eqn i hi
    by_cases h : i < cut+k
    · let j : Fin k := ⟨i-cut,by omega⟩
      have hj : cut+j.val=i := by dsimp [j];omega
      simpa only [highDigits,hj,coeff_sub,sub_eq_zero] using congrFun eqn j
    · rw [coeff_sub,(degree_lt_iff_coeff_zero _ _).mp hp _ (by omega),
        (degree_lt_iff_coeff_zero _ _).mp hq _ (by omega),sub_self]
  · intro h;funext i
    simpa only [coeff_sub,sub_eq_zero,highDigits] using h (cut+i.val) (by omega)

variable [CharP K 2]

private theorem cramer (π τ F : K[X]) :
    axisDet π τ * axisE π F = axisE π τ * axisD π F + π * axisD τ F := by
  have alg (a b c f x y : K[X]) :
      (b*c+a*f)*(b*x+X*a*y) = (b*f+X*a*c)*(b*y+a*x)+(b^2+X*a^2)*(f*y+c*x) := by
    linear_combination -(b^2*f*y+X*a^2*c*x)*(two_eq_zero_polyK (K:=K))
  calc _ = (split0K π*split0K τ+X*split1K π*split1K τ)*axisD π F +
      ((split0K π)^2+X*(split1K π)^2)*axisD τ F := by
        rw [axisE_eq,axisD_eq,axisD_eq]; exact alg _ _ _ _ _ _
       _ = _ := by rw [←axisE_eq,←frobenius_split_exists_K π]

private theorem frob_lt {F : K[X]} {d : ℕ} :
    F.degree < ↑(2*d) ↔ (split0K F).degree < ↑d ∧ (split1K F).degree < ↑d := by
  simp only [degree_lt_iff_coeff_zero]
  constructor
  · intro h
    exact ⟨fun j hj => by rw [coeff_split0K,h _ (by omega),map_zero],
      fun j hj => by rw [coeff_split1K,h _ (by omega),map_zero]⟩
  · rintro ⟨h₀,h₁⟩ j hj
    by_cases h : j%2=0
    · have eqn := h₀ (j/2) (by omega)
      rw [coeff_split0K,show 2*(j/2)=j by omega] at eqn
      simpa using eqn
    · have eqn := h₁ (j/2) (by omega)
      rw [coeff_split1K,show 2*(j/2)+1=j by omega] at eqn
      simpa using eqn

/-- The linear joint image before translation to the monic input layer. -/
theorem even_box_image {π τ D s t : K[X]} {A d r k : ℕ}
    (hπ : π.Monic) (hτ : τ.Monic) (hD : D.Monic)
    (assoc : Associated D (axisDet π τ)) (dπ : π.natDegree=r) (dτ : τ.natDegree=r)
    (hk : r=D.natDegree+k) (hA : A+r=2*d)
    (hs : s*split1K π+t*split0K π=1) (U V : degreeLT K d) :
    (∃ F : degreeLT K A, axisD π F.1=U.1 ∧ axisD τ F.1=V.1) ↔
      boxLabel D (s*split1K τ+t*split0K τ) (axisE π τ) hD d k U =
        boxLabel D 1 π hD d k V := by
  have hdet : axisDet π τ ≠ 0 := fun hh => hD.ne_zero (assoc.eq_zero_iff.mpr hh)
  have de : D.natDegree = (axisDet π τ).natDegree := le_antisymm
    (natDegree_le_of_dvd assoc.dvd hdet) (natDegree_le_of_dvd assoc.symm.dvd hD.ne_zero)
  have dprod : (π*τ).natDegree=2*r := by rw [natDegree_mul hπ.ne_zero hτ.ne_zero,dπ,dτ];omega
  have sig := (frobSplitEquivEvenK (K:=K) r ⟨π*τ,hπ.mul hτ,dprod⟩).1.2
  change (axisE π τ).Monic ∧ (axisE π τ).natDegree=r at sig
  have ncut : d+D.natDegree+k=r+d := by omega
  have hu : (axisE π τ*U.1).degree < ↑(d+D.natDegree+k) := by
    rw [ncut]; exact (mul_lt sig.1.ne_zero sig.2).mpr (mem_degreeLT.mp U.2)
  have hv : (π*V.1).degree < ↑(d+D.natDegree+k) := by
    rw [ncut]; exact (mul_lt hπ.ne_zero dπ).mpr (mem_degreeLT.mp V.2)
  simp only [boxLabel,Prod.mk.injEq,Subtype.mk.injEq,one_mul]
  rw [@eq_comm _ (_ %ₘ D) (V.1 %ₘ D), ←sub_eq_zero, ←sub_modByMonic,
    modByMonic_eq_zero_iff_dvd hD,assoc.dvd_iff_dvd_left,highDigits_box_eq hu hv,
    CharTwo.sub_eq_add (axisE π τ * U.1) (π * V.1)]
  have smith := axis_smith_image (split1K π) (split0K π) (split1K τ) (split0K τ) s t U.1 V.1 hs
  rw [show split1K π*split0K τ-split0K π*split1K τ=axisDet π τ by
    rw [CharTwo.sub_eq_add];unfold axisDet;ring] at smith
  have pdeg (F : K[X]) : F.degree < ↑A ↔
      (axisE π F).degree < ↑d ∧ (axisD π F).degree < ↑d := by
    rw [←mul_lt hπ.ne_zero dπ, show r+A=2*d by omega]
    exact frob_lt
  have bd (E : K[X]) : (axisDet π τ*E).degree < ↑(d+D.natDegree) ↔ E.degree < ↑d := by
    rw [show d+D.natDegree=(axisDet π τ).natDegree+d by omega]
    exact mul_lt hdet rfl
  constructor
  · rintro ⟨F,p,q⟩
    refine ⟨smith.mp ⟨split0K F.1,split1K F.1,?_,?_⟩,?_⟩
    · rw [←p,axisD_eq];ring
    · rw [←q,axisD_eq];ring
    · rw [←p,←q,←cramer,bd]
      exact ((pdeg _).mp (mem_degreeLT.mp F.2)).1
  · rintro ⟨lo,hi⟩
    obtain ⟨x,y,hx,hy⟩ := smith.mpr lo
    let F := x^2+X*y^2
    have axes (p : K[X]) : axisD p F=split1K p*x+split0K p*y := by
      rw [axisD_eq,show F=x^2+X*y^2 from rfl,split0K_frob,split1K_frob];ring
    have u := (axes π).trans hx
    have v := (axes τ).trans hy
    rw [←u,←v,←cramer,bd] at hi
    exact ⟨⟨F,mem_degreeLT.mpr ((pdeg _).mpr ⟨hi,u ▸ mem_degreeLT.mp U.2⟩)⟩,u,v⟩

/-- The actual odd Frobenius coordinate on the monic even-product layer.
It can have any leading coefficient, including zero. -/
noncomputable def evenAxis {A d r : ℕ} {π : K[X]} (hπ : π.Monic) (dπ : π.natDegree=r)
    (hA : A+r=2*d) (F : MonicDegK K A) : degreeLT K d :=
  let hp : (π*F.1).natDegree=2*d := by
    rw [natDegree_mul hπ.ne_zero F.2.1.ne_zero,dπ,F.2.2];omega
  (frobSplitEquivEvenK (K:=K) d ⟨π*F.1,hπ.mul F.2.1,hp⟩).2

/-- Translation of the projection by the coordinate of the reference
polynomial `X^A`. -/
noncomputable def evenLabel {A d r : ℕ} {π : K[X]}
    (hπ : π.Monic) (dπ : π.natDegree=r) (hA : A+r=2*d)
    (D L M : K[X]) (hD : D.Monic) (k : ℕ) (U : degreeLT K d) :=
  boxLabel D L M hD d k
    (U-evenAxis hπ dπ hA ⟨X^A,monic_X_pow _,natDegree_X_pow _⟩)

private theorem even_image {A d r k : ℕ} {π τ D s t : K[X]}
    (hπ : π.Monic) (hτ : τ.Monic) (dπ : π.natDegree=r) (dτ : τ.natDegree=r)
    (hD : D.Monic) (assoc : Associated D (axisDet π τ)) (hr : r=D.natDegree+k)
    (hA : A+r=2*d) (hs : s*split1K π+t*split0K π=1) (U V : degreeLT K d) :
    (∃ F : MonicDegK K A, evenAxis hπ dπ hA F=U ∧ evenAxis hτ dτ hA F=V) ↔
      evenLabel hπ dπ hA D (s*split1K τ+t*split0K τ) (axisE π τ) hD k U =
        evenLabel hτ dτ hA D 1 π hD k V := by
  let H : MonicDegK K A := ⟨X^A,monic_X_pow _,natDegree_X_pow _⟩
  let u₀ := evenAxis hπ dπ hA H
  let v₀ := evenAxis hτ dτ hA H
  change _ ↔ boxLabel _ _ _ _ _ _ (U-u₀) = boxLabel _ _ _ _ _ _ (V-v₀)
  rw [←even_box_image hπ hτ hD assoc dπ dτ hr hA hs]
  constructor
  · rintro ⟨F,hx,hy⟩
    refine ⟨(degreeLTEquivMonicDegK K A).symm F,?_,?_⟩
    · change axisD π (F.1-X^A)=U.1-axisD π (X^A)
      rw [CharTwo.sub_eq_add,axisD_add,←hx,CharTwo.sub_eq_add];rfl
    · change axisD τ (F.1-X^A)=V.1-axisD τ (X^A)
      rw [CharTwo.sub_eq_add,axisD_add,←hy,CharTwo.sub_eq_add];rfl
  · rintro ⟨u,hx,hy⟩
    refine ⟨degreeLTEquivMonicDegK K A u,Subtype.ext ?_,Subtype.ext ?_⟩
    · change axisD π (X^A+u.1)=U.1
      change axisD π u.1=U.1-axisD π (X^A) at hx
      rw [axisD_add,hx];ring
    · change axisD τ (X^A+u.1)=V.1
      change axisD τ u.1=V.1-axisD τ (X^A) at hy
      rw [axisD_add,hy];ring

/-- Joint-image and uniformity properties of the actual even-product axes. -/
theorem even_axis_geometry {A d r k m : ℕ} {π τ D s t : K[X]}
    (pπ : Irreducible π) (pτ : Irreducible τ) (hne : π≠τ)
    (hπ : π.Monic) (hτ : τ.Monic) (dπ : π.natDegree=r) (dτ : τ.natDegree=r)
    (hD : D.Monic) (assoc : Associated D (axisDet π τ))
    (hr : r=D.natDegree+k) (hd : d=m+r) (hA : A+r=2*d)
    (hs : s*split1K π+t*split0K π=1) :
    let x := evenAxis hπ dπ hA
    let y := evenAxis hτ dτ hA
    let px := evenLabel hπ dπ hA D (s*split1K τ+t*split0K τ) (axisE π τ) hD k
    let py := evenLabel hτ dτ hA D 1 π hD k
    Function.Injective (fun a => (x a,y a)) ∧ (∀ a, px (x a)=py (y a)) ∧
      (∀ u v, px u=py v → ∃ a, x a=u ∧ y a=v) ∧
      (∀ g, Fintype.card {u // px u=g}=Fintype.card K^m) ∧
      (∀ g, Fintype.card {v // py v=g}=Fintype.card K^m) := by
  let im := even_image hπ hτ dπ dτ hD assoc hr hA hs
  have hprim := (frobenius_split_squarefree_iff_isCoprime_K (split0K τ) (split1K τ)).mp
    ((frobenius_split_exists_K τ) ▸ pτ.squarefree)
  obtain ⟨v,w,hw⟩ := hprim.symm
  have hc := axis_smith_coprime (split1K π) (split0K π) (split1K τ) (split0K τ) s t v w hs hw
  rw [show split1K π*split0K τ-split0K π*split1K τ = axisDet π τ by
    rw [CharTwo.sub_eq_add];unfold axisDet;ring] at hc
  have hp : (π*τ).natDegree=2*r := by rw [natDegree_mul hπ.ne_zero hτ.ne_zero,dπ,dτ];omega
  have sig := (frobSplitEquivEvenK (K:=K) r ⟨π*τ,hπ.mul hτ,hp⟩).1.2
  change (axisE π τ).Monic ∧ (axisE π τ).natDegree=r at sig
  refine ⟨?_,fun _ => (im _ _).mp ⟨_,rfl,rfl⟩, fun U V => (im U V).mpr, ?_, ?_⟩
  · intro F H he;apply Subtype.ext
    apply Part42a.axis_pair_injective hπ hτ pπ pτ hne
    exact congrArg (fun z : degreeLT K d × degreeLT K d => (z.1.1,z.2.1)) he
  · exact shifted_label_uniform hD sig.1 (hc.of_isCoprime_of_dvd_left assoc.dvd) sig.2 hr hd _
  · exact shifted_label_uniform hD hπ isCoprime_one_right dπ hr hd _

/-- Conditional product formula on all monic inputs of degree `A`, with
arbitrary weights on the actual even axes. -/
theorem even_axis_product_mean {A d r k m : ℕ} {π τ D s t : K[X]}
    (pπ : Irreducible π) (pτ : Irreducible τ) (hne : π≠τ)
    (hπ : π.Monic) (hτ : τ.Monic) (dπ : π.natDegree=r) (dτ : τ.natDegree=r)
    (hD : D.Monic) (assoc : Associated D (axisDet π τ))
    (hr : r=D.natDegree+k) (hd : d=m+r) (hA : A+r=2*d) (hs : s*split1K π+t*split0K π=1)
    (f g : degreeLT K d → ℝ) :
    wAvg (fun F => f (evenAxis hπ dπ hA F) * g (evenAxis hτ dτ hA F)) =
      wAvg (fun z =>
        fibreMean (evenLabel hπ dπ hA D (s*split1K τ+t*split0K τ) (axisE π τ) hD k) f z *
        fibreMean (evenLabel hτ dτ hA D 1 π hD k) g z) := by
  obtain ⟨inj,matchAxes,onto,ux,uy⟩ := even_axis_geometry pπ pτ hne hπ hτ dπ dτ hD assoc hr hd hA hs
  exact matched_product_mean _ _ _ _ inj matchAxes onto ux uy _ _

/-- The even joint projection has `r` free digits. Normalized centred
covariances of arbitrary externally indexed weights satisfy the same
constant-one inequality as on odd axes. -/
theorem even_axis_covariance_sq_le {B : Type*} [Fintype B] {A d r k m : ℕ} {π τ D s t : K[X]}
    (pπ : Irreducible π) (pτ : Irreducible τ) (hne : π≠τ)
    (hπ : π.Monic) (hτ : τ.Monic) (dπ : π.natDegree=r) (dτ : τ.natDegree=r)
    (hD : D.Monic) (assoc : Associated D (axisDet π τ))
    (hr : r=D.natDegree+k) (hd : d=m+r) (hA : A+r=2*d) (hs : s*split1K π+t*split0K π=1)
    (f g : B → degreeLT K d → ℝ) :
    (wAvg (fun b => wAvg (fun F =>
      (f b (evenAxis hπ dπ hA F) - wAvg (f b)) *
      (g b (evenAxis hτ dτ hA F) - wAvg (g b)))))^2 ≤
      projectionEnergy (evenLabel hπ dπ hA D (s*split1K τ+t*split0K τ) (axisE π τ) hD k) f *
      projectionEnergy (evenLabel hτ dτ hA D 1 π hD k) g := by
  obtain ⟨inj,matchAxes,onto,ux,uy⟩ := even_axis_geometry pπ pτ hne hπ hτ dπ dτ hD assoc hr hd hA hs
  exact matched_covariance_sq_le _ _ _ _ inj matchAxes onto ux uy _ _

end SuperPolyChar2.Part45o
