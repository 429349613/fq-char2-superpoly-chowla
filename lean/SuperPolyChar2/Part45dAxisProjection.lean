import SuperPolyChar2.Part42bPrimeFrequencies

/-! # Polynomial coordinates for a two-axis fibre

The leading coefficient of a product of monic polynomials is fixed. The
projection records only the free high coefficients below that leading term,
together with a residue modulo the determinant. Its fibres are translates
of the determinant times the polynomials of bounded degree.
-/

namespace SuperPolyChar2.Part45d

open Polynomial
variable {K : Type*} [Field K]

/-- The free high coefficients start at `cut`; the fixed leading one at
`cut + k` is deliberately omitted. -/
def highDigits (cut k : ℕ) (P : K[X]) : Fin k → K :=
  fun i => P.coeff (cut + i.val)

/-- Equality of the free high coefficients is equivalent to cancellation
down to the cutoff on a monic layer. -/
theorem highDigits_eq_iff {cut k : ℕ} {P Q : K[X]} (hp : P.Monic) (hq : Q.Monic)
    (dp : P.natDegree = cut + k) (dq : Q.natDegree = cut + k) :
    highDigits cut k P = highDigits cut k Q ↔ (P - Q).degree < ↑cut := by
  have hdeg : P.degree = Q.degree := by
    rw [degree_eq_natDegree hp.ne_zero, degree_eq_natDegree hq.ne_zero, dp, dq]
  have htop := degree_sub_lt_left hdeg hp.ne_zero (hp.trans hq.symm)
  rw [degree_eq_natDegree hp.ne_zero, dp] at htop
  rw [degree_lt_iff_coeff_zero]
  constructor
  · intro h i hi
    by_cases below : i < cut + k
    · let j : Fin k := ⟨i - cut, by omega⟩
      have hj : cut + j.val = i := by dsimp [j]; omega
      have e := congrFun h j
      simpa only [highDigits, hj, coeff_sub, sub_eq_zero] using e
    · exact (degree_lt_iff_coeff_zero _ _).mp htop i (by omega)
  · intro h
    funext i
    simpa only [coeff_sub, sub_eq_zero, highDigits] using h (cut+i.val) (by omega)

/-- A polynomial residue with no choice of representatives and an ordered
tuple of the free high coefficients. -/
noncomputable def axisProjection (D L M : K[X]) (cut k : ℕ) (U : K[X]) :=
  ((L * U) %ₘ D, highDigits cut k (M * U))

/-- Exact fibres of the projection at determinant degree `e`, with
`r = e+k+1` and fibre dimension `m = d+1-r`. The polynomial `L`
represents a unit modulo `D`. -/
theorem axisProjection_eq_iff {D L M U V : K[X]} {d e r k m : ℕ}
    (hD : D.Monic) (hM : M.Monic) (hU : U.Monic) (hV : V.Monic)
    (hL : IsCoprime D L)
    (dD : D.natDegree = e) (dM : M.natDegree = r)
    (dU : U.natDegree = d) (dV : V.natDegree = d)
    (hr : r = e + k + 1) (hd : d + 1 = m + r) :
    axisProjection D L M (d+e+1) k U = axisProjection D L M (d+e+1) k V ↔
      ∃ w : K[X], w.degree < ↑m ∧ U = V + D*w := by
  have prodDeg (W : K[X]) (hw : W.Monic) (dw : W.natDegree = d) :
      (M*W).natDegree = d+e+1+k := by
    rw [natDegree_mul hM.ne_zero hw.ne_zero, dM, dw]; omega
  have low : (L*U) %ₘ D = (L*V) %ₘ D ↔ D ∣ U - V := by
    rw [← sub_eq_zero, ← sub_modByMonic, ← mul_sub, modByMonic_eq_zero_iff_dvd hD]
    exact ⟨hL.dvd_of_dvd_mul_left, fun h => h.mul_left L⟩
  unfold axisProjection
  rw [Prod.mk.injEq, low, highDigits_eq_iff (hM.mul hU) (hM.mul hV)
    (prodDeg U hU dU) (prodDeg V hV dV), ← mul_sub]
  have bound (w : K[X]) : (M*(D*w)).degree < ↑(d+e+1) ↔ w.degree < ↑m := by
    by_cases hw : w = 0
    · simp [hw]
    · rw [degree_eq_natDegree (mul_ne_zero hM.ne_zero (mul_ne_zero hD.ne_zero hw)),
        degree_eq_natDegree hw,
        natDegree_mul hM.ne_zero (mul_ne_zero hD.ne_zero hw), natDegree_mul hD.ne_zero hw,
        dM, dD]
      simpa only [Nat.cast_withBot, WithBot.coe_lt_coe] using
        (show r+(e+w.natDegree) < d+e+1 ↔ w.natDegree < m by omega)
  constructor
  · rintro ⟨⟨w, he⟩, hb⟩
    exact ⟨w, (bound w).mp (he ▸ hb), by linear_combination he⟩
  · rintro ⟨w, hw, he⟩
    have hh : U-V = D*w := by linear_combination he
    exact ⟨⟨w, hh⟩, hh ▸ (bound w).mpr hw⟩

open Char2Chowla.Part27a1

/-- On a monic layer each nonempty fibre has exactly `|K|^m` elements.
This includes the zero-dimensional boundary `m = 0`. -/
theorem axisProjection_fibre_card [Fintype K] {D L M : K[X]} {d e r k m : ℕ}
    (hD : D.Monic) (hM : M.Monic) (hL : IsCoprime D L)
    (dD : D.natDegree = e) (dM : M.natDegree = r)
    (hr : r = e+k+1) (hd : d+1 = m+r) (V : MonicDegK K d) :
    Nat.card {U : MonicDegK K d //
      axisProjection D L M (d+e+1) k U.1 = axisProjection D L M (d+e+1) k V.1} =
      Fintype.card K ^ m := by
  let fibre := {U : MonicDegK K d //
      axisProjection D L M (d+e+1) k U.1 = axisProjection D L M (d+e+1) k V.1}
  have short (w : degreeLT K m) : (D*w.1).degree < V.1.degree := by
    rw [degree_eq_natDegree V.2.1.ne_zero, V.2.2]
    by_cases hw : w.1 = 0
    · simp [hw]
    · rw [degree_eq_natDegree (mul_ne_zero hD.ne_zero hw), natDegree_mul hD.ne_zero hw, dD]
      have hw' := mem_degreeLT.mp w.2
      rw [degree_eq_natDegree hw] at hw'
      have hw'' : w.1.natDegree < m := by exact_mod_cast hw'
      exact_mod_cast (show e+w.1.natDegree < d by omega)
  let param (w : degreeLT K m) : fibre := by
    let U := V.1 + D*w.1
    have hu : U.Monic := V.2.1.add_of_left (short w)
    have du : U.natDegree = d := (natDegree_add_eq_left_of_degree_lt (short w)).trans V.2.2
    exact ⟨⟨U, hu, du⟩, (axisProjection_eq_iff hD hM hu V.2.1 hL dD dM du V.2.2 hr hd).mpr
      ⟨w.1, mem_degreeLT.mp w.2, rfl⟩⟩
  have bij : Function.Bijective param := by
    constructor
    · intro u w he
      have hh := congrArg (fun z : fibre => z.1.1) he
      change V.1+D*u.1 = V.1+D*w.1 at hh
      exact Subtype.ext (mul_left_cancel₀ hD.ne_zero (add_left_cancel hh))
    · intro U
      obtain ⟨w, hw, he⟩ := (axisProjection_eq_iff hD hM U.1.2.1 V.2.1 hL dD dM
        U.1.2.2 V.2.2 hr hd).mp U.2
      exact ⟨⟨w, mem_degreeLT.mpr hw⟩, Subtype.ext (Subtype.ext he.symm)⟩
  let := fintypeDegreeLTK K m
  calc Nat.card fibre = Nat.card (degreeLT K m) := Nat.card_congr (Equiv.ofBijective param bij).symm
       _ = Fintype.card K ^ m := by rw [Nat.card_eq_fintype_card, card_degreeLTK]; rfl

/-- Bézout reduction of the two axis congruences, with an explicit lift
of every admissible pair. The two rows are written in coordinate order. -/
theorem axis_smith_image (a b c f s t U V : K[X]) (hab : s*a+t*b=1) :
    (∃ x y : K[X], a*x+b*y=U ∧ c*x+f*y=V) ↔
      a*f-b*c ∣ V-(s*c+t*f)*U := by
  constructor
  · rintro ⟨x, y, rfl, rfl⟩
    refine ⟨s*y-t*x, ?_⟩
    linear_combination -(c*x+f*y)*hab
  · rintro ⟨w, hw⟩
    refine ⟨s*U-b*w, t*U+a*w, ?_, ?_⟩
    · linear_combination U*hab
    · linear_combination -hw

/-- The Bézout multiplier in the first projection is a unit modulo the
determinant whenever both rows are primitive. -/
theorem axis_smith_coprime (a b c f s t v w : K[X])
    (hab : s*a+t*b=1) (hcf : v*c+w*f=1) :
    IsCoprime (a*f-b*c) (s*c+t*f) := by
  refine ⟨w*s-v*t, v*a+w*b, ?_⟩
  linear_combination (v*c+w*f)*hab + hcf

open SuperPolyChar2.Part32a
variable [Fintype K] [CharP K 2]

private theorem axis_cramer_high (π τ F : K[X]) :
    axisDet π τ * axisE π F = axisE π τ * axisD π F + π * axisD τ F := by
  have alg (a b c f x y : K[X]) :
      (b*c+a*f)*(b*x+X*a*y) = (b*f+X*a*c)*(b*y+a*x)+(b^2+X*a^2)*(f*y+c*x) := by
    linear_combination -(b^2*f*y+X*a^2*c*x)*(two_eq_zero_polyK (K:=K))
  calc
    _ = (split0K π*split0K τ+X*split1K π*split1K τ) * axisD π F +
        ((split0K π)^2+X*(split1K π)^2) * axisD τ F := by
      rw [axisE_eq, axisD_eq, axisD_eq]
      exact alg _ _ _ _ _ _
    _ = _ := by rw [←axisE_eq, ←frobenius_split_exists_K π]

/-- Equality of the residue and the free high digits characterizes the actual
joint Frobenius-axis image on the odd degree layer. The determinant need not
be monic. -/
theorem axis_pair_image {π τ s t : K[X]} {A d r k : ℕ}
    (hπ : π.Monic) (hτ : τ.Monic) (dπ : π.natDegree = r) (dτ : τ.natDegree = r)
    (hdet : axisDet π τ ≠ 0) (hk : (axisDet π τ).natDegree+k+1=r)
    (hs : s*split1K π+t*split0K π=1) (hA : A+r=2*d+1)
    (U V : MonicDegK K d) :
    (∃ F : MonicDegK K A, axisD π F.1=U.1 ∧ axisD τ F.1=V.1) ↔
      axisDet π τ ∣ V.1-(s*split1K τ+t*split0K τ)*U.1 ∧
      highDigits (d+(axisDet π τ).natDegree+1) k (axisE π τ * U.1) =
        highDigits (d+(axisDet π τ).natDegree+1) k (π * V.1) := by
  have pdeg : (π*τ).natDegree=2*r := by rw [natDegree_mul hπ.ne_zero hτ.ne_zero,dπ,dτ]; omega
  have sig := (frobSplitEquivEvenK (K:=K) r ⟨π*τ,hπ.mul hτ,pdeg⟩).1.2
  change (axisE π τ).Monic ∧ (axisE π τ).natDegree=r at sig
  have uw := U.2
  have vw := V.2
  have du : (axisE π τ * U.1).natDegree=d+(axisDet π τ).natDegree+1+k := by
    rw [natDegree_mul sig.1.ne_zero uw.1.ne_zero, sig.2, uw.2]; omega
  have dv : (π * V.1).natDegree=d+(axisDet π τ).natDegree+1+k := by
    rw [natDegree_mul hπ.ne_zero vw.1.ne_zero, dπ, vw.2]; omega
  rw [highDigits_eq_iff (sig.1.mul uw.1) (hπ.mul vw.1) du dv, CharTwo.sub_eq_add
    (axisE π τ * U.1) (π * V.1)]
  have det : split1K π*split0K τ-split0K π*split1K τ = axisDet π τ := by
    rw [CharTwo.sub_eq_add]; unfold axisDet; ring
  have smith := axis_smith_image (split1K π) (split0K π) (split1K τ) (split0K τ) s t U.1 V.1 hs
  rw [det] at smith
  have bd (E : K[X]) : (axisDet π τ * E).degree < ↑(d+(axisDet π τ).natDegree+1) ↔
      E.degree < ↑(d+1) := by
    by_cases he : E=0
    · simp [he]
    · rw [degree_eq_natDegree (mul_ne_zero hdet he), degree_eq_natDegree he,
        natDegree_mul hdet he]
      exact_mod_cast (show (axisDet π τ).natDegree+E.natDegree < d+(axisDet π τ).natDegree+1
        ↔ E.natDegree < d+1 by omega)
  constructor
  · rintro ⟨F, hu, hv⟩
    have hdeg : (π*F.1).natDegree=2*d+1 := by
      rw [natDegree_mul hπ.ne_zero F.2.1.ne_zero, dπ, F.2.2]; omega
    have he := (frobSplitEquivOddK (K:=K) d ⟨π*F.1,hπ.mul F.2.1,hdeg⟩).1.2
    refine ⟨smith.mp ⟨split0K F.1, split1K F.1, ?_, ?_⟩, ?_⟩
    · rw [←hu,axisD_eq]; ring
    · rw [←hv,axisD_eq]; ring
    · rw [←hu,←hv,←axis_cramer_high]
      exact (bd _).mpr (mem_degreeLT.mp he)
  · rintro ⟨hlow,hhigh⟩
    obtain ⟨x,y,hx,hy⟩ := smith.mpr hlow
    let F := x^2+X*y^2
    have axes (p : K[X]) : axisD p F=split1K p*x+split0K p*y := by
      rw [axisD_eq,show F=x^2+X*y^2 from rfl,split0K_frob,split1K_frob]; ring
    have hu := (axes π).trans hx
    have hv := (axes τ).trans hy
    rw [←hu,←hv,←axis_cramer_high] at hhigh
    have he := (bd _).mp hhigh
    let P := (frobSplitEquivOddK (K:=K) d).symm
      (⟨axisE π F,mem_degreeLT.mpr he⟩, U)
    have hprod : π*F=P.1 := by
      change π*F=(axisE π F)^2+X*U.1^2
      rw [←hu]; exact axis_frob_identity π F
    have hm : (π*F).Monic := hprod ▸ P.2.1
    have hf := hπ.of_mul_monic_left hm
    have dn := P.2.2
    rw [←hprod, natDegree_mul hπ.ne_zero hf.ne_zero, dπ] at dn
    exact ⟨⟨F, hf, by omega⟩, hu, hv⟩

end SuperPolyChar2.Part45d
