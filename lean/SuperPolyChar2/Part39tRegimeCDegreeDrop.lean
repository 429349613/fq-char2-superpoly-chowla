import SuperPolyChar2.Part39eLinearTypeII
import SuperPolyChar2.Part39qEvenAxis
import SuperPolyChar2.Part39fWitnessTuples
import SuperPolyChar2.Part39cWitnessFibre
import SuperPolyChar2.Part35a1UnifDirAndCrossColl

/-! # Arbitrary affine offsets and the degree-drop exceptional set

The offset may have the same degree as the dilated variable. In particular the
conductor can be identically zero on an individual row with squarefree input.
-/
namespace SuperPolyChar2.Part39t

open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27a3A Char2Chowla.Part27b1A
open Char2Chowla.Part27b1 Char2Chowla.Part27b2A Char2Chowla.Part27b2C Char2Chowla.Part27b2D
open SuperPolyChar2.Part32a SuperPolyChar2.Part32b SuperPolyChar2.Part32d SuperPolyChar2.Part33b
open SuperPolyChar2.Part33c1 SuperPolyChar2.Part34 SuperPolyChar2.Part39
open SuperPolyChar2.Part39a SuperPolyChar2.Part39c SuperPolyChar2.Part39f
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable local instance part39tRegimeCDegreeDropInst1 (L : Type*) [Field L] [Fintype L] (n : ℕ) :
    Fintype (degreeLT L n) := fintypeDegreeLTK L n

/-- The odd axis reduction to an affine progression on the full low-digit box.
There is no size or leading-coefficient hypothesis on the constant polynomial. -/
theorem prob_affine_axis_le {n r d m : ℕ} {π : K[X]}
    (hπm : π.Monic) (hπi : Irreducible π) (hπd : π.natDegree = r)
    (hodd : n+r = 2*d+1) (hm : d+m=n) (hn : 0<n)
    (Q C : K[X]) (E : K[X] → Prop) :
    probMonicDegK K n (fun G => E (Q * axisD π G + C)) ≤
      (((univ : Finset (degreeLT K d)).filter
        (fun x => E (Q*x.1+(Q*Polynomial.X^d+C)))).card : ℝ) / (qK K : ℝ)^d := by
  classical
  have h := prob_axisD_le (h_s := 0) hπm hπi hπd hodd hm (by simpa using hn)
    (fun U => E (Q*U+C))
  simpa only [add_zero] using h.trans_eq (by
    rw [probMonicDegK_eq_avg_degLT, card_degreeLTK, Nat.cast_pow]
    congr 1
    have hval (x : degreeLT K d) :
        Q * (monicOfDegLT d x).1 + C = Q*x.1+(Q*Polynomial.X^d+C) := by
      change Q*(Polynomial.X^d + x.1)+C = _; ring
    simp only [hval, Finset.sum_boole])

set_option maxHeartbeats 800000 in
/-- The error estimate includes zero conductors. No lower degree bound on
the output, monicity of the output, or bound on the moving shift is required. -/
theorem prob_raw_degree_drop {n r d m κ : ℕ} {π c : K[X]}
    (hπm : π.Monic) (hπi : Irreducible π) (hπd : π.natDegree = r)
    (hodd : n+r = 2*d+1) (hm : d+m=n) (hn : 0<n) (hc : c.Monic)
    (hκ : κ ≤ d) (a : K[X]) :
    probMonicDegK K n (fun G => let W := axisD π (c^2*G+a)
      W = 0 ∨ W.natDegree < d+c.natDegree-κ) ≤ (qK K : ℝ)^(-(κ:ℤ)) := by
  have h₁ := prob_affine_axis_le hπm hπi hπd hodd hm hn c (axisD π a)
    (fun W => W=0 ∨ W.natDegree<d+c.natDegree-κ)
  have h₂ := density_degDrop_apModQ_le (m := d) (Q := c) (C := c*Polynomial.X^d+axisD π a)
    (B := c.natDegree) (ρ := κ) hκ hc rfl
  simp only [axisD_dil]
  apply h₁.trans
  convert h₂ using 1
  congr 3
  ext z
  simp

/-- At most one value of the unshifted axis conductor gives zero after
any nonzero monic dilation and additive translation. -/
theorem prob_raw_zero {n r d m : ℕ} {π c : K[X]}
    (hπm : π.Monic) (hπi : Irreducible π) (hπd : π.natDegree = r)
    (hodd : n+r = 2*d+1) (hm : d+m=n) (hn : 0<n) (hc : c.Monic) (a : K[X]) :
    probMonicDegK K n (fun G => axisD π (c^2*G+a)=0) ≤ (qK K : ℝ)^(-(d:ℤ)) := by
  apply le_trans _ (prob_raw_degree_drop hπm hπi hπd hodd hm hn hc (le_refl d) a)
  exact probMonicDegK_mono (fun _ h => Or.inl h)

/-- Both infinity-degree hypotheses appearing in the original general good-row
theorem follow from the endpoint bound on the shifted polynomial, without
assuming that its leading term survives. -/
theorem moving_offset_split_degrees {n : ℕ} {l k g S R h : K[X]}
    (hl : l=g*(S*R^2)) (hk : k=g*h) (hg : g.Monic) (hS : S.Monic) (hR : R.Monic)
    (hkdeg : k.natDegree ≤ n+l.natDegree+1) :
    (split0K (S*h)).natDegree ≤ n/2+(S*R).natDegree+1 ∧
      (split1K (S*h)).natDegree ≤ n/2+(S*R).natDegree := by
  have hld : l.natDegree = g.natDegree+S.natDegree+2*R.natDegree := by
    rw [hl, Polynomial.natDegree_mul hg.ne_zero (mul_ne_zero hS.ne_zero (pow_ne_zero _ hR.ne_zero)),
      Polynomial.natDegree_mul hS.ne_zero (pow_ne_zero _ hR.ne_zero), Polynomial.natDegree_pow]; omega
  have hcd := Polynomial.natDegree_mul hS.ne_zero hR.ne_zero
  have hSh : (S*h).natDegree ≤ n+2*(S*R).natDegree+1 := by
    by_cases hh : h=0
    · simp [hh]
    · rw [hk,Polynomial.natDegree_mul hg.ne_zero hh] at hkdeg
      rw [Polynomial.natDegree_mul hS.ne_zero hh]; omega
  constructor
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun j hj => ?_)
    rw [coeff_split0K,Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),map_zero]
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun j hj => ?_)
    rw [coeff_split1K,Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),map_zero]

omit [Fintype K] [CharP K 2] in
/-- The physical change of variables to a monic quotient preserves the
`degree of quotient + degree of slope + 1` bound for every residue. -/
theorem moving_offset_on_residue {A : ℕ} {s b t h : K[X]}
    (hs : s.Monic) (hb : b.Monic) (hsA : s.natDegree ≤ A)
    (ht : t.natDegree ≤ s.natDegree) (hh : h.natDegree ≤ A+b.natDegree+1) :
    (b*t+h).natDegree ≤ (A-s.natDegree)+(s*b).natDegree+1 := by
  have hbd := Polynomial.natDegree_mul_le (p := b) (q := t)
  rw [Polynomial.natDegree_mul hs.ne_zero hb.ne_zero]
  exact (Polynomial.natDegree_add_le _ _).trans (max_le (by omega) (by omega))

/-- The same reduction applies to squarefull and small-prime tails of the
primitive progression. A degree bound on the offset suffices, even with
equality of its leading degree with the variable term. -/
theorem prob_primitive_axis_tails {n r d m D : ℕ} {π Q C : K[X]}
    (hπm : π.Monic) (hπi : Irreducible π) (hπd : π.natDegree=r)
    (hodd : n+r=2*d+1) (hm : d+m=n) (hn : 0<n)
    (P : SemiprimeParamsK K 1 d) (hQ : Q.Monic) (hcop : IsCoprime Q C)
    (hQD : d+Q.natDegree ≤ D) (hCD : C.natDegree ≤ D) (hD : D ≤ d+d/50+1) :
    probMonicDegK K n (fun G => let W := Q*axisD π G+C
      W=0 ∨ W.natDegree<d+Q.natDegree-P.κ₀ ∨ P.hstar<(sqfullPartK W).natDegree ∨
       P.D₀<(j0SmoothSqfK P.j₀ W).natDegree) ≤
      1/(d:ℝ)^5 + (1-(qK K : ℝ)^(-(1/2:ℝ)))⁻¹^2 * (2/(d:ℝ)^2) + 1/(d:ℝ)^2 := by
  have hc' : IsCoprime Q (Q*Polynomial.X^d+C) := by
    obtain ⟨u,v,h⟩ := hcop
    exact ⟨u-v*Polynomial.X^d,v,by linear_combination h⟩
  have hle (x : degreeLT K d) : (Q*x.1+(Q*Polynomial.X^d+C)).natDegree ≤ D := by
    have hx : x.1.natDegree ≤ d := by
      by_cases hz : x.1=0
      · simp [hz]
      · exact (natDegree_lt_of_mem_degreeLTK x.2 hz).le
    have ht : (Q*Polynomial.X^d).natDegree ≤ D := by
      rw [Polynomial.natDegree_mul hQ.ne_zero (pow_ne_zero _ Polynomial.X_ne_zero),
        Polynomial.natDegree_X_pow]; omega
    exact (Polynomial.natDegree_add_le _ _).trans (max_le
      (Polynomial.natDegree_mul_le.trans (by omega))
      ((Polynomial.natDegree_add_le _ _).trans (max_le ht hCD)))
  apply (prob_affine_axis_le hπm hπi hπd hodd hm hn Q C (fun W =>
    W=0 ∨ W.natDegree<d+Q.natDegree-P.κ₀ ∨ P.hstar<(sqfullPartK W).natDegree ∨
      P.D₀<(j0SmoothSqfK P.j₀ W).natDegree)).trans
  have he := density_primitive_row_tails P hD hQ hc' hle
  convert he using 1
  congr 3
  ext x
  simp

omit [CharP K 2] in
/-- A nonzero conductor need not be monic to bound its number of marked factors. -/
theorem abs_weight_nonzero {k L : ℕ} {D : Fin k → K[X]} (t : Fin k → ℕ)
    (hne : ∀ i, D i ≠ 0) (hd : ∀ i, (D i).natDegree ≤ L) :
    |conductorWeight t D| ≤ (L:ℝ)^k := by
  classical
  rw [conductorWeight_eq_card, abs_of_nonneg (by positivity), Fintype.card_piFinset]
  have hcard (i : Fin k) : ((monicIrredFinsetK K (t i)).filter (· ∣ D i)).card ≤ L := by
    have hs : (monicIrredFinsetK K (t i)).filter (· ∣ D i) ⊆ irredSuppK (D i) := by
      intro p hp
      obtain ⟨hmem,hdiv⟩ := Finset.mem_filter.mp hp
      obtain ⟨hm,hp,_⟩ := mem_monicIrredFinsetK_iff.mp hmem
      exact (mem_irredSuppK_iff (hne i)).mpr ⟨hm,hp,hdiv⟩
    exact ((Finset.card_le_card hs).trans (Part35.card_irredSuppK_le_natDegree_35a (hne i))).trans (hd i)
  exact_mod_cast (Finset.prod_le_prod (s := Finset.univ) (fun i _ => hcard i)).trans_eq
    (by simp : (∏ _i : Fin k, L) = L^k)

omit [CharP K 2] in
theorem abs_weight_le_all_tuples {k : ℕ} (t : Fin k → ℕ) (D : Fin k → K[X]) :
    |conductorWeight t D| ≤ ((primeTuples K t).card : ℝ) := by
  classical
  rw [conductorWeight,Finset.sum_boole,abs_of_nonneg (by positivity)]
  exact_mod_cast Finset.card_filter_le _ _

/-- The diagonal second moment absorbs even an identically zero raw row at
cost k times q to the minus d times the square of the total tuple count. -/
theorem raw_weight_second_moment {n r d m k L : ℕ} {π : K[X]}
    (hπm : π.Monic) (hπi : Irreducible π) (hπd : π.natDegree=r)
    (hodd : n+r=2*d+1) (hm : d+m=n) (hn : 0<n)
    (c a : Fin k → K[X]) (hc : ∀ i, (c i).Monic) (t : Fin k → ℕ)
    (hdeg : ∀ G : MonicDegK K n, ∀ i, (axisD π ((c i)^2*G.1+a i)).natDegree ≤ L) :
    wAvg (fun x : degreeLT K n => (conductorWeight t
      (fun i => axisD π ((c i)^2*(monicOfDegLT n x).1 + a i)))^2) ≤
      ((L:ℝ)^k)^2 + ((primeTuples K t).card:ℝ)^2 * (k * (qK K : ℝ)^(-(d:ℤ))) := by
  classical
  let D (G : K[X]) (i : Fin k) := axisD π ((c i)^2*G + a i)
  let Z (G : K[X]) := ∃ i, D G i = 0
  let M := (L:ℝ)^k
  let U := ((primeTuples K t).card : ℝ)
  have hz : probMonicDegK K n Z ≤ k*(qK K : ℝ)^(-(d:ℤ)) := by
    have h := tail_union_le (fun i G => D G i = 0) (fun _ _ => False)
      ((qK K : ℝ)^(-(d:ℤ))) 0
      (fun i => prob_raw_zero hπm hπi hπd hodd hm hn (hc i) (a i))
      (fun _ => by simp [probMonicDegK])
    simpa only [or_false,add_zero] using h
  have hpt (G : MonicDegK K n) :
      (conductorWeight t (D G.1))^2 ≤ M^2 + U^2*(@ite ℝ (Z G.1) (Classical.propDecidable _) 1 0) := by
    by_cases he : Z G.1
    · rw [ite_eq_left he,mul_one]
      have h := pow_le_pow_left₀ (abs_nonneg _) (abs_weight_le_all_tuples t (D G.1)) 2
      rw [sq_abs] at h
      exact h.trans (le_add_of_nonneg_left (sq_nonneg M))
    · rw [ite_eq_right he,mul_zero,add_zero]
      have h := pow_le_pow_left₀ (abs_nonneg _)
        (abs_weight_nonzero t (fun i hi => he ⟨i,hi⟩) (hdeg G)) 2
      simpa only [sq_abs] using h
  have hcard : (0:ℝ) < Fintype.card (degreeLT K n) := by exact_mod_cast Fintype.card_pos
  unfold wAvg
  apply (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => hpt (monicOfDegLT n x))) hcard.le).trans
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul, ← Finset.mul_sum,
    add_div, mul_div_cancel_left₀ _ hcard.ne', mul_div_assoc]
  rw [probMonicDegK_eq_avg_degLT] at hz
  exact add_le_add_right (mul_le_mul_of_nonneg_left hz (sq_nonneg U)) _

/-- The precise two infinity-degree alternatives of the general-Λ CRT
calculation both follow after the `2*κ+4` trim. The leading coefficient of
the conductor can be any nonzero field element. -/
theorem moving_trimmed_crt {m κ B α β : ℕ} (hgap : 2*κ+5 ≤ m)
    (hbox : α+β=m-2*κ-4) (hbal : α=β ∨ α=β+1)
    {Q V z E : K[X]} (hQ : Q.Monic) (hB : Q.natDegree=B)
    (hV : m+B ≤ V.natDegree+κ+1) (hE : (Q*z+E).natDegree ≤ m+B+1) :
    let c := V.leadingCoeff
    let M := Polynomial.C c⁻¹ * V
    let Λ := Polynomial.C c⁻¹ * Q
    let e := splitPairK (Polynomial.C c⁻¹ * (Q*z+E))
    ∃ ε : ℤ, |ε|=1 ∧ ∀ x ∈ subBoxK α β 0,
      muK ((Q*(z+frobNormMapK x)+E)^2+Polynomial.X*V^2) =
      ε * chiSingleHcanK M 0 (genLamAffineK Λ e x) *
      ∏ p ∈ irredSuppK (sqfreePartK M), chiMultiPK_genLam Λ e M {0} p x := by
  have hvd : 1 ≤ V.natDegree := by omega
  have hne : V ≠ 0 := by intro hz; simp [hz] at hvd
  apply genLam_single_crt_split_K (m' := m-2*κ-4) hbox hbal (by omega) hQ hB hne hvd
  by_cases hh : (Q*z+E).natDegree ≤ V.natDegree
  · exact Or.inl ⟨hh,by omega⟩
  · exact Or.inr ⟨by omega,by omega⟩

/-- Even-parity pushforward to the low-degree box, expressed without the
leading monomial used by the equivalent monic-space estimate. -/
theorem prob_axisD_even_le {n r₀ dD mW : ℕ} {π : K[X]}
    (hπm : π.Monic) (hπi : Irreducible π) (hπd : π.natDegree=r₀)
    (heven : n+r₀=2*dD) (hmW : dD+mW=n) (P : K[X] → Prop) :
    probMonicDegK K n (fun F => P (axisD π F)) ≤
      (((univ : Finset (degreeLT K dD)).filter (fun D => P D.1)).card : ℝ) / (qK K : ℝ)^dD := by
  classical
  have h := Part39q.prob_even_axis_lift_le hπm hπi hπd heven hmW
    (fun f => P (Polynomial.X^dD + f))
  have ht (F : K[X]) : Polynomial.X^dD+(Polynomial.X^dD+F) = F := by
    rw [←add_assoc,add_self_polyK,zero_add]
  simp only [ht] at h
  refine h.trans_eq ?_
  rw [probMonicDegK_eq_avg_degLT,card_degreeLTK,Nat.cast_pow]
  change (∑ x : degreeLT K dD, if P (Polynomial.X^dD+(Polynomial.X^dD+x.1)) then (1:ℝ) else 0) / _ = _
  simp only [ht,Finset.sum_boole]

end SuperPolyChar2.Part39t
