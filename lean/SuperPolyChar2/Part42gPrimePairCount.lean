import SuperPolyChar2.Part42eResidueCollisions
import SuperPolyChar2.Part33aSelberg1DApModQ

/-! # Prime-pair counts for the two-slope collision energy -/

namespace SuperPolyChar2.Part42g
open Finset Polynomial
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open SuperPolyChar2.Part32a SuperPolyChar2.Part33a SuperPolyChar2.Part42e
open scoped Classical

variable {K : Type*} [Field K]

/-- A polynomial representing U/b at a prime outside b. -/
noncomputable def residue (p b U : K[X]) : K[X] :=
  if h : IsCoprime b p then h.choose * U else 0

theorem denominator_cleared {p b : K[X]} (hp : Irreducible p) (hb : ¬p∣b) (U : K[X]) :
    p∣b*residue p b U - U := by
  have h : IsCoprime b p := ((hp.isCoprime_or_dvd b).resolve_right hb).symm
  rw [residue,dite_eq_left h]
  obtain ⟨v,hv⟩ := h.choose_spec
  exact ⟨-(v*U),by linear_combination U*hv⟩

theorem collision_clears {p b c : K[X]} (hp : Irreducible p) (hb : ¬p∣b) (hc : ¬p∣c)
    (u v : K[X]) (he : p∣residue p b u+residue p c v) : p∣c*u+b*v := by
  obtain ⟨z,hz⟩ := he
  obtain ⟨s,hs⟩ := denominator_cleared hp hb u
  obtain ⟨w,hw⟩ := denominator_cleared hp hc v
  exact ⟨b*c*z-c*s-b*w,by linear_combination b*c*hz-c*hs-b*hw⟩

variable [Fintype K] [CharP K 2]

private noncomputable def tally (P : Finset K[X]) (π b c h : K[X]) := (P.filter
  (fun p => p∣residue p b (axisD π (b*h))+residue p c (axisD π (c*h)))).card

theorem single_prime_count {t : ℕ} (ht : 0<t) {a b c h : K[X]}
    (hb : b≠0) (hc : c≠0) (db : b.natDegree<t) (dc : c.natDegree<t)
    (ha : axisD a (b*c*(b+c)*h)≠0) :
    ((monicIrredFinsetK K t).filter (fun p => p∣residue p b (axisD a (b*h))+residue p c (axisD a (c*h)))).card ≤
      (axisD a (b*c*(b+c)*h)).natDegree/t := by
  refine (Finset.card_le_card ?_).trans (card_irred_dvd_le ha ht)
  intro p hmem
  obtain ⟨hp,he⟩ := Finset.mem_filter.mp hmem
  obtain ⟨_,ipr,dp⟩ := mem_monicIrredFinsetK_iff.mp hp
  have nb : ¬p∣b := fun d => (not_le_of_gt db) (dp ▸ natDegree_le_of_dvd d hb)
  have nc : ¬p∣c := fun d => (not_le_of_gt dc) (dp ▸ natDegree_le_of_dvd d hc)
  refine Finset.mem_filter.mpr ⟨hp,?_⟩
  rw [show axisD a (b*c*(b+c)*h)=c*axisD a (b*h)+b*axisD a (c*h) from (axis_cross ..).symm]
  exact collision_clears ipr nb nc _ _ he

/-- For any two distinct prime axes and off-diagonal slopes, the total
number of prime pairs with both residue equalities is bounded by one full
prime count times the largest conductor degree divided by the witness degree.
This includes degeneracy on one axis. -/
theorem joint_prime_count {t : ℕ} (ht : 0<t) {π τ b c h : K[X]}
    (hπ : π.Monic) (hτ : τ.Monic) (iπ : Irreducible π) (iτ : Irreducible τ) (hne : π≠τ)
    (hb : b≠0) (hc : c≠0) (hbc : b≠c) (hh : h≠0) (db : b.natDegree<t) (dc : c.natDegree<t) :
    let P := monicIrredFinsetK K t
    let U := b*c*(b+c)*h
    ((P.filter (fun p => p∣residue p b (axisD π (b*h))+residue p c (axisD π (c*h)))).card)*
      ((P.filter (fun p => p∣residue p b (axisD τ (b*h))+residue p c (axisD τ (c*h)))).card) ≤
      P.card*(max (axisD π U).natDegree (axisD τ U).natDegree/t) := by
  intro P U
  have small (a : K[X]) (ha : axisD a U≠0) :
      tally P a b c h ≤ (axisD a U).natDegree/t := single_prime_count ht hb hc db dc ha
  have trivial (a : K[X]) : tally P a b c h ≤ P.card := card_le_card (filter_subset _ _)
  have hcases := collision_axis_nonzero hπ hτ iπ iτ hne hb hc hbc hh
  rw [axis_cross,axis_cross] at hcases
  change tally P π b c h*tally P τ b c h ≤ _
  rcases hcases with ha|ha
  · rw [Nat.mul_comm (tally P π b c h)]
    exact Nat.mul_le_mul (trivial _) ((small _ ha).trans (Nat.div_le_div_right (le_max_left _ _)))
  · exact Nat.mul_le_mul (trivial _) ((small _ ha).trans (Nat.div_le_div_right (le_max_right _ _)))

/-- Both collision conductors have degree at most half the degree budget
before Frobenius splitting. The statement also covers the zero conductor. -/
theorem collision_degree_le {a b c h : K[X]} {r B n t : ℕ}
    (da : a.natDegree≤r) (db : b.natDegree≤B) (dc : c.natDegree≤B) (dh : h.natDegree≤n) :
    (axisD a (b*c*(b+c)*h)).natDegree/t ≤ ((r+3*B+n)/2)/t := by
  apply Nat.div_le_div_right
  unfold axisD
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  have ds := (natDegree_add_le b c).trans (max_le db dc)
  have du := natDegree_mul_le (p:=b*c*(b+c)) (q:=h)
  have dv := natDegree_mul_le (p:=b*c) (q:=b+c)
  have dw := natDegree_mul_le (p:=b) (q:=c)
  have dx := natDegree_mul_le (p:=a) (q:=b*c*(b+c)*h)
  rw [coeff_split1K, coeff_eq_zero_of_natDegree_lt (by omega),map_zero]

end SuperPolyChar2.Part42g
