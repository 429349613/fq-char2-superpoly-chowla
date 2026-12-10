import SuperPolyChar2.Part41g2ProductEstimate
import SuperPolyChar2.Part39xOddLeadingRows
import SuperPolyChar2.Part41jExponentialTransfers

/-! # Unequal-square slopes in compatibility classes for Liouville correlations -/

namespace SuperPolyChar2.Part41n

open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27a3A Char2Chowla.Part27b2A
open Char2Chowla.Part27a2A Char2Chowla.Part27a2B Char2Chowla.Part27a3B
open Char2Chowla.Part27b2C Char2Chowla.Part27b2D
open SuperPolyChar2.Part32a SuperPolyChar2.Part34 SuperPolyChar2.Part39j SuperPolyChar2.Part41e
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK fintypeDegreeLTK

omit [Fintype K] in
/-- A compatible tuple for moving shifts has the correct strict degree bound
after division by squares, even for shifts of degree n−1. -/
theorem square_head_rows {k n : ℕ} {h d : Fin k → K[X]} (hinj : Function.Injective h)
    (hdeg : ∀ i, (h i).natDegree < n) (hd : ∀ i, (d i).Monic)
    {r : K[X]} (hr : ∀ i, (d i)^2 ∣ r+h i) (hfit : 2*(tupleLcmK d).natDegree < n) :
    let D := tupleLcmK d
    let c i := D /ₘ d i
    let z i := (r %ₘ D^2+h i) /ₘ (d i)^2
    (∀ i, (c i).Monic ∧ (c i).natDegree ≤ D.natDegree ∧
      (z i).natDegree < n-2*D.natDegree + 2*(c i).natDegree) ∧
      ∀ i j, i ≠ j → (c j)^2*z i+(c i)^2*z j ≠ 0 := by
  intro D c z
  obtain ⟨hcd,hzd,hc,_,hdet⟩ := dilated_tuple_props hinj hd hr
  refine ⟨fun i => ⟨(hc i).1,(hc i).2,?_⟩,hdet⟩
  have hDm : D.Monic := lcmModK_monic d
  have hRem : (r %ₘ D^2).natDegree ≤ 2*D.natDegree := by
    by_cases h : D^2=1
    · simp [h]
    · exact (Polynomial.natDegree_modByMonic_lt r (hDm.pow 2) h).le.trans_eq (hDm.natDegree_pow 2)
  have hcdg := congrArg Polynomial.natDegree (hcd i)
  change (d i*c i).natDegree=D.natDegree at hcdg
  rw [Polynomial.natDegree_mul (hd i).ne_zero (hc i).1.ne_zero] at hcdg
  by_cases hz : z i=0
  · rw [hz,Polynomial.natDegree_zero]; dsimp only [D] at *; omega
  · have e := congrArg Polynomial.natDegree (hzd i)
    change ((d i)^2*z i).natDegree=(r %ₘ D^2+h i).natDegree at e
    rw [Polynomial.natDegree_mul ((hd i).pow 2).ne_zero hz,(hd i).natDegree_pow] at e
    have hlt := (Polynomial.natDegree_add_le (r %ₘ D^2) (h i)).trans_lt
      (max_lt (hRem.trans_lt hfit) (hdeg i))
    dsimp only [D,c,z] at *
    omega

/-- Actual squarefull tail for the dilated conductor at full lower height. -/
theorem squarefull_dilated_lower {n r d m B H : ℕ} {π c z : K[X]}
    (hπ : π.Monic) (hπi : Irreducible π) (hπd : π.natDegree=r) (ho : n+r=2*d+1)
    (hs : d+m=n) (hn : 0<n) (hd : 0<d) (hc : c.Monic) (hcB : c.natDegree≤B)
    (hB : B≤d) (hz : z.natDegree < n+2*c.natDegree) :
    probMonicDegK K n (fun F => H+2*B < (sqfullPartK (axisD π (c^2*F+z))).natDegree) ≤
      12*(qK K:ℝ)^(-(H:ℝ)/2) + 12*(B:ℝ)*(qK K:ℝ)^(-((d-B:ℕ):ℝ)/2) :=
  (Part39x.odd_affine_projection hπ hπi hπd ho hs hn c z
    (fun v => H+2*B < (sqfullPartK v).natDegree)).trans
    (monicAP_sqfull_tail hc hcB hB hd (Part39x.odd_intercept_lt hπd ho hd hz))

/-- The true Möbius factor on a frozen dilated row. The odd coordinate has
degree d+deg(cᵢ), and the argument of every simple factor has slope πcᵢR. -/
theorem frozen_dilated_row {k n r d : ℕ} (π : K[X]) (c z : Fin k → K[X]) (F : MonicDegK K n)
    (w v : K[X]) (i : Fin k) (hπ : Irreducible π) (hm : π.Monic) (hpd : π.natDegree=r)
    (ho : n+r=2*d+1) (hd : 0<d) (hc : (c i).Monic)
    (hz : (z i).natDegree<n+2*(c i).natDegree)
    (hp : ¬π ∣ rows π c z F.1 i)
    (hW : (((π*c i)*(w+freezeMod (rows π c z F.1)*v))).natDegree ≤ d+(c i).natDegree) :
    let D := rows π c z F.1
    let R := freezeMod D
    let U := axisE π ((c i)^2*F.1+z i)+(π*c i)*w
    muK ((c i)^2*(F.1+π*(w+R*v)^2)+z i) =
      -(oddInfSignK K (d+(c i).natDegree)*chiSingleHcanK (D i) 0 (splitPairK U) *
        ∏ P ∈ irredSuppK (sqfreePartK (D i)),
          chiMultiPK (D i) {0} P (splitPairK (U+((π*c i)*R)*v))) := by
  intro D R U
  obtain ⟨hDm,hDd,hEd⟩ := Part39x.odd_leading_shape hm hpd ho hc hz F
  rw [muK_dil_axis_case1 hπ hp]
  let E := axisE π ((c i)^2*F.1+z i)
  have e : E+(π*c i)*(w+R*v) = U+R*((π*c i)*v) := by dsimp [U,E]; ring
  have e' : R*((π*c i)*v) = ((π*c i)*R)*v := by ring
  have hu : (U+R*((π*c i)*v)).natDegree≤d+(c i).natDegree := by
    rw [←e]
    exact (Polynomial.natDegree_add_le ..).trans (max_le hEd hW)
  have hh := odd_row_on_class D i U ((π*c i)*v) hDm hDd (by omega) hu
  change -muK ((E+(π*c i)*(w+R*v))^2+X*(D i)^2) = _
  change muK ((U+R*((π*c i)*v))^2+X*(D i)^2) = _ at hh
  rw [e,hh]
  change -(_ * ∏ P ∈ _,chiMultiPK _ _ P (splitPairK (U+R*((π*c i)*v)))) = _
  rw [e']

end SuperPolyChar2.Part41n
