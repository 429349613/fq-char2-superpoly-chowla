
import SuperPolyChar2.Part64AxisTwoOffdiagGeometry
import SuperPolyChar2.Part63CompactAxisFrobenius

/-! Native multi-bin Walsh saving on the actual Orientation 2 affine leaf. -/
namespace SuperPolyChar2.Part64
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27a2A
open Char2Chowla.Part27a2B Char2Chowla.Part27a3A Char2Chowla.Part27b2A Char2Chowla.Part27b2C
open Part32a Part39a SuperPolyChar2.Part63
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {J a r k m t H : ℕ} {ρ : Fin J → ℕ} {s π : K[X]}
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK
set_option maxHeartbeats 1000000

def axisTwoPairF (s : K[X]) (Q E : Fin 2 → K[X]) (π : K[X]) (a : ℕ)
    (U : MonicDegK K k) (x : K[X]) (i : Fin 2) : K[X] :=
  s^2*(Q i)*((compactAxisSection π a U).val+π*x^2)+E i

def axisTwoPairC (s : K[X]) (Q E : Fin 2 → K[X]) (π : K[X]) (U : MonicDegK K k)
    (i : Fin 2) : K[X] := longConductor π s (Q i) (E i) U.val

omit [Fintype K] [CharP K 2] in
private theorem axisTwo_mark_simple {P C : K[X]} (hp : P.Monic) (hir : Irreducible P)
    (hC : C.Monic) (hdiv : P∣C) (hS : ¬P^2∣C) :
    P∈irredSuppK (sqfreePartK C) := by
  have h₀ := (dvd_iff_multK_pos hp hir.prime hC.ne_zero).mp hdiv
  have h₁ : ¬2 ≤ multK C P := fun hh =>
    hS ((pow_dvd_iff_multK_le hp hir.prime hC.ne_zero 2).mpr hh)
  exact mem_irredSuppK_sqfreePartK.mpr
    ⟨(mem_irredSuppK_iff hC.ne_zero).mpr ⟨hp,hir,hdiv⟩,by omega⟩

theorem axisTwo_pair_good_frozen {Q E : Fin 2 → K[X]} {R : K[X]} {U : MonicDegK K k}
    (j₀ : Fin J) (hρ : Function.Injective ρ) (hs : s.Monic)
    (hQ : ∀ i, IsMonicOfDegree (Q i) t)
    (hp : IsMonicOfDegree π r) (hi : Irreducible π)
    (ha : r+2*m=a+1) (hk : r+a=2*k+1) (hk₀ : 1 ≤ k) (hH : 1 ≤ H)
    (hE : ∀ i, (E i).degree < ((2*s.natDegree+t+a:ℕ):WithBot ℕ))
    (sqf : ∀ i, Squarefree (Q i)) (pq : ∀ i, ¬π∣Q i)
    (pa : ∀ i, ¬π∣s^2*Q i*(compactAxisSection π a U).val+E i)
    (co : ∀ i, IsCoprime (s^2*Q i) (E i))
    (P : Fin 2 → Fin J → K[X])
    (hmark : ∀ i j, P i j∈monicIrredFinsetK K (ρ j) ∧
      P i j∣axisTwoPairC s Q E π U i ∧ ¬(P i j)^2∣axisTwoPairC s Q E π U i)
    (hiso : ¬P 0 j₀∣axisTwoPairC s Q E π U 1)
    (hunit : ¬P 0 j₀∣π*s*Q 0)
    (hfull : ∀ i, (sqfullPartK (axisTwoPairC s Q E π U i)).natDegree ≤ H)
    (hR : R.Monic) (hRh : R.natDegree ≤ H)
    (hrow : s.natDegree+t+k+6*H+2 ≤ m+∑ j,ρ j)
    (hshort : ∀ j,ρ j+6*H+2 ≤ m) (hbox : 2*ρ j₀+5*H+2 ≤ m) (ht : H < ρ j₀) :
    let Rf := compactLowFreeze (axisTwoPairC s Q E π U) R
    ∀ w : degreeLT K Rf.natDegree,
      |wAvg (fun x : degreeLT K (m-Rf.natDegree) => 
        ∏ i,(muK (axisTwoPairF s Q E π a U (w.val+Rf*x.val) i):ℝ))|^(8^(2*J+1)) ≤ 
        2 / Real.sqrt ((qK K:ℝ)^(ρ j₀)) + ((2:ℝ)^(3*(2*J+1))-1)*((qK K:ℝ)^H)⁻¹ := by
  intro Rf w
  let C := axisTwoPairC s Q E π U
  let Z := (compactAxisSection π a U).val
  have hZ : IsMonicOfDegree Z a :=
    ⟨(compactAxisSection π a U).property.2,(compactAxisSection π a U).property.1⟩
  have hc (i : Fin 2) : IsMonicOfDegree (C i) (s.natDegree+t+k) := by
    rw [←(hQ i).natDegree_eq]
    exact compact_axis_conductor_degree hs (hQ i).monic hp U hk
      (by rw [(hQ i).natDegree_eq]; exact hE i)
  have hC : (fun i => compactLowOdd π s (Q i) (E i) Z)=C := by
    funext i
    change axisD (π*Q i) (s^2*Q i*Z+E i)=longConductor π s (Q i) (E i) U.val
    rw [←longConductor_eq_axisD,compact_axis_section_spec hp hi.squarefree ha hk]
  have hRf : Rf.natDegree ≤ 5*H+2 := compactLowFreeze_degree C hR hRh hfull
  have hcut : (compactLowFreeze (fun i=> compactLowOdd π s (Q i) (E i) Z) R).natDegree ≤ m := by
    rw [hC]
    change Rf.natDegree ≤ m
    omega
  have hfreeze := compactLow_frozen_pair_product hp hi hZ ha hk hk₀
    (fun _=> s) Q E (fun _=> hs) (fun i=> (hQ i).monic) sqf pq pa co
      (fun i=> by rw [(hQ i).natDegree_eq];exact hE i) hR hcut
  rw [hC] at hfreeze
  obtain ⟨b,hb,hSign⟩ := hfreeze w
  let V (i : Fin 2) := compactLowEven π s (Q i) (E i) Z+(π*s*Q i)*w.val
  let S (i : Fin 2) := (π*s*Q i)*Rf
  let g (x : degreeLT K (m-Rf.natDegree)) : ℝ :=
    ∏ i,∏ p∈irredSuppK (sqfreePartK (C i)),
      (chiMultiPK (C i) {0} p (splitPairK (V i+S i*x.val)):ℝ)
  have hp' (i j) := mem_monicIrredFinsetK.mp (hmark i j).1
  have hpi (i j) := (hp' i j).2.2
  have hdeg (i j) := (hp' i j).2.1
  have hinj (i) : Function.Injective (P i) := by
    intro p p' h
    exact hρ ((hdeg i p).symm.trans ((congrArg natDegree h).trans (hdeg i p')))
  have hsimple (i j) : P i j∈irredSuppK (sqfreePartK (C i)) :=
    axisTwo_mark_simple (hp' i j).1 (hpi i j) (hc i).monic
      (hmark i j).2.1 (hmark i j).2.2
  have hpH : H < (P 0 j₀).natDegree := (hdeg 0 j₀).symm ▸ ht
  have hno := compactLowFreeze_target_unit C (hpi 0 j₀) hH hpH hR hRh hfull
  have hS : ¬P 0 j₀∣S 0 := fun hd => 
    ((hpi 0 j₀).prime.dvd_or_dvd hd).elim hunit hno
  have hrows (i) : (C i).natDegree+H ≤ m-Rf.natDegree+∑ j,(P i j).natDegree := by
    simp_rw [(hc i).natDegree_eq,hdeg]
    omega
  have hshort' (i j) : (P i j).natDegree+H ≤ m-Rf.natDegree := by
    rw [hdeg]
    have := hshort j
    omega
  have hw := compact_axis_multi_walsh j₀ C V S P hpi (fun i => (hc i).monic)
    hinj hsimple hiso (hmark 0 j₀).2.1 (hmark 0 j₀).2.2 hS hrows hshort' hpH.le (by rw [hdeg];omega)
  rw [hdeg] at hw
  let u (x : degreeLT K (m-Rf.natDegree)) : ℝ :=
    ∏ i,(muK (axisTwoPairF s Q E π a U (w.val+Rf*x.val) i):ℝ)
  have hEq (x) : u x=b*g x := hSign x
  have hAvg : wAvg u=b*wAvg g := by
    unfold wAvg
    simp only [hEq,←Finset.mul_sum,mul_div_assoc]
  change |wAvg u|^(8^(2*J+1)) ≤ _
  rw [hAvg,abs_mul]
  exact (pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (mul_le_of_le_one_left (abs_nonneg _) hb) _).trans hw

end
end SuperPolyChar2.Part64
#print axioms SuperPolyChar2.Part64.axisTwo_pair_good_frozen
