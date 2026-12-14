
import SuperPolyChar2.Part64AxisTwoPairGain
import SuperPolyChar2.Part63CompactAxisUniformPair

/-! Exceptional thick and collision rows, with the actual lifted intercepts. -/
namespace SuperPolyChar2.Part64
open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27a3A Char2Chowla.Part27b1A
open Char2Chowla.Part27b2A Part36b1b Part34 Part32a SuperPolyChar2.Part63
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {J a r k m t H v : ℕ} {ρ : Fin J → ℕ} {s π : K[X]}
attribute [local instance] fintypeMonicDegK
set_option maxHeartbeats 950000

def axisTwoThickRows (ρ : Fin J → ℕ) (s Q E π : K[X]) (k H : ℕ) :
    Finset (MonicDegK K k) :=
  univ.filter fun U =>
    let C := longConductor π s Q E U.val
    axisDivisorCount ρ (s^2*Q) C ≠ 0 ∧ H < (sqfullPartK C).natDegree

theorem axisTwo_thick_rows_bound {Q E D Ht B₀ : K[X]}
    (hs : s.Monic) (hQ : IsMonicOfDegree Q t) (hπ : IsMonicOfDegree π r)
    (sqf : Squarefree Q) (pq : IsCoprime Q π) (qh : IsCoprime Q Ht)
    (lift : D*E=s^2*Q*B₀+Ht) (he : E.degree < ((2*s.natDegree+t+a:ℕ):WithBot ℕ))
    (hk : r+a=2*k+1) (hm : k+1=r+m) (hρ : ∀ i, 3*ρ i < m)
    (ht : (∑ i,ρ i)=2*s.natDegree+t+r+v)
    (hb : s.natDegree ≤ H/3) (hH : H ≤ k) (hv : H/3 ≤ r+v) :
    (axisTwoThickRows ρ s Q E π k H).card ≤ (k+1)*qK K^(k+s.natDegree-H/3) := by
  have hunit : IsCoprime (axisD (π*Q) E) Q := by
    simpa only [longConductor,mul_zero,zero_add] using
      (longConductor_coprime 0 lift sqf pq qh).symm
  refine (card_le_card ?_).trans (compact_axis_thick_count hs hunit hb (by omega))
  intro U hU
  obtain ⟨hZ,hbig⟩ := (mem_filter.mp hU).2
  have hC := compact_axis_conductor_degree hs hQ.monic hπ U hk
    (by rw [hQ.natDegree_eq]; exact he)
  refine mem_filter.mpr ⟨mem_univ _,hC.monic,lt_of_le_of_lt (by omega : 3*(H/3) ≤ H) hbig,?_⟩
  intro P hmon hirr hdvd
  refine compact_axis_witness_prime_cap (L:=k-H/3) hC.monic hZ ?_ ?_ P hmon hirr
    ((dvd_pow_self P (by decide : 2≠0)).trans hdvd)
  · intro i
    have := hρ i
    omega
  · rw [hC.natDegree_eq,hQ.natDegree_eq,ht]
    omega

def axisTwoPairBad (ρ : Fin J → ℕ) (s : K[X]) (Q E : Fin 2 → K[X])
    (π : K[X]) (k H : ℕ) (j₀ : Fin J) : Finset (MonicDegK K k) :=
  (axisTwoThickRows ρ s (Q 0) (E 0) π k H ∪ axisTwoThickRows ρ s (Q 1) (E 1) π k H) ∪
    axisTwoCollision s (Q 0) (Q 1) (E 0) (E 1) π (ρ j₀) k

theorem axisTwo_pair_bad_card {Q E : Fin 2 → K[X]} {D Ht B₀ : K[X]}
    (j₀ : Fin J) (hs : s.Monic) (hQ : ∀ i, IsMonicOfDegree (Q i) t)
    (neq : Q 0≠Q 1) (hπ : IsMonicOfDegree π r)
    (sqf : ∀ i, Squarefree (Q i)) (pq : ∀ i,IsCoprime (Q i) π)
    (qh : ∀ i,IsCoprime (Q i) Ht) (lift : ∀ i,D*E i=s^2*Q i*B₀+Ht)
    (he : ∀ i,(E i).degree < ((2*s.natDegree+t+a:ℕ):WithBot ℕ))
    (hk : r+a=2*k+1) (hm : k+1=r+m) (hρ : ∀ i, 3*ρ i < m)
    (ht : (∑ i,ρ i)=2*s.natDegree+t+r+v)
    (hb : s.natDegree ≤ H/3) (hH : H ≤ k) (hv : H/3 ≤ r+v)
    (hj : 0<ρ j₀) (jk : ρ j₀ ≤ k) :
    (axisTwoPairBad ρ s Q E π k H j₀).card ≤ compactAxisPairBadCount (qK K) k s.natDegree t (ρ j₀) H := by
  have p (i : Fin 2) := axisTwo_thick_rows_bound hs (hQ i) hπ (sqf i) (pq i) (qh i) (lift i)
    (he i) hk hm hρ ht hb hH hv
  have coll := axisTwo_collision_bound hs (hQ 0) (hQ 1) hπ (sqf 0) (pq 0) (qh 0)
    neq (lift 0) (he 0) (he 1) hk hj jk
  unfold axisTwoPairBad compactAxisPairBadCount
  rw [two_mul]
  exact (card_union_le ..).trans (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add (p 0) (p 1))) coll)

omit [Fintype K] [CharP K 2] in
private theorem axisTwo_simple_from_thin {D P : K[X]} (hD : D≠0)
    (pm : P.Monic) (pi : Irreducible P)
    (hdeg : (sqfullPartK D).natDegree < P.natDegree) :
    ¬P^2∣D := by
  intro co
  have hm := (pow_dvd_iff_multK_le pm pi.prime hD 2).mp co
  have hp : P∈irredSuppK D := (mem_irredSuppK_iff hD).mpr
    ⟨pm,pi,dvd_trans (dvd_pow_self _ (by decide : 2≠0)) co⟩
  have hdiv : P∣sqfullPartK D := dvd_trans
    (dvd_pow_self _ (by omega : multK D P≠0))
    (Finset.dvd_prod_of_mem (f:=fun J=>J^multK D J) (mem_filter.mpr ⟨hp,hm⟩))
  exact (not_le_of_gt hdeg) (natDegree_le_of_dvd hdiv (sqfullPartK_monic D).ne_zero)

theorem axisTwo_pair_markers {Q E : Fin 2 → K[X]} {U : MonicDegK K k}
    (j₀ : Fin J) (hπ : IsMonicOfDegree π r) (hi : Irreducible π)
    (hρ : ∀ i, H<ρ i ∧ ρ i < r)
    (hc : ∀ i, (axisTwoPairC s Q E π U i).Monic)
    (hcount : ∀ i,axisDivisorCount ρ (s^2*Q i) (axisTwoPairC s Q E π U i)≠0)
    (hg : U∉axisTwoPairBad ρ s Q E π k H j₀) :
    ∃ P : Fin 2 → Fin J → K[X],
      (∀ i j,P i j∈monicIrredFinsetK K (ρ j) ∧ P i j∣axisTwoPairC s Q E π U i ∧
        ¬(P i j)^2∣axisTwoPairC s Q E π U i) ∧
      ¬P 0 j₀∣axisTwoPairC s Q E π U 1 ∧ ¬P 0 j₀∣π*s*Q 0 ∧
      (∀ i,(sqfullPartK (axisTwoPairC s Q E π U i)).natDegree ≤ H) := by
  let C := axisTwoPairC s Q E π U
  have hthin (i : Fin 2) : (sqfullPartK (C i)).natDegree ≤ H := by
    by_contra! hbad
    have hthick : U∈axisTwoThickRows ρ s (Q i) (E i) π k H :=
      mem_filter.mpr ⟨mem_univ _,hcount i,hbad⟩
    apply hg
    refine mem_union_left _ ?_
    fin_cases i
    · exact mem_union_left _ hthick
    · exact mem_union_right _ hthick
  have tu (i : Fin 2) : ∃ p∈axisTuples ρ (s^2*Q i), (∏ j,p j)∣C i := by
    by_contra! hnone
    apply hcount i
    exact sum_eq_zero (fun p hp => ite_eq_right (hnone p hp))
  choose p hp hdiv using tu
  have hpd (i j) : p i j∣C i := (dvd_prod_of_mem (p i) (mem_univ j)).trans (hdiv i)
  have pr (i j) := (axisTuple_stats (hp i)).1 j
  obtain ⟨pm,pi,pd,pnd⟩ := pr 0 j₀
  have hP : p 0 j₀∈monicIrredFinsetK K (ρ j₀) := mem_monicIrredFinsetK.mpr ⟨pm,pd,pi⟩
  refine ⟨p,?_,?_,?_,hthin⟩
  · intro i j
    obtain ⟨pm',pi',pd',_⟩ := pr i j
    exact ⟨mem_monicIrredFinsetK.mpr ⟨pm',pd',pi'⟩,hpd i j,
      axisTwo_simple_from_thin (hc i).ne_zero pm' pi' ((hthin i).trans_lt ((hρ j).1.trans_eq pd'.symm))⟩
  · intro hcross
    exact hg (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,p 0 j₀,hP,pnd,hpd 0 j₀,hcross⟩))
  · intro hd
    rcases pi.prime.dvd_or_dvd hd with hD | hq
    · rcases pi.prime.dvd_or_dvd hD with hπ' | hs'
      · have ee := eq_of_monic_of_associated pm hπ.monic (pi.associated_of_dvd hi hπ')
        have v : ρ j₀=r := pd.symm.trans ((congrArg natDegree ee).trans hπ.natDegree_eq)
        exact (hρ j₀).2.ne v
      · exact pnd (dvd_mul_of_dvd_left (hs'.trans (dvd_pow_self _ (by decide : 2≠0))) _)
    · exact pnd (dvd_mul_of_dvd_right hq _)

end
end SuperPolyChar2.Part64
#print axioms SuperPolyChar2.Part64.axisTwo_pair_bad_card
#print axioms SuperPolyChar2.Part64.axisTwo_pair_markers
