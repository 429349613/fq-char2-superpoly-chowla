import SuperPolyChar2.Part63CompactAxisCollision
import SuperPolyChar2.Part63CompactAxisThick

/-! The squarefull conductor estimate on actual signed Q support. -/
namespace SuperPolyChar2.Part63
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27a3A
open Char2Chowla.Part27b1A Char2Chowla.Part27b2A Part36b1b Part34 Part32a
open scoped Classical
noncomputable section
attribute [local instance] fintypeMonicDegK

variable {K : Type*} [Field K] [Fintype K] {k : ℕ}

variable [CharP K 2] {s Q M π h Z : K[X]} {J t l r a m v H : ℕ}
  {ρ : Fin J → ℕ} {β : K[X] → ℂ} {tag : K[X] → K[X] → ℂ}

/-- The exceptional set includes only conductors with an actual
witness tuple. This restriction is essential to the degree bound. -/
def compactAxisThickRows (ρ : Fin J → ℕ) (s Q h M π : K[X]) (k H : ℕ) :
    Finset (MonicDegK K k) :=
  univ.filter fun U =>
    let C := longConductor π s Q (compactAxisSignedE s Q h M) U.val
    axisDivisorCount ρ (s^2*Q) C ≠ 0 ∧ H < (sqfullPartK C).natDegree

/-- Thick-part tail on the complete U box. For u=⌊H/3⌋ the saving
is u−deg s. The actual witness degree sum leaves at most k−u because
deg C = deg s + deg Q + k, whereas the marked product has degree
2 deg s + deg Q + r + v. Its individual factors have 3ρᵢ < m. -/
theorem compact_axis_thick_rows_bound
    (hs : s.Monic) (hQ : IsMonicOfDegree Q t) (hM : IsMonicOfDegree M l)
    (hπ : IsMonicOfDegree π r) (hi : Irreducible π)
    (hn : compactSignedQ ρ β tag s Q h M Z π ≠ 0)
    (hh : h.degree < ((2*s.natDegree+t+l+a:ℕ):WithBot ℕ))
    (hk : r+a = 2*k+1) (hm : k+1 = r+m)
    (hρ : ∀ i, 3*ρ i < m) (ht : (∑ i, ρ i) = 2*s.natDegree+t+r+v)
    (hb : s.natDegree ≤ H/3) (hH : H ≤ k) (hv : H/3 ≤ r+v) :
    (compactAxisThickRows ρ s Q h M π k H).card ≤
      (k+1)*qK K^(k+s.natDegree-H/3) := by
  obtain ⟨hsq,hc,hd,hp,_⟩ := compact_signed_support hi hn
  let e := compactAxisSignedE s Q h M
  have hhe : h.degree < (((s^2*Q).natDegree+l+a:ℕ):WithBot ℕ) := by
    rw [(hs.pow 2).natDegree_mul hQ.monic,natDegree_pow,hQ.natDegree_eq]
    exact hh
  obtain ⟨_,hl,he⟩ := compact_axis_lift_stats ((hs.pow 2).mul hQ.monic) hM hc hhe
  have hunit : IsCoprime (axisD (π*Q) e) Q := by
    simpa only [longConductor,mul_zero,zero_add,compactAxisSignedE,e] using
      (longConductor_coprime 0 hl hsq hp hd.of_mul_left_left.of_mul_left_right).symm
  refine (card_le_card ?_).trans (compact_axis_thick_count hs hunit hb (by omega))
  intro U hU
  obtain ⟨hZ,hbig⟩ := (mem_filter.mp hU).2
  rw [(hs.pow 2).natDegree_mul hQ.monic,natDegree_pow] at he
  have hC := compact_axis_conductor_degree hs hQ.monic hπ U hk he
  refine mem_filter.mpr ⟨mem_univ _,hC.monic,lt_of_le_of_lt (by omega : 3*(H/3) ≤ H) hbig,?_⟩
  intro P hmon hirr hdvd
  refine compact_axis_witness_prime_cap (L:=k-H/3) hC.monic hZ ?_ ?_ P hmon hirr
    ((dvd_pow_self P (by decide : 2 ≠ 0)).trans hdvd)
  · intro i
    have := hρ i
    omega
  · rw [hC.natDegree_eq,hQ.natDegree_eq,ht]
    omega

end
end SuperPolyChar2.Part63
