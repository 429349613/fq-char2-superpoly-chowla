import SuperPolyChar2.Part64EvenRowScale
import SuperPolyChar2.Part64LowEvenConductor
import SuperPolyChar2.Part63LowDiagonalThickTail

/-! # Unconditional thick-square tail for the actual non-monic row
Only the choice of a square divisor is made in the monic representative.
All counts thereafter keep the original slope and offset. -/
namespace SuperPolyChar2.Part64

open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open SuperPolyChar2.Part50SwanBridge SuperPolyChar2.Part63 SuperPolyChar2.Part32a
open scoped Classical BigOperators

noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK

omit [Fintype K] [CharP K 2] in
theorem goldbachLow_oddModulus_dvd {F B : K[X]} (hF : F ≠ 0) :
    B ∣ oddModulus F ↔ B ∣ F := by
  have hc : F.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hF
  unfold oddModulus
  constructor
  · intro h
    have h' := dvd_mul_of_dvd_right h (C F.leadingCoeff)
    rwa [←mul_assoc,←map_mul,mul_inv_cancel₀ hc,map_one,one_mul] at h'
  · exact fun h => dvd_mul_of_dvd_right h _

def goldbachLowThickSet (s Q c : K[X]) (k u : ℕ) : Finset (MonicDegK K k) :=
  univ.filter fun U =>
    let F := s*Q*U.val+c
    F ≠ 0 ∧ 3*u < (sqfullPartK F).natDegree ∧
      ∀ P : K[X], P.Monic → Irreducible P → P^2 ∣ F → P.natDegree ≤ k-u

omit [CharP K 2] in
/-- No witness divisibility or monicity of the affine output is used. -/
theorem goldbachLow_nonmonic_thick_count {s Q c : K[X]} {k u : ℕ} (hs : s.Monic)
    (hc : IsCoprime c Q) (hb : s.natDegree ≤ u) (hu : 3*u ≤ k) :
    (goldbachLowThickSet s Q c k u).card ≤ (k+1)*qK K^(k+s.natDegree-u) := by
  let I := (range (k+1)).filter (fun j => u < j ∧ j ≤ k-u)
  let A := fun j (B : MonicDegK K j) =>
    (univ : Finset (MonicDegK K k)).filter (fun U => B.val^2 ∣ s*Q*U.val+c)
  let T := fun j => (univ : Finset (MonicDegK K j)).biUnion (A j)
  have hsub : goldbachLowThickSet s Q c k u ⊆ I.biUnion T := by
    intro U hU
    obtain ⟨hne,hbig,hp⟩ := (mem_filter.mp hU).2
    let F := s*Q*U.val+c
    have hM : (oddModulus F).Monic := oddModulus_monic hne
    have hsf := (goldbachEvenRow_oddModulus_support hne).2.2
    have hBig : 3*u < (sqfullPartK (oddModulus F)).natDegree := by rw [hsf]; exact hbig
    obtain ⟨B,hB,hd,hl,hh⟩ := compact_sqfull_square_dvd hM hBig (by omega : 2*u ≤ k-u)
      (fun P hm hP hd => hp P hm hP ((goldbachLow_oddModulus_dvd hne).mp hd))
    refine mem_biUnion.mpr ⟨B.natDegree,mem_filter.mpr ⟨mem_range.mpr (by omega),hl,hh⟩,
      mem_biUnion.mpr ⟨⟨B,hB,rfl⟩,mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩⟩
    exact (goldbachLow_oddModulus_dvd hne).mp hd
  have hT (j) (hj : j ∈ I) : (T j).card ≤ qK K^(k+s.natDegree-u) := by
    obtain ⟨hlo,hhi⟩ := (mem_filter.mp hj).2
    have hB (B : MonicDegK K j) (_ : B ∈ univ) :
        (A j B).card ≤ qK K^(k-(j+u-s.natDegree)) := by
      refine compact_axis_gcd_ap_bound k hs (B.property.1.pow 2) hc ?_
      rw [natDegree_pow,B.property.2]
      omega
    refine card_biUnion_le.trans ((sum_le_sum hB).trans ?_)
    rw [sum_const,card_univ,card_monicDegK,smul_eq_mul,← pow_add]
    exact Nat.pow_le_pow_right Fintype.card_pos (by omega)
  refine (card_le_card hsub).trans (card_biUnion_le.trans ((sum_le_sum hT).trans ?_))
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (card_range _).le)

/-- P3 on the original uniform U box. The trace filter alone guarantees
the conductor is nonzero; the exact conductor degree controls every
large repeated prime unconditionally. -/
theorem goldbachLow_even_thick_mean {a r k u H : ℕ} {π s Q b : K[X]}
    (hp : π.IsMonicOfDegree r) (hs : s.Monic) (hQ : Q.Monic) (hk : r+a=2*k+1)
    (hb : b.IsMonicOfDegree (2*s.natDegree+Q.natDegree+a+1))
    (hTrace : coeffTrace π ≠ lowForbiddenTrace Q b)
    (hc : IsCoprime (axisD (π*Q) b) Q) (hsu : s.natDegree ≤ u)
    (hku : 3*u ≤ k) (hHu : 3*u ≤ H) (hfit : s.natDegree+Q.natDegree+2*u ≤ k) :
    (𝔼 U : MonicDegK K k,
      if H < (sqfullPartK (longConductor π s Q b U.val)).natDegree then (1:ℝ) else 0) ≤
        ((k+1:ℕ):ℝ)/(qK K:ℝ)^(u-s.natDegree) := by
  let S := (univ : Finset (MonicDegK K k)).filter
    fun U => H < (sqfullPartK (longConductor π s Q b U.val)).natDegree
  let T := goldbachLowThickSet s Q (axisD (π*Q) b) k u
  have hsub : S ⊆ T := by
    intro U hU
    obtain ⟨hne,hdeg,_⟩ := goldbachLow_even_conductor hp hs hQ hb hk hTrace U
    obtain ⟨_,hV⟩ := mem_filter.mp hU
    refine mem_filter.mpr ⟨mem_univ _,hne,hHu.trans_lt hV,?_⟩
    intro P _ _ hdiv
    change P^2 ∣ longConductor π s Q b U.val at hdiv
    have h := natDegree_le_of_dvd hdiv hne
    rw [natDegree_pow,hdeg] at h
    omega
  have ht := (card_le_card hsub).trans (goldbachLow_nonmonic_thick_count hs hc hsu hku)
  rw [expect_eq_sum_div_card,← sum_filter,sum_const,nsmul_eq_mul,mul_one,
    card_univ,card_monicDegK,Nat.cast_pow]
  have hq : (0:ℝ) < qK K := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  have hcN : (S.card:ℝ) ≤ ((k+1:ℕ):ℝ)*(qK K:ℝ)^(k+s.natDegree-u) := by exact_mod_cast ht
  refine (div_le_div_of_nonneg_right hcN (by positivity)).trans_eq ?_
  have heq : (qK K:ℝ)^k =
      (qK K:ℝ)^(k+s.natDegree-u)*(qK K:ℝ)^(u-s.natDegree) := by
    rw [← pow_add]
    congr 1
    omega
  rw [heq]
  field_simp

end
end SuperPolyChar2.Part64
