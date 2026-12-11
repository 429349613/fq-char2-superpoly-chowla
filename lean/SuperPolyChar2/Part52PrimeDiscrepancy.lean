import SuperPolyChar2.Part48f2ElementaryFourier
import SuperPolyChar2.Part48b3SquarefreeConductors
import SuperPolyChar2.Part48eTotientCofactors

/-! # Reduced residue discrepancy on the actual prime layer -/
namespace SuperPolyChar2.Part52PrimeDiscrepancy

open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part46l4 Part47e
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable def discrepancy (n : ℕ) (m a : K[X]) : ℝ :=
  ‖(((monicIrredFinsetK K n).filter (fun P => m ∣ P-a)).card:ℂ) -
    (Iq K n:ℂ)/(residueUnitCount m:ℂ)‖

/-- For n larger than the degree of the modulus, the principal term
is exact, and the triangle inequality leaves only nonprincipal sums. -/
theorem discrepancy_le {k n : ℕ} (m : Part48b.SquarefreeModuli K k)
    (a : K[X]) (ha : IsCoprime a m.1.1) (hn : k<n) :
    discrepancy n m.1.1 a ≤ (residueUnitCount m.1.1:ℝ)⁻¹ *
      ∑ χ : {χ : MulChar (AdjoinRoot m.1.1) ℂ // χ ≠ 1},
        ‖∑ P ∈ monicIrredFinsetK K n, χ.1 (AdjoinRoot.mk m.1.1 P)‖ := by
  classical
  let M := m.1.1
  let u := ((unit_mk_iff M a).mpr ha).unit
  let C := MulChar (AdjoinRoot M) ℂ
  let w (χ : C) := χ (↑(u⁻¹) : AdjoinRoot M)
  let S (χ : C) := ∑ P ∈ monicIrredFinsetK K n, χ (AdjoinRoot.mk M P)
  let N := ((monicIrredFinsetK K n).filter (fun P => M ∣ P-a)).card
  let φ := residueUnitCount M
  have φpos : 0 < (φ:ℝ) := Part48e.totient_pos m.1.2.1
  have nonzero : (φ:ℂ) ≠ 0 := by exact_mod_cast φpos.ne'
  have H : (∑ χ : C, w χ * S χ) = (φ:ℂ)*(N:ℂ) := by
    unfold S
    simp_rw [mul_sum]
    rw [sum_comm]
    have rows (P : K[X]) : (∑ χ : C, w χ * χ (AdjoinRoot.mk M P)) =
        if M∣P-a then (φ:ℂ) else 0 := by
      have e : φ = Nat.card (AdjoinRoot M)ˣ :=
        Part46l5.residue_unit_count_eq_card_units m.1.2.1
      rw [e]
      exact Part48f2.class_fourier (m:=M) ha P
    simp_rw [rows]
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    exact mul_comm _ _
  have prin : w 1 * S 1 = (Iq K n:ℂ) := by
    have hv : w 1 = 1 := MulChar.one_apply (u⁻¹).isUnit
    rw [hv, one_mul]
    unfold S
    have each (P) (hp : P∈monicIrredFinsetK K n) :
        (1:C) (AdjoinRoot.mk M P) = 1 := by
      obtain ⟨_,hi,pd⟩ := mem_monicIrredFinsetK_iff.mp hp
      apply MulChar.one_apply
      apply (unit_mk_iff M P).mpr
      apply hi.coprime_iff_not_dvd.mpr
      intro d
      have b := natDegree_le_of_dvd d m.1.2.1.ne_zero
      have mk : M.natDegree = k := m.1.2.2
      omega
    rw [sum_congr rfl each]
    simp [Iq]
  have rest : (∑ χ ∈ (univ : Finset C).erase 1, w χ*S χ) =
      (φ:ℂ)*(N:ℂ) - (Iq K n:ℂ) := by
    apply eq_sub_of_add_eq
    rw [←prin,sum_erase_add _ _ (mem_univ _)]
    exact H
  change ‖(N:ℂ)-(Iq K n:ℂ)/(φ:ℂ)‖ ≤ _
  have he : (N:ℂ)-(Iq K n:ℂ)/(φ:ℂ) =
      (∑ χ ∈ (univ : Finset C).erase 1, w χ*S χ)/(φ:ℂ) := by
    rw [rest]
    field_simp
  rw [he,norm_div,Complex.norm_natCast,div_eq_mul_inv,mul_comm _ (φ:ℝ)⁻¹]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr φpos.le)
  apply (norm_sum_le ..).trans
  have f (χ : C) : ‖w χ * S χ‖ = ‖S χ‖ := by
    rw [norm_mul,show ‖w χ‖=1 from
      Complex.norm_eq_one_of_mem_rootsOfUnity (χ.apply_mem_rootsOfUnity (u⁻¹)),one_mul]
  simp_rw [f]
  exact (sum_subtype _ (p:=fun χ : C => χ≠1) (fun _ => by simp) _).le

end SuperPolyChar2.Part52PrimeDiscrepancy

#print axioms SuperPolyChar2.Part52PrimeDiscrepancy.discrepancy_le
