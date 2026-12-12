import SuperPolyChar2.Part58BExceptionWronskian

/-! # Reversing the parameter for a large Wronskian prime square -/
namespace SuperPolyChar2.Part58BExceptions
open Polynomial Finset
open Char2Chowla.Part27a1 Part58BExceptionWronskian
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- Fixing d and its square part, the nonzero Wronskian event pays the
full degree of P², or is empty. -/
theorem reversed_wronskian_card {A : ℕ} {d g M P : K[X]}
    (dEq : d = g^2*M) (mm : M.Monic) (ms : Squarefree M)
    (ma : M.natDegree ≤ A) (pm : P.Monic) (pi : Irreducible P) (pg : ¬P ∣ g) :
    ((layer K true A).filter
      (fun a => W d a ≠ 0 ∧ P^2 ∣ W d a)).card ≤ qK K ^ (A-2*P.natDegree) := by
  let k := (A+M.natDegree)/2
  let F := (layer K true A).filter (fun a => W d a ≠ 0 ∧ P^2 ∣ W d a)
  have inc : F ⊆ (layer K true A).filter (fun a => W M a ≠ 0 ∧ P^2 ∣ W M a) := by
    intro a ha
    obtain ⟨am,hn,dv⟩ := mem_filter.mp ha
    rw [dEq,W_sq_mul] at hn dv
    refine mem_filter.mpr ⟨am,right_ne_zero_of_mul hn,?_⟩
    exact ((pi.coprime_iff_not_dvd.mpr pg).pow_left (m:=2)).dvd_of_dvd_mul_left dv
  change F.card ≤ _
  by_cases hroom : 2*P.natDegree ≤ k
  · have sub : F ⊆ (layer K true A).filter (fun a => P^2 ∣ W M a + 0) := by
      intro a ha
      exact mem_filter.mpr ⟨(mem_filter.mp ha).1,by simpa using (mem_filter.mp (inc ha)).2.2⟩
    refine (card_le_card sub).trans ?_
    have hb := W_residue_le mm ms ma (pm.pow 2) true 0
    rw [natDegree_pow, min_eq_left hroom] at hb
    exact hb
  · suffices emp : F = ∅ by rw [emp,card_empty]; exact Nat.zero_le _
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨a,ha⟩
    obtain ⟨hm,hz,hD⟩ := mem_filter.mp (inc ha)
    have row := W_mem mm hm
    have deg : (W M a).natDegree ≤ k := by
      generalize outputTop true (A+M.natDegree) = parity at row
      cases parity
      · exact (natDegree_lt_of_mem_degreeLTK (mem_low.mp row) hz).le
      · exact (mem_top.mp row).2.le
    have Z := natDegree_le_of_dvd hD hz
    rw [natDegree_pow] at Z
    omega

end
end SuperPolyChar2.Part58BExceptions
#print axioms SuperPolyChar2.Part58BExceptions.reversed_wronskian_card
