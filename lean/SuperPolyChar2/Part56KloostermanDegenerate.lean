import SuperPolyChar2.Part56NativeHasseSharp

/-! # Exact degenerate local coefficients for squarefree dispersion -/
namespace SuperPolyChar2.Part56KloostermanDegenerate
open Finset Char2Chowla.Part1 Char2Chowla.Part27a1
open Part56KloostermanCurve
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

private theorem full_linear_zero (a : K) (ha : a≠0) :
    (∑ x : K, signZ2 (trK (a*x)))=0 := by
  obtain ⟨y,hy⟩ := trK_ne_zero (K:=K)
  have yt : trK y=1 := by
    rcases (by decide : ∀ x : ZMod 2, x=0 ∨ x=1) (trK y) with h|h
    · exact (hy h).elim
    · exact h
  let s := a⁻¹*y
  have S : a*s=y := by dsimp [s]; rw [←mul_assoc,mul_inv_cancel₀ ha,one_mul]
  have H (x : K) : signZ2 (trK (a*(s+x))) = -signZ2 (trK (a*x)) := by
    rw [mul_add,S,map_add,signZ2_add,yt,signZ2_one,neg_one_mul]
  have E := Fintype.sum_equiv (Equiv.addLeft s) (fun x => -signZ2 (trK (a*x)))
    (fun x => signZ2 (trK (a*x))) (fun x => (H x).symm)
  simp only [sum_neg_distrib] at E
  omega

theorem kloosterman_right_zero (a : K) (ha : a≠0) : kloosterman a 0 = -1 := by
  unfold kloosterman
  simp only [zero_div,add_zero]
  rw [←Finset.sum_subtype ((univ : Finset K).erase 0) (fun x : K => by simp)
    (fun x => signZ2 (trK (a*x)))]
  have S := (univ : Finset K).sum_erase_add (fun x => signZ2 (trK (a*x))) (mem_univ 0)
  simp only [mul_zero,map_zero,signZ2_zero,full_linear_zero a ha] at S
  omega

theorem kloosterman_left_zero (b : K) (hb : b≠0) : kloosterman 0 b = -1 := by
  have E : kloosterman 0 b = kloosterman b 0 := by
    unfold kloosterman
    let inv : {x : K // x≠0} ≃ {x : K // x≠0} :=
      ⟨fun x => ⟨x.val⁻¹,inv_ne_zero x.property⟩,fun x => ⟨x.val⁻¹,inv_ne_zero x.property⟩,
        (fun x => Subtype.ext (inv_inv x.val)),fun x => Subtype.ext (inv_inv x.val)⟩
    refine Fintype.sum_equiv inv _ _ ?_
    intro x
    change signZ2 (trK (0*x.val+b/x.val)) = signZ2 (trK (b*x.val⁻¹+0/x.val⁻¹))
    simp [div_eq_mul_inv]
  rw [E,kloosterman_right_zero b hb]

theorem kloosterman_both_zero : kloosterman (0:K) 0 = (Fintype.card K:ℤ)-1 := by
  unfold kloosterman
  simp only [zero_mul,zero_div,add_zero,map_zero,signZ2_zero]
  rw [←Finset.sum_subtype ((univ : Finset K).erase 0) (fun x : K => by simp)
    (fun _ => (1:ℤ))]
  have S := (univ : Finset K).sum_erase_add (fun _ => (1:ℤ)) (mem_univ 0)
  simpa using eq_sub_of_add_eq S

/-- One nonvanishing coefficient is sufficient for the usual uniform
bound; both-zero factors are the precise remaining local degeneracy. -/
theorem sharp_or_one_zero {a b : K} (h : a≠0 ∨ b≠0) :
    |(kloosterman a b:ℝ)|≤2*Real.sqrt (Fintype.card K:ℝ) := by
  have Q : (1:ℝ)≤Fintype.card K := by exact_mod_cast Fintype.card_pos
  have H : (1:ℝ)≤2*Real.sqrt (Fintype.card K:ℝ) := by
    have v := Real.sqrt_le_sqrt Q
    rw [Real.sqrt_one] at v
    linarith only [v]
  rcases eq_or_ne a 0 with rfl|ha
  · rw [kloosterman_left_zero b (h.resolve_left (by simp))]
    simpa using H
  rcases eq_or_ne b 0 with rfl|hb
  · rw [kloosterman_right_zero a ha]
    simpa using H
  · exact Part56NativeHasse.sharp ha hb

end
end SuperPolyChar2.Part56KloostermanDegenerate
#print axioms SuperPolyChar2.Part56KloostermanDegenerate.kloosterman_both_zero
#print axioms SuperPolyChar2.Part56KloostermanDegenerate.sharp_or_one_zero
