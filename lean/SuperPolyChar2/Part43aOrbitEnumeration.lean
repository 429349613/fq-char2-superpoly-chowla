import SuperPolyChar2.Part43aFixedOrbitBias

/-! # Summation over the actual exceptional polynomials in each even degree -/

namespace SuperPolyChar2.Part43a

open Polynomial Finset Char2Chowla.Part27a1
open scoped Classical

local notation "𝔽" => ZMod 2
local notation "A" => Polynomial 𝔽
local notation "M" => MonicDegK 𝔽
attribute [local instance] fintypeMonicDegK

private theorem as_degree : asCoordinate.natDegree = 2 := by
  unfold asCoordinate
  compute_degree!

private theorem as_injective : Function.Injective (fun G : A => G.comp asCoordinate) := by
  intro P Q h
  have hz : (P-Q).comp asCoordinate = 0 := by rw [sub_comp, sub_eq_zero]; exact h
  rcases comp_eq_zero_iff.mp hz with e | ⟨_, e⟩
  · exact sub_eq_zero.mp e
  · have hn := congrArg natDegree e
    simp [as_degree] at hn

private theorem as_monic {F : A} (h : F ≠ 0) : F.Monic := by
  have hn := leadingCoeff_ne_zero.mpr h
  change F.leadingCoeff = 1
  generalize he : F.leadingCoeff = v at *
  fin_cases v
  · exact (hn rfl).elim
  · rfl

private theorem sum_as_family {t : A} (ht : t.natDegree ≤ 1) {k : ℕ} (hk : 2 ≤ k) (w : A → ℤ) :
    (∑ F : M (2*k) with (∃ G : A, F.1 = t+G.comp asCoordinate), w F.1) =
      ∑ G : M k, w (t+G.1.comp asCoordinate) := by
  have hgen (G : M k) : (t+G.1.comp asCoordinate).natDegree = 2*k := by
    have hd : (G.1.comp asCoordinate).natDegree = k*2 := by rw [natDegree_comp, G.2.2, as_degree]
    rw [natDegree_add_eq_right_of_natDegree_lt (by omega), hd, Nat.mul_comm]
  let j (G : M k) : M (2*k) := ⟨t+G.1.comp asCoordinate, as_monic (fun h => by
    have hd := hgen G; rw [h, natDegree_zero] at hd; omega), hgen G⟩
  symm
  apply Finset.sum_bij (fun G _ => j G)
  · intro G _
    exact Finset.mem_filter.mpr ⟨mem_univ _,G.1,rfl⟩
  · intro G _ H _ h
    have he : t+G.1.comp asCoordinate = t+H.1.comp asCoordinate :=
      congrArg (fun F : M (2*k) => F.1) h
    exact Subtype.ext (as_injective (add_left_cancel he))
  · intro F h
    obtain ⟨G,hG⟩ := (Finset.mem_filter.mp h).2
    have hd : (F.1-t).natDegree = 2*k :=
      (natDegree_sub_eq_left_of_natDegree_lt (by rw [F.2.2]; omega)).trans F.2.2
    rw [hG, add_sub_cancel_left, natDegree_comp, as_degree] at hd
    have hm : G.natDegree = k := by omega
    have hn : G ≠ 0 := by rintro rfl; simp at hm; omega
    exact ⟨⟨G,as_monic hn,hm⟩,mem_univ _,Subtype.ext hG.symm⟩
  · intro G _
    rfl

/-- In the degree layer itself, the sum of the fixed and swapped contributions has the
two exact lower-dimensional terms. Each sum runs over the original input polynomials. -/
theorem exceptional_orbit_bias {k : ℕ} (hk : 2 ≤ k) :
    (∑ F : M (2*k) with translating F.1 = F.1, muK F.1 * muK (F.1+1)) +
    (∑ F : M (2*k) with translating F.1 = F.1+1, muK F.1 * muK (F.1+1)) =
      twinSquarefreeCount k + swapSquarefreeCount k := by
  have h0 := sum_as_family (t := 0) (by simp) hk (fun F => muK F * muK (F+1))
  have hX := sum_as_family (t := X) (by simp) hk (fun F => muK F * muK (F+1))
  simp only [zero_add] at h0
  simp only [translation_fixed_iff, translation_swapped_iff]
  rw [h0, hX, translation_bias k hk]

/-- Every non-free orbit agrees pointwise with the unsigned count in degrees at least three. -/
theorem exceptional_weight_eq_unsigned {F : A} (hd : 3 ≤ F.natDegree)
    (he : translating F = F ∨ translating F = F+1) :
    muK F * muK (F+1) = muK F ^ 2 * muK (F+1) ^ 2 := by
  rw [← mul_pow]
  rcases he with hf | hs
  · obtain ⟨G,rfl⟩ := (translation_fixed_iff _).mp hf
    rw [natDegree_comp, as_degree] at hd
    rw [fixed_orbit_weight (by omega : 2 ≤ G.natDegree), mu_sq, mu_sq]
    split_ifs <;> norm_num
  · rw [swapped_orbit_weight hs]
    split_ifs <;> norm_num

/-- An explicit squarefree point on the swapped family in every even degree at least four. -/
theorem swapped_witness_squarefree {k : ℕ} (hk : 2 ≤ k) :
    Squarefree (X+asCoordinate^k : A) := by
  have hL : derivative asCoordinate = 1 := by
    simp [asCoordinate,derivative_pow]
    exact CharP.cast_eq_zero _ 2
  apply PerfectField.separable_iff_squarefree.mp
  change IsCoprime _ _
  rw [derivative_add,derivative_X,derivative_pow,hL,mul_one]
  rcases ((by decide : ∀ a : 𝔽,a=0 ∨ a=1) (k:𝔽)) with hz | ho
  · simp only [hz,map_zero,zero_mul,add_zero]
    exact isCoprime_one_right
  · rw [ho,map_one,one_mul]
    have hX : IsCoprime (X:A) (1+asCoordinate^(k-1)) := by
      apply irreducible_X.coprime_iff_not_dvd.mpr
      intro hv
      have hx : (1+asCoordinate^(k-1)).eval 0 = 0 := by
        obtain ⟨a,ha⟩ := hv
        rw [ha];simp
      simp [asCoordinate,zero_pow (by omega : k-1≠0)] at hx
    apply (IsCoprime.add_mul_right_left_iff (z:=asCoordinate)).mp
    have he : (X+asCoordinate^k) + asCoordinate*(1+asCoordinate^(k-1)) = (X:A)^2 := by
      rw [mul_add,mul_one,←pow_succ',Nat.sub_add_cancel (by omega : 1≤k)]
      rw [show X+asCoordinate^k+(asCoordinate+asCoordinate^k) =
        (X+asCoordinate)+(asCoordinate^k+asCoordinate^k) by ring,CharTwo.add_self_eq_zero,add_zero]
      unfold asCoordinate
      rw [add_left_comm,CharTwo.add_self_eq_zero,add_zero]
    rw [he]
    exact hX.pow_left

/-- In particular the deterministic signed contribution from the exceptional families is positive. -/
theorem exceptional_bias_pos {k : ℕ} (hk : 2 ≤ k) :
    0 < twinSquarefreeCount k + swapSquarefreeCount k := by
  have h₁ : 0 ≤ twinSquarefreeCount k :=
    Finset.sum_nonneg (fun F _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  let G : MonicDegK 𝔽 k := ⟨X^k,monic_X.pow _,natDegree_X_pow k⟩
  have hs : Squarefree (X+G.1.comp asCoordinate) := by
    simpa only [G,pow_comp,X_comp] using swapped_witness_squarefree hk
  have h₂ : 1 ≤ swapSquarefreeCount k := by
    have h := Finset.single_le_sum (f := fun G : MonicDegK 𝔽 k =>
      if Squarefree (X+G.1.comp asCoordinate) then (1:ℤ) else 0)
      (fun a _ => by split_ifs <;> decide) (Finset.mem_univ G)
    rw [ite_eq_left hs] at h
    unfold swapSquarefreeCount
    convert! h using 2
  omega

end SuperPolyChar2.Part43a
