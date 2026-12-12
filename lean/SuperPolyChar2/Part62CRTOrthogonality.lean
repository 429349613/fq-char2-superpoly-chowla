import SuperPolyChar2.Part62CRTPhase
import SuperPolyChar2.Part62Kernel

/-! # A residue class on the binary monic layer -/

namespace SuperPolyChar2.Part62
open Polynomial Finset Char2Chowla.Part27a1 Part46f Part42c
open scoped Classical Topology
noncomputable section

theorem crt_mem_lowBox {s : ℕ} {W : Pol} :
    W ∈ lowBox s ↔ W = 0 ∨ W.natDegree < s := by
  have h : W ∈ lowBox s ↔ W ∈ degreeLT K s := by
    rw [lowBox, mem_image]
    constructor
    · rintro ⟨v, _, rfl⟩
      exact v.2
    · exact fun hW => ⟨⟨W,hW⟩, mem_univ _, rfl⟩
  rw [h]
  by_cases hw : W = 0
  · simp [hw]
  rw [or_iff_right hw, mem_degreeLT, degree_eq_natDegree hw]
  exact WithBot.coe_lt_coe

theorem crt_mem_frequency {s : ℕ} {W : Pol} :
    W ∈ (lowBox s).erase 0 ↔ W ≠ 0 ∧ W.natDegree < s := by
  rw [mem_erase, crt_mem_lowBox]
  tauto

theorem crt_residue_indicator {L : Pol} (hL : L.Monic) (hp : 0 < L.natDegree) (Z : Pol) :
    (if L ∣ Z then (1:ℝ) else 0) =
      (∑ W ∈ lowBox L.natDegree, primeSign L W Z) / (2:ℝ)^L.natDegree := by
  have h := residue_orthogonality hL rfl hp Z
  rw [← h, lowBox, sum_image Subtype.val_injective.injOn]
  unfold Part39a.wAvg
  simp only [card_degreeLTK, qK, K, ZMod.card, Nat.cast_pow, Nat.cast_ofNat]
  congr 2
  ext W
  simp

/-- Exact count on a monic layer. If the modulus degree is at most the
layer degree, the nonzero frequency sum is empty. -/
theorem crt_single_modulus {L : Pol} (hL : L.Monic) (hp : 0 < L.natDegree)
    (R : Pol) (N : ℕ) :
    (∑ A ∈ monics K N, if L ∣ A+R then (1:ℝ) else 0) =
      (2:ℝ)^N / (2:ℝ)^L.natDegree *
        (1 + ∑ W ∈ (lowBox (L.natDegree-N)).erase 0,
          phaseSign N L.natDegree W * primeSign L W R) := by
  let F (W : Pol) := ∑ A ∈ monics K N, primeSign L W (A+R)
  have h0 : F 0 = (2:ℝ)^N := by
    simp only [F, Part42i.primeSign_zero_num, sum_const, nsmul_eq_mul, mul_one, monics,
      card_image_of_injective _ Subtype.val_injective, card_univ, card_monicDegK,
      qK, K, ZMod.card, Nat.cast_pow, Nat.cast_ofNat]
  have incl : lowBox (L.natDegree-N) ⊆ lowBox L.natDegree := by
    intro W hw
    exact crt_mem_lowBox.mpr ((crt_mem_lowBox.mp hw).imp_right
      (fun h => lt_of_lt_of_le h (Nat.sub_le _ _)))
  have zero : (0:Pol) ∈ lowBox (L.natDegree-N) := crt_mem_lowBox.mpr (Or.inl rfl)
  have hdrop : (∑ W ∈ lowBox (L.natDegree-N), F W) = ∑ W ∈ lowBox L.natDegree, F W := by
    apply sum_subset incl
    intro W hw hw'
    have hn : W ≠ 0 := fun e => hw' (e.symm ▸ zero)
    have ht := (crt_mem_lowBox.mp hw).resolve_left hn
    exact crt_sign_layer_zero hL hn ht (fun h => hw' (crt_mem_lowBox.mpr (Or.inr h))) R
  have hsum : (∑ W ∈ (lowBox (L.natDegree-N)).erase 0, F W) =
      (2:ℝ)^N * ∑ W ∈ (lowBox (L.natDegree-N)).erase 0,
        phaseSign N L.natDegree W * primeSign L W R := by
    rw [mul_sum]
    apply sum_congr rfl
    intro W hw
    obtain ⟨hn,hd⟩ := crt_mem_frequency.mp hw
    exact crt_sign_layer_live hL hn hd R
  simp_rw [crt_residue_indicator hL hp]
  rw [← sum_div, sum_comm]
  change (∑ W ∈ lowBox L.natDegree, F W) / _ = _
  rw [← hdrop, ← add_sum_erase _ F zero, h0, hsum]
  ring

end
end SuperPolyChar2.Part62
