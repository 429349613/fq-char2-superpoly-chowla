import SuperPolyChar2.Part62Base
import SuperPolyChar2.Part54CStripRectanglePhase

/-!
# Binary residue characters on a monic layer

The first nonzero Laurent coefficient detects the last possible
frequency. A translation within the monic layer cancels all larger
frequencies, including the case when the layer fills the modulus.
-/

namespace SuperPolyChar2.Part62
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part25d1
open Part46f Part46h1 Part32d Part42c
open scoped Classical Topology
noncomputable section

local instance (a : ℕ) : Fintype (degreeLT K a) := fintypeDegreeLTK K a
attribute [local instance] fintypeMonicDegK fintypeDegreeLTK

private theorem crt_monic_box {k : Type*} [Field k] [Fintype k] [CharP k 2]
    (N : ℕ) (f : k[X] → ℝ) :
    (∑ A ∈ monics k N, f A) = ∑ v : degreeLT k N, f (monicOfDegLT N v).val := by
  rw [monics, sum_image Subtype.val_injective.injOn]
  exact ((monicOfDegLT (K:=k) N).sum_comp (fun a : MonicDegK k N => f a.val)).symm

theorem crt_sign_product (L W A : Pol) :
    primeSign L W A = primeSign L 1 (W*A) := by
  simp only [primeSign, one_mul]

theorem crt_sign_congr {L : Pol} (hL : L.Monic) {Z T : Pol}
    (h : AdjoinRoot.mk L Z = AdjoinRoot.mk L T) :
    primeSign L 1 Z = primeSign L 1 T := by
  rw [← Part53FiniteGaussBinary.phase_mk hL, h, Part53FiniteGaussBinary.phase_mk hL]

private theorem crt_sign_top {L A : Pol} (hL : L.Monic) (h : A.natDegree < L.natDegree) :
    primeSign L 1 A = walshSign (A.coeff (L.natDegree-1)) := by
  have hpos : 0 < L.natDegree := by omega
  have ha : A ∈ degreeLT K L.natDegree := mem_degreeLT.mpr
    ((degree_le_natDegree (p:=A)).trans_lt (by exact_mod_cast h))
  have ht := Part54CStripRectanglePhase.phase_top hL hpos A
  rw [Part54CBinaryFourier.phaseR, Part53FiniteGaussBinary.phase_mk hL,
    Part32a.modByMonic_eq_self_of_mem_degreeLTK hL ha] at ht
  exact ht

theorem crt_sign_low {L A : Pol} (hL : L.Monic) (h : A.natDegree+1 < L.natDegree) :
    primeSign L 1 A = 1 := by
  rw [crt_sign_top hL (by omega), coeff_eq_zero_of_natDegree_lt (by omega), walshSign_zero]

private theorem crt_sign_boundary {L W A : Pol} (hL : L.Monic) (hW : W ≠ 0)
    (hA : A ≠ 0) (h : W.natDegree + 1 + A.natDegree = L.natDegree) :
    primeSign L W A = -1 := by
  have he : (W*A).natDegree + 1 = L.natDegree := by
    rw [natDegree_mul hW hA]
    omega
  rw [crt_sign_product, crt_sign_top hL (by omega),
    show L.natDegree-1=(W*A).natDegree by omega, coeff_natDegree, walshSign,
    ite_eq_right (leadingCoeff_ne_zero.mpr (mul_ne_zero hW hA))]

theorem crt_sign_layer {L W : Pol} (hL : L.Monic) (hW : W ≠ 0)
    {N : ℕ} (hs : W.natDegree < L.natDegree-N) {A : Pol} (hA : A ∈ monics K N) :
    primeSign L W A = if W.natDegree+1+N=L.natDegree then -1 else 1 := by
  obtain ⟨hm,hd⟩ := mem_monic_layer.mp hA
  split
  · exact crt_sign_boundary hL hW hm.ne_zero (by omega)
  · rw [crt_sign_product]
    apply crt_sign_low hL
    have hdeg := natDegree_mul_le (p:=W) (q:=A)
    omega

theorem crt_sign_layer_zero {L W : Pol} (hL : L.Monic) (hW : W ≠ 0)
    (hw : W.natDegree < L.natDegree) {N : ℕ}
    (hs : ¬ W.natDegree < L.natDegree-N) (R : Pol) :
    (∑ A ∈ monics K N, primeSign L W (A+R)) = 0 := by
  let j := L.natDegree-1-W.natDegree
  have hj : j < N := by dsimp [j]; omega
  let z : degreeLT K N := ⟨X^j, mem_degreeLT.mpr (by rw [degree_X_pow]; exact_mod_cast hj)⟩
  have hn : primeSign L W z.val = -1 := by
    apply crt_sign_boundary hL hW (pow_ne_zero _ X_ne_zero)
    change W.natDegree+1+(X^j : Pol).natDegree=L.natDegree
    rw [natDegree_X_pow]
    dsimp [j]
    omega
  let f (v : degreeLT K N) := primeSign L W ((monicOfDegLT N v).val + R)
  have hf (v : degreeLT K N) : f (v+z) = -f v := by
    dsimp only [f]
    rw [monicOfDegLT_add, add_right_comm _ z.val, primeSign_add _ _ _ z.val, hn, mul_neg_one]
  have e := Equiv.sum_comp (Equiv.addRight z) f
  change (∑ v : degreeLT K N, f (v+z)) = ∑ v : degreeLT K N, f v at e
  simp_rw [hf, sum_neg_distrib] at e
  have e' : (∑ v : degreeLT K N, f v) = 0 := by linarith
  rw [crt_monic_box N (fun A => primeSign L W (A+R))]
  exact e'

theorem crt_sign_layer_live {L W : Pol} (hL : L.Monic) (hW : W ≠ 0)
    {N : ℕ} (hs : W.natDegree < L.natDegree-N) (R : Pol) :
    (∑ A ∈ monics K N, primeSign L W (A+R)) =
      (2:ℝ)^N * ((if W.natDegree+1+N=L.natDegree then -1 else 1) * primeSign L W R) := by
  have card : (monics K N).card = 2^N := by
    simp only [monics, card_image_of_injective _ Subtype.val_injective, card_univ,
      card_monicDegK, qK, K, ZMod.card]
  rw [← show ((monics K N).card : ℝ)=(2:ℝ)^N by simp only [card, Nat.cast_pow, Nat.cast_ofNat],
    ← nsmul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro A hA
  rw [primeSign_add, crt_sign_layer hL hW hs hA]

end
end SuperPolyChar2.Part62
