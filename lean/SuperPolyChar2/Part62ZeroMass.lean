import SuperPolyChar2.Part62Base

/-!
# Normalized multiplicity of a screened divisor

A short congruence depends only on the residue modulo the product A D.
The injection into a full layer of monic multiples gives an upper bound
in every degree, with arbitrary intersections between A, D and Z.
-/

namespace SuperPolyChar2.Part62

open Polynomial Finset Part36b1b Part46f Part46h1
open Char2Chowla.Part27a1 Char2Chowla.Part27a3A
open scoped Classical Topology

noncomputable section
attribute [local instance] fintypeMonicDegK fintypeDegreeLTK

private theorem zero_uniform_layer {F : Type*} [Field F] [Fintype F]
    {M : F[X]} {n : ℕ} (hM : M.Monic) (hd : M.natDegree ≤ n)
    (w : F[X] → ℝ) (hw : ∀ B, w B = w (B %ₘ M)) :
    (∑ B ∈ monics F n, w B) =
      (qK F : ℝ)^(n-M.natDegree) * ∑ x : degreeLT F M.natDegree, w x.val := by
  let r : MonicDegK F n → degreeLT F M.natDegree :=
    fun B => ⟨B.val %ₘ M, Part32a.modByMonic_mem_degreeLTK hM _⟩
  rw [monics, sum_image (fun _ _ _ _ he => Subtype.ext he), ← sum_fiberwise univ r, mul_sum]
  apply sum_congr rfl
  intro x _
  have he : univ.filter (fun B => r B = x) =
      (univ : Finset (MonicDegK F n)).filter (fun B => B.val %ₘ M = x.val) := by
    ext B
    simp only [mem_filter, Subtype.ext_iff, r]
  rw [he]
  calc
    _ = ∑ _B ∈ (univ : Finset (MonicDegK F n)).filter (fun B => B.val %ₘ M = x.val), w x.val := by
      apply sum_congr rfl
      intro B hB
      exact (hw B.val).trans (congrArg w (mem_filter.mp hB).2)
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, Part32a.card_monicDegK_modByMonic_eq hM hd, Nat.cast_pow]

private theorem zero_multiples_card {F : Type*} [Field F] [Fintype F]
    {A : F[X]} {n : ℕ} (ha : A.Monic) (hd : A.natDegree ≤ n) :
    ((monics F n).filter (A ∣ ·)).card = qK F ^ (n-A.natDegree) := by
  rw [monics, filter_image, card_image_of_injective _ Subtype.val_injective]
  exact Part36b1a.card_monicDegK_dvd ha hd

/-- The divisibility condition for one common divisor and one prime row. -/
def zeroMask (A D Z B : Pol) : ℝ :=
  if A ∣ Z*B ∧ ¬D ∣ Z*B then 1 else 0

/-- The probability on the B layer, divided by the size of Z. -/
def zeroRate (A D Z : Pol) (t : ℕ) : ℝ :=
  (∑ B ∈ monics K t, zeroMask A D Z B) / (2 : ℝ)^(Z.natDegree+t)

private theorem zeroMask_mod (A D Z B : Pol) :
    zeroMask A D Z B = zeroMask A D Z (B %ₘ (A*D)) := by
  have hd : A*D ∣ Z*B - Z*(B %ₘ (A*D)) := by
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (Part32a.dvd_sub_modByMonic_K _ _) _
  have h₁ := dvd_iff_dvd_of_dvd_sub ((dvd_mul_right A D).trans hd)
  have h₂ := dvd_iff_dvd_of_dvd_sub ((dvd_mul_left D A).trans hd)
  exact if_congr (and_congr h₁ (not_congr h₂)) rfl rfl

/-- Complete residue classes have equal mass in any sufficiently long layer. -/
theorem zeroRate_stable {A D : Pol} (Z : Pol) (ha : A.Monic) (hd : D.Monic)
    {t v : ℕ} (ht : A.natDegree + D.natDegree ≤ t) (hv : A.natDegree + D.natDegree ≤ v) :
    zeroRate A D Z t = zeroRate A D Z v := by
  rw [← ha.natDegree_mul hd] at ht hv
  rw [zeroRate, zeroRate, zero_uniform_layer (ha.mul hd) ht _ (zeroMask_mod A D Z),
    zero_uniform_layer (ha.mul hd) hv _ (zeroMask_mod A D Z)]
  have q : qK K = 2 := ZMod.card 2
  rw [q, Nat.cast_ofNat]
  have hden (u : ℕ) (hu : (A*D).natDegree ≤ u) :
      (2 : ℝ)^(Z.natDegree+u) =
        2^(u-(A*D).natDegree) * 2^(Z.natDegree+(A*D).natDegree) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hden t ht, hden v hv, mul_div_mul_left _ _ (by positivity : (2 : ℝ)^(t-(A*D).natDegree) ≠ 0),
    mul_div_mul_left _ _ (by positivity : (2 : ℝ)^(v-(A*D).natDegree) ≠ 0)]

theorem zeroRate_nonneg (A D Z : Pol) (t : ℕ) : 0 ≤ zeroRate A D Z t := by
  apply div_nonneg _ (by positivity)
  apply sum_nonneg
  intro B _
  unfold zeroMask
  split <;> norm_num

/-- The map B ↦ Z B is injective and lands among the monic multiples of A.
This estimate does not require coprimality between A and Z. -/
theorem zeroRate_le {A Z : Pol} (D : Pol) (t : ℕ) (ha : A.Monic) (hz : Z.Monic) :
    zeroRate A D Z t ≤ 1 / (2 : ℝ)^A.natDegree := by
  let L := (monics K t).filter (fun B => A ∣ Z*B ∧ ¬D ∣ Z*B)
  let R := (monics K (Z.natDegree+t)).filter (A ∣ ·)
  have hc : L.card ≤ R.card := by
    apply card_le_card_of_injOn (fun B => Z*B)
    · intro B hB
      obtain ⟨hb, hu⟩ := mem_filter.mp hB
      obtain ⟨bm, bd⟩ := mem_monic_layer.mp hb
      exact mem_filter.mpr ⟨mem_monic_layer.mpr ⟨hz.mul bm,
        by rw [hz.natDegree_mul bm, bd]⟩, hu.1⟩
    · exact fun _ _ _ _ he => mul_left_cancel₀ hz.ne_zero he
  have he : zeroRate A D Z t = (L.card : ℝ) / 2^(Z.natDegree+t) := by
    unfold L zeroRate zeroMask
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [he]
  apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity : 0 ≤ (2 : ℝ)^(Z.natDegree+t))).trans
  by_cases h : A.natDegree ≤ Z.natDegree+t
  · have eq : R.card = 2^(Z.natDegree+t-A.natDegree) := by
      simpa only [K, qK, ZMod.card] using zero_multiples_card ha h
    rw [eq, Nat.cast_pow, Nat.cast_ofNat, div_le_div_iff₀ (by positivity) (by positivity),
      one_mul, ← pow_add, Nat.sub_add_cancel h]
  · have eq : R = ∅ := by
      apply eq_empty_of_forall_notMem
      intro B hB
      obtain ⟨hb, hv⟩ := mem_filter.mp hB
      obtain ⟨bm, bd⟩ := mem_monic_layer.mp hb
      exact h ((natDegree_le_of_dvd hv bm.ne_zero).trans_eq bd)
    rw [eq, card_empty, Nat.cast_zero, zero_div]
    positivity

theorem zeroRate_diff_le {A Z : Pol} (D : Pol) (t v : ℕ) (ha : A.Monic) (hz : Z.Monic) :
    |zeroRate A D Z t - zeroRate A D Z v| ≤ 1 / (2 : ℝ)^A.natDegree := by
  exact abs_sub_le_iff.mpr
    ⟨(sub_le_self _ (zeroRate_nonneg ..)).trans (zeroRate_le D t ha hz),
      (sub_le_self _ (zeroRate_nonneg ..)).trans (zeroRate_le D v ha hz)⟩

end
end SuperPolyChar2.Part62
