import SuperPolyChar2.Part60Switch
import SuperPolyChar2.Part60CRT

/-!
# Exterior-power progressions for one long marked divisor

The degree-j Möbius sum is a function of the whole polynomial G. Switching
from B,C to G = B*C permits a single-class estimate after fixing D.
Grouping G by its remainder modulo the quadratic shift keeps the unit
restriction in every block.
-/

namespace SuperPolyChar2.Part61

open Polynomial Finset Filter Part46f Part46h1 Part59 Part60 Char2Chowla.Part27a1
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K]

/-- The degree-j divisor sum corresponding to the j-th exterior power,
including the sign (-1)^j. Only the marked factor carries a Möbius weight. -/
def hookLayer (K : Type*) [Field K] [Fintype K] (j : ℕ) (G : K[X]) : ℝ :=
  ∑ C ∈ monics K j, if C ∣ G then (muK C : ℝ) else 0

/-- The external one-class bound. The two terms allow for the progression
error and the average over units, respectively. -/
def HookProgressions (h : K[X]) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n : ℕ in atTop,
    ∀ j d : ℕ, 17*n/25 < j → j ≤ n → 1 ≤ d → d ≤ 17*n/25 →
      ∀ D ∈ monics K d, Squarefree D → IsCoprime D h →
        ∀ a : K[X], IsCoprime a (D*h) →
          |∑ G ∈ monics K n, if D*h ∣ G-a then hookLayer K j G else 0| ≤
            A * (qK K : ℝ)^(n-d) *
              ((63 : ℝ)^(n-d) * (qK K : ℝ)^(-((n-d : ℕ) : ℝ)/2) +
                (qK K : ℝ)^(-(n : ℝ)/4))

/-- The complementary polynomial is uniquely determined by G and C,
even when they have common repeated factors. -/
private theorem sum_monic_multiples {n j : ℕ} {C : K[X]} (hj : j ≤ n)
    (hC : C ∈ monics K j) (w : K[X] → ℝ) :
    (∑ B ∈ monics K (n-j), w (B*C)) =
      ∑ G ∈ monics K n, if C ∣ G then w G else 0 := by
  obtain ⟨cm, cd⟩ := mem_monic_layer.mp hC
  rw [← sum_filter]
  refine sum_bij (fun B _ => B*C) ?_ ?_ ?_ ?_
  · intro B hB
    obtain ⟨bm, bd⟩ := mem_monic_layer.mp hB
    refine mem_filter.mpr ⟨mem_monic_layer.mpr ⟨bm.mul cm, ?_⟩, dvd_mul_left ..⟩
    rw [bm.natDegree_mul cm, bd, cd, Nat.sub_add_cancel hj]
  · intro B _ B' _ he
    exact mul_right_cancel₀ cm.ne_zero he
  · intro G hG
    obtain ⟨hg, B, hb⟩ := mem_filter.mp hG
    obtain ⟨gm, gd⟩ := mem_monic_layer.mp hg
    have bm := Monic.of_mul_monic_left cm (hb ▸ gm)
    rw [hb, cm.natDegree_mul bm] at gd
    exact ⟨B, mem_monic_layer.mpr ⟨bm, by omega⟩, (mul_comm B C).trans hb.symm⟩
  · intro B _
    rfl

/-- Exact reindexing at fixed marked degrees. No squarefree condition
is imposed on G or on its complementary divisor B. -/
theorem markedBlock_hook (h : K[X]) {n j : ℕ} (hj : j ≤ n) (d : ℕ) :
    markedBlock h n j d =
      ∑ D ∈ monics K d, (muK D : ℝ) *
        ∑ G ∈ monics K n,
          if IsCoprime G h ∧ D ∣ G+h then hookLayer K j G else 0 := by
  unfold markedBlock markedRow
  rw [sum_comm]
  apply sum_congr rfl
  intro D _
  rw [← mul_sum]
  congr 1
  rw [sum_comm]
  conv_rhs => rw [← sum_filter]
  unfold hookLayer
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro C hC
  refine (sum_monic_multiples hj hC (fun G =>
    if IsCoprime G h ∧ D ∣ G+h then (muK C : ℝ) else 0)).trans ?_
  rw [sum_filter]
  apply sum_congr rfl
  intro G _
  by_cases hc : C ∣ G <;> simp [hc]

/-- Each nonempty fibre of the remainder map on the restricted G-sum is
one full unit class modulo D*h. There are at most q² fibres. -/
private theorem hook_crt_bound {h D : K[X]} {n : ℕ} {R : ℝ}
    (hm : h.Monic) (hs : Squarefree h) (hd : h.natDegree = 2)
    (w : K[X] → ℝ) (hR : 0 ≤ R)
    (hclass : Squarefree (D*h) → ∀ a : K[X], IsCoprime a (D*h) →
      |∑ G ∈ monics K n, if D*h ∣ G-a then w G else 0| ≤ R) :
    |(muK D : ℝ) * ∑ G ∈ monics K n,
      if IsCoprime G h ∧ D ∣ G+h then w G else 0| ≤ (qK K : ℝ)^2 * R := by
  by_cases hsf : Squarefree D
  · have hmu : |(muK D : ℝ)| ≤ 1 := by exact_mod_cast abs_muK_le_one D
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) hmu).trans ?_
    let _ : Fintype (degreeLT K 2) := fintypeDegreeLTK K 2
    let rem : K[X] → degreeLT K 2 := fun G =>
      ⟨G %ₘ h, mem_degreeLT.mpr (by
        have hg := degree_modByMonic_lt G hm
        rwa [degree_eq_natDegree hm.ne_zero, hd] at hg)⟩
    let S := (monics K n).filter (fun G => IsCoprime G h ∧ D ∣ G+h)
    rw [← sum_filter, ← Finset.sum_fiberwise S rem w]
    apply (abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ _r : degreeLT K 2, R := by
        apply sum_le_sum
        intro r _
        let E := S.filter (fun G => rem G = r)
        change |∑ G ∈ E, w G| ≤ R
        by_cases hne : E.Nonempty
        · obtain ⟨a, ha⟩ := hne
          obtain ⟨haS, har⟩ := mem_filter.mp ha
          have hu : IsCoprime (1*a) h ∧ D ∣ 1*a+h := by
            simpa only [one_mul] using (mem_filter.mp haS).2
          obtain ⟨hDh, _, hunit⟩ := marked_coprime hu
          have hprod : Squarefree (D*h) :=
            squarefree_mul_iff.mpr ⟨hDh.isRelPrime, hsf, hs⟩
          have he : E = (monics K n).filter (fun G => D*h ∣ G-a) := by
            ext G
            have hr : rem G = rem a ↔ G %ₘ h = a %ₘ h := Subtype.ext_iff
            simp only [E, S, mem_filter, and_assoc, ← har, hr, ← marked_crt_iff hm hu G,
              one_mul]
          rw [he, sum_filter]
          exact hclass hprod a hunit
        · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty, abs_zero]
          exact hR
      _ = _ := by rw [sum_const, card_univ, card_degreeLTK, nsmul_eq_mul, Nat.cast_pow]
  · rw [muK_of_not_squarefree hsf, Int.cast_zero, zero_mul, abs_zero]
    exact mul_nonneg (sq_nonneg _) hR

/-- Summing the individual exterior-power estimates over the marked D
and the remainder classes costs q^d and a field-dependent constant. -/
theorem hook_cross {h : K[X]} (hm : h.Monic) (hs : Squarefree h)
    (hd : h.natDegree = 2) (hp : HookProgressions h) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n : ℕ in atTop,
      ∀ j d : ℕ, 17*n/25 < j → j ≤ n → 1 ≤ d → d ≤ 17*n/25 →
        |Part60.markedBlock h n j d| ≤ A * (qK K : ℝ)^n *
          ((63 : ℝ)^(n-d) * (qK K : ℝ)^(-((n-d : ℕ) : ℝ)/2) +
            (qK K : ℝ)^(-(n : ℝ)/4)) := by
  obtain ⟨A, hA, hb⟩ := hp
  refine ⟨(qK K : ℝ)^2 * A, mul_nonneg (sq_nonneg _) hA, ?_⟩
  filter_upwards [hb] with n hn
  intro j d hj hjn hd1 hdJ
  let T := (63 : ℝ)^(n-d) * (qK K : ℝ)^(-((n-d : ℕ) : ℝ)/2) +
    (qK K : ℝ)^(-(n : ℝ)/4)
  let R := A * (qK K : ℝ)^(n-d) * T
  have hR : 0 ≤ R := by unfold R T; positivity
  rw [markedBlock_hook h hjn d]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _D ∈ monics K d, (qK K : ℝ)^2 * R := by
      apply sum_le_sum
      intro D hD
      apply hook_crt_bound hm hs hd (hookLayer K j) hR
      intro hprod a ha
      obtain ⟨hc, hsf, _⟩ := squarefree_mul_iff.mp hprod
      exact hn j d hj hjn hd1 hdJ D hD hsf (isRelPrime_iff_isCoprime.mp hc) a ha
    _ = (qK K : ℝ)^2 * A * ((qK K : ℝ)^d * (qK K : ℝ)^(n-d)) * T := by
      rw [sum_const, nsmul_eq_mul, monics_size, Nat.cast_pow]
      unfold R
      ring
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le (by omega : d ≤ n)]

end
end SuperPolyChar2.Part61
