import SuperPolyChar2.Part60Defs

/-!
# Marked divisors and a squarefree progression modulus

Group the admissible polynomials by their remainder modulo the shift.
Each nonempty group is exactly one unit class modulo the product of the
marked divisor and the shift. Empty classes need no progression estimate.
-/

namespace SuperPolyChar2.Part60

open Polynomial Finset Part46f Part46h1 Char2Chowla.Part27a1
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] {h B D a : K[X]}

/-- A witness of the progression condition forces the two moduli to be
coprime and is itself a unit modulo their product. -/
theorem marked_coprime (ha : IsCoprime (B*a) h ∧ D ∣ B*a+h) :
    IsCoprime D h ∧ IsCoprime D B ∧ IsCoprime a (D*h) := by
  have hu : IsCoprime (B*a+h) h := by
    simpa only [mul_one] using ha.1.add_mul_left_left 1
  have hDh := hu.of_isCoprime_of_dvd_left ha.2
  obtain ⟨Z, hz⟩ := ha.2
  have hm : IsCoprime (B*a) D := by
    rw [show B*a = D*Z-h by rw [← hz, add_sub_cancel_right],
      IsCoprime.mul_sub_left_left_iff]
    exact hDh.symm
  exact ⟨hDh, hm.of_mul_left_left.symm, hm.of_mul_left_right.mul_right ha.1.of_mul_left_right⟩

/-- On any nonempty remainder fibre, the two congruences combine into
one congruence. The converse preserves the entire unit condition. -/
theorem marked_crt_iff (hm : h.Monic) (ha : IsCoprime (B*a) h ∧ D ∣ B*a+h)
    (C : K[X]) :
    ((IsCoprime (B*C) h ∧ D ∣ B*C+h) ∧ C %ₘ h = a %ₘ h) ↔ D*h ∣ C-a := by
  obtain ⟨hDh, hDB, _⟩ := marked_coprime ha
  constructor
  · rintro ⟨⟨_, hc⟩, hr⟩
    apply hDh.mul_dvd
    · have ht := dvd_sub hc ha.2
      rw [add_sub_add_right_eq_sub, ← mul_sub] at ht
      exact hDB.dvd_of_dvd_mul_left ht
    · have ht := dvd_sub (dvd_modByMonic_sub a h) (dvd_modByMonic_sub C h)
      rw [hr, show a %ₘ h - a - (a %ₘ h - C) = C-a by ring] at ht
      exact ht
  · intro ht
    have hD : D ∣ C-a := (dvd_mul_right D h).trans ht
    have hh : h ∣ C-a := (dvd_mul_left h D).trans ht
    refine ⟨⟨?_, ?_⟩, modByMonic_eq_of_dvd_sub hm hh⟩
    · obtain ⟨r, hr⟩ := hh
      have he : C = a + h*r := by rw [← hr, add_sub_cancel]
      rw [he]
      exact ha.1.of_mul_left_left.mul_left (ha.1.of_mul_left_right.add_mul_left_left r)
    · have hd : D ∣ (B*C+h) - (B*a+h) := by
        rw [add_sub_add_right_eq_sub, ← mul_sub]
        exact dvd_mul_of_dvd_right hD B
      exact (dvd_iff_dvd_of_dvd_sub hd).mpr ha.2

variable [Fintype K]

/-- The actual Möbius weight removes nonsquarefree marked divisors.
There are at most q² remainder classes, including the empty ones. -/
theorem marked_row_crt_bound (hm : h.Monic) (hs : Squarefree h) (hd : h.natDegree = 2)
    {j : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (hclass : ∀ a : K[X], Squarefree (D*h) → IsCoprime a (D*h) →
      |∑ C ∈ monics K j, if D*h ∣ C-a then (muK C : ℝ) else 0| ≤ R) :
    |markedRow h j B D| ≤ (qK K : ℝ)^2 * R := by
  by_cases hsf : Squarefree D
  · have hmu : |(muK D : ℝ)| ≤ 1 := by exact_mod_cast abs_muK_le_one D
    rw [markedRow, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) hmu).trans ?_
    let _ : Fintype (degreeLT K 2) := fintypeDegreeLTK K 2
    let rem : K[X] → degreeLT K 2 := fun C =>
      ⟨C %ₘ h, mem_degreeLT.mpr (by
        have hc := degree_modByMonic_lt C hm
        rwa [degree_eq_natDegree hm.ne_zero, hd] at hc)⟩
    let S := (monics K j).filter (fun C => IsCoprime (B*C) h ∧ D ∣ B*C+h)
    rw [← sum_filter, ← Finset.sum_fiberwise S rem (fun C => (muK C : ℝ))]
    apply (abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ _r : degreeLT K 2, R := by
        apply sum_le_sum
        intro r _
        let E := S.filter (fun C => rem C = r)
        change |∑ C ∈ E, (muK C : ℝ)| ≤ R
        by_cases hne : E.Nonempty
        · obtain ⟨a, ha⟩ := hne
          obtain ⟨haS, har⟩ := mem_filter.mp ha
          have hu := (mem_filter.mp haS).2
          obtain ⟨hDh, _, hunit⟩ := marked_coprime hu
          have hprod : Squarefree (D*h) :=
            squarefree_mul_iff.mpr ⟨hDh.isRelPrime, hsf, hs⟩
          have he : E = (monics K j).filter (fun C => D*h ∣ C-a) := by
            ext C
            have hr : rem C = rem a ↔ C %ₘ h = a %ₘ h := Subtype.ext_iff
            simp only [E, S, mem_filter, and_assoc, ← har, hr, ← marked_crt_iff hm hu C]
          rw [he, sum_filter]
          exact hclass a hprod hunit
        · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty, abs_zero]
          exact hR
      _ = _ := by rw [sum_const, card_univ, card_degreeLTK, nsmul_eq_mul, Nat.cast_pow]
  · rw [markedRow, muK_of_not_squarefree hsf, Int.cast_zero, zero_mul, abs_zero]
    exact mul_nonneg (sq_nonneg _) hR

/-- The admissible range for the degree of the combined modulus includes
the two degrees of the shift. -/
theorem MarkedDegrees.ap_range {n j d : ℕ} (deg : MarkedDegrees n j d)
    (hcut : 15*d ≤ 14*j) : 200*(d+2) ≤ 187*j := by
  have := deg.size
  have := deg.lower
  omega

/-- A single-class estimate with constant independent of the modulus and
residue yields a uniform bound for every marked row in the first range. -/
theorem marked_row_ap {h : K[X]} (hm : h.Monic) (hs : Squarefree h)
    (hd : h.natDegree = 2) (hap : MobiusProgressions K) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ ⦃n j d : ℕ⦄, MarkedDegrees n j d → 15*d ≤ 14*j →
      ∀ ⦃B D : K[X]⦄, B ∈ monics K (n-j) → D ∈ monics K d →
      |markedRow h j B D| ≤ A * (qK K:ℝ)^(j-(d+2)) * (81:ℝ)^(j-(d+2)) *
        (qK K:ℝ)^(-((j-(d+2):ℕ):ℝ)/2) := by
  obtain ⟨A, hA, hap⟩ := hap
  refine ⟨(qK K : ℝ)^2 * A, mul_nonneg (sq_nonneg _) hA, ?_⟩
  intro n j d deg hcut B D _ hD
  obtain ⟨dm, dd⟩ := mem_monic_layer.mp hD
  have hmd : (D*h).natDegree = d+2 := by rw [dm.natDegree_mul hm, dd, hd]
  have hr : 200*(D*h).natDegree ≤ 187*j := by rw [hmd]; exact deg.ap_range hcut
  let R := A * (qK K:ℝ)^(j-(d+2)) * (81:ℝ)^(j-(d+2)) *
    (qK K:ℝ)^(-((j-(d+2):ℕ):ℝ)/2)
  have hR : 0 ≤ R := by unfold R; positivity
  calc
    _ ≤ (qK K : ℝ)^2 * R := by
      apply marked_row_crt_bound hm hs hd hR
      intro a hsf hu
      have hb := hap j (D*h) a (dm.mul hm) hsf hu hr
      rw [hmd] at hb
      exact hb
    _ = _ := by unfold R; ring

end
end SuperPolyChar2.Part60
