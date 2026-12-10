import SuperPolyChar2.Part45gWitnessGram

/-! # Degree-t collisions for targets of degree A+B+1 -/

namespace SuperPolyChar2.Part45l

open Finset Polynomial Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part32a Part33a Part42e Part42g Part44i Part45a Part45g
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- In the third-band schedule the moving target contributes its full degree
to the cleared numerator budget. -/
theorem upper_marker_budget {A B n g r t : ℕ} (hn : A+B=n) (hg : 3*B+g=n)
    (hwide : n ≤ 5*B) (hgap : 400 ≤ g) (hr : r ≤ g/20+1)
    (ht : t = B+3*g/20) : r+3*B+(A+B+1) < 8*t := by omega

/-- An off-diagonal residue collision forces the marker to divide the
nonzero odd coordinate of π*q₁*q₂*(q₁+q₂)*h. The common multiplier s
is invertible at every marker. This counts all possible collisions even
when the target is too large for the one-prime cutoff. -/
theorem upper_witness_hits {t r B D : ℕ} (ht : 0 < t) {π h s q₁ q₂ : K[X]}
    (hm₁ : q₁.Monic) (hm₂ : q₂.Monic)
    (hs₁ : Squarefree q₁) (hs₂ : Squarefree q₂)
    (hπ₁ : IsCoprime q₁ π) (hπ₂ : IsCoprime q₂ π)
    (hh₁ : IsCoprime q₁ h) (hh₂ : IsCoprime q₂ h)
    (hne : q₁ ≠ q₂) (hs : s ≠ 0)
    (d₁ : (s*q₁).natDegree < t) (d₂ : (s*q₂).natDegree < t)
    (dπ : π.natDegree ≤ r) (dh : h.natDegree ≤ D)
    (dq₁ : q₁.natDegree ≤ B) (dq₂ : q₂.natDegree ≤ B) :
    ((monicIrredFinsetK K t).filter (fun p =>
      p ∣ residue p (s*q₁) (axisD π (q₁*h)) + residue p (s*q₂) (axisD π (q₂*h)))).card
      ≤ ((r+3*B+D)/2)/t := by
  classical
  let W := axisD π (q₁*q₂*(q₁+q₂)*h)
  have key : q₂*axisD π (q₁*h) + q₁*axisD π (q₂*h) = W := axis_cross ..
  have hW : W ≠ 0 := fun hz => hne ((witness_collision_iff hm₁ hm₂ hs₁ hs₂ hπ₁ hπ₂ hh₁ hh₂).mp
    (key.trans hz))
  apply le_trans _ (collision_degree_le (t:=t) dπ dq₁ dq₂ dh)
  change _ ≤ W.natDegree/t
  apply le_trans _ (card_irred_dvd_le hW ht)
  apply Finset.card_le_card
  intro p hmem
  obtain ⟨hp, he⟩ := mem_filter.mp hmem
  obtain ⟨_, hi, dp⟩ := mem_monicIrredFinsetK_iff.mp hp
  have nb₁ : ¬p ∣ s*q₁ := fun e => d₁.not_ge (dp ▸ natDegree_le_of_dvd e (mul_ne_zero hs hm₁.ne_zero))
  have nb₂ : ¬p ∣ s*q₂ := fun e => d₂.not_ge (dp ▸ natDegree_le_of_dvd e (mul_ne_zero hs hm₂.ne_zero))
  have ns : ¬ p ∣ s := fun e => nb₁ (dvd_mul_of_dvd_left e _)
  have hclear : p ∣ s*W := by
    rw [←key]
    simpa only [mul_add, mul_assoc] using collision_clears hi nb₁ nb₂ _ _ he
  exact mem_filter.mpr ⟨hp,(hi.prime.dvd_mul.mp hclear).resolve_left ns⟩

/-- Off-diagonal entries of the actual nonzero-frequency Gram matrix. -/
theorem upper_gram_off_diagonal {t r B D : ℕ} (ht : 0<t) {π h s q₁ q₂ : K[X]}
    (hm₁ : q₁.Monic) (hm₂ : q₂.Monic)
    (hs₁ : Squarefree q₁) (hs₂ : Squarefree q₂)
    (hπ₁ : IsCoprime q₁ π) (hπ₂ : IsCoprime q₂ π)
    (hh₁ : IsCoprime q₁ h) (hh₂ : IsCoprime q₂ h)
    (hne : q₁ ≠ q₂) (hs : s ≠ 0)
    (d₁ : (s*q₁).natDegree < t) (d₂ : (s*q₂).natDegree < t)
    (dπ : π.natDegree ≤ r) (dh : h.natDegree ≤ D)
    (dq₁ : q₁.natDegree ≤ B) (dq₂ : q₂.natDegree ≤ B)
    (hcut : r+3*B+D < 8*t) :
    |∑ z : ↥(fractions (F:=K) t), witnessPhase (s*q₁) (axisD π (q₁*h)) z.1 *
      witnessPhase (s*q₂) (axisD π (q₂*h)) z.1| ≤ 3*(qK K:ℝ)^t := by
  classical
  rw [witness_gram_entry ht]
  let hits := ((monicIrredFinsetK K t).filter (fun p =>
    p ∣ residue p (s*q₁) (axisD π (q₁*h)) + residue p (s*q₂) (axisD π (q₂*h)))).card
  let M : ℝ := (qK K : ℝ)^t
  change |M*(hits:ℝ) - Iq K t| ≤ 3*M
  have hp : 0 ≤ M := by dsimp [M]; positivity
  have hN : (Iq K t:ℝ) ≤ M := by
    have h := Iq_upper_bound (K:=K) ht
    dsimp [M]
    exact_mod_cast (Nat.le_trans (Nat.le_mul_of_pos_left _ ht) h : Iq K t ≤ (qK K)^t)
  have H : hits ≤ 3 := by
    refine (upper_witness_hits ht hm₁ hm₂ hs₁ hs₂ hπ₁ hπ₂ hh₁ hh₂ hne hs d₁ d₂
      dπ dh dq₁ dq₂).trans ?_
    have hh : (r+3*B+D)/2 < 4*t := by omega
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul ht).mpr hh)
  have H' : (hits:ℝ) ≤ 3 := by exact_mod_cast H
  have nonneg : (0:ℝ) ≤ Iq K t := by positivity
  exact abs_le.mpr ⟨by nlinarith [mul_nonneg hp (Nat.cast_nonneg hits)],
    by nlinarith [mul_le_mul_of_nonneg_left H' hp]⟩

/-- The moving-target phase matrix still has the expected order of magnitude
in the third-band schedule, with the constant four coming from the three
possible off-diagonal prime hits and the diagonal prime count. -/
theorem upper_witness_gram_energy {I : Type*} [Fintype I] {A B n g r t : ℕ}
    (hn : A+B=n) (hg : 3*B+g=n) (hwide : n ≤ 5*B) (hgap : 400 ≤ g)
    (hr : r ≤ g/20+1) (ht : t = B+3*g/20)
    (q : I → K[X]) (inj : Function.Injective q) (π h s : K[X]) (hs : s ≠ 0)
    (hm : ∀ i, (q i).Monic) (hsf : ∀ i, Squarefree (q i))
    (hπ : ∀ i, IsCoprime (q i) π) (hh : ∀ i, IsCoprime (q i) h)
    (db : ∀ i, (s*q i).natDegree < t) (dπ : π.natDegree ≤ r)
    (dh : h.natDegree ≤ A+B+1) (dq : ∀ i, (q i).natDegree ≤ B)
    (hsize : t * Fintype.card I ≤ qK K ^ t) :
    Part45e.TransposeEnergyBound
      (fun (z : ↥(fractions (F:=K) t)) j => witnessPhase (s*q j) (axisD π (q j*h)) z.1)
      (4 * (qK K : ℝ)^(2*t) / t) := by
  classical
  have htpos : 0<t := by omega
  have hcut := upper_marker_budget hn hg hwide hgap hr ht
  apply Part45e.transpose_energy_of_gram_rows _ (by positivity)
  intro i
  let L (z : ↥(fractions (F:=K) t)) (j : I) := witnessPhase (s*q j) (axisD π (q j*h)) z.1
  let M : ℝ := (qK K:ℝ)^t
  let N : ℝ := Iq K t
  have pos : 0 ≤ M := by dsimp [M]; positivity
  have HN : (t:ℝ)*N ≤ M := by dsimp [M,N]; exact_mod_cast Iq_upper_bound (K:=K) htpos
  have HI : (t:ℝ)*Fintype.card I ≤ M := by dsimp [M]; exact_mod_cast hsize
  have diag : |∑ z, L z i * L z i| ≤ M*N := by
    have H := witness_gram_entry htpos (s*q i) (s*q i) (axisD π (q i*h)) (axisD π (q i*h))
    change |∑ z : ↥(fractions (F:=K) t), witnessPhase _ _ z.1 * witnessPhase _ _ z.1| ≤ _
    rw [H]
    simp only [CharTwo.add_self_eq_zero, dvd_zero, Finset.filter_true]
    change |M*N-N| ≤ M*N
    have oneM : 1 ≤ M := one_le_pow₀ (by exact_mod_cast (Fintype.card_pos_iff.mpr (inferInstance : Nonempty K)) : (1:ℝ) ≤ qK K)
    have Npos : 0 ≤ N := Nat.cast_nonneg _
    rw [abs_of_nonneg (by nlinarith : 0 ≤ M*N-N)]
    linarith
  change ∑ j, |∑ z, L z i * L z j| ≤ _
  calc
    _ ≤ ∑ j : I, ((if j=i then M*N else 0) + 3*M) := by
      apply sum_le_sum
      intro j _
      by_cases e : j = i
      · subst j; simpa using diag.trans (le_add_of_nonneg_right (by positivity : 0 ≤ 3*M))
      · simpa [e] using upper_gram_off_diagonal htpos (hm i) (hm j) (hsf i) (hsf j)
          (hπ i) (hπ j) (hh i) (hh j) (fun eq => e (inj eq).symm) hs (db i) (db j) dπ dh (dq i) (dq j) hcut
    _ = M*N + (Fintype.card I:ℝ)*(3*M) := by simp [Finset.sum_add_distrib]
    _ ≤ _ := by
      rw [two_mul t, pow_add, le_div_iff₀ (by positivity : (0:ℝ)<t)]
      change (M*N + (Fintype.card I:ℝ)*(3*M))*t ≤ 4*(M*M)
      nlinarith [mul_le_mul_of_nonneg_left HN pos, mul_le_mul_of_nonneg_left HI pos]

end SuperPolyChar2.Part45l
