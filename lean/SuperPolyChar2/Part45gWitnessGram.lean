import SuperPolyChar2.Part45aWitnessCollision
import SuperPolyChar2.Part45eGramEnergy
import SuperPolyChar2.Part44hTraceCoefficientEnergy
import SuperPolyChar2.Part44iCenteredWitnesses

/-! # Fourier factorization and Gram bounds for squarefree slopes -/

namespace SuperPolyChar2.Part45g

open Finset Polynomial Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part32a Part39a Part42g Part44b Part44h Part44i Part45a
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance (t : ℕ) : Fintype (degreeLT K t) := fintypeDegreeLTK K t

/-- Phase of one reduced prime frequency at a residue with the full
denominator, including the common square-part root. -/
noncomputable def witnessPhase (b v : K[X]) (z : K[X] × K[X]) : ℝ :=
  primeSign z.1 z.2 (residue z.1 b v)

private theorem centered_prime_character {t : ℕ} (ht : 0 < t) {p : K[X]}
    (hm : p.Monic) (dt : p.natDegree = t) (u : K[X]) :
    (∑ c ∈ (univ : Finset (degreeLT K t)).erase 0, primeSign p c.1 u) =
      (if p ∣ u then (qK K : ℝ)^t else 0) - 1 := by
  classical
  have hq : (0:ℝ) < qK K := by exact_mod_cast Fintype.card_pos
  have hor := residue_orthogonality hm dt ht u
  rw [wAvg, card_degreeLTK, Nat.cast_pow, div_eq_iff (by positivity)] at hor
  have H := (univ : Finset (degreeLT K t)).sum_erase_add
    (fun c => primeSign p c.1 u) (mem_univ 0)
  simp only [Submodule.coe_zero, primeSign_zero_num] at H
  by_cases h : p ∣ u <;> simp only [h, ite_true, ite_false, one_mul, zero_mul] at hor ⊢ <;> linarith

/-- Exact matrix factorization of the centered prime witness at any offset.
Specializing b to s*q and v to Dπ(q*h) gives the square-part rows. -/
theorem centered_witness_fourier {t : ℕ} (ht : 0 < t) {b : K[X]}
    (hb : b ≠ 0) (db : b.natDegree < t) (v U : K[X]) :
    (qK K : ℝ)^t * (∑ p : ↥(monicIrredFinsetK K t),
      ((if p.1 ∣ b*U+v then 1 else 0) - ((qK K:ℝ)^t)⁻¹)) =
    ∑ z : ↥(fractions (F:=K) t), witnessPhase b v z.1 * primeSign z.1.1 z.1.2 U := by
  classical
  rw [sum_fractions t (fun p c => witnessPhase b v (p,c) * primeSign p c U), Finset.mul_sum]
  apply sum_congr rfl
  intro p _
  obtain ⟨hm, hi, dt⟩ := mem_monicIrredFinsetK_iff.mp p.2
  let r := residue p.1 b v
  have hn : ¬p.1 ∣ b := fun hv => (not_le_of_gt db) (dt ▸ natDegree_le_of_dvd hv hb)
  have hr : p.1 ∣ b*r-v := denominator_cleared hi hn v
  have iffP : p.1 ∣ U+r ↔ p.1 ∣ b*U+v := by
    have he : b*(U+r) = (b*U+v)+(b*r-v) := by ring
    have hiff : p.1 ∣ b*(U+r) ↔ p.1 ∣ b*U+v := by rw [he, dvd_add_left hr]
    rw [← hiff]
    exact ⟨fun hu => dvd_mul_of_dvd_right hu _, fun hz => (hi.prime.dvd_mul.mp hz).resolve_left hn⟩
  have hx (c : degreeLT K t) :
      witnessPhase b v (p.1,c.1) * primeSign p.1 c.1 U = primeSign p.1 c.1 (U+r) := by
    rw [primeSign_add, mul_comm]; rfl
  simp only [hx]
  rw [centered_prime_character ht hm dt, iffP, mul_sub, mul_inv_cancel₀]
  · split_ifs <;> ring
  · have hq : (0:ℝ) < qK K := by exact_mod_cast Fintype.card_pos
    positivity

/-- Sum over all nonzero frequency columns, with the zero character removed
once for each prime. -/
theorem witness_gram_entry {t : ℕ} (ht : 0<t) (b c u v : K[X]) :
    let P := monicIrredFinsetK K t
    let hits := (P.filter (fun p => p ∣ residue p b u + residue p c v)).card
    ∑ z : ↥(fractions (F:=K) t), witnessPhase b u z.1 * witnessPhase c v z.1 =
      (qK K:ℝ)^t * hits - Iq K t := by
  classical
  intro P hits
  rw [sum_fractions t (fun p α => witnessPhase b u (p,α) * witnessPhase c v (p,α))]
  have hp (p:↥P) := mem_monicIrredFinsetK_iff.mp p.2
  have he (p : ↥P) (α : degreeLT K t) :
      witnessPhase b u (p.1,α.1) * witnessPhase c v (p.1,α.1) =
      primeSign p.1 α.1 (residue p.1 b u + residue p.1 c v) := (primeSign_add ..).symm
  simp_rw [he, centered_prime_character ht (hp _).1 (hp _).2.2]
  rw [Finset.sum_sub_distrib]
  have hsum : (∑ p : ↥P, if p.1 ∣ residue p.1 b u + residue p.1 c v then (qK K : ℝ)^t else 0) =
      (qK K:ℝ)^t * hits := by
    rw [← prime_hits]
    simp only [Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [hsum]
  simp [Iq]

/-- At most one prime coordinate can match on distinct reduced slopes. -/
theorem witness_hits_le_one {t : ℕ} {π s h q₁ q₂ : K[X]}
    (hm₁ : q₁.Monic) (hm₂ : q₂.Monic)
    (hs₁ : Squarefree q₁) (hs₂ : Squarefree q₂)
    (hπ₁ : IsCoprime q₁ π) (hπ₂ : IsCoprime q₂ π)
    (hh₁ : IsCoprime q₁ h) (hh₂ : IsCoprime q₂ h)
    (hne : q₁ ≠ q₂) (hs : s ≠ 0)
    (d₁ : (s*q₁).natDegree < t) (d₂ : (s*q₂).natDegree < t)
    (hdeg : (s*(q₂*axisD π (q₁*h) + q₁*axisD π (q₂*h))).natDegree < 2*t) :
    ((monicIrredFinsetK K t).filter (fun p =>
      p ∣ residue p (s*q₁) (axisD π (q₁*h)) + residue p (s*q₂) (axisD π (q₂*h)))).card ≤ 1 := by
  classical
  let Δ := s*(q₂*axisD π (q₁*h) + q₁*axisD π (q₂*h))
  have clear {p : K[X]} (hmem : p ∈ monicIrredFinsetK K t) (H :
      p ∣ residue p (s*q₁) (axisD π (q₁*h)) + residue p (s*q₂) (axisD π (q₂*h))) : p ∣ Δ := by
    obtain ⟨_, hi, dt⟩ := mem_monicIrredFinsetK_iff.mp hmem
    have nb₁ : ¬p ∣ s*q₁ := fun e => d₁.not_ge (dt ▸ natDegree_le_of_dvd e (mul_ne_zero hs hm₁.ne_zero))
    have nb₂ : ¬p ∣ s*q₂ := fun e => d₂.not_ge (dt ▸ natDegree_le_of_dvd e (mul_ne_zero hs hm₂.ne_zero))
    simpa only [Δ, mul_add, mul_assoc] using collision_clears hi nb₁ nb₂ _ _ H
  apply Finset.card_le_one.mpr
  intro P hP Q hQ
  obtain ⟨hP, hdP⟩ := Finset.mem_filter.mp hP
  obtain ⟨hQ, hdQ⟩ := Finset.mem_filter.mp hQ
  obtain ⟨hmP, hiP, dP⟩ := mem_monicIrredFinsetK_iff.mp hP
  obtain ⟨hmQ, _, dQ⟩ := mem_monicIrredFinsetK_iff.mp hQ
  exact witness_prime_unique hm₁ hm₂ hs₁ hs₂ hπ₁ hπ₂ hh₁ hh₂ hne hs hmP hmQ hiP
    dP dQ hdeg (clear hP hdP) (clear hQ hdQ)

/-- Gershgorin row sum for the squarefree slopes and any nonzero common root s.
The two degree cutoffs control invertibility and the number of colliding primes.
The cardinality hypothesis is the integer short-side budget. -/
theorem witness_gram_row_bound {I : Type*} [Fintype I] {t : ℕ} (ht : 0 < t)
    (q : I → K[X]) (inj : Function.Injective q) (π h s : K[X]) (hs : s ≠ 0)
    (hm : ∀ i, (q i).Monic) (hsf : ∀ i, Squarefree (q i))
    (hπ : ∀ i, IsCoprime (q i) π) (hh : ∀ i, IsCoprime (q i) h)
    (db : ∀ i, (s*q i).natDegree < t)
    (dg : ∀ i j, i ≠ j →
      (s*(q j * axisD π (q i*h) + q i * axisD π (q j*h))).natDegree < 2*t)
    (hsize : t * Fintype.card I ≤ qK K ^ t) (i : I) :
    let L (z : ↥(fractions (F:=K) t)) (j : I) :=
      witnessPhase (s*q j) (axisD π (q j*h)) z.1
    ∑ j, |∑ z, L z i * L z j| ≤ 2 * (qK K : ℝ)^(2*t) / t := by
  classical
  intro L
  let M : ℝ := (qK K : ℝ)^t
  let N : ℝ := Iq K t
  have pos : 0 < M := by
    have : (0:ℝ) < qK K := by exact_mod_cast Fintype.card_pos
    dsimp [M]; positivity
  have Npos : 0 ≤ N := Nat.cast_nonneg _
  have HN : (t:ℝ)*N ≤ M := by dsimp [N,M]; exact_mod_cast Iq_upper_bound (K:=K) ht
  have HI : (t:ℝ)*Fintype.card I ≤ M := by dsimp [M]; exact_mod_cast hsize
  have oneT : (1:ℝ) ≤ t := by exact_mod_cast ht
  have nsmall : N ≤ M := (le_mul_of_one_le_left Npos oneT).trans HN
  have diagonal : |∑ z, L z i * L z i| ≤ M*N := by
    have H := witness_gram_entry ht (s*q i) (s*q i) (axisD π (q i*h)) (axisD π (q i*h))
    change |∑ z : ↥(fractions (F:=K) t), witnessPhase _ _ z.1 * witnessPhase _ _ z.1| ≤ _
    rw [H]
    simp only [CharTwo.add_self_eq_zero, dvd_zero, Finset.filter_true]
    change |M*N-N| ≤ M*N
    have oneM : 1 ≤ M := by
      have oneQ : (1:ℝ) ≤ qK K := by exact_mod_cast (Fintype.card_pos_iff.mpr (inferInstance : Nonempty K))
      exact one_le_pow₀ oneQ
    rw [abs_of_nonneg (by nlinarith : 0 ≤ M*N-N)]
    linarith
  have off (j : I) (hne : i ≠ j) : |∑ z, L z i * L z j| ≤ M := by
    let hits := ((monicIrredFinsetK K t).filter (fun p =>
      p ∣ residue p (s*q i) (axisD π (q i*h)) + residue p (s*q j) (axisD π (q j*h)))).card
    have H := witness_gram_entry ht (s*q i) (s*q j) (axisD π (q i*h)) (axisD π (q j*h))
    change |∑ z : ↥(fractions (F:=K) t), witnessPhase _ _ z.1 * witnessPhase _ _ z.1| ≤ _
    rw [H]
    change |M*(hits:ℝ)-N| ≤ M
    have leone : hits ≤ 1 := witness_hits_le_one (hm i) (hm j) (hsf i) (hsf j)
      (hπ i) (hπ j) (hh i) (hh j) (fun e => hne (inj e)) hs (db i) (db j) (dg i j hne)
    have hhits : (hits:ℝ) ≤ 1 := by exact_mod_cast leone
    exact abs_le.mpr ⟨by nlinarith [mul_nonneg pos.le (Nat.cast_nonneg hits)],
      by nlinarith [mul_le_mul_of_nonneg_left hhits pos.le]⟩
  calc
    _ ≤ ∑ j : I, ((if j=i then M*N else 0) + M) := by
      apply sum_le_sum
      intro j _
      by_cases e : j = i
      · subst j; simpa using diagonal.trans (le_add_of_nonneg_right pos.le)
      · simpa [e] using off j (Ne.symm e)
    _ = M*N + (Fintype.card I:ℝ)*M := by simp [Finset.sum_add_distrib]
    _ ≤ _ := by
      rw [two_mul t, pow_add, le_div_iff₀ (by positivity : (0:ℝ)<t)]
      change (M*N + (Fintype.card I:ℝ)*M)*t ≤ 2*(M*M)
      nlinarith [mul_le_mul_of_nonneg_left HN pos.le, mul_le_mul_of_nonneg_left HI pos.le]

/-- Counting-measure squared operator bound for the residue-phase matrix. -/
theorem witness_gram_energy {I : Type*} [Fintype I] {t : ℕ} (ht : 0 < t)
    (q : I → K[X]) (inj : Function.Injective q) (π h s : K[X]) (hs : s ≠ 0)
    (hm : ∀ i, (q i).Monic) (hsf : ∀ i, Squarefree (q i))
    (hπ : ∀ i, IsCoprime (q i) π) (hh : ∀ i, IsCoprime (q i) h)
    (db : ∀ i, (s*q i).natDegree < t)
    (dg : ∀ i j, i ≠ j →
      (s*(q j * axisD π (q i*h) + q i * axisD π (q j*h))).natDegree < 2*t)
    (hsize : t * Fintype.card I ≤ qK K ^ t) :
    Part45e.TransposeEnergyBound
      (fun (z : ↥(fractions (F:=K) t)) j => witnessPhase (s*q j) (axisD π (q j*h)) z.1)
      (2 * (qK K : ℝ)^(2*t) / t) := by
  apply Part45e.transpose_energy_of_gram_rows _ (by positivity)
  exact witness_gram_row_bound ht q inj π h s hs hm hsf hπ hh db dg hsize

end SuperPolyChar2.Part45g
