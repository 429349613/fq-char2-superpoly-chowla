import SuperPolyChar2.Part46aBuchstab
import Char2Chowla.Part27b2ABinPackAndRankinFq

/-! # Finite bound for the balanced semiprime strip

The smaller degree determines a layer. Within one layer the image of prime
pairs counts a monic semiprime only once, including squares on the diagonal.
-/

namespace SuperPolyChar2.Part46d

open Polynomial UniqueFactorizationMonoid Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open SuperPolyChar2.Part46a
open scoped Classical

variable {K : Type*} [Field K] [Fintype K]

noncomputable def stripLayer (K : Type*) [Field K] [Fintype K] (n k : ℕ) : Finset K[X] :=
  ((monicIrredFinsetK K k) ×ˢ (monicIrredFinsetK K (n-k))).image (fun t => t.1*t.2)

noncomputable def stripPolynomials (K : Type*) [Field K] [Fintype K] (n y : ℕ) : Finset K[X] :=
  (Icc (y+1) (n/2)).biUnion (stripLayer K n)

private theorem ordered_pair_mem {P Q : K[X]} {n y : ℕ}
    (hP : P.Monic) (iP : Irreducible P) (hQ : Q.Monic) (iQ : Irreducible Q)
    (hd : P.natDegree + Q.natDegree = n) (hy : y < P.natDegree)
    (ho : P.natDegree ≤ Q.natDegree) :
    P*Q ∈ stripPolynomials K n y := by
  classical
  apply mem_biUnion.mpr
  refine ⟨P.natDegree, mem_Icc.mpr ⟨hy, by omega⟩, mem_image.mpr ?_⟩
  exact ⟨(P,Q), mem_product.mpr ⟨mem_monicIrredFinsetK_iff.mpr ⟨hP,iP,rfl⟩,
    mem_monicIrredFinsetK_iff.mpr ⟨hQ,iQ,by change Q.natDegree = n-P.natDegree; omega⟩⟩, rfl⟩

/-- Identify the counting set with the polynomial strip in the Buchstab identity. -/
theorem mem_stripPolynomials {F : K[X]} {n y : ℕ} :
    F ∈ stripPolynomials K n y ↔ F.Monic ∧ F.natDegree = n ∧ Strip y F := by
  classical
  constructor
  · intro h
    obtain ⟨k,hk,ht⟩ := mem_biUnion.mp h
    obtain ⟨⟨P,Q⟩,hpq,rfl⟩ := mem_image.mp ht
    obtain ⟨hP,hQ⟩ := mem_product.mp hpq
    obtain ⟨hmP,hiP,hdP⟩ := mem_monicIrredFinsetK_iff.mp hP
    obtain ⟨hmQ,hiQ,hdQ⟩ := mem_monicIrredFinsetK_iff.mp hQ
    change P.natDegree = k at hdP
    change Q.natDegree = n-k at hdQ
    obtain ⟨hky,hkn⟩ := mem_Icc.mp hk
    have hs : normalizedFactors (P*Q) = {P,Q} := by
      rw [normalizedFactors_mul hmP.ne_zero hmQ.ne_zero, normalizedFactors_irreducible hiP,
        normalizedFactors_irreducible hiQ, hmP.normalize_eq_self, hmQ.normalize_eq_self]
      simp
    change (P*Q).Monic ∧ (P*Q).natDegree = n ∧ Strip y (P*Q)
    refine ⟨hmP.mul hmQ, by rw [natDegree_mul hmP.ne_zero hmQ.ne_zero]; change P.natDegree + Q.natDegree = n; omega,
      by simp [hs], ?_⟩
    intro R hR
    rw [hs] at hR
    have hR : R = P ∨ R = Q := by simpa using hR
    rcases hR with rfl | rfl <;> omega
  · rintro ⟨hm,hd,hc,hr⟩
    obtain ⟨P,Q,hs⟩ := Multiset.card_eq_two.mp hc
    have hP : P ∈ normalizedFactors F := by simp [hs]
    have hQ : Q ∈ normalizedFactors F := by simp [hs]
    obtain ⟨hiP,hmP,_⟩ := (Polynomial.mem_normalizedFactors_iff hm.ne_zero).mp hP
    obtain ⟨hiQ,hmQ,_⟩ := (Polynomial.mem_normalizedFactors_iff hm.ne_zero).mp hQ
    have hpq : P*Q = F := by
      simpa [hm.leadingCoeff,hs] using leadingCoeff_mul_prod_normalizedFactors F
    have hdeg : P.natDegree+Q.natDegree=n := by
      rw [← natDegree_mul hmP.ne_zero hmQ.ne_zero, hpq,hd]
    rcases le_total P.natDegree Q.natDegree with ho | ho
    · rw [← hpq]
      exact ordered_pair_mem hmP hiP hmQ hiQ hdeg (hr P hP) ho
    · rw [← hpq, mul_comm]
      exact ordered_pair_mem hmQ hiQ hmP hiP (by omega) (hr Q hQ) ho

/-- Uniform finite count. The width n/2-y is exact even at an integer endpoint. -/
theorem strip_count (K : Type*) [Field K] [Fintype K] [CharP K 2] (n y : ℕ) :
    (y+1)^2 * (stripPolynomials K n y).card ≤ (n/2-y) * (qK K)^n := by
  classical
  have hbound (k : ℕ) (hk : k ∈ Icc (y+1) (n/2)) :
      (y+1)^2 * (stripLayer K n k).card ≤ (qK K)^n := by
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hk
    have hcount : (stripLayer K n k).card ≤ Iq K k * Iq K (n-k) := by
      simpa only [stripLayer, card_product, Iq] using (card_image_le (s :=
        (monicIrredFinsetK K k) ×ˢ (monicIrredFinsetK K (n-k))) (f:=fun t => t.1*t.2))
    have hs : (y+1)^2 ≤ k*(n-k) := by
      rw [pow_two]
      exact Nat.mul_le_mul hlo (by omega)
    calc
      _ ≤ (k * (n-k)) * (Iq K k * Iq K (n-k)) := Nat.mul_le_mul hs hcount
      _ = (k*Iq K k)*((n-k)*Iq K (n-k)) := by ring
      _ ≤ (qK K)^k * (qK K)^(n-k) := Nat.mul_le_mul
        (Iq_upper_bound (K:=K) (by omega)) (Iq_upper_bound (K:=K) (by omega))
      _ = _ := by rw [← pow_add]; congr 1; omega
  calc
    _ ≤ (y+1)^2 * ∑ k ∈ Icc (y+1) (n/2), (stripLayer K n k).card :=
      Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ k ∈ Icc (y+1) (n/2), (y+1)^2 * (stripLayer K n k).card := mul_sum ..
    _ ≤ ∑ _k ∈ Icc (y+1) (n/2), (qK K)^n := sum_le_sum hbound
    _ = _ := by simp [Nat.card_Icc]

/-- The strip count relative to all primes of the same degree, with no
implicit constant and without a prime number theorem in progressions. -/
theorem strip_prime_ratio (K : Type*) [Field K] [Fintype K] [CharP K 2]
    {n : ℕ} (hn : 1 ≤ n) (y : ℕ) :
    ((stripPolynomials K n y).card : ℝ) / Iq K n ≤
      2 * n * ((n/2-y : ℕ) : ℝ) / ((y+1 : ℕ) : ℝ)^2 := by
  have hq : 0 < qK K ^ n := pow_pos (by have := two_le_qK (K:=K); omega) _
  have hlow := Iq_lower_bound (K:=K) hn
  have hI : 0 < Iq K n := by
    by_contra! h
    have hh := hq.trans_le hlow
    rw [Nat.eq_zero_of_le_zero h, mul_zero, mul_zero] at hh
    exact Nat.lt_irrefl _ hh
  have h : (y+1)^2 * (stripPolynomials K n y).card ≤
      (n/2-y) * (2*(n*Iq K n)) :=
    (strip_count K n y).trans (Nat.mul_le_mul_left _ hlow)
  have hcast : ((y+1 : ℕ) : ℝ)^2 * (stripPolynomials K n y).card ≤
      ((n/2-y : ℕ) : ℝ) * (2*((n:ℝ)*Iq K n)) := by exact_mod_cast h
  apply (div_le_div_iff₀ (by exact_mod_cast hI) (by positivity)).mpr
  linarith

end SuperPolyChar2.Part46d
