import SuperPolyChar2.Part49cFastFundamental
import SuperPolyChar2.Part47eArithmeticInputs

/-! # Degree layers and multiplicities of the Bonferroni sieve moduli -/

namespace SuperPolyChar2.Part49c

open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A Part46i Part46f Part47a Part47e
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]

private noncomputable def modulus (U : Finset K[X]) := ∏ p ∈ U,p

/-- The squarefree polynomial itself determines the weight. This remains
true after separating the mark and the small modulus into degree layers. -/
noncomputable def smallModuli (K : Type*) [Field K] [Fintype K] (z k l : ℕ) : Finset K[X] :=
  ((supports K z k).image modulus).filter (fun d => d.natDegree=l)

noncomputable def smallSign (d : K[X]) : ℝ := (-1:ℝ)^(irredSuppK d).card

omit [Fintype K] in
theorem smallSign_abs (d : K[X]) : |smallSign d| = 1 := by simp [smallSign,abs_pow]

theorem small_modulus_properties {z k l : ℕ} {d : K[X]} (hd : d∈smallModuli K z k l) :
    d.Monic ∧ Squarefree d ∧ d.natDegree=l ∧ l≤k*z ∧
      ∀ p∈irredSuppK d, p.natDegree<z ∨ z=0 := by
  classical
  obtain ⟨hx,hd'⟩ := mem_filter.mp hd
  obtain ⟨U,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨hm,hdeg,hs⟩ := modulus_spec K hu
  have subs := mem_powerset.mp (mem_filter.mp hu).1
  have prime (p) (hp : p∈U) := mem_smoothPrimesK_iff.mp (subs hp)
  refine ⟨hm,?_,hd',?_,?_⟩
  · apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p hp q hq neq
      apply isRelPrime_iff_isCoprime.mpr
      exact (prime p hp).2.1.coprime_iff_not_dvd.mpr fun ha => neq
        (monic_prime_dvd_prime_eq (prime p hp).1 (prime q hq).1 (prime p hp).2.1.prime (prime q hq).2.1.prime ha)
    · intro p hp; exact (prime p hp).2.1.squarefree
  · rw [←hd']; exact hdeg.trans (Nat.mul_le_mul (Nat.sub_le ..) (Nat.sub_le ..))
  · change ∀ p∈irredSuppK (∏ x ∈ U,x), _
    rw [hs]
    intro p hp
    have hd := (prime p hp).2.2
    change p.natDegree≤z-1 at hd
    omega

/-- Exact sum over degrees of distinct monic small moduli. There is no
divisor-count or factorial factor in the coefficient of a given modulus. -/
theorem support_layers (z k : ℕ) (H : K[X]→ℝ) :
    ∑ U ∈ supports K z k, (-1:ℝ)^U.card*H (modulus U) =
      ∑ l ∈ range (k*z+1), ∑ d ∈ smallModuli K z k l, smallSign d*H d := by
  classical
  symm
  unfold smallModuli
  rw [sum_fiberwise_of_maps_to]
  · rw [sum_image]
    · apply sum_congr rfl
      intro U hu
      rw [smallSign,show irredSuppK (modulus U)=U from (modulus_spec K hu).2.2]
    · exact modulus_injective K
  · intro d hd
    obtain ⟨U,hu,rfl⟩ := mem_image.mp hd
    have hdeg := (modulus_spec K hu).2.1.trans (Nat.mul_le_mul (Nat.sub_le ..) (Nat.sub_le ..) :
      (k-1)*(z-1)≤k*z)
    exact mem_range.mpr (Nat.lt_succ_of_le hdeg)

/-- The marked small sieve on one actual prime degree has exactly the
degree-layer coefficients of the smooth squarefree moduli. -/
theorem marked_degree_identity (f : K[X]→ℤ) {h : K[X]} {n : ℕ} (hh : h.natDegree<n)
    (z k D : ℕ) :
    (∑ F ∈ monics K n, (∑ P ∈ monicIrredFinsetK K D,
      if P∣F then roughWeight K z k (F /ₘ P) else 0)*f (F+h)) =
      ∑ l ∈ range (k*z+1), ∑ P ∈ monicIrredFinsetK K D, ∑ d ∈ smallModuli K z k l,
        smallSign d*(progressionSum n (P*d) h f:ℝ) := by
  classical
  have hs (F : K[X]) : roughWeight K z k F =
      divisorWeight (supports K z k) modulus (fun U => (-1:ℝ)^U.card) F :=
    rough_weight_eq_moduli K z k F
  simp_rw [hs]
  rw [sum_marked_divisor_weight f h hh _ (fun _ hp => (mem_monicIrredFinsetK_iff.mp hp).1),
    sum_comm (s:=range (k*z+1)) (t:=monicIrredFinsetK K D)]
  apply sum_congr rfl
  intro P _
  exact support_layers z k (fun d => (progressionSum n (P*d) h f:ℝ))

/-- Passing from fixed degree pairs to the whole marked sieve costs the
number of possible degrees, without another count of primes or moduli. -/
theorem marked_layers_bound (f : K[X]→ℤ) {h : K[X]} {n : ℕ} (hh : h.natDegree<n)
    (z k lo hi : ℕ) {L : ℝ}
    (rows : ∀ D∈Icc lo hi, ∀ l∈range (k*z+1),
      |∑ P ∈ monicIrredFinsetK K D, ∑ d ∈ smallModuli K z k l,
        smallSign d*(progressionSum n (P*d) h f:ℝ)| ≤ L) :
    |∑ D ∈ Icc lo hi, ∑ F ∈ monics K n, (∑ P ∈ monicIrredFinsetK K D,
      if P∣F then roughWeight K z k (F /ₘ P) else 0)*f (F+h)| ≤
      ((Icc lo hi).card:ℝ)*(k*z+1)*L := by
  simp_rw [marked_degree_identity f hh]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ D ∈ Icc lo hi, ∑ l ∈ range (k*z+1), L := by
      apply sum_le_sum
      intro D hD
      exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun l hl => rows D hD l hl)
    _ = _ := by simp;ring

end SuperPolyChar2.Part49c
