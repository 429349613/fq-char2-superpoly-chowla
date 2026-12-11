/-
Copyright Visio-Vanitas.
SPDX-License-Identifier: Apache-2.0
Adapted from the pure finite sieve bounds in ZeroZ0ChenWeightedLiouville.lean,
goldbach-sieve-parity-toolkit. The polynomial divisor proofs are new.
-/
import SuperPolyChar2.Part55ChenWeighted

/-! # Exact polynomial Chen divisor collection and uniform budgets -/
namespace SuperPolyChar2.Part55ChenDivisorBudgets
open Polynomial Finset Char2Chowla.Part27a1 UniqueFactorizationMonoid
open scoped Classical BigOperators
noncomputable section

/-- No logarithmic loss in the L1 norm: the signed Chen weight remains
pointwise below the rough indicator, even when it is negative. -/
theorem weighted_L1 {I J : Type*} (S : Finset I) (rough : I → Prop)
    (lower : I → ℝ) (B : I → Finset J) (upper : I → J → ℝ)
    (hl : ∀ a ∈ S, lower a ≤ if rough a then 1 else 0)
    (hu : ∀ a ∈ S, ∀ p ∈ B a, 0 ≤ upper a p) :
    let W := fun a => Part55Chen.weighted (lower a) (B a) (upper a)
    (∑ a ∈ S, |W a|) ≤ 2*(∑ a ∈ S, if rough a then (1:ℝ) else 0) - ∑ a ∈ S, W a := by
  dsimp only
  rw [mul_sum, ← sum_sub_distrib]
  apply sum_le_sum
  intro a ha
  let I : ℝ := if rough a then 1 else 0
  have hn : 0 ≤ I := by dsimp [I]; split <;> norm_num
  have hW : Part55Chen.weighted (lower a) (B a) (upper a) ≤ I := by
    have hs := sum_nonneg (hu a ha)
    unfold Part55Chen.weighted
    exact (sub_le_self _ (mul_nonneg (by norm_num) hs)).trans (hl a ha)
  change |Part55Chen.weighted (lower a) (B a) (upper a)| ≤
    2*I-Part55Chen.weighted (lower a) (B a) (upper a)
  rcases le_or_gt 0 (Part55Chen.weighted (lower a) (B a) (upper a)) with h | h
  · rw [abs_of_nonneg h]; linarith
  · rw [abs_of_neg h]; linarith

variable {K : Type*} [Field K]

/-- Support for sieve coefficients on small-prime polynomials. -/
def Small (z : ℕ) (d : K[X]) : Prop :=
  d.Monic ∧ ∀ p ∈ normalizedFactors d, p.natDegree < z

theorem not_dvd_small {p d : K[X]} {z : ℕ} (hp : p.Monic)
    (ip : Irreducible p) (hb : z ≤ p.natDegree) (hd : Small z d) : ¬ p ∣ d := by
  intro dv
  exact (not_lt_of_ge hb) (hd.2 p ((Polynomial.mem_normalizedFactors_iff hd.1.ne_zero).mpr
    ⟨ip,hp,dv⟩))

/-- A marked squarefree modulus has exactly one band prime. -/
theorem marked_injective {p r d e : K[X]} {z : ℕ}
    (hp : p.Monic) (hr : r.Monic) (ip : Irreducible p) (ir : Irreducible r)
    (hb : z ≤ p.natDegree) (he : Small z e) (eq : p*d=r*e) :
    p=r ∧ d=e := by
  have hpd : p ∣ r*e := eq ▸ (dvd_mul_right p d)
  have hpr : p ∣ r := (ip.prime.dvd_mul.mp hpd).resolve_right (not_dvd_small hp ip hb he)
  have H := eq_of_monic_of_associated hp hr (ip.associated_of_dvd ir hpr)
  exact ⟨H, mul_left_cancel₀ hr.ne_zero (by simpa only [H] using eq)⟩

/-- For a monic marked prime the actual quotient test is exactly a
single divisibility test against the collected modulus p*d. -/
theorem marked_quotient_iff {p d F : K[X]} (hp : p.Monic) :
    p*d ∣ F ↔ p ∣ F ∧ d ∣ F /ₘ p := by
  constructor
  · rintro ⟨H,rfl⟩
    rw [mul_assoc, mul_divByMonic_cancel_left _ hp]
    exact ⟨dvd_mul_right _ _,dvd_mul_right _ _⟩
  · rintro ⟨⟨G,e⟩,hd⟩
    rw [e,mul_divByMonic_cancel_left _ hp] at hd
    obtain ⟨U,rfl⟩ := hd
    exact ⟨U,by rw [e,mul_assoc]⟩

def mark (x : Σ _p : K[X], K[X]) : K[X] :=
  x.1*x.2

def collectedSupport (S B : Finset K[X]) (U : K[X] → Finset K[X]) : Finset K[X] :=
  S ∪ (B.sigma U).image (mark)

def collectedCoeff (S B : Finset K[X]) (U : K[X] → Finset K[X])
    (a : K[X] → ℝ) (b : K[X] → K[X] → ℝ) (m : K[X]) : ℝ :=
  (if m ∈ S then a m else 0) -
    (1/2:ℝ)*∑ x ∈ (B.sigma U).filter (fun x => mark x = m), b x.1 x.2

def divisorWeight (S : Finset K[X]) (a : K[X] → ℝ) (F : K[X]) : ℝ :=
  ∑ m ∈ S, if m ∣ F then a m else 0

theorem actual_divisor_expansion (S B : Finset K[X]) (U : K[X] → Finset K[X])
    (a : K[X] → ℝ) (b : K[X] → K[X] → ℝ) (F : K[X])
    (hm : ∀ p ∈ B, p.Monic) :
    Part55Chen.weighted (divisorWeight S a F) (B.filter (· ∣ F))
      (fun p => divisorWeight (U p) (b p) (F /ₘ p)) =
    divisorWeight (collectedSupport S B U) (collectedCoeff S B U a b) F := by
  classical
  let T := collectedSupport S B U
  let π := mark (K:=K)
  have lower : divisorWeight S a F =
      ∑ m ∈ T, if m ∣ F then (if m ∈ S then a m else 0) else 0 := by
    unfold divisorWeight
    simp_rw [← ite_and]
    have eq : T.filter (fun m => m ∣ F ∧ m ∈ S) = S.filter (· ∣ F) := by
      ext m
      simp only [T,collectedSupport,mem_filter,mem_union]
      tauto
    rw [← sum_filter, ← sum_filter, eq]
  have upper : (∑ p ∈ B.filter (· ∣ F), divisorWeight (U p) (b p) (F /ₘ p)) =
      ∑ x ∈ B.sigma U, if π x ∣ F then b x.1 x.2 else 0 := by
    change _ = ∑ x ∈ B.sigma U, if x.1*x.2 ∣ F then b x.1 x.2 else 0
    rw [← sum_sigma' B U (fun p d => if p*d ∣ F then b p d else 0), sum_filter]
    apply sum_congr rfl
    intro p hp
    by_cases dv : p ∣ F
    · simp only [dv,ite_true,divisorWeight]
      apply sum_congr rfl
      intro d _
      simp [marked_quotient_iff (hm p hp),dv]
    · simp [dv,marked_quotient_iff (hm p hp)]
  have split : (∑ x ∈ B.sigma U, if π x ∣ F then b x.1 x.2 else 0) =
      ∑ m ∈ T, if m ∣ F then
        ∑ x ∈ (B.sigma U).filter (fun x => π x=m), b x.1 x.2 else 0 := by
    rw [← sum_fiberwise_of_maps_to (s:=B.sigma U) (t:=T) (g:=π)
      (fun x hx => mem_union_right _ (mem_image.mpr ⟨x,hx,rfl⟩))]
    apply sum_congr rfl
    intro m _
    by_cases h : m ∣ F
    · simp only [h,ite_true]
      apply sum_congr rfl
      intro x hx
      simp [(mem_filter.mp hx).2,h]
    · simp only [h,ite_false]
      apply sum_eq_zero
      intro x hx
      simp [(mem_filter.mp hx).2,h]
  rw [Part55Chen.weighted, lower, upper, split, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro m _
  by_cases h : m ∣ F <;> simp [h,collectedCoeff,π]


/-- For the actual split supports there is no additive collision
between lower and marked rows, nor between two different marks. -/
theorem actual_coeff_le_one (S B : Finset K[X]) (U : K[X] → Finset K[X])
    (a : K[X] → ℝ) (b : K[X] → K[X] → ℝ) {z : ℕ}
    (hS : ∀ m ∈ S, Small z m)
    (hB : ∀ p ∈ B, p.Monic ∧ Irreducible p ∧ z ≤ p.natDegree)
    (hU : ∀ p ∈ B, ∀ d ∈ U p, Small z d)
    (ha : ∀ m ∈ S, |a m| ≤ 1)
    (hb : ∀ p ∈ B, ∀ d ∈ U p, |b p d| ≤ 1) (m : K[X]) :
    |collectedCoeff S B U a b m| ≤ 1 := by
  classical
  let Q := (B.sigma U).filter (fun x => mark x=m)
  have notBoth (x : Σ _p : K[X], K[X]) (hx : x ∈ Q) : m ∉ S := by
    intro hm
    obtain ⟨hxm,hq⟩ := mem_filter.mp hx
    have hp := (mem_sigma.mp hxm).1
    exact not_dvd_small (hB _ hp).1 (hB _ hp).2.1 (hB _ hp).2.2 (hS _ hm)
      ⟨x.2,hq.symm⟩
  have unique (x y : Σ _p : K[X], K[X]) (hx : x ∈ Q) (hy : y ∈ Q) : x = y := by
    obtain ⟨p,d⟩ := x
    obtain ⟨r,e⟩ := y
    obtain ⟨hx,ex⟩ := mem_filter.mp hx
    obtain ⟨hy,ey⟩ := mem_filter.mp hy
    obtain ⟨px,dx⟩ := mem_sigma.mp hx
    obtain ⟨py,dy⟩ := mem_sigma.mp hy
    obtain ⟨rfl,rfl⟩ := marked_injective (hB _ px).1 (hB _ py).1
      (hB _ px).2.1 (hB _ py).2.1 (hB _ px).2.2 (hU _ py _ dy) (ex.trans ey.symm)
    rfl
  change |(if m ∈ S then a m else 0)-(1/2:ℝ)*∑ x ∈ Q, b x.1 x.2| ≤ 1
  by_cases h : Q.Nonempty
  · obtain ⟨x,hx⟩ := h
    have ex : Q = {x} := by
      ext y
      rw [mem_singleton]
      exact ⟨fun hy => unique y x hy hx,fun eq => eq ▸ hx⟩
    obtain ⟨hp,hd⟩ := mem_sigma.mp (mem_filter.mp hx).1
    rw [ite_eq_right (notBoth x hx),ex,sum_singleton,zero_sub,abs_neg,abs_mul]
    rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith [hb _ hp _ hd]
  · have emp : Q = ∅ := not_nonempty_iff_eq_empty.mp h
    rw [emp,sum_empty,mul_zero,sub_zero]
    by_cases hm : m ∈ S
    · simpa only [ite_eq_left hm] using ha m hm
    · simp [hm]

/-- Actual supported moduli are squarefree, coprime to the shift,
and at the chosen degree level. This is what ordinary BV can test. -/
theorem actual_support_geometry (S B : Finset K[X]) (U : K[X] → Finset K[X])
    (h : K[X]) {z D : ℕ}
    (hS : ∀ m ∈ S, m.Monic ∧ Squarefree m ∧ IsCoprime m h ∧ m.natDegree ≤ D)
    (hB : ∀ p ∈ B, p.Monic ∧ Irreducible p ∧ z ≤ p.natDegree ∧ IsCoprime p h)
    (hU : ∀ p ∈ B, ∀ d ∈ U p, Small z d ∧ Squarefree d ∧ IsCoprime d h ∧
      p.natDegree+d.natDegree ≤ D)
    (m : K[X]) (hm : m ∈ collectedSupport S B U) :
    m.Monic ∧ Squarefree m ∧ IsCoprime m h ∧ m.natDegree ≤ D := by
  classical
  rcases mem_union.mp hm with h | hh
  · exact hS _ h
  · obtain ⟨⟨p,d⟩,hs,rfl⟩ := mem_image.mp hh
    obtain ⟨hp,hd⟩ := mem_sigma.mp hs
    obtain ⟨mp,ip,bp,cp⟩ := hB _ hp
    obtain ⟨sd,sqd,cd,nd⟩ := hU _ hp _ hd
    have cop := ip.coprime_iff_not_dvd.mpr (not_dvd_small mp ip bp sd)
    exact ⟨mp.mul sd.1, squarefree_mul_of_isCoprime cop ip.squarefree sqd,cp.mul_left cd,
      (natDegree_mul mp.ne_zero sd.1.ne_zero).le.trans nd⟩


/-- The fixed global band of eligible primes, after the divisibility
filter, is the genuine band of normalized factors of F. This bridges
the divisor expansion to the signed pointwise Chen module. -/
theorem filter_eq_polyBand (B : Finset K[X]) (F : K[X]) (hn : F ≠ 0)
    (z y : ℕ) (hB : ∀ p, p ∈ B ↔
      p.Monic ∧ Irreducible p ∧ z ≤ p.natDegree ∧ p.natDegree < y) :
    B.filter (· ∣ F) = Part55Chen.polyBand z y F := by
  classical
  ext p
  simp only [mem_filter, Part55Chen.polyBand, Multiset.mem_toFinset, Multiset.mem_filter,
    Polynomial.mem_normalizedFactors_iff hn, hB]
  tauto

/-- The same finite coefficient list gives ordinary and signed
progression sums, with no rough mask applied to the signed rows. -/
theorem divisor_progression_expansion {J : Type*} (A : Finset J)
    (T : Finset K[X]) (c : K[X] → ℝ) (F : J → K[X]) (v : J → ℝ) :
    (∑ x ∈ A, divisorWeight T c (F x)*v x) =
      ∑ m ∈ T, c m*(∑ x ∈ A, if m ∣ F x then v x else 0) := by
  classical
  unfold divisorWeight
  simp_rw [sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro x _
  by_cases h : m ∣ F x <;> simp [h]

/-- An aggregate progression error bound suffices for the actual
divisor-weighted sum as soon as the collected coefficients are ≤1.
For Liouville take v x=λ(F x) and choose zero row main terms. -/
theorem progression_budget {J : Type*} (A : Finset J)
    (T : Finset K[X]) (c : K[X] → ℝ) (F : J → K[X]) (v : J → ℝ)
    (main : K[X] → ℝ) (hc : ∀ m ∈ T, |c m| ≤ 1) :
    |(∑ x ∈ A, divisorWeight T c (F x)*v x) - ∑ m ∈ T, c m*main m| ≤
      ∑ m ∈ T, |(∑ x ∈ A, if m ∣ F x then v x else 0)-main m| := by
  rw [divisor_progression_expansion, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro m hm
  rw [← mul_sub, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hc m hm)


/-- End-to-end finite handoff for the actual shifted Chen divisor weight.
The row main term is supplied externally (zero for a signed control).
This does not construct the dimension-one extremal coefficient tables or
prove bounds on the individual/aggregate arithmetic progression errors. -/
theorem actual_shifted_progression_budget [Fintype K] {n z : ℕ}
    (S B : Finset K[X]) (U : K[X] → Finset K[X])
    (a : K[X] → ℝ) (b : K[X] → K[X] → ℝ) (h : K[X])
    (v main : K[X] → ℝ)
    (hS : ∀ m ∈ S, Small z m)
    (hB : ∀ p ∈ B, p.Monic ∧ Irreducible p ∧ z ≤ p.natDegree)
    (hU : ∀ p ∈ B, ∀ d ∈ U p, Small z d)
    (ha : ∀ m ∈ S, |a m| ≤ 1)
    (hb : ∀ p ∈ B, ∀ d ∈ U p, |b p d| ≤ 1) :
    let V := collectedSupport S B U
    let c := collectedCoeff S B U a b
    let A := monicIrredFinsetK K n
    let W := fun F : K[X] => Part55Chen.weighted (divisorWeight S a F)
      (B.filter (· ∣ F)) (fun p => divisorWeight (U p) (b p) (F /ₘ p))
    |(∑ P ∈ A, W (P+h)*v P) - ∑ m ∈ V, c m*main m| ≤
      ∑ m ∈ V, |(∑ P ∈ A, if m ∣ P+h then v P else 0)-main m| := by
  dsimp only
  simp_rw [actual_divisor_expansion S B U a b _ (fun p hp => (hB p hp).1)]
  exact progression_budget _ _ _ (fun P => P+h) v main
    (fun m _ => actual_coeff_le_one S B U a b hS hB hU ha hb m)

end
end SuperPolyChar2.Part55ChenDivisorBudgets
#print axioms SuperPolyChar2.Part55ChenDivisorBudgets.weighted_L1
#print axioms SuperPolyChar2.Part55ChenDivisorBudgets.marked_injective
#print axioms SuperPolyChar2.Part55ChenDivisorBudgets.marked_quotient_iff
#print axioms SuperPolyChar2.Part55ChenDivisorBudgets.actual_divisor_expansion

#print axioms SuperPolyChar2.Part55ChenDivisorBudgets.actual_coeff_le_one
#print axioms SuperPolyChar2.Part55ChenDivisorBudgets.actual_support_geometry




#print axioms SuperPolyChar2.Part55ChenDivisorBudgets.filter_eq_polyBand
#print axioms SuperPolyChar2.Part55ChenDivisorBudgets.progression_budget



#print axioms SuperPolyChar2.Part55ChenDivisorBudgets.actual_shifted_progression_budget

