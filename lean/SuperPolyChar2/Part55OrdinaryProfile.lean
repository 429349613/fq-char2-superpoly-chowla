import SuperPolyChar2.Part55CertifiedThreshold

/-! # Ordinary Chen profile: exact reduction to finite linear-sieve masses

There is no analytic sieve theorem asserted in this file. We separate
the exact ordinary coefficient main term, the lower/upper dimension-one
sieve estimates, and the prime-weighted Riemann sum.
-/
namespace SuperPolyChar2.Part55OrdinaryProfile

open Finset Polynomial Filter Part55ChenThreshold Part55ChenDivisorBudgets
open Char2Chowla.Part27a1 Part47e Part48e Part46l5
open scoped Classical

variable {K : Type*} [Field K]

theorem collected_model_split (T : Tables K) (M : K[X] → ℝ) :
    (∑ m ∈ T.support, T.coeff m * M m) =
      (∑ m ∈ T.lowerSupport, T.lowerCoeff m * M m) -
      (1/2:ℝ) * ∑ p ∈ T.band, ∑ d ∈ T.upperSupport p, T.upperCoeff p d * M (p*d) := by
  classical
  let U := T.band.sigma T.upperSupport
  let A := T.support
  have inc : T.lowerSupport ⊆ A := fun _ h => mem_union_left _ h
  have lo : (∑ m ∈ A, (if m ∈ T.lowerSupport then T.lowerCoeff m else 0)*M m) =
      ∑ m ∈ T.lowerSupport, T.lowerCoeff m*M m := by
    simp_rw [ite_mul, zero_mul, ← sum_filter]
    congr 1
    ext m
    simp only [mem_filter]
    exact ⟨And.right,fun h => ⟨inc h,h⟩⟩
  have maps : ∀ x ∈ U, mark x ∈ A :=
    fun x hx => mem_union_right _ (mem_image.mpr ⟨x,hx,rfl⟩)
  have up : (∑ x ∈ U, T.upperCoeff x.1 x.2 * M (mark x)) =
      ∑ m ∈ A, (∑ x ∈ U.filter (fun x => mark x=m), T.upperCoeff x.1 x.2)*M m := by
    rw [← sum_fiberwise_of_maps_to maps]
    refine sum_congr rfl (fun m _ => ?_)
    rw [sum_mul]
    exact sum_congr rfl (fun x hx => by rw [(mem_filter.mp hx).2])
  change (∑ m ∈ A, collectedCoeff T.lowerSupport T.band T.upperSupport
    T.lowerCoeff T.upperCoeff m * M m) = _
  simp_rw [collectedCoeff,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum]
  rw [lo, ← up]
  simp only [U, sum_sigma', mark]

variable [Fintype K]

noncomputable def localMass (S : Finset K[X]) (w : K[X] → ℝ) : ℝ :=
  ∑ m ∈ S, w m / (residueUnitCount m:ℝ)

theorem prime_model_split [CharP K 2] (T : Tables K) {n : ℕ}
    (H : T.Good (zDegree n) (yDegree n)) :
    (∑ m ∈ T.support, T.coeff m * primeModel n m) =
      (Iq K n:ℝ) * (localMass T.lowerSupport T.lowerCoeff -
        (1/2:ℝ) * ∑ p ∈ T.band, localMass (T.upperSupport p) (T.upperCoeff p) /
          (residueUnitCount p:ℝ)) := by
  classical
  rw [collected_model_split]
  have A : (∑ m ∈ T.lowerSupport, T.lowerCoeff m * primeModel n m) =
      (Iq K n:ℝ) * localMass T.lowerSupport T.lowerCoeff := by
    rw [localMass,mul_sum]
    exact sum_congr rfl (fun _ _ => by unfold primeModel; ring)
  have B : (∑ p ∈ T.band, ∑ d ∈ T.upperSupport p, T.upperCoeff p d * primeModel n (p*d)) =
      (Iq K n:ℝ) * ∑ p ∈ T.band, localMass (T.upperSupport p) (T.upperCoeff p) /
        (residueUnitCount p:ℝ) := by
    simp only [localMass, mul_sum, div_eq_mul_inv, sum_mul]
    refine sum_congr rfl (fun p hp => sum_congr rfl (fun d hd => ?_))
    obtain ⟨mp,ip,zp,_⟩ := (H.bandSpec p).mp hp
    have small := H.smallUpper p hp d hd
    have cop := ip.coprime_iff_not_dvd.mpr (not_dvd_small mp ip zp small)
    rw [primeModel,residue_unit_mul mp small.1 cop,Nat.cast_mul,div_eq_mul_inv,mul_inv]
    ring
  rw [A,B]
  ring

omit [Fintype K] in
/-- The exact finite support of the ordinary discrepancy is reduced,
squarefree, and in the common level, including the marked rows. -/
theorem reduced_support (T : Tables K) (h : K[X]) {n : ℕ}
    (H : T.Good (zDegree n) (yDegree n))
    (L : ∀ m ∈ T.lowerSupport, Squarefree m ∧ IsCoprime m h ∧
      m.natDegree ≤ ordinaryLevelDegree n)
    (B : ∀ p ∈ T.band, IsCoprime p h)
    (U : ∀ p ∈ T.band, ∀ d ∈ T.upperSupport p, Squarefree d ∧ IsCoprime d h ∧
      p.natDegree+d.natDegree ≤ ordinaryLevelDegree n)
    (m : K[X]) (hm : m ∈ T.support) :
    m.Monic ∧ Squarefree m ∧ IsCoprime (-h) m ∧ m.natDegree ≤ ordinaryLevelDegree n := by
  obtain ⟨a,b,c,d⟩ := actual_support_geometry T.lowerSupport T.band T.upperSupport h
    (fun m hm => ⟨(H.smallLower m hm).1,L m hm⟩)
    (fun p hp => ⟨((H.bandSpec p).mp hp).1,((H.bandSpec p).mp hp).2.1,
      ((H.bandSpec p).mp hp).2.2.1,B p hp⟩)
    (fun p hp d hd => ⟨H.smallUpper p hp d hd,U p hp d hd⟩) m hm
  exact ⟨a,b,by obtain ⟨x,y,e⟩ := c.symm; exact ⟨-x,y,by simpa using e⟩,d⟩


/-- The normalized band quadrature at the actual prime-degree marks.
The measure weights here are precisely the reduced-class probabilities,
not a uniform average over primes or over degrees. -/
noncomputable def bandQuadrature (T : Tables K) (n : ℕ) : ℝ :=
  (1/2:ℝ) * ∑ p ∈ T.band,
    normalizedF ((level-(p.natDegree:ℝ)/n)/z0) / (residueUnitCount p:ℝ)

noncomputable def bandWeight (T : Tables K) : ℝ :=
  (1/2:ℝ) * ∑ p ∈ T.band, 1/(residueUnitCount p:ℝ)

/-- All analytic errors have their correct finite amplification. The
lower and each upper input are authentic dimension-one finite sieve
mass inequalities for the same common normalized local product V.
The remaining analytic input is the weighted quadrature estimate. -/
theorem ordinary_main_of_actual_profile [CharP K 2] (T : Tables K) {n : ℕ}
    (H : T.Good (zDegree n) (yDegree n))
    {V lowerErr rowErr integralErr : ℝ}
    (Vnonneg : 0 ≤ V)
    (lower : V*(normalizedf (level/z0)-lowerErr) ≤ localMass T.lowerSupport T.lowerCoeff)
    (upper : ∀ p ∈ T.band, localMass (T.upperSupport p) (T.upperCoeff p) ≤
      V*(normalizedF ((level-(p.natDegree:ℝ)/n)/z0)+rowErr))
    (integral : bandQuadrature T n ≤ middleModel normalizedF + integralErr)
    (err : lowerErr + rowErr*bandWeight T + integralErr ≤ tolerance/2) :
    (normalizedf (level/z0)-middleModel normalizedF-tolerance/2) *
      ((Iq K n:ℝ)*V) ≤ ∑ m ∈ T.support, T.coeff m*primeModel n m := by
  rw [prime_model_split T H]
  have u :
      (1/2:ℝ) * (∑ p ∈ T.band, localMass (T.upperSupport p) (T.upperCoeff p) /
        (residueUnitCount p:ℝ)) ≤ V*(bandQuadrature T n + rowErr*bandWeight T) := by
    calc
      _ ≤ (1/2:ℝ) * (∑ p ∈ T.band, (V*(normalizedF ((level-(p.natDegree:ℝ)/n)/z0)+rowErr)) /
        (residueUnitCount p:ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact sum_le_sum (fun p hp => div_le_div_of_nonneg_right (upper p hp) (by positivity))
      _ = _ := by
        unfold bandQuadrature bandWeight
        let f (p : K[X]) := normalizedF ((level-(p.natDegree:ℝ)/n)/z0)
        change (1/2:ℝ)*(∑ p ∈ T.band, V*(f p+rowErr)/(residueUnitCount p:ℝ)) =
          V*((1/2:ℝ)*(∑ p ∈ T.band, f p/(residueUnitCount p:ℝ)) +
            rowErr*((1/2:ℝ)*∑ p ∈ T.band, 1/(residueUnitCount p:ℝ)))
        simp only [div_eq_mul_inv, mul_add, add_mul, sum_add_distrib, mul_sum]
        congr 1 <;> exact sum_congr rfl (fun _ _ => by ring)
  have t := mul_le_mul_of_nonneg_left integral Vnonneg
  have b := mul_le_mul_of_nonneg_left err Vnonneg
  calc
    _ = (Iq K n:ℝ)*(V*(normalizedf (level/z0)-middleModel normalizedF-tolerance/2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [lower,u,t,b]) (by positivity)

end SuperPolyChar2.Part55OrdinaryProfile

#print axioms SuperPolyChar2.Part55OrdinaryProfile.prime_model_split
#print axioms SuperPolyChar2.Part55OrdinaryProfile.reduced_support
#print axioms SuperPolyChar2.Part55OrdinaryProfile.ordinary_main_of_actual_profile