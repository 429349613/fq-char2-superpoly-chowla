import SuperPolyChar2.Part43c3MissingDegrees

/-! # Exact marking of prime occurrences in an almost-prime polynomial

Each occurrence of a selected prime contributes one marked power. The
reciprocal of the number of eligible occurrences removes the ordering and
handles repeated prime factors without an exceptional set.
-/

namespace SuperPolyChar2.Part43c

open Polynomial Finset UniqueFactorizationMonoid
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical

variable {K : Type*} [Field K] [Fintype K]

noncomputable def markCount (S : Finset K[X]) (F : K[X]) : ℕ :=
  ∑ P ∈ S, multK F P

noncomputable def longWeight (S : Finset K[X]) (s j : ℕ) (a : K[X]) : ℝ :=
  if bigOmega a+j=s then 1/((markCount S a+j:ℕ):ℝ) else 0

omit [Fintype K] in
theorem longWeight_bounded (S : Finset K[X]) (s : ℕ) {j : ℕ} (hj : 1≤j) (a : K[X]) :
    |longWeight S s j a| ≤ 1 := by
  unfold longWeight
  split_ifs
  · rw [abs_of_nonneg (by positivity)]
    apply (div_le_one (by exact_mod_cast (show 0 < markCount S a+j by omega))).mpr
    exact_mod_cast (show 1 ≤ markCount S a+j by omega)
  · norm_num

omit [Fintype K] in
theorem omega_prime_pow_mul {P a : K[X]} (hm : P.Monic) (hp : Irreducible P) (ha : a≠0) (j : ℕ) :
    bigOmega (P^j*a) = bigOmega a+j := by
  simp [bigOmega,normalizedFactors_mul (pow_ne_zero j hm.ne_zero) ha,
    normalizedFactors_pow,normalizedFactors_irreducible hp,hm.normalize_eq_self,Nat.add_comm]

omit [Fintype K] in
theorem markCount_prime_pow_mul {S : Finset K[X]} {P a : K[X]} (hP : P∈S)
    (hm : P.Monic) (hp : Irreducible P) (ha : a≠0) (j : ℕ) :
    markCount S (P^j*a) = markCount S a+j := by
  classical
  unfold markCount multK
  simp only [normalizedFactors_mul (pow_ne_zero j hm.ne_zero) ha,normalizedFactors_pow,
    normalizedFactors_irreducible hp,hm.normalize_eq_self,Multiset.count_add,Multiset.count_nsmul,
    Finset.sum_add_distrib]
  have he : (∑ Q ∈ S, j*Multiset.count Q ({P}:Multiset K[X])) = j := by
    rw [← Finset.mul_sum]
    simp [Multiset.count_singleton,hP]
  omega

omit [Fintype K] in
private theorem marks_at_prime {P F : K[X]} (hPm : P.Monic) (hPi : Irreducible P)
    (hF : F≠0) {s : ℕ} (hs : bigOmega F=s) :
    ((Icc 1 s).filter (fun j => P^j ∣ F)).card = multK F P := by
  classical
  have hc : multK F P ≤ s := hs ▸ Multiset.count_le_card ..
  have he : (Icc 1 s).filter (fun j => P^j ∣ F) = Icc 1 (multK F P) := by
    ext j
    simp only [mem_filter,mem_Icc,pow_dvd_iff_multK_le hPm (UniqueFactorizationMonoid.irreducible_iff_prime.mp hPi) hF]
    omega
  rw [he,Nat.card_Icc]; omega

omit [Fintype K] in
/-- The marked-power sum is the exact natural indicator, with no omission at
repeated factors and no ordering or tie-breaking choice. -/
theorem marked_layer_identity (S : Finset K[X]) (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (s : ℕ) {F : K[X]} (hm : F.Monic) :
    (∑ P ∈ S, ∑ j ∈ Icc 1 s,
      if P^j ∣ F then longWeight S s j (F /ₘ P^j) else 0) =
      if bigOmega F=s ∧ 0 < markCount S F then (1:ℝ) else 0 := by
  classical
  have he {P : K[X]} (hP : P∈S) (j : ℕ) (hd : P^j ∣ F) :
      longWeight S s j (F /ₘ P^j) = if bigOmega F=s then 1/(markCount S F:ℝ) else 0 := by
    obtain ⟨hPm,hPi⟩ := hS P hP
    obtain ⟨a,hFa⟩ := hd
    have ham := Polynomial.Monic.of_mul_monic_left (hPm.pow j) (hFa ▸ hm)
    rw [hFa,Polynomial.mul_divByMonic_cancel_left _ (hPm.pow j)]
    simp only [longWeight,omega_prime_pow_mul hPm hPi ham.ne_zero,markCount_prime_pow_mul hP hPm hPi ham.ne_zero]
  by_cases hs : bigOmega F=s
  · simp only [hs,true_and]
    have hinner (P) (hP : P∈S) : (∑ j ∈ Icc 1 s, if P^j ∣ F then longWeight S s j (F /ₘ P^j) else 0) =
        (multK F P:ℝ)*(1/(markCount S F:ℝ)) := by
      rw [← sum_filter]
      calc _ = ∑ _j ∈ (Icc 1 s).filter (fun j => P^j ∣ F), 1/(markCount S F:ℝ) :=
              sum_congr rfl (fun j hj => by simpa only [hs,↓reduceIte] using he hP j (mem_filter.mp hj).2)
        _ = _ := by simp only [sum_const,nsmul_eq_mul,marks_at_prime (hS _ hP).1 (hS _ hP).2 hm.ne_zero hs]
    rw [sum_congr rfl hinner,←sum_mul,←Nat.cast_sum]
    change (markCount S F:ℝ)*(1/(markCount S F:ℝ))=_
    split_ifs with h
    · field_simp [show (markCount S F:ℝ) ≠ 0 by positivity]
    · have hz : markCount S F=0 := by omega
      simp [hz]
  · simp only [hs,false_and,↓reduceIte]
    apply sum_eq_zero
    intro P hP
    apply sum_eq_zero
    intro j _
    split_ifs with hd
    · simpa only [hs,↓reduceIte] using he hP j hd
    · rfl

end SuperPolyChar2.Part43c
