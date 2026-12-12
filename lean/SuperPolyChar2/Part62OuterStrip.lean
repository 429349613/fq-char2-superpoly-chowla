import SuperPolyChar2.Part62Base
import SuperPolyChar2.Part47dPrimeRemainder

/-!
# Signed sums on the central semiprime strip

The smaller prime degree gives disjoint layers. At equal degrees the two
orderings coincide exactly on prime squares, so a diagonal correction is
needed when passing to a sum over distinct product polynomials.
-/

namespace SuperPolyChar2.Part62

open Polynomial Finset Filter UniqueFactorizationMonoid
open Part46a Part46b Part46d Part46f Part46h1 Part47d Char2Chowla.Part27a1
open scoped Classical Topology
noncomputable section

local instance stripDecidableEqK : DecidableEq K := fun a b => Classical.propDecidable (a = b)

private abbrev primes (j : ℕ) := monicIrredFinsetK K j

private theorem pair_or_swap {P Q R S : Pol} {i j k l : ℕ}
    (hP : P ∈ primes i) (hQ : Q ∈ primes j)
    (hR : R ∈ primes k) (hS : S ∈ primes l) (he : P*Q = R*S) :
    (P = R ∧ Q = S) ∨ (P = S ∧ Q = R) := by
  obtain ⟨pm, _, pi⟩ := mem_monicIrredFinsetK.mp hP
  obtain ⟨qm, _, qi⟩ := mem_monicIrredFinsetK.mp hQ
  obtain ⟨rm, _, ri⟩ := mem_monicIrredFinsetK.mp hR
  obtain ⟨sm, _, si⟩ := mem_monicIrredFinsetK.mp hS
  have h : P ∈ normalizedFactors (R*S) := by
    rw [← he, normalizedFactors_mul pm.ne_zero qm.ne_zero,
      normalizedFactors_irreducible pi, pm.normalize_eq_self]
    simp
  rw [normalizedFactors_mul rm.ne_zero sm.ne_zero, normalizedFactors_irreducible ri,
    normalizedFactors_irreducible si, rm.normalize_eq_self, sm.normalize_eq_self] at h
  rcases (show P = R ∨ P = S by simpa using h) with rfl | rfl
  · exact Or.inl ⟨rfl, mul_left_cancel₀ pm.ne_zero he⟩
  · exact Or.inr ⟨rfl, mul_left_cancel₀ pm.ne_zero (he.trans (mul_comm ..))⟩

private theorem strip_disjoint (n y : ℕ) :
    (↑(Icc (y+1) (n/2)) : Set ℕ).PairwiseDisjoint (stripLayer K n) := by
  intro i hi j hj hne
  apply Finset.disjoint_left.mpr
  intro F hFi hFj
  obtain ⟨⟨P,Q⟩,hpq,eq⟩ := mem_image.mp hFi
  obtain ⟨⟨R,S⟩,hrs,er⟩ := mem_image.mp hFj
  obtain ⟨hp,hq⟩ := mem_product.mp hpq
  obtain ⟨hr,hs⟩ := mem_product.mp hrs
  have dp : P.natDegree = i := (mem_monicIrredFinsetK.mp hp).2.1
  have dr : R.natDegree = j := (mem_monicIrredFinsetK.mp hr).2.1
  have ds : S.natDegree = n-j := (mem_monicIrredFinsetK.mp hs).2.1
  have hi' := (mem_Icc.mp hi).2
  have hj' := (mem_Icc.mp hj).2
  rcases pair_or_swap hp hq hr hs (eq.trans er.symm) with ⟨e,_⟩ | ⟨e,_⟩
  · dsimp only at e
    rw [e] at dp
    omega
  · dsimp only at e
    rw [e] at dp
    omega

private theorem sum_unequal (w : Pol → ℝ) {m n : ℕ} (hm : 2*m < n) :
    (∑ F ∈ stripLayer K n m, w F) =
      ∑ t ∈ (primes m ×ˢ primes (n-m)), w (t.1*t.2) := by
  unfold stripLayer
  apply sum_image
  rintro ⟨P,Q⟩ hpq ⟨R,S⟩ hrs he
  obtain ⟨hp,hq⟩ := mem_product.mp hpq
  obtain ⟨hr,hs⟩ := mem_product.mp hrs
  rcases pair_or_swap hp hq hr hs he with ⟨e₁,e₂⟩ | ⟨e₁,_⟩
  · exact Prod.ext e₁ e₂
  · dsimp only at e₁
    have dp : P.natDegree = m := (mem_monicIrredFinsetK.mp hp).2.1
    have ds : S.natDegree = n-m := (mem_monicIrredFinsetK.mp hs).2.1
    rw [e₁] at dp
    omega

private theorem equal_fibre {P Q : Pol} {m : ℕ} (hp : P ∈ primes m) (hq : Q ∈ primes m) :
    (primes m ×ˢ primes m).filter (fun t => t.1*t.2 = P*Q) = {(P,Q),(Q,P)} := by
  ext ⟨R,S⟩
  constructor
  · intro h
    obtain ⟨hr,hs⟩ := mem_product.mp (mem_filter.mp h).1
    rcases pair_or_swap hr hs hp hq (mem_filter.mp h).2 with ⟨e₁,e₂⟩ | ⟨e₁,e₂⟩ <;>
      (dsimp only at e₁ e₂; simp [e₁,e₂])
  · intro h
    rcases mem_insert.mp h with e | e
    · rw [e]
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hp,hq⟩,rfl⟩
    · rw [mem_singleton.mp e]
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hq,hp⟩,mul_comm ..⟩

private theorem sum_equal (w : Pol → ℝ) (m : ℕ) :
    (∑ t ∈ (primes m ×ˢ primes m), w (t.1*t.2)) + (∑ P ∈ primes m, w (P*P)) =
      2 * ∑ F ∈ (primes m ×ˢ primes m).image (fun t => t.1*t.2), w F := by
  let S := primes m ×ˢ primes m
  let T : Pol × Pol → Pol := fun t => t.1*t.2
  have diag :
      (∑ t ∈ S, if t.1 = t.2 then w (t.1*t.2) else 0) = ∑ P ∈ primes m, w (P*P) := by
    unfold S
    rw [sum_product]
    apply sum_congr rfl
    intro P hp
    simp only [sum_ite_eq, ite_eq_left hp]
  have maps : ∀ t ∈ S, T t ∈ S.image T := fun t ht => mem_image_of_mem T ht
  rw [← diag, ← sum_add_distrib, ← sum_fiberwise_of_maps_to maps, mul_sum]
  apply sum_congr rfl
  intro F hF
  obtain ⟨⟨P,Q⟩,hpq,e⟩ := mem_image.mp hF
  obtain ⟨hp,hq⟩ := mem_product.mp hpq
  change P*Q = F at e
  subst F
  unfold S T
  rw [equal_fibre hp hq]
  by_cases he : P = Q
  · subst Q
    simp [two_mul]
  · have hne : (P,Q) ≠ (Q,P) := fun h => he (congrArg Prod.fst h)
    rw [sum_pair hne]
    simp [he,Ne.symm he,two_mul,mul_comm Q P]

private theorem pwgt_pairs (f : Pol → ℤ) (n m : ℕ) :
    shiftSum f n m pwgt pwgt =
      ∑ t ∈ (primes m ×ˢ primes (n-m)), (f (t.1*t.2+shift) : ℝ) := by
  have irred (j : ℕ) : primes j = (monics K j).filter Irreducible := rfl
  rw [shiftSum, irred, irred, sum_product, sum_filter]
  apply sum_congr rfl
  intro P _
  by_cases hi : Irreducible P
  · simp only [pwgt, hi, ite_true, one_mul, sum_filter]
    apply sum_congr rfl
    intro Q _
    split <;> simp
  · simp [pwgt,hi]

set_option maxHeartbeats 600000 in
/-- At half degree, add a single copy of the squares before dividing by two. -/
theorem outer_strip_identity (f : Pol → ℤ) {n m : ℕ} (hm : m ≤ n/2) :
    (∑ F ∈ stripLayer K n m, (f (F+shift) : ℝ)) =
      if 2*m = n then
        (shiftSum f n m pwgt pwgt +
          ∑ P ∈ monicIrredFinsetK K m, (f (P*P+shift) : ℝ)) / 2
      else shiftSum f n m pwgt pwgt := by
  rw [pwgt_pairs]
  by_cases h : 2*m = n
  · rw [ite_eq_left h,stripLayer,show n-m=m by omega]
    exact (eq_div_iff_mul_eq (by norm_num : (2:ℝ) ≠ 0)).mpr
      ((mul_comm ..).trans (sum_equal (fun G => (f (G+shift) : ℝ)) m).symm)
  · rw [ite_eq_right h]
    exact sum_unequal (fun G => (f (G+shift) : ℝ)) (by omega)


private theorem square_correction (f : Pol → ℤ) (hf : ∀ F, |(f F : ℝ)| ≤ 1)
    {n m : ℕ} (hm : 1 ≤ m) (hn : m ≤ n/2) :
    |∑ P ∈ monicIrredFinsetK K m, (f (P*P+shift) : ℝ)| ≤ (2:ℝ)^(n/2) := by
  have hq : qK K = 2 := by simp [qK,K]
  have hic : (monicIrredFinsetK K m).card ≤ 2^(n/2) := by
    change Iq K m ≤ _
    have hi := Iq_upper_bound (K:=K) hm
    rw [hq] at hi
    exact ((Nat.le_mul_of_pos_left _ hm).trans hi).trans (Nat.pow_le_pow_right (by decide) hn)
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _P ∈ monicIrredFinsetK K m, (1:ℝ) := sum_le_sum fun P _ => hf (P*P+shift)
    _ ≤ _ := by rw [sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hic

/-- An absolute bound for the signed strip only loses its number of degree
layers and a square correction. In particular the signs in each layer stay
together until the ordered pair estimate has been applied. -/
theorem outer_strip_bound {f : Pol → ℤ} {n y : ℕ} {R : ℝ}
    (hf : ∀ F, |(f F : ℝ)| ≤ 1)
    (hp : ∀ m : ℕ, y < m → m ≤ n/2 → |shiftSum f n m pwgt pwgt| ≤ R) :
    |∑ F ∈ stripPolynomials K n y, (f (F+shift) : ℝ)| ≤
      ((n/2-y : ℕ) : ℝ) * (R + (2 : ℝ)^(n/2)) := by
  rw [stripPolynomials, sum_biUnion (strip_disjoint n y)]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _m ∈ Icc (y+1) (n/2), (R + (2 : ℝ)^(n/2)) := by
      refine sum_le_sum ?_
      intro m h
      obtain ⟨hl,hu⟩ := mem_Icc.mp h
      have hmain := hp m hl hu
      rw [outer_strip_identity f hu]
      split
      · rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
        have hdiag := square_correction f hf (by omega : 1 ≤ m) hu
        have hplus := (abs_add_le ..).trans (add_le_add hmain hdiag)
        linarith only [hplus, (abs_nonneg _).trans hmain, (abs_nonneg _).trans hdiag]
      · exact hmain.trans (le_add_of_nonneg_right (by positivity))
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Icc, show n/2+1-(y+1) = n/2-y by omega]

end
end SuperPolyChar2.Part62
