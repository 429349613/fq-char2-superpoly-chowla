import SuperPolyChar2.Part58WallDefs

/-!
# Finite prime-exponent boxes

Build the same actual monic box for one-variable and equal-support
two-variable Euler products. Each prime has its own independent pair of
exponents, with either both exponents positive or both zero in the latter.
No asymptotic interchange of summation is used.
-/

namespace SuperPolyChar2.Part58BVEuler

open Polynomial Finset Char2Chowla.Part27a1 Part58 Part53InfiniteSingular
open scoped Classical
noncomputable section
set_option maxHeartbeats 850000

private theorem supp_one : irredSuppK (1:R) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro p hp
  obtain ⟨_,hi,hd⟩ := (mem_irredSuppK_iff one_ne_zero).mp hp
  exact hi.not_isUnit (isUnit_of_dvd_one hd)

private theorem supp_mul {P a : R} (pm : P.Monic) (pi : Irreducible P)
    (am : a.Monic) (i : ℕ) :
    irredSuppK (P^(i+1)*a) = insert P (irredSuppK a) := by
  ext Q
  rw [mem_irredSuppK_iff (((pm.pow _).mul am).ne_zero),mem_insert,
    mem_irredSuppK_iff am.ne_zero]
  constructor
  · rintro ⟨qm,qi,dvd⟩
    rcases qi.prime.dvd_or_dvd dvd with h | h
    · exact Or.inl (monic_prime_dvd_prime_eq qm pm qi.prime pi.prime
        (qi.prime.dvd_of_dvd_pow h))
    · exact Or.inr ⟨qm,qi,h⟩
  · rintro (rfl|⟨qm,qi,h⟩)
    · exact ⟨pm,pi,dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _⟩
    · exact ⟨qm,qi,dvd_mul_of_dvd_right h _⟩

private def extBox (P : R) (m : ℕ) (A : Finset R) : Finset R :=
  ((range (m+1)) ×ˢ A).image (fun x => P^x.1 * x.2)

private theorem ext_sum {P : R} (pm : P.Monic) (pi : Irreducible P)
    (m : ℕ) {A : Finset R} (ha : ∀ a ∈ A, a.Monic ∧ P ∉ irredSuppK a) (f : R → ℝ) :
    ∑ a ∈ extBox P m A, f a =
      (∑ a ∈ A, f a) + ∑ i ∈ range m, ∑ a ∈ A, f (P^(i+1)*a) := by
  have nodvd (a : R) (aA : a ∈ A) : ¬P ∣ a := fun d =>
    (ha a aA).2 ((mem_irredSuppK_iff (ha a aA).1.ne_zero).mpr ⟨pm,pi,d⟩)
  have order {i j : ℕ} {a b : R} (aA : a ∈ A)
      (eq : P^i*a = P^j*b) : j ≤ i := by
    by_contra! lt
    have e : a = P^(j-i)*b := by
      apply mul_left_cancel₀ (pow_ne_zero i pm.ne_zero)
      rw [← mul_assoc,←pow_add,Nat.add_sub_of_le lt.le,eq]
    exact nodvd a aA (e ▸ dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)
  have inj : Set.InjOn (fun x : ℕ × R => P^x.1 * x.2) (↑((range (m+1)) ×ˢ A)) := by
    rintro ⟨i,a⟩ ha' ⟨j,b⟩ hb' e
    change P^i*a = P^j*b at e
    have ij := le_antisymm (order (mem_product.mp hb').2 e.symm) (order (mem_product.mp ha').2 e)
    subst j
    exact Prod.ext rfl (mul_left_cancel₀ (pow_ne_zero i pm.ne_zero) e)
  rw [extBox,sum_image inj,sum_product,sum_range_succ']
  simp only [pow_zero,one_mul,add_comm]

private def W (c : R → ℝ) (x : ℝ) (a : R) : ℝ :=
  (∏ P ∈ irredSuppK a, c P) * x^a.natDegree

private def W₂ (c : R → ℝ) (x : ℝ) (a b : R) : ℝ :=
  if irredSuppK a = irredSuppK b then
    (∏ P ∈ irredSuppK a, c P) * x^(a.natDegree + b.natDegree) else 0

private theorem W_mul {P a : R} (pm : P.Monic) (pi : Irreducible P)
    (am : a.Monic) (na : P ∉ irredSuppK a) (c : R → ℝ) (x : ℝ) (i : ℕ) :
    W c x (P^(i+1)*a) = c P * x^((i+1)*P.natDegree) * W c x a := by
  rw [W,W,supp_mul pm pi am,prod_insert na,natDegree_mul (pm.pow _).ne_zero am.ne_zero,
    pm.natDegree_pow,pow_add]
  ring

private theorem W₂_mul {P a b : R} (pm : P.Monic) (pi : Irreducible P)
    (am : a.Monic) (na : P ∉ irredSuppK a) (bm : b.Monic) (nb : P ∉ irredSuppK b)
    (c : R → ℝ) (x : ℝ) (i j : ℕ) :
    W₂ c x (P^(i+1)*a) (P^(j+1)*b) =
      c P * x^((i+1)*P.natDegree) * x^((j+1)*P.natDegree) * W₂ c x a b := by
  have iff1 : insert P (irredSuppK a) = insert P (irredSuppK b) ↔
      irredSuppK a = irredSuppK b := by
    constructor
    · intro e
      simpa only [erase_insert na,erase_insert nb] using congrArg (fun s : Finset R => s.erase P) e
    · intro h
      rw [h]
  simp only [W₂,supp_mul pm pi am,supp_mul pm pi bm,iff1,prod_insert na]
  split
  · rw [natDegree_mul (pm.pow _).ne_zero am.ne_zero,natDegree_mul (pm.pow _).ne_zero bm.ne_zero,
      pm.natDegree_pow,pm.natDegree_pow]
    simp only [pow_add]
    ring
  · rw [mul_zero]

private theorem ext_W₂ {P : R} (pm : P.Monic) (pi : Irreducible P)
    (m : ℕ) {A : Finset R} (ha : ∀ a ∈ A, a.Monic ∧ P ∉ irredSuppK a)
    (c : R → ℝ) (x : ℝ) :
    (∑ a ∈ extBox P m A, ∑ b ∈ extBox P m A, W₂ c x a b) =
      (1+c P*(∑ e ∈ range m, x^((e+1)*P.natDegree))^2)*
        (∑ a ∈ A, ∑ b ∈ A, W₂ c x a b) := by
  have old (a : R) (aA : a ∈ A) :
      (∑ b ∈ extBox P m A, W₂ c x a b) = ∑ b ∈ A, W₂ c x a b := by
    rw [ext_sum pm pi m ha,add_eq_left]
    refine sum_eq_zero fun i _ => sum_eq_zero fun b bA => ?_
    have ne : irredSuppK a ≠ irredSuppK (P^(i+1)*b) := by
      rw [supp_mul pm pi (ha b bA).1]
      exact fun e => (ha a aA).2 (by rw [e];simp)
    exact ite_eq_right ne
  have new (i : ℕ) (a : R) (aA : a ∈ A) :
      (∑ b ∈ extBox P m A, W₂ c x (P^(i+1)*a) b) =
      c P*x^((i+1)*P.natDegree)*(∑ e ∈ range m, x^((e+1)*P.natDegree))*
        ∑ b ∈ A, W₂ c x a b := by
    have z : (∑ b ∈ A, W₂ c x (P^(i+1)*a) b) = 0 := by
      refine sum_eq_zero fun b bA => ?_
      have ne : irredSuppK (P^(i+1)*a) ≠ irredSuppK b := by
        rw [supp_mul pm pi (ha a aA).1]
        exact fun e => (ha b bA).2 (by rw [← e];simp)
      exact ite_eq_right ne
    rw [ext_sum pm pi m ha,z,zero_add,mul_sum (range m),sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b bA => ?_
    exact W₂_mul pm pi (ha a aA).1 (ha a aA).2 (ha b bA).1 (ha b bA).2 c x i j
  rw [ext_sum pm pi m ha,sum_congr rfl old,add_mul,one_mul]
  congr 1
  rw [sq,←mul_assoc (c P)]
  conv_rhs => lhs; lhs; rw [mul_sum]
  rw [sum_mul,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl (new i)

private theorem build_box (m : ℕ) (T : Finset R) (ht : ∀ p ∈ T, p.Monic ∧ Irreducible p) :
    ∃ A : Finset R, (∀ a ∈ A, a.Monic ∧ irredSuppK a ⊆ T) ∧
      (∀ e : R → ℕ, (∀ p ∈ T, e p ≤ m) → (∏ p ∈ T, p^(e p)) ∈ A) ∧
      (∀ (c : R → ℝ) (x : ℝ),
        (∏ P ∈ T, (1 + c P * ∑ e ∈ range m, x^((e+1)*P.natDegree))) =
          ∑ a ∈ A, W c x a) ∧
      (∀ (c : R → ℝ) (x : ℝ),
        (∏ P ∈ T, (1 + c P * (∑ e ∈ range m, x^((e+1)*P.natDegree))^2)) =
          ∑ a ∈ A, ∑ b ∈ A, W₂ c x a b) := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨{1}, ?_, ?_, ?_, ?_⟩ <;> simp [W,W₂,supp_one]
  | @insert P T hP ih =>
    obtain ⟨pm,pi⟩ := ht P (mem_insert_self _ _)
    obtain ⟨A,hA,eA,wA,w₂A⟩ := ih fun p hp => ht p (mem_insert_of_mem hp)
    have ha : ∀ a ∈ A, a.Monic ∧ P ∉ irredSuppK a :=
      fun a aA => ⟨(hA a aA).1,fun bad => hP ((hA a aA).2 bad)⟩
    refine ⟨extBox P m A,?_,?_,?_,?_⟩
    · intro a ha'
      obtain ⟨⟨i,b⟩,hb,rfl⟩ := mem_image.mp ha'
      have bA : b ∈ A := (mem_product.mp hb).2
      have bm := (hA b bA).1
      change (P^i*b).Monic ∧ irredSuppK (P^i*b) ⊆ insert P T
      refine ⟨(pm.pow _).mul bm,?_⟩
      cases i with
      | zero =>
        rw [pow_zero,one_mul]
        exact (hA b bA).2.trans (subset_insert _ _)
      | succ i =>
        rw [supp_mul pm pi bm]
        exact insert_subset_insert P (hA b bA).2
    · intro e he
      rw [prod_insert hP]
      refine mem_image.mpr ⟨(e P,∏ p ∈ T, p^e p),mem_product.mpr ⟨?_,?_⟩,rfl⟩
      · exact mem_range.mpr (Nat.lt_succ_of_le (he P (mem_insert_self _ _)))
      · exact eA e fun p hp => he p (mem_insert_of_mem hp)
    · intro c x
      rw [prod_insert hP,wA,ext_sum pm pi m ha,add_mul,one_mul]
      congr 1
      rw [mul_sum (range m),sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun a aA => (W_mul pm pi (ha a aA).1 (ha a aA).2 c x i).symm
    · intro c x
      rw [prod_insert hP,w₂A,ext_W₂ pm pi m ha]

/-- A common finite polynomial box for both Euler products. It contains
the whole degree-≤D monic layer and may also contain higher degrees. -/
theorem box (D m : ℕ) (hDm : D ≤ m) :
    ∃ A : Finset R, (∀ a ∈ A, a.Monic) ∧ (∀ a : R, a.Monic → a.natDegree ≤ D → a ∈ A) ∧
      (∀ (c : R → ℝ) (x : ℝ),
        (∏ P ∈ prefixPrimes D, (1 + c P * ∑ e ∈ range m, x^((e+1)*P.natDegree))) =
          ∑ a ∈ A, (∏ P ∈ irredSuppK a, c P) * x^a.natDegree) ∧
      (∀ (c : R → ℝ) (x : ℝ),
        (∏ P ∈ prefixPrimes D, (1 + c P * (∑ e ∈ range m, x^((e+1)*P.natDegree))^2)) =
          ∑ a ∈ A, ∑ b ∈ A, if irredSuppK a = irredSuppK b then
            (∏ P ∈ irredSuppK a, c P) * x^(a.natDegree + b.natDegree) else 0) := by
  have ht (p : R) (hp : p ∈ prefixPrimes D) : p.Monic ∧ Irreducible p := by
    obtain ⟨pm,pi,_⟩ := Part53FixedRoughBinPrime.mem_primesUpTo.mp hp
    exact ⟨pm,pi⟩
  obtain ⟨A,hA,eA,wA,w₂A⟩ := build_box m (prefixPrimes D) ht
  refine ⟨A,fun a h => (hA a h).1,?_,wA,w₂A⟩
  intro a am ad
  have sub : irredSuppK a ⊆ prefixPrimes D := by
    intro p hp
    obtain ⟨pm,pi,pd⟩ := (mem_irredSuppK_iff am.ne_zero).mp hp
    exact Part53FixedRoughBinPrime.mem_primesUpTo.mpr
      ⟨pm,pi,(natDegree_le_of_dvd pd am.ne_zero).trans ad⟩
  have mul (p : R) (hp : p ∈ prefixPrimes D) : multK a p ≤ m := by
    obtain ⟨pm,pi⟩ := ht p hp
    have dv := (pow_dvd_iff_multK_le pm pi.prime am.ne_zero (multK a p)).mpr le_rfl
    have b := natDegree_le_of_dvd dv am.ne_zero
    rw [pm.natDegree_pow] at b
    exact (Nat.le_mul_of_pos_right _ pi.natDegree_pos).trans (b.trans (ad.trans hDm))
  have eq : (∏ p ∈ prefixPrimes D, p^multK a p) = a := by
    refine Eq.trans (Finset.prod_subset sub ?_).symm (monic_eq_prod_irredSuppK am).symm
    intro p hp np
    obtain ⟨pm,pi⟩ := ht p hp
    have z : multK a p = 0 := by
      by_contra! h
      exact np ((mem_irredSuppK_iff am.ne_zero).mpr
        ⟨pm,pi,(dvd_iff_multK_pos pm pi.prime am.ne_zero).mpr (by omega)⟩)
    rw [z,pow_zero]
  exact eq ▸ eA (multK a) mul

end
end SuperPolyChar2.Part58BVEuler

#print axioms SuperPolyChar2.Part58BVEuler.box
