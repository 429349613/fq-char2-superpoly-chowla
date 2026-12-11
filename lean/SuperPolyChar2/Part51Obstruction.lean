import SuperPolyChar2.FrobRankNullityObstruction

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Frontier 10A — Algebraic obstructions

The joint quadratic kernel below is taken on the full polynomial ring. A degree
window can remove the explicit nonzero witness in the equal-core case. The cubic
statements describe fibers algebraically and do not infer injectivity from a
numerical fiber histogram.
-/

namespace SuperPolyChar2.Part51Obstruction

open Polynomial
open Char2Chowla.Part27a1
open SuperPolyChar2.FrobObstruction
open UniqueFactorizationMonoid

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

omit [Fintype K] [CharP K 2] in
/-- The monic squarefree factor is determined uniquely by the parity of
the irreducible multiplicities. -/
theorem monic_core_unique {S₁ S₂ C₁ C₂ : K[X]}
    (hm₁ : S₁.Monic) (hm₂ : S₂.Monic) (hs₁ : Squarefree S₁) (hs₂ : Squarefree S₂)
    (hc₁ : C₁ ≠ 0) (hc₂ : C₂ ≠ 0)
    (heq : S₁ * C₁ ^ 2 = S₂ * C₂ ^ 2) : S₁ = S₂ := by
  classical
  apply Polynomial.eq_of_monic_of_associated hm₁ hm₂
  apply (associated_iff_normalizedFactors_eq_normalizedFactors hm₁.ne_zero hm₂.ne_zero).2
  refine Multiset.ext.mpr (fun P => ?_)
  have h₁ := (Multiset.nodup_iff_count_le_one.mp
    ((squarefree_iff_nodup_normalizedFactors hm₁.ne_zero).mp hs₁)) P
  have h₂ := (Multiset.nodup_iff_count_le_one.mp
    ((squarefree_iff_nodup_normalizedFactors hm₂.ne_zero).mp hs₂)) P
  have h := congrArg (fun x : K[X] => (normalizedFactors x).count P) heq
  change (normalizedFactors (S₁ * C₁ ^ 2)).count P =
    (normalizedFactors (S₂ * C₂ ^ 2)).count P at h
  rw [normalizedFactors_mul hm₁.ne_zero (pow_ne_zero 2 hc₁),
    normalizedFactors_mul hm₂.ne_zero (pow_ne_zero 2 hc₂),
    pow_two C₁, pow_two C₂, normalizedFactors_mul hc₁ hc₁, normalizedFactors_mul hc₂ hc₂] at h
  simp only [Multiset.count_add] at h
  omega

/-- Canonical parity core of a nonzero polynomial, not the product of all
distinct prime divisors. -/
noncomputable def sqfreeCore (b : K[X]) (hb : b ≠ 0) : K[X] :=
  Classical.choose (exists_sqfree_core_mul_sq hb)

/-- The characteristic-two parity core is monic and squarefree, and its
complement is a nonzero square. -/
theorem sqfreeCore_spec {b : K[X]} (hb : b ≠ 0) :
    ∃ R : K[X], (sqfreeCore b hb).Monic ∧ Squarefree (sqfreeCore b hb) ∧
      R ≠ 0 ∧ b = sqfreeCore b hb * R ^ 2 :=
  Classical.choose_spec (exists_sqfree_core_mul_sq hb)

private theorem split1_zero_iff_square (f : K[X]) :
    split1K f = 0 ↔ ∃ x : K[X], f = x ^ 2 := by
  constructor
  · intro h
    refine ⟨split0K f, ?_⟩
    simpa [h] using frobenius_split_exists_K f
  · rintro ⟨x, rfl⟩
    simpa using (split1K_frob x (0 : K[X]))

/-- Theorem 10A-3 for specified monic squarefree factorizations. -/
theorem quadratic_typeII_kernel_trivial_of_factors
    {A b₁ b₂ S₁ S₂ R₁ R₂ : K[X]} (hA : A ≠ 0)
    (hm₁ : S₁.Monic) (hm₂ : S₂.Monic) (hs₁ : Squarefree S₁) (hs₂ : Squarefree S₂)
    (hR₁ : R₁ ≠ 0) (hR₂ : R₂ ≠ 0) (hf₁ : b₁ = S₁ * R₁ ^ 2) (hf₂ : b₂ = S₂ * R₂ ^ 2) :
    (∀ W : K[X], (split1K (A * b₁ * W), split1K (A * b₂ * W)) = (0, 0) → W = 0) ↔
      S₁ ≠ S₂ := by
  constructor
  · intro h heq
    let W := A * S₁
    have hp₁ : A * b₁ * W = (A * S₁ * R₁) ^ 2 := by
      dsimp only [W]
      rw [hf₁]
      ring
    have hp₂ : A * b₂ * W = (A * S₂ * R₂) ^ 2 := by
      dsimp only [W]
      rw [heq, hf₂]
      ring
    have hw := h W (Prod.ext ((split1_zero_iff_square _).2 ⟨_, hp₁⟩)
      ((split1_zero_iff_square _).2 ⟨_, hp₂⟩))
    exact mul_ne_zero hA hm₁.ne_zero hw
  · intro h W hW
    by_contra hW0
    obtain ⟨x₁, hx₁⟩ := (split1_zero_iff_square _).1 (congrArg Prod.fst hW)
    obtain ⟨x₂, hx₂⟩ := (split1_zero_iff_square _).1 (congrArg Prod.snd hW)
    have hb₁ : b₁ ≠ 0 := by rw [hf₁]; exact mul_ne_zero hm₁.ne_zero (pow_ne_zero 2 hR₁)
    have hb₂ : b₂ ≠ 0 := by rw [hf₂]; exact mul_ne_zero hm₂.ne_zero (pow_ne_zero 2 hR₂)
    have hx₁0 : x₁ ≠ 0 := by
      intro hz
      apply mul_ne_zero (mul_ne_zero hA hb₁) hW0
      simpa [hz] using hx₁
    have hx₂0 : x₂ ≠ 0 := by
      intro hz
      apply mul_ne_zero (mul_ne_zero hA hb₂) hW0
      simpa [hz] using hx₂
    have hcross : b₁ * x₂ ^ 2 = b₂ * x₁ ^ 2 := by rw [← hx₁, ← hx₂]; ring
    have hc : S₁ * (R₁ * x₂) ^ 2 = S₂ * (R₂ * x₁) ^ 2 := by
      calc
        _ = b₁ * x₂ ^ 2 := by rw [hf₁]; ring
        _ = b₂ * x₁ ^ 2 := hcross
        _ = _ := by rw [hf₂]; ring
    exact h (monic_core_unique hm₁ hm₂ hs₁ hs₂ (mul_ne_zero hR₁ hx₂0)
      (mul_ne_zero hR₂ hx₁0) hc)

/-- The joint quadratic kernel on the polynomial ring is trivial exactly when
the two monic parity cores differ. In the equal-core case the kernel contains
the nonzero polynomial `A * sqfreeCore b₁ hb₁`. -/
theorem quadratic_typeII_kernel_trivial_iff {A b₁ b₂ : K[X]}
    (hA : A ≠ 0) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) :
    (∀ W : K[X], (split1K (A * b₁ * W), split1K (A * b₂ * W)) = (0, 0) → W = 0) ↔
      sqfreeCore b₁ hb₁ ≠ sqfreeCore b₂ hb₂ := by
  obtain ⟨R₁, hm₁, hs₁, hR₁, hf₁⟩ := sqfreeCore_spec hb₁
  obtain ⟨R₂, hm₂, hs₂, hR₂, hf₂⟩ := sqfreeCore_spec hb₂
  exact quadratic_typeII_kernel_trivial_of_factors hA hm₁ hm₂ hs₁ hs₂ hR₁ hR₂ hf₁ hf₂

/-- Set-theoretic form of the exact kernel-collapse equivalence. -/
theorem quadratic_typeII_kernel_eq_singleton_iff {A b₁ b₂ : K[X]}
    (hA : A ≠ 0) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) :
    {W : K[X] | (split1K (A * b₁ * W), split1K (A * b₂ * W)) = (0, 0)} =
      ({0} : Set K[X]) ↔ sqfreeCore b₁ hb₁ ≠ sqfreeCore b₂ hb₂ := by
  rw [← quadratic_typeII_kernel_trivial_iff hA hb₁ hb₂]
  constructor
  · intro h W hW
    have hw : W ∈ {V : K[X] | (split1K (A * b₁ * V), split1K (A * b₂ * V)) = (0, 0)} := hW
    rw [h] at hw
    exact Set.mem_singleton_iff.mp hw
  · intro h
    ext W
    change (split1K (A * b₁ * W), split1K (A * b₂ * W)) = (0, 0) ↔ W = 0
    refine ⟨h W, ?_⟩
    rintro rfl
    have hz : split1K (0 : K[X]) = 0 := (split1_zero_iff_square _).2 ⟨0, by simp⟩
    simp [hz]

-- The additive structure here is over the prime field, not over all scalar
-- multipliers in K: taking a square root is Frobenius-semilinear.
theorem quadratic_typeII_fiber_subsingleton {A b₁ b₂ : K[X]} (hA : A ≠ 0)
    (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (hcore : sqfreeCore b₁ hb₁ ≠ sqfreeCore b₂ hb₂)
    {F G : K[X]}
    (h₁ : split1K (A * b₁ * F) = split1K (A * b₁ * G))
    (h₂ : split1K (A * b₂ * F) = split1K (A * b₂ * G)) : F = G := by
  apply eq_of_sub_eq_zero
  refine (quadratic_typeII_kernel_trivial_iff hA hb₁ hb₂).2 hcore _ (Prod.ext ?_ ?_)
  · change split1K (A * b₁ * (F - G)) = 0
    rw [mul_sub, sub_eq_add_neg, CharTwo.neg_eq, split1K_add, h₁, CharTwo.add_self_eq_zero]
  · change split1K (A * b₂ * (F - G)) = 0
    rw [mul_sub, sub_eq_add_neg, CharTwo.neg_eq, split1K_add, h₂, CharTwo.add_self_eq_zero]

private theorem odd_component_square_mul (F V : K[X]) :
    split1K (F ^ 2 * V) = F * split1K V := by
  have heq : F ^ 2 * V = (F * split0K V) ^ 2 + X * (F * split1K V) ^ 2 := by
    conv_lhs => rw [frobenius_split_exists_K V]
    ring
  rw [heq, split1K_frob]

/-- The cubic odd coordinate is a product of the odd coordinate of the input
and the input itself, plus the odd coordinate of the affine term. -/
theorem cubic_odd_component (F A B : K[X]) :
    split1K (F ^ 3 + A * F + B) = split1K F * F + split1K (A * F + B) := by
  rw [add_assoc, split1K_add, show F ^ 3 = F ^ 2 * F by ring,
    odd_component_square_mul, mul_comm F]

/-- The cubic odd coordinate for `F^3 + X`. -/
noncomputable def cubicFiber (F : K[X]) : K[X] := split1K (F ^ 3 + X)

theorem cubicFiber_eq (F : K[X]) : cubicFiber F = split1K F * F + 1 := by
  have hX : split1K (X : K[X]) = 1 := by
    simpa using (split1K_frob (0 : K[X]) 1)
  rw [cubicFiber, show F ^ 3 = F ^ 2 * F by ring, split1K_add,
    odd_component_square_mul, mul_comm F, hX]

/-- On each fixed odd-coordinate row other than zero, the cubic odd-coordinate
map is injective. In particular there is no nontrivial square-shift direction
on such a row. -/
theorem cubicFiber_injective_on_nonsquare_row {F G : K[X]}
    (hrow : split1K F = split1K G) (hn : split1K F ≠ 0) :
    cubicFiber F = cubicFiber G ↔ F = G := by
  constructor
  · intro h
    rw [cubicFiber_eq, cubicFiber_eq, ← hrow] at h
    exact mul_left_cancel₀ hn (add_right_cancel h)
  · rintro rfl
    rfl

/-- The exceptional fiber of `F^3 + X` is exactly the square row. -/
theorem cubicFiber_one_iff_square (F : K[X]) :
    cubicFiber F = 1 ↔ ∃ V : K[X], F = V ^ 2 := by
  rw [cubicFiber_eq, ← split1_zero_iff_square]
  constructor
  · intro h
    have hp : split1K F * F = 0 := add_right_cancel (h.trans (zero_add 1).symm)
    rcases mul_eq_zero.mp hp with hz | hz
    · exact hz
    · subst F
      exact (split1_zero_iff_square _).2 ⟨0, by simp⟩
  · intro h
    simp [h]

/-- Adding a square leaves the row fixed and moves the cubic fiber by exactly
`split1K F * W^2`. This is the explicit obstruction to affine square fibers. -/
theorem cubicFiber_add_square (F W : K[X]) :
    cubicFiber (F + W ^ 2) = cubicFiber F + split1K F * W ^ 2 := by
  have hW : split1K (W ^ 2) = 0 := (split1_zero_iff_square _).2 ⟨W, rfl⟩
  rw [cubicFiber_eq, cubicFiber_eq, split1K_add, hW, add_zero]
  ring

/-- A nonzero square shift stays in a cubic fiber exactly on the square row. -/
theorem cubicFiber_no_nonzero_square_shift {F W : K[X]} (hW : W ≠ 0) :
    cubicFiber (F + W ^ 2) = cubicFiber F ↔ split1K F = 0 := by
  rw [cubicFiber_add_square]
  constructor
  · intro h
    have hp : split1K F * W ^ 2 = 0 := add_left_cancel (h.trans (add_zero _).symm)
    exact (mul_eq_zero.mp hp).resolve_right (pow_ne_zero 2 hW)
  · intro h
    simp [h]

/-- An affine map would have zero mixed difference at `0, 1, X, 1 + X`.
For this cubic odd coordinate the mixed difference is the unit polynomial. -/
theorem cubicFiber_mixed_difference :
    cubicFiber ((1 : K[X]) + X) + cubicFiber (X : K[X]) +
      cubicFiber (1 : K[X]) + cubicFiber (0 : K[X]) = 1 := by
  have hX : split1K (X : K[X]) = 1 := by
    simpa using (split1K_frob (0 : K[X]) 1)
  have h0 : split1K (0 : K[X]) = 0 := (split1_zero_iff_square _).2 ⟨0, by simp⟩
  have h1 : split1K (1 : K[X]) = 0 := (split1_zero_iff_square _).2 ⟨1, by simp⟩
  simp only [cubicFiber_eq, split1K_add, hX, h0, h1]
  linear_combination ((X : K[X]) + 2) * (CharTwo.add_self_eq_zero (1 : K[X]))

end SuperPolyChar2.Part51Obstruction
