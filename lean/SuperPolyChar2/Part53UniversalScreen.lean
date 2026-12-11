import SuperPolyChar2.Part53RoughRayProducts
import SuperPolyChar2.Part53FixedRoughBinPrime

/-! # Concrete universal prime-power screens for moving arithmetic boxes -/
namespace SuperPolyChar2.Part53UniversalScreen
open Polynomial Finset UniqueFactorizationMonoid Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical
noncomputable section

variable (K : Type*) [Field K] [Fintype K]

/-- A simple actual screen with just the primes of degree at most w.
The ample multiplicities avoid imposing squarefree conductors. -/
def W (w : ℕ) : K[X] :=
  ∏ P ∈ Part53FixedRoughBinPrime.primesUpTo (K:=K) w,P^(w+1)

theorem W_monic (w : ℕ) : (W K w).Monic :=
  monic_prod_of_monic _ _ (fun _ hp =>
    (Part53FixedRoughBinPrime.mem_primesUpTo.mp hp).1.pow _)

theorem W_degree (w : ℕ) :
    (W K w).natDegree =
      ∑ P ∈ Part53FixedRoughBinPrime.primesUpTo (K:=K) w,(w+1)*P.natDegree := by
  unfold W
  rw [natDegree_prod_of_monic _ _ (fun _ hp =>
    (Part53FixedRoughBinPrime.mem_primesUpTo.mp hp).1.pow _)]
  simp only [natDegree_pow]

/-- Every actual monic modulus in the required degree range divides the
screen, even when its conductor involves repeated primes. -/
theorem dvd_W {w : ℕ} {M : K[X]} (mm : M.Monic) (d : M.natDegree ≤ w) :
    M ∣ W K w := by
  let F := normalizedFactors M
  have subset : F.toFinset ⊆ Part53FixedRoughBinPrime.primesUpTo (K:=K) w := by
    intro P hp
    have h := Multiset.mem_toFinset.mp hp
    obtain ⟨pi,pm,hdiv⟩ := (Polynomial.mem_normalizedFactors_iff mm.ne_zero).mp h
    exact Part53FixedRoughBinPrime.mem_primesUpTo.mpr
      ⟨pm,pi,(natDegree_le_of_dvd hdiv mm.ne_zero).trans d⟩
  have size : F.card ≤ w := by
    have h := Part53RoughRayProducts.normalized_factor_count M
      (z:=1) (fun P hp => (Polynomial.mem_normalizedFactors_iff mm.ne_zero).mp hp |>.1.natDegree_pos)
    simpa only [mul_one] using h.trans d
  have hF : F.prod=M := prod_normalizedFactors_monic mm
  rw [←hF,prod_multiset_count_of_subset F _ subset]
  unfold W
  exact prod_dvd_prod_of_dvd _ _ (fun P _ =>
    pow_dvd_pow P ((Multiset.count_le_card P F).trans (size.trans (Nat.le_succ w))))

end
end SuperPolyChar2.Part53UniversalScreen

#print axioms SuperPolyChar2.Part53UniversalScreen.W_monic
#print axioms SuperPolyChar2.Part53UniversalScreen.W_degree
#print axioms SuperPolyChar2.Part53UniversalScreen.dvd_W
