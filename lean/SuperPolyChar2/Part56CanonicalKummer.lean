import SuperPolyChar2.Part56NativeKummerScalar
import SuperPolyChar2.Part56DegreeParallelogram

/-! # Canonical reduced Kummer pairs, including the point at infinity -/
namespace SuperPolyChar2.Part56CanonicalKummer
open Polynomial Part56NativeKummerPrimitive Part56NativeKummerScalar
noncomputable section
variable {K : Type*} [Field K]

/-- X-coordinate chart: none represents ∞; an affine rational coordinate
uses Mathlib's normalized coprime numerator/denominator. -/
def pair : Option (RatFunc K) → K[X] × K[X]
  | none => (1,0)
  | some f => (f.num, f.denom)

theorem pair_isCoprime (x : Option (RatFunc K)) : IsCoprime (pair x).1 (pair x).2 := by
  cases x with
  | none => exact ⟨1,0,by simp [pair]⟩
  | some f => exact RatFunc.isCoprime_num_denom f

theorem affine_pair_denom_ne_zero (f : RatFunc K) : (pair (some f)).2 ≠ 0 :=
  RatFunc.denom_ne_zero f

theorem affine_pair_value (f : RatFunc K) :
    algebraMap K[X] (RatFunc K) (pair (some f)).1 /
      algebraMap K[X] (RatFunc K) (pair (some f)).2 = f :=
  RatFunc.num_div_denom f

def degree (x : Option (RatFunc K)) : ℕ := pairDegree (pair x).1 (pair x).2

@[simp] theorem degree_infty : degree (none : Option (RatFunc K)) = 0 := by
  simp [degree,pair,pairDegree]

theorem degree_affine (f : RatFunc K) : degree (some f) =
    max f.num.natDegree f.denom.natDegree := rfl

theorem degree_polynomial (f : K[X]) :
    degree (some (algebraMap K[X] (RatFunc K) f)) = f.natDegree := by
  simp [degree_affine,RatFunc.num_algebraMap,RatFunc.denom_algebraMap]

theorem degree_power_X (n : ℕ) :
    degree (some ((algebraMap K[X] (RatFunc K) X)^n)) = n := by
  have E : (algebraMap K[X] (RatFunc K) X)^n = algebraMap K[X] (RatFunc K) (X^n) := (map_pow _ _ _).symm
  rw [E,degree_polynomial,natDegree_pow,natDegree_X,mul_one]

variable [CharP K 2] {L : Type*} [Field L] [Algebra (RatFunc K) L]

/-- The canonical degree behaves correctly for every represented affine
coordinate and for infinity. A genuine projective add/sub identity in
the common extension gives the degree equality directly. -/
theorem degree_add_sub (c : K) (hc : c≠0) [(ordinaryCurve c).IsElliptic]
    (x y p m : Option (RatFunc K)) (s : L) (s0 : s≠0)
    (eq : ∀ i,
      algebraMap (RatFunc K) L (algebraMap K[X] (RatFunc K)
        (output (ordinaryCurve c) (symPair (pair x).1 (pair x).2 (pair y).1 (pair y).2) i)) =
      s*algebraMap (RatFunc K) L (algebraMap K[X] (RatFunc K)
        (symPair (pair p).1 (pair p).2 (pair m).1 (pair m).2 i))) :
    degree p + degree m = 2*(degree x + degree y) :=
  native_parallelogram_of_projective_identity c hc _ _ _ _ _ _ _ _
    (pair_isCoprime x) (pair_isCoprime y) (pair_isCoprime p) (pair_isCoprime m) s s0 eq

end
end SuperPolyChar2.Part56CanonicalKummer
#print axioms SuperPolyChar2.Part56CanonicalKummer.degree_power_X
#print axioms SuperPolyChar2.Part56CanonicalKummer.degree_add_sub
