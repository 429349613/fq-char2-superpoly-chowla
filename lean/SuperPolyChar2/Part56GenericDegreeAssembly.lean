import SuperPolyChar2.Part56PointKummer
import SuperPolyChar2.Part56NativeDegreePointCount

/-! # Hasse assembly from actual generic point rational coordinates -/
namespace SuperPolyChar2.Part56GenericDegreeAssembly
open Polynomial
open Part56KloostermanCurve Part56NativeDegreeAggregate Part56NativeDegreePointCount
open Part56NativeKummerPrimitive Part56CanonicalKummer Part56PointKummer
open scoped Classical WeierstrassCurve
noncomputable section

variable {K L : Type*} [Field K] [Fintype K] [Field L] [CharP K 2] [CharP L 2]
  [Algebra (RatFunc K) L]

/-- The only remaining input to this concrete Hasse assembly is a rational
x-coordinate realization of the actual two-generator point family in
the same generic curve, with the four indicated base coordinates. -/
theorem sharp_bound_of_generic_coordinates
    {a b : K} (ha : a≠0) (hb : b≠0) (r : ℕ) (hq : Fintype.card K=2^(r+1))
    [(ordinaryCurve (a*b)).IsElliptic] [(targetCurve (L:=L) (a*b)).IsElliptic]
    (P Q : WeierstrassCurve.Affine.Point (targetCurve (L:=L) (a*b)))
    (x : ℤ → ℤ → Option (RatFunc K))
    (rep : ∀ m n : ℤ, Represents (a*b) (x m n) (m • P+n • Q))
    (x₀ : x 0 0 = none)
    (x₁ : x 1 0 = some (algebraMap K[X] (RatFunc K) X))
    (xπ : x 0 1 = some ((algebraMap K[X] (RatFunc K) X)^(2^(r+1) : ℕ)))
    (xι : x 1 (-1) = some (frobRational (a*b) r)) :
    |(kloosterman a b:ℝ)| ≤ 2*Real.sqrt (Fintype.card K:ℝ) := by
  let D (m n : ℤ) : ℤ := degree (x m n)
  have nn (m n : ℤ) : 0≤D m n := by unfold D; positivity
  have d0 : D 0 0=0 := by simp [D,x₀]
  have d1 : D 1 0=1 := by simp [D,x₁,degree_polynomial,natDegree_X]
  have dπ : D 0 1=Fintype.card K := by
    unfold D
    rw [xπ,degree_power_X,hq]
  have dι : D 1 (-1)=ellipticCount (a*b) := by
    unfold D
    rw [xι,degree_affine,projective_degree_eq_ellipticCount (a*b) (mul_ne_zero ha hb) r hq]
  have row (m n : ℤ) : D (m+1) n + D (m-1) n = 2*D m n+2 := by
    have hplus : Represents (a*b) (x (m+1) n) ((m • P+n • Q)+P) := by
      rw [show (m • P+n • Q)+P=(m+1) • P+n • Q by rw [add_zsmul,one_zsmul]; abel]
      exact rep (m+1) n
    have hminus : Represents (a*b) (x (m-1) n) ((m • P+n • Q)-P) := by
      rw [show (m • P+n • Q)-P=(m-1) • P+n • Q by rw [sub_zsmul,one_zsmul]; abel]
      exact rep (m-1) n
    have B := degree_of_actual_point_add_sub (a*b) (mul_ne_zero ha hb)
      (m • P+n • Q) P (x m n) (x 1 0) (x (m+1) n) (x (m-1) n)
      (rep m n) (by simpa using rep 1 0) hplus hminus
    have C : D (m+1) n + D (m-1) n = 2*(D m n+D 1 0) := by unfold D; exact_mod_cast B
    omega
  have col (m n : ℤ) : D m (n+1) + D m (n-1) = 2*D m n+2*(Fintype.card K:ℤ) := by
    have hplus : Represents (a*b) (x m (n+1)) ((m • P+n • Q)+Q) := by
      rw [show (m • P+n • Q)+Q=m • P+(n+1) • Q by rw [add_zsmul,one_zsmul]; abel]
      exact rep m (n+1)
    have hminus : Represents (a*b) (x m (n-1)) ((m • P+n • Q)-Q) := by
      rw [show (m • P+n • Q)-Q=m • P+(n-1) • Q by rw [sub_zsmul,one_zsmul]; abel]
      exact rep m (n-1)
    have B := degree_of_actual_point_add_sub (a*b) (mul_ne_zero ha hb)
      (m • P+n • Q) Q (x m n) (x 0 1) (x m (n+1)) (x m (n-1))
      (rep m n) (by simpa using rep 0 1) hplus hminus
    have C : D m (n+1) + D m (n-1) = 2*(D m n+D 0 1) := by unfold D; exact_mod_cast B
    omega
  exact Part56DegreeParallelogram.kloosterman_bound_of_degree_steps ha b D nn d0 d1 dπ dι row col

end
end SuperPolyChar2.Part56GenericDegreeAssembly
#print axioms SuperPolyChar2.Part56GenericDegreeAssembly.sharp_bound_of_generic_coordinates
