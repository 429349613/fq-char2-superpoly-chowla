import SuperPolyChar2.Part42z5NarrowHeadAssembly
import SuperPolyChar2.Part42s4MarkedLambdaFibre

/-! # Binary Liouville Type II on the entire fixed-slope narrow band -/
namespace SuperPolyChar2.Part42z
open Polynomial Filter Char2Chowla.Part27a1
open Part39a Part40d Part42k Part42q Part42r
open scoped Classical Topology

theorem narrow_liouville_pairs (S : ℕ) (hS : 40000≤S) :
    NarrowPairEstimateFor lambdaK 5324 S := by
  apply narrow_lambda_pairs_of_terminal S hS
  intro m r j π a Z p cert hi hπs hr hj ht
  have he := Part42s.marked_lambdaHead_fibre cert hi hπs hr hj ht
  simpa only [show qK F=2 by decide,Nat.cast_ofNat,headProduct] using he

theorem narrow_liouville_squared (S : ℕ) (hS : 40000≤S) :
    SquaredBranch lambdaK binaryHeight S (fun n B => 20*B≤n) := by
  apply narrow_squared_for lambdaK _ 5324 (by norm_num) S hS (narrow_liouville_pairs S hS)
  intro x
  unfold lambdaK
  split_ifs <;> simp [abs_pow]

theorem narrow_liouville (S : ℕ) (hS : 40000≤S) :
    NormBranch lambdaK binaryHeight S (fun n B => 20*B≤n) :=
  normBranch_of_squared (narrow_liouville_squared S hS)

/-- Arbitrary bounded complex weights on all monic slopes. Both the
lower shifts and the monic targets one degree above the products are uniform. -/
theorem narrow_liouville_typeII :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ A B : ℕ, 1≤B → 20*B≤n →
      ∀ α β : F[X]→ℂ, (∀ x, ‖α x‖≤1) → (∀ x, ‖β x‖≤1) →
      let R := (2:ℝ)^(-(B:ℝ)/2)+(2:ℝ)^(-c*n)
      (A+B=n → ∀ h : F[X], h≠0 → h.natDegree<A+B → ‖weightedShift lambdaK h A B α β‖≤R) ∧
      (A+B+1=n → ∀ N : MonicDegK F n, ‖weightedShift lambdaK N.1 A B α β‖≤R) := by
  obtain ⟨c,hc,H⟩ := narrow_liouville 40000 (by decide)
  refine ⟨c,hc,?_⟩
  filter_upwards [H] with n hn A B hB hs α β hα hβ R
  have hfrac : 2000*n≤40000*(n-4*B) := by omega
  constructor
  · intro he h hz hd
    simpa only [show qK F=2 by decide,Nat.cast_ofNat,R] using
      hn A B hB he.le (by omega) hfrac hs h (Or.inl ⟨hz,hd,he⟩) α β hα hβ
  · intro he N
    simpa only [show qK F=2 by decide,Nat.cast_ofNat,R] using
      hn A B hB (by omega) he.ge hfrac hs N.1 (Or.inr ⟨N.2.1,N.2.2,he⟩) α β hα hβ

end SuperPolyChar2.Part42z
