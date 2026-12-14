import SuperPolyChar2.Part63ReciprocalAlgebra
import SuperPolyChar2.Part63MovingWitnessExclusion

/-! Separate low-diagonal and long-axis witness selections, and the exact
moving-target integer budget from the S85 Q3b truncation. -/

namespace SuperPolyChar2.Part63

open Polynomial Finset
open scoped Classical
noncomputable section

variable {K : Type*} [Field K]

/-- S85 P3: the reference probability and the actual witness set use this
same h-independent filter. -/
def lowDiagonalWitnessSet (S : Finset K[X]) (D M : K[X]) : Finset K[X] :=
  S.filter (fun P => ¬ P ∣ D*M)

/-- S85 P2: the separate long-axis exclusion does include the target. -/
def longAxisWitnessSet (S : Finset K[X]) (D M h : K[X]) : Finset K[X] :=
  (lowDiagonalWitnessSet S D M).filter (fun P => ¬ P ∣ h)

theorem mem_lowDiagonalWitnessSet {S : Finset K[X]} {D M P : K[X]} :
    P ∈ lowDiagonalWitnessSet S D M ↔ P ∈ S ∧ ¬ P ∣ D*M := by
  rw [lowDiagonalWitnessSet, mem_filter]

theorem mem_longAxisWitnessSet {S : Finset K[X]} {D M h P : K[X]} :
    P ∈ longAxisWitnessSet S D M h ↔ P ∈ S ∧ ¬ P ∣ D*M ∧ ¬ P ∣ h := by
  rw [longAxisWitnessSet, mem_filter, mem_lowDiagonalWitnessSet, and_assoc]

theorem lowDiagonalWitnessExists (S : Finset K[X]) (D M : K[X]) (r : ℕ)
    (hDM : D * M ≠ 0) (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P ∧ P.natDegree = r)
    (hlarge : (D*M).natDegree < S.card * r) :
    (lowDiagonalWitnessSet S D M).Nonempty := by
  obtain ⟨P,hP,hd⟩ := witnessExistsAvoidingTarget S (D*M) r hDM hS hlarge
  exact ⟨P,mem_lowDiagonalWitnessSet.mpr ⟨hP,hd⟩⟩

/-- The +2 is an explicit allowance for integer endpoint slack, not an
asymptotic error. A negative untruncated completion length costs zero. -/
theorem moving_corner_truncation_budget {i j n t g : ℕ}
    (hi : 1000*i ≤ 501*n) (hj : 1000*j ≤ 501*n)
    (ht : 2000*t ≤ n) (hg : g ≤ i+j+t-n+2) :
    400*g ≤ n+800 := by omega

theorem moving_reciprocal_corner_budget {u v j n t g : ℕ} (hn : 100 ≤ n)
    (hi : 499*n ≤ 1000*(u+v)) (hi' : 1000*(u+v) ≤ 501*n)
    (hj : 499*n ≤ 1000*j) (hj' : 1000*j ≤ 501*n)
    (hu : u+v ≤ 4*u) (hv : u+v ≤ 4*v)
    (ht : 2000*t ≤ n) (hg : g ≤ u+v+j+t-n+2) :
    25*j+3*n ≤ 25*(v+2*u) ∧ 3*n ≤ 25*v ∧ v+g < j ∧ u+g < j :=
  reciprocal_corner_budget hn hi hi' hj hj' hu hv
    (moving_corner_truncation_budget hi' hj' ht hg)

end
end SuperPolyChar2.Part63