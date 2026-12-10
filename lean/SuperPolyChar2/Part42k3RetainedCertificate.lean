import SuperPolyChar2.Part42m4RetainedInput

/-! # Marked certificates for both leading-degree regimes on retained slopes -/

namespace SuperPolyChar2.Part42m.RetainedPair
open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open SuperPolyChar2.Part32a SuperPolyChar2.Part42k SuperPolyChar2.Part42k1
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
variable {A B r d m : ℕ} {h : K[X]} {b : Fin 2 → MonicDegK K B}

/-- A nonexceptional fibre with two prime hits realizes the certificate
used by the signed marked-axis estimate. The markers may have different degrees. -/
theorem axisCertificate (v : RetainedPair h b r) (t : Fin 2→ℕ)
    (N : Geometry m (4*r) d B r r (5*r) t)
    (hmarks : ∀ i, 5*r<t i)
    {π : K[X]} (hπ : π.Monic) (hr : π.natDegree=r) (hA : 0<A) (hm : d+m=A)
    (hcase : (A+r=2*d+1 ∧ h.natDegree<A+B) ∨ (A+r=2*d ∧ h.Monic ∧ h.natDegree=A+B+1))
    (a : MonicDegK K A)
    (hgood : ¬ badRows π h (fun i => (b i).1) (fun i => v.Z.core i*v.Z.root i)
      (fun i => v.Z.core i*v.Z.reduced i) (t 0) (5*r) a.1)
    (p : Fin 2→K[X]) (hp : ∀ i,p i∈monicIrredFinsetK K (t i))
    (hits : ∀ i,p i ∣ (b i).1*axisD π a.1+axisD π ((b i).1*h)) :
    Nonempty (AxisCertificate m (4*r) π a.1 v.Z p) := by
  have hbt : B<t 0 := by have := N.primeLarge 0;omega
  obtain ⟨ha,hs,hother⟩ := v.axis_fields_of_not_badRows π a.1 (p 0) (hp 0) hbt (hits 0) hgood
  have hshape := v.shape hπ hr hA hcase a
  have hmpos : 0 < m := by have := N.frozen;have := N.gapPos;omega
  have hheight : r+(m-1)≤d := by rcases hcase with ⟨ho,_⟩|⟨he,_,_⟩ <;> omega
  exact certificate N hπ hr v.Z p hp (fun i => by rw [v.b_eq,v.h_eq];exact hits i) v.gm v.gdeg
    (fun i => by rw [v.b_eq];exact (b i).2.1.ne_zero)
    (fun i => by rw [v.b_eq,(b i).2.2]) v.slope_degree
    (fun i => (hshape i).1) (fun i => (hshape i).2) hheight ha hs hother hmarks

end SuperPolyChar2.Part42m.RetainedPair
