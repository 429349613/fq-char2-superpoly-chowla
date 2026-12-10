import SuperPolyChar2.Part42k3RetainedCertificate

/-! # Necessary degree budget for the common-marker two-axis estimate -/

namespace SuperPolyChar2.Part44z
open Polynomial Char2Chowla.Part27a1
open Part32a Part34 Part42m Part42k1
open scoped Classical

/-- The row remainder fits in one bin, and the squared two-axis
coefficient estimate fits in the short side. Keeping the margins in both
inequalities gives a necessary condition on the bandwidth. -/
theorem common_marker_budget {A B d m t r J L : ℕ}
    (hpar : A+r≤2*d+1) (hbox : d+m=A) (hrow : d+B+J ≤ m+t)
    (hsieve : (2*d-A)+2*(2*t-d)+L≤B) :
    4*B+4*J+4*r+L≤A+B+4 := by omega

/-- Any positive radius and positive bin margin force the strict quarter
bound in this implementation, even if no degree restriction on prime
invertibility is entered into the derivation. -/
theorem common_marker_strict_quarter {A B d m t r J G H L : ℕ}
    (N : Geometry m J d B r G H (fun _=> t)) (hr : 0<r)
    (hpar : A+r≤2*d+1) (hbox : d+m=A)
    (hsieve : (2*d-A)+2*(2*t-d)+L≤B) : 4*B<A+B := by
  have hv := common_marker_budget hpar hbox (N.rowGap 0) hsieve
  have hj := N.gapPos
  omega

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- A marker on a retained row can have degree below the slope degree.
Avoiding the bounded gcd, square root and axis is sufficient for it to be
a unit in both the original slope and the primitive affine coefficient. -/
theorem hit_avoids_slope {r B : ℕ} {h π a P : K[X]} {b : Fin 2 → MonicDegK K B}
    (v : RetainedPair h b r) (i : Fin 2) (hπ : π≠0) (hp : Irreducible P)
    (hbig : max r π.natDegree<P.natDegree)
    (hit : P∣(b i).1*axisD π a+axisD π ((b i).1*h)) :
    ¬P∣(b i).1 ∧ ¬P∣π*(v.Z.core i*v.Z.root i) := by
  have ng : ¬P∣v.Z.g i := fun hv => not_lt_of_ge (natDegree_le_of_dvd hv (v.gm i).ne_zero)
    (((v.gdeg i).trans (Nat.le_max_left ..)).trans_lt hbig)
  have nr : ¬P∣v.Z.root i := fun hv => not_lt_of_ge (natDegree_le_of_dvd hv (v.rootm i).ne_zero)
    (((v.rootdeg i).trans (Nat.le_max_left ..)).trans_lt hbig)
  have nπ : ¬P∣π := fun hv => not_lt_of_ge (natDegree_le_of_dvd hv hπ) ((Nat.le_max_right ..).trans_lt hbig)
  have hz : P ∣ v.Z.b i*axisD π a + axisD π (v.Z.b i*v.Z.h i) := by
    simpa only [v.b_eq,v.h_eq] using hit
  rw [clear_original_hit] at hz
  have hpr := (hp.prime.dvd_or_dvd hz).resolve_left (fun h => (hp.prime.dvd_or_dvd h).elim ng nr)
  have prim : P ∣ (v.Z.core i*v.Z.root i)*axisD π a+axisD π (v.Z.core i*v.Z.reduced i) := by
    simpa only [actualF,axisD_dil] using hpr
  have nu : ¬P∣v.Z.core i*v.Z.root i := by
    intro hsr
    have hi : P ∣ axisD π (v.Z.core i*v.Z.reduced i) :=
      (dvd_add_right (dvd_mul_of_dvd_left hsr (axisD π a))).mp prim
    have hall := common_slope_conductor_dvd (v.Z.sqfree i) (v.Z.coprime i).of_mul_left_left hsr hi
    exact (hp.prime.dvd_or_dvd hall).elim nπ nr
  constructor
  · intro hb
    rw [←v.b_eq i,v.Z.b_eq i,show v.Z.core i*v.Z.root i^2=(v.Z.core i*v.Z.root i)*v.Z.root i by ring] at hb
    exact (hp.prime.dvd_or_dvd ((hp.prime.dvd_or_dvd hb).resolve_left ng)).elim nu nr
  · exact fun h => (hp.prime.dvd_or_dvd h).elim nπ nu

end SuperPolyChar2.Part44z
