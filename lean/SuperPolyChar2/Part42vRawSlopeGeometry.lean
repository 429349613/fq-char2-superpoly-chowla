import SuperPolyChar2.Part42m4RetainedInput
import SuperPolyChar2.Part42k1AxisCertificate
import SuperPolyChar2.Part42q4BilinearBandwidth

/-! # Numerical and arithmetic data on retained pairs in the quarter band -/

namespace SuperPolyChar2.Part42v
open Finset Polynomial
open Char2Chowla.Part27a1 Char2Chowla.Part27a3A Char2Chowla.Part27b1A Char2Chowla.Part27b2A
open Part32a Part37k Part39j Part42k1 Part42m
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

omit [Fintype K] [CharP K 2] in
/-- Increasing the cutoff preserves every retained slope. -/
theorem retain_of_le {h b : K[X]} {J r : ℕ} (hle : J≤r) (hg : ¬exceptSlope h J b) :
    ¬exceptSlope h r b := by
  rintro (hdeg | ⟨z,hm,hd,dv⟩)
  · exact hg (Or.inl (hle.trans_lt hdeg))
  · exact hg (Or.inr ⟨z,hm,hle.trans_lt hd,dv⟩)

omit [Fintype K] [CharP K 2] in
/-- The slope cutoff used in the probability bound is weak enough to
produce the retained data at the radius used by both conductor estimates. -/
theorem retained_at_radius {B r J : ℕ} (h : K[X]) (b : Fin 2 → MonicDegK K B)
    (hle : J≤r) (hg : ∀ i, ¬exceptSlope h J (b i).1) : Nonempty (RetainedPair h b r) :=
  exists_retained_pair h b r (fun i => retain_of_le hle (hg i))

omit [Fintype K] [CharP K 2] in
theorem reduced_axis_units {B r : ℕ} {h π : K[X]} {b : Fin 2 → MonicDegK K B}
    (P : RetainedPair h b r) (hπ : ¬π∣(b 0).1*(b 1).1) (i : Fin 2) :
    ¬π∣P.Z.core i*P.Z.root i := by
  intro hit
  have hc : P.Z.core i*P.Z.root i∣(b i).1 :=
    ⟨P.Z.g i*P.Z.root i, by rw [←P.b_eq i,P.Z.b_eq i];ring⟩
  have raw := hit.trans hc
  fin_cases i
  · exact hπ (dvd_mul_of_dvd_left raw _)
  · exact hπ (dvd_mul_of_dvd_right raw _)

/-- All numerical fields for the squarefull estimates, marker inequalities,
monic box and the two-row terminal at the common marker degree. -/
structure WideGeometry (A B r d m t : ℕ) : Prop where
  geom : Geometry m (4*r) d B r r (5*r) (fun _ => t)
  split : d+m=A
  longPos : 0<A
  axisPos : 0<r
  projPos : 0<d
  axisFit : r≤d
  shortFit : B≤d
  markFit : t≤d
  markPos : 0<t
  squareFit : 5*r<t
  shortMark : B<t
  axisBox : r+2*m≤A+1
  shiftBox : r+(m-1)≤d
  boxSize : A≤4*t
  shortPos : 1≤B

/-- The projected degree and physical dimension are the same for both
choices of parity. The affine height only selects the axis radius. -/
theorem wide_geometry_data {A B n r : ℕ} (hr : 1≤r) (hs : 20000*r≤n)
    (hlo : n≤A+B+1) (hhi : A+B≤n) (hgap : 4*B+1000*r≤n) (hwide : n≤20*B) :
    let d := (A+r)/2
    let m := A-d
    let t := max ((A+3)/4) (B+160*r)
    WideGeometry A B r d m t := by
  intro d m t
  have hd : 2*d≤A+r ∧ A+r≤2*d+1 := by dsimp [d];omega
  have hsp : d+m=A := by dsimp [d,m];omega
  have cap : freezeCap r (5*r)≤100*r := by dsimp [freezeCap];omega
  have geom := wide_geometry hr hs hlo hhi hgap hwide hd hsp cap
  refine ⟨geom,hsp,?_,hr,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    (try dsimp [d,m,t]) <;> omega

/-- Translate the arithmetic height range to the two alternatives for
which the primitive conductor is monic of the controlled odd height. -/
theorem scheduled_height {A B n S : ℕ} {h : (ZMod 2)[X]} (hS : 40000≤S) (hn : 2*S≤n)
    (hgap : 2000*n≤S*(n-4*B)) (hh : Part42q.binaryHeight n A B h) :
    let p := if h.natDegree=A+B+1 then A else A+1
    let r := Part42f.parityRadius S n p
    let d := (A+r)/2
    (A+r=2*d+1 ∧ h.natDegree<A+B) ∨ (A+r=2*d ∧ h.Monic ∧ h.natDegree=A+B+1) := by
  intro p r d
  have hp := (Part42f.radius_spec p hS hn hgap).2.1
  change r%2=p%2 at hp
  rcases hh with ⟨_,hlo,_⟩ | ⟨hm,hs,ht⟩
  · have e : p=A+1 := by simp [p,show h.natDegree≠A+B+1 by omega]
    rw [e] at hp
    exact Or.inl ⟨by dsimp [d];omega,hlo⟩
  · have e : p=A := by simp [p,hs,ht]
    rw [e] at hp
    exact Or.inr ⟨by dsimp [d];omega,hm,by omega⟩

/-- A degree bound on the actual cross determinant, uniform in the moving shift. -/
theorem raw_cross_degree {B r n : ℕ} {π h : K[X]} (hπ : π.natDegree=r) (hh : h.natDegree≤n)
    (b : Fin 2 → MonicDegK K B) :
    ((b 1).1*axisD π ((b 0).1*h)+(b 0).1*axisD π ((b 1).1*h)).natDegree ≤ r+3*B+n := by
  have hbd (i : Fin 2) : (axisD π ((b i).1*h)).natDegree ≤ r+B+n :=
    (Part32c.axisD_natDegree_le hπ.le (Polynomial.natDegree_mul_le (p:=(b i).1) (q:=h))).trans
      (by rw [(b i).2.2];omega)
  apply (Polynomial.natDegree_add_le ..).trans
  apply max_le <;> apply Polynomial.natDegree_mul_le.trans
  · rw [(b 1).2.2]; have := hbd 0;omega
  · rw [(b 0).2.2]; have := hbd 1;omega

end SuperPolyChar2.Part42v
