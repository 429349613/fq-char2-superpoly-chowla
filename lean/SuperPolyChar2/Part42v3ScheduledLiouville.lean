import SuperPolyChar2.Part42vRawSlopeGeometry
import SuperPolyChar2.Part42s4MarkedLambdaFibre
import SuperPolyChar2.Part42s6LambdaRetainedMoment
import SuperPolyChar2.Part42q8RetainedWide
import SuperPolyChar2.Part42s7LambdaError

/-! # Signed Liouville moments at the original retained wide-band slopes -/

namespace SuperPolyChar2.Part42v
open Finset Polynomial Filter Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part32a Part37k Part39a Part42j Part42k Part42m Part42p Part42q Part42s
open scoped Classical Topology
private abbrev F := ZMod 2
noncomputable local instance liouvilleSampleFintype (n : ℕ) : Fintype (MonicDegK F n) := fintypeMonicDegK F n

noncomputable local instance liouvilleFibreFintype (n : ℕ) : Fintype (degreeLT F n) := fintypeDegreeLTK F n

set_option maxHeartbeats 750000 in
/-- The sign of the original Liouville pair is retained when both
square-divisor heads are integrated against the actual two prime markers. -/
theorem retained_lambda_at_axis {A B r m d t j : ℕ} {h : F[X]}
    {π : Axis r} (b c : MonicDegK F B) (N : WideGeometry A B r d m t)
    (v : RetainedPair h ![b,c] r)
    (hA : 4≤A) (hB : 2*B+2≤A) (hj : j≤r)
    (hc : (A+r=2*d+1 ∧ h.natDegree<A+B) ∨ (A+r=2*d ∧ h.Monic ∧ h.natDegree=A+B+1))
    (hu : ¬π.1∣b.1*c.1) (hd : c.1*axisD π.1 (b.1*h)+b.1*axisD π.1 (c.1*h)≠0) :
    let M := (((d+B)/t:ℕ):ℝ)^2
    let D := (c.1*axisD π.1 (b.1*h)+b.1*axisD π.1 (c.1*h)).natDegree
    markedPair (A:=A) t lambdaK h π b c ≤
      4*M*(2*((2:ℝ)^j)⁻¹ + 2*(2:ℝ)^(((A+B+1)/2:ℕ):ℝ)/(2:ℝ)^A) +
      ((2*(2:ℝ)^j)^2*(2*Real.exp (-(Real.log 2)*(r:ℝ)/2048)))*M +
      M*((((D/t:ℕ):ℝ))*((2:ℝ)^t)⁻¹+2*(squarefullError F d B r+((2:ℝ)^r)⁻¹)) := by
  let bs : Fin 2 → MonicDegK F B := ![b,c]
  intro M D
  obtain ⟨hπ,hir,dπ⟩ := mem_monicIrredFinsetK_iff.mp π.2
  have units := reduced_axis_units v (π:=π.1) (show ¬π.1∣(bs 0).1*(bs 1).1 from hu)
  have raw (k : Fin 2) : ¬π.1∣v.Z.core k := fun h => units k (dvd_mul_of_dvd_left h _)
  let η := (2*(2:ℝ)^j)^2*(2*Real.exp (-(Real.log 2)*(r:ℝ)/2048))
  have hav := retained_lambda_moment (j:=j) v (fun _ => t) N.geom (fun _ => N.squareFit)
    hπ hir dπ hA hB N.split N.axisFit N.markFit N.shortFit hc hd hu (η:=η)
    (by dsimp [η]; positivity) (fun a p hp C => by
      have hf := marked_lambdaHead_fibre C hir raw N.axisPos (by omega : 2*j+r≤4*r)
        (fun k => by have ht := (mem_monicIrredFinsetK_iff.mp (hp k)).2.2
                     have := N.squareFit
                     omega)
      simpa only [show qK F=2 by decide,Nat.cast_ofNat] using hf)
  dsimp only at hav
  change |wAvg (fun a : MonicDegK F A => (primeWitness t π.1 b.1 h (axisD π.1 a.1) *
    primeWitness t π.1 c.1 h (axisD π.1 a.1))*((lambdaK (b.1*a.1+h):ℝ)*(lambdaK (c.1*a.1+h):ℝ)))|≤_
  simpa only [M,D,η,Fin.prod_univ_two,sq,Matrix.cons_val_zero,Matrix.cons_val_one] using hav

set_option maxHeartbeats 1000000 in
/-- The pointwise arithmetic input to the wide-band witness variance, for
all retained pairs and all nondegenerate axes in either height regime. -/
theorem retained_wide_liouville (S : ℕ) (hS : 40000≤S) : RetainedWide lambdaK S := by
  obtain ⟨u,hu,herr⟩ := lambda_signed_error_eventually S hS
  refine ⟨500,u,by norm_num,hu,3,?_⟩
  filter_upwards [herr,eventually_ge_atTop (2*S)] with n hn hlarge A B _hB hlo hhi hgap hwide h hh p r t b c _hbc hb hc i hunit hdet
  let d := (A+r)/2
  let m := A-d
  let D := (c.1*axisD i.1 (b.1*h)+b.1*axisD i.1 (c.1*h)).natDegree
  let bs : Fin 2 → MonicDegK F B := ![b,c]
  obtain ⟨hr,_,hlin,hsmall,hspare⟩ := Part42f.radius_spec p hS hlarge hgap
  change 1≤r at hr
  change n≤2*S*r at hlin
  change 20000*r≤n at hsmall
  change 4*B+1000*r≤n at hspare
  have Jle : n/(2*S)≤r := Nat.div_le_of_le_mul (by simpa only [Nat.mul_comm r (2*S)] using hlin)
  have hkeep (j : Fin 2) : ¬exceptSlope h (n/(2*S)) (bs j).1 := by
    fin_cases j
    · exact hb
    · exact hc
  obtain ⟨P⟩ := retained_at_radius h bs Jle hkeep
  have H : WideGeometry A B r d m t := wide_geometry_data hr hsmall hhi hlo hspare hwide
  obtain ⟨hπ,hir,hdeg⟩ := mem_monicIrredFinsetK_iff.mp i.2
  have he := retained_lambda_at_axis (j:=r/100000) b c H P (by omega) (by omega) (Nat.div_le_self ..)
    (scheduled_height hS hlarge hgap hh) hunit hdet
  have dh : h.natDegree≤n := by rcases hh with ⟨_,hdegree,hs⟩ | ⟨_,hs,_⟩ <;> omega
  have dD : D≤r+3*B+n := raw_cross_degree hdeg dh bs
  have hd : d≤n := by have := H.split;omega
  have hpar : A+r≤2*d+1 := by dsimp [d];omega
  have hrt : r≤t := by have := H.squareFit;omega
  have hrate := hn A B d r t D hlo hhi (by omega) (by omega) hd hpar hlin hrt dD (by omega)
  apply he.trans
  simpa only [sq] using hrate

end SuperPolyChar2.Part42v
