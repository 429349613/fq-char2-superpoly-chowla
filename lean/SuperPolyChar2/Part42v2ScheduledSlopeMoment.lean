import SuperPolyChar2.Part42vRawSlopeGeometry
import SuperPolyChar2.Part42k4RetainedMoment
import SuperPolyChar2.Part42q8RetainedWide
import SuperPolyChar2.Part42p3SignedError

/-! # Exponentially small signed prime moments of the actual retained slopes -/

namespace SuperPolyChar2.Part42v
open Finset Polynomial Filter Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part39a Part32a Part37k Part42j Part42k Part42m Part42p Part42q
open scoped Classical Topology
private abbrev F := ZMod 2
noncomputable local instance scheduledMobiusMonic (n : ℕ) : Fintype (MonicDegK F n) := fintypeMonicDegK F n

set_option maxHeartbeats 1000000 in
/-- The pointwise arithmetic input to the wide-band witness variance, for
all retained pairs and all nondegenerate axes in either height regime. -/
theorem retained_wide_mobius (S : ℕ) (hS : 40000≤S) : RetainedWide muK S := by
  obtain ⟨u,hu,herr⟩ := signed_error_eventually S hS
  refine ⟨100,u,by norm_num,hu,3,?_⟩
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
  have hu := reduced_axis_units P (π:=i.1) (show ¬i.1∣(bs 0).1*(bs 1).1 from hunit)
  have he := retained_signed_pair bs P H.geom hπ hir hdeg H.longPos H.split H.axisFit H.markFit
    H.boxSize H.shortPos H.squareFit (scheduled_height hS hlarge hgap hh) hdet hu
  have dh : h.natDegree≤n := by rcases hh with ⟨_,hdegree,hs⟩ | ⟨_,hs,_⟩ <;> omega
  have dD : D≤r+3*B+n := raw_cross_degree hdeg dh bs
  have hd : d≤n := by have := H.split;omega
  have hpar : A+r≤2*d+1 := by dsimp [d];omega
  have hrt : r≤t := by have := H.squareFit;omega
  have hrate := hn A B d r t (4*r) D hlo hhi (by omega) (by omega) hd hpar hlin
    (by omega) hrt dD
  change |wAvg (fun a : MonicDegK F A => (primeWitness t i.1 b.1 h (axisD i.1 a.1) * primeWitness t i.1 c.1 h (axisD i.1 a.1))*
      ((muK (b.1*a.1+h):ℝ)*(muK (c.1*a.1+h):ℝ)))|≤_
  exact he.trans hrate

end SuperPolyChar2.Part42v
