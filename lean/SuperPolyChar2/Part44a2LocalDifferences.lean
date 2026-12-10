import SuperPolyChar2.Part41aInvariant

/-! # Two differences of the simple-prime cubic and the two-row bin budget -/
namespace SuperPolyChar2.Part44a
open Char2Chowla.Part1

/-- Polarization of the characteristic-two cubic in two independent translations. -/
theorem second_cubic {E : Type*} [CommRing E] [CharP E 2] (y u v : E) :
    y^3+(y+u)^3+(y+v)^3+(y+u+v)^3=u*v*(u+v) := by
  have h : y^3+(y+u)^3+(y+v)^3+(y+u+v)^3-u*v*(u+v) =
      2*(2*y^3+3*y^2*(u+v)+3*y*(u^2+u*v+v^2)+u^3+v^3+u^2*v+u*v^2) := by ring
  rw [show (2:E)=0 by simpa using CharP.cast_eq_zero E 2,zero_mul] at h
  exact sub_eq_zero.mp h

/-- At a fixed non-pole coordinate, these are precisely the field operations
in the single-shift simple-prime phase. Both variable coordinates are residues. -/
def residueSign {E : Type*} [Field E] (tr : E→+ZMod 2) (d σ η y : E) : ℤ :=
  signZ2 (tr ((y+σ*d)^3/(d^2*η)))

/-- The surviving second difference is independent of y and still depends
on the pole coordinate η. On any field with two distinct nonzero directions
it attains the sign -1 for some nonzero η. -/
theorem second_difference_negative {E : Type*} [Field E] [CharP E 2] (tr : E→+ZMod 2)
    (htr : tr≠0) (d σ u v : E) (hd : d≠0) (hu : u≠0) (hv : v≠0) (huv : u+v≠0) :
    ∃ η : E, η≠0 ∧ ∀ y : E,
      residueSign tr d σ η y*residueSign tr d σ η (y+u)*
      residueSign tr d σ η (y+v)*residueSign tr d σ η (y+u+v) = -1 := by
  have ht : ∃ z, tr z≠0 := by
    by_contra! hz
    apply htr
    ext x
    exact hz x
  obtain ⟨z,hz⟩ := ht
  have hz0 : z≠0 := by rintro rfl; exact hz (map_zero _)
  have hz1 : tr z=1 := (show ∀ b:ZMod 2,b≠0→b=1 by decide) _ hz
  let η := u*v*(u+v)/(d^2*z)
  have hη : η≠0 := div_ne_zero (mul_ne_zero (mul_ne_zero hu hv) huv) (mul_ne_zero (pow_ne_zero _ hd) hz0)
  refine ⟨η,hη,fun y => ?_⟩
  have hsum : (y+σ*d)^3+(y+u+σ*d)^3+(y+v+σ*d)^3+(y+u+v+σ*d)^3 = u*v*(u+v) := by
    convert! second_cubic (y+σ*d) u v using 1
    ring
  have hq : u*v*(u+v)/(d^2*η)=z := by
    apply (div_eq_iff (mul_ne_zero (pow_ne_zero _ hd) hη)).mpr
    dsimp only [η]
    field_simp
  simp only [residueSign,←signZ2_add,←map_add,←add_div,hsum,hq,hz1,signZ2_one]

/-- If both row remainders have degree d-T and the remaining marker has
degree T, no two of the three chunks fit into a bin of capacity below m.
This is an obstruction to a universal argument using only their degrees. -/
theorem two_bin_degree_obstruction {d m T capacity : ℕ} (hm : m ≤ d) (hT : 2*T ≤ m) (hc : capacity < m) :
    capacity < (d - T)+(d - T) ∧ capacity < (d - T)+T := by omega

end SuperPolyChar2.Part44a
