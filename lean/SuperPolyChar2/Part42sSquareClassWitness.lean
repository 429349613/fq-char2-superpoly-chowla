import SuperPolyChar2.Part42iWitnessSize
import SuperPolyChar2.Part37eLiouvilleTransfer

/-! # Exact transport of prime witnesses through Liouville square-divisor classes -/
namespace SuperPolyChar2.Part42s
open Finset Polynomial Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part32a Part34 Part39a Part36b2b
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- An arbitrary square divisor is detected in both Frobenius coordinates,
including composite divisors with multiplicities. -/
theorem square_dvd_coordinates (d U D : K[X]) :
    d^2∣U^2+X*D^2 ↔ d∣U ∧ d∣D := by
  constructor
  · rintro ⟨H,hH⟩
    have he : U^2+X*D^2=(d*split0K H)^2+X*(d*split1K H)^2 := by
      calc _ = d^2*H := hH
           _ = d^2*((split0K H)^2+X*(split1K H)^2) := congrArg (fun x => d^2*x) (frobenius_split_exists_K H)
           _ = _ := by ring
    obtain ⟨hU,hD⟩ := frobenius_split_unique_K he
    exact ⟨⟨_,hU⟩,⟨_,hD⟩⟩
  · rintro ⟨hU,hD⟩
    exact dvd_add (pow_dvd_pow_of_dvd hU 2) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hD 2) _)

omit [Fintype K] [CharP K 2] in
/-- A compatible residue class restores an affine row after exact division
by its selected square, with an explicitly dilated slope. -/
theorem square_class_quotient {e z d L s a₀ H : K[X]} (hd : d.Monic) (hL : L=d*s)
    (hoff : e*a₀+z=d^2*H) (G : K[X]) :
    (e*(a₀+L^2*G)+z)/ₘ(d^2)=(e*s^2)*G+H := by
  rw [show e*(a₀+L^2*G)+z=d^2*((e*s^2)*G+H) by rw [hL];linear_combination hoff,
    mul_divByMonic_cancel_left _ (hd.pow _)]

omit [Fintype K] [CharP K 2] in
/-- No new common divisor can come from the original primitive slope.
The complete new gcd is a divisor of the complementary square. -/
theorem common_dvd_complement {e z d s a₀ H g : K[X]} (hc : IsCoprime e z)
    (hoff : e*a₀+z=d^2*H) (hgb : g∣e*s^2) (hgh : g∣H) : g∣s^2 := by
  have hcop : IsCoprime e (e*a₀+z) := by simpa [IsCoprime.mul_add_right_right_iff] using hc
  rw [hoff] at hcop
  have heH := (IsCoprime.mul_right_iff.mp hcop).2
  exact (heH.symm.of_isCoprime_of_dvd_left hgh).dvd_of_dvd_mul_left hgb

/-- The original and new prime-marker tests agree after clearing only
the stripped gcd, the selected square root and its complementary factor. -/
theorem square_class_axis_identity {b h g e z d L s a₀ H : K[X]}
    (hb : b=g*e) (hh : h=g*z) (hL : L=d*s) (hoff : e*a₀+z=d^2*H)
    (π G : K[X]) :
    (g*d)*axisD π ((e*s^2)*((e*s^2)*G+H)) =
      s*axisD π (b*(b*(a₀+L^2*G)+h)) := by
  rw [←axisD_mul_sq,←axisD_mul_sq]
  congr 1
  rw [hb,hh,hL]
  linear_combination -g^2*e*s^2*hoff

theorem square_class_preserves_marker {b h g e z d L s a₀ H P : K[X]}
    (hb : b=g*e) (hh : h=g*z) (hL : L=d*s) (hoff : e*a₀+z=d^2*H)
    (hP : Irreducible P) (hg : ¬P∣g) (hd : ¬P∣d) (hs : ¬P∣s) (π G : K[X]) :
    P∣axisD π (b*(b*(a₀+L^2*G)+h)) ↔ P∣axisD π ((e*s^2)*((e*s^2)*G+H)) := by
  have he := square_class_axis_identity hb hh hL hoff π G
  have hgd : ¬P∣g*d := fun h => (hP.prime.dvd_mul.mp h).elim hg hd
  constructor
  · intro hv
    exact (hP.prime.dvd_mul.mp (he.symm ▸ dvd_mul_of_dvd_right hv s)).resolve_left hgd
  · intro hv
    exact (hP.prime.dvd_mul.mp (he ▸ dvd_mul_of_dvd_right hv (g*d))).resolve_left hs

omit [Fintype K] [CharP K 2] in
/-- Entire truncated rows along a fixed Frobenius fibre, divided by an
arbitrary compatible monic square. -/
theorem square_class_fibre_quotient {U c D d D' U' L s x₀ : K[X]} (hd : d.Monic)
    (hD : D=d*D') (hU : U+c*x₀=d*U') (hL : L=d*s) (x : K[X]) :
    ((U+c*(x₀+L*x))^2+X*D^2)/ₘ(d^2)=(U'+c*s*x)^2+X*D'^2 := by
  have he : U+c*(x₀+L*x)=d*(U'+c*s*x) := by rw [hL];linear_combination hU
  rw [he,hD,show (d*(U'+c*s*x))^2+X*(d*D')^2=d^2*((U'+c*s*x)^2+X*D'^2) by ring,
    mul_divByMonic_cancel_left _ (hd.pow _)]

end SuperPolyChar2.Part42s
