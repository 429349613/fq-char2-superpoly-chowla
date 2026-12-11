import SuperPolyChar2.Part53FiniteGaussMass
import SuperPolyChar2.Part42cPrimeLargeSieve

/-! # Binary composite-modulus Gauss mass for the rational phase in the mixed arc -/
namespace SuperPolyChar2.Part53FiniteGaussBinary
open Polynomial Finset Part47c Part48b Part42c Part53FiniteGaussSupport
open Char2Chowla.Part27a1 Char2Chowla.Part25d1
open scoped Classical
noncomputable section
abbrev F := ZMod 2
local instance dFinite (d : ℕ) : Fintype (degreeLT F d) := fintypeDegreeLTK F d

private def repr {m : F[X]} (x : AdjoinRoot m) : F[X] :=
  Classical.choose (AdjoinRoot.mk_surjective x)
private theorem repr_eq {m : F[X]} (x : AdjoinRoot m) : AdjoinRoot.mk m (repr x)=x :=
  Classical.choose_spec (AdjoinRoot.mk_surjective x)

/-- The binary rational additive sign descended through the genuine
residue ring, including composite monic moduli. -/
def phase {m : F[X]} (x : AdjoinRoot m) : ℝ := primeSign m 1 (repr x)

theorem phase_mk {m : F[X]} (hm : m.Monic) (a : F[X]) :
    phase (AdjoinRoot.mk m a)=primeSign m 1 a := by
  obtain ⟨z,hz⟩ := AdjoinRoot.mk_eq_mk.mp (repr_eq (AdjoinRoot.mk m a))
  have e : repr (AdjoinRoot.mk m a)=a+m*z := by rw [←hz]; ring
  rw [phase,e,primeSign_add,primeSign_multiple hm,mul_one]

theorem phase_mul_mk {m : F[X]} (hm : m.Monic) (a b : F[X]) :
    phase (AdjoinRoot.mk m a * AdjoinRoot.mk m b)=primeSign m a b := by
  rw [←map_mul,phase_mk hm]
  simp only [primeSign,one_mul]

theorem phase_zero {m : F[X]} (hm : m.Monic) : phase (0:AdjoinRoot m)=1 := by
  rw [←map_zero (AdjoinRoot.mk m),phase_mk hm]
  simpa only [mul_zero] using primeSign_multiple hm 1 0

theorem phase_add {m : F[X]} (hm : m.Monic) (x y : AdjoinRoot m) :
    phase (x+y)=phase x*phase y := by
  obtain ⟨a,rfl⟩ := AdjoinRoot.mk_surjective x
  obtain ⟨b,rfl⟩ := AdjoinRoot.mk_surjective y
  rw [←map_add,phase_mk hm,phase_mk hm,phase_mk hm,primeSign_add]

theorem phase_detect {m : F[X]} (hm : m.Monic) (mp : 0 < m.natDegree)
    (x : AdjoinRoot m) (nx : x≠0) : ∃ z,phase (z*x)= -1 := by
  obtain ⟨a,rfl⟩ := AdjoinRoot.mk_surjective x
  have nda : ¬m∣a := fun h => nx (AdjoinRoot.mk_eq_zero.mpr h)
  have orth := residue_orthogonality hm rfl mp a
  rw [ite_eq_right nda] at orth
  by_contra! none
  have rows (u : degreeLT F m.natDegree) : primeSign m u.val a=1 := by
    have not := none (AdjoinRoot.mk m u.val)
    rw [phase_mul_mk hm] at not
    unfold primeSign at *
    unfold walshSign at *
    split_ifs at * <;> simp_all
  simp_rw [rows] at orth
  unfold SuperPolyChar2.Part39a.wAvg at orth
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at orth
  have c : (Fintype.card (degreeLT F m.natDegree):ℝ)≠0 :=
    by exact_mod_cast Fintype.card_ne_zero
  rw [div_self c] at orth
  exact one_ne_zero orth

/-- Actual normalized finite Gauss factor in characteristic two over
F2, with no assumption that the modulus is irreducible or squarefree. -/
theorem actual_binary_finite_mass {m : F[X]} [Fintype (AdjoinRoot m)] (hm : m.Monic)
    (mp : 0 < m.natDegree) (chi : PolynomialCharacter m) (prim : Primitive chi) :
    let phi := ((univ : Finset (AdjoinRoot m)).filter IsUnit).card
    (∑ x,‖transform (residueCharacter chi) (fun u => (phase u:ℂ)) x/(phi:ℂ)‖^4) =
      (Fintype.card (AdjoinRoot m):ℝ)^2/(phi:ℝ)^3 :=
  Part53FiniteGaussMass.primitive_fourth_mass hm chi prim phase
    (phase_zero hm) (phase_add hm) (phase_detect hm mp)

end
end SuperPolyChar2.Part53FiniteGaussBinary
#print axioms SuperPolyChar2.Part53FiniteGaussBinary.actual_binary_finite_mass