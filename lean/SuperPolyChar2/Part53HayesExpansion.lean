import SuperPolyChar2.Part53HayesSurvivors

/-! # Exact infinity Gauss expansion into the fixed low representatives -/
namespace SuperPolyChar2.Part53HayesExpansion
open Polynomial Finset Part53HayesUnits Part53HayesPhase Part53HayesCoset
open Part53HayesSurvivors
open scoped Classical
noncomputable section
variable {K : Type*} [Field K]

def polynomialRep {k : ℕ} (u : oneUnits (K:=K) k) : K[X] :=
  Classical.choose (AdjoinRoot.mk_surjective (u.val:Trunc K k))

theorem polynomialRep_spec {k : ℕ} (u : oneUnits (K:=K) k) :
    AdjoinRoot.mk (powerMod (K:=K) k) (polynomialRep u) = (u.val:Trunc K k) :=
  Classical.choose_spec (AdjoinRoot.mk_surjective (u.val:Trunc K k))

def phase {k : ℕ} (psi : K→ℂ) (beta : ℕ→K) (u : oneUnits (K:=K) k) : ℂ :=
  psi (linearDigits k beta (polynomialRep u))

theorem phase_ofPoly {k : ℕ} (psi : K→ℂ) (beta : ℕ→K) (P : K[X]) (P1 : P.coeff 0=1) :
    phase psi beta (ofPoly k P P1)=psi (linearDigits k beta P) := by
  unfold phase
  rw [linearDigits_congr beta ((polynomialRep_spec (ofPoly k P P1)).trans (ofPoly_coe k P P1))]

theorem pack_mul {b k : ℕ} (b0 : 0<b) (z : Low K b × High K b k) :
    pack b0 z=ofPoly k z.1.val z.1.property.2 * highUnit k b b0 z.2.val := by
  apply Subtype.ext
  apply Units.ext
  change ((pack b0 z).val:Trunc K k) =
    ((ofPoly k z.1.val z.1.property.2).val:Trunc K k) * ((highUnit k b b0 z.2.val).val:Trunc K k)
  simp only [pack,highUnit,ofPoly_coe,map_mul]

private theorem digit_add (k : ℕ) (beta : ℕ→K) (P Q : K[X]) :
    linearDigits k beta (P+Q)=linearDigits k beta P+linearDigits k beta Q := by
  simp only [linearDigits,coeff_add,mul_add,sum_add_distrib]

/-- Reindex the actual 1-unit character sum by the polynomial low--high
equivalence. It applies to the character or its conjugate, supplied as
the monoid hom chi. -/
theorem exact_expansion {b k : ℕ} (b0 : 0<b) (bk : b≤k)
    [Fintype (oneUnits (K:=K) k)] [Fintype (Low K b)] [Fintype (High K b k)]
    (psi : K→ℂ) (padd : ∀ x y,psi (x+y)=psi x*psi y)
    (chi : oneUnits (K:=K) k→*ℂ) (beta : ℕ→K) :
    (∑ u,phase psi beta u * chi u) =
      ∑ P : Low K b, psi (linearDigits k beta P.val)*chi (ofPoly k P.val P.property.2) *
        (∑ U : High K b k, psi (linearDigits k beta (P.val*X^b*U.val))*chi (highUnit k b b0 U.val)) := by
  classical
  let e := low_high_equiv (K:=K) b0 bk
  let f := fun u => phase psi beta u * chi u
  have reindex : (∑ u,f u) = ∑ z : Low K b × High K b k,f (pack b0 z) :=
    (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
  change (∑ u,f u)=_
  rw [reindex,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro P _
  rw [mul_sum]
  apply sum_congr rfl
  intro U _
  dsimp only [f]
  have E : phase psi beta (pack b0 (P,U)) =
      psi (linearDigits k beta P.val)*psi (linearDigits k beta (P.val*X^b*U.val)) := by
    unfold pack
    rw [phase_ofPoly,mul_add,mul_one,←mul_assoc,digit_add,padd]
  rw [E,pack_mul,map_mul]
  ring

end
end SuperPolyChar2.Part53HayesExpansion
#print axioms SuperPolyChar2.Part53HayesExpansion.exact_expansion