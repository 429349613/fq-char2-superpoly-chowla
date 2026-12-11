import SuperPolyChar2.Part53HayesExpansion
import Char2Chowla.Part21a1RestrictedBoxAndCompletion

/-! # Coordinate models of the actual low and high polynomial factors -/
namespace SuperPolyChar2.Part53HayesCoordinates
open Polynomial Part53HayesCoset Part53HayesUnits
open Char2Chowla.Part27a1
open scoped Classical
noncomputable section
variable {K : Type*} [Field K]

/-- The high polynomial is exactly the free digit space, with the
constant coefficient included. -/
def highDegree {b k : ℕ} (bk : b≤k) : High K b k ≃ degreeLT K (k-b+1) := by
  have e (U : K[X]) : U.natDegree+b≤k ↔ U∈degreeLT K (k-b+1) := by
    rw [mem_degreeLT]
    by_cases uz : U=0
    · rw [uz,natDegree_zero,zero_add,degree_zero]
      simp [bk]
    · rw [degree_eq_natDegree uz]
      constructor
      · intro h
        have G : U.natDegree < k-b+1 := by omega
        exact_mod_cast G
      · intro h
        have G : U.natDegree < k-b+1 := by exact_mod_cast h
        omega
  exact Equiv.subtypeEquivRight e

def highDigits {b k : ℕ} (bk : b≤k) : High K b k ≃ (Fin (k-b+1) → K) :=
  (highDegree bk).trans (degreeLTEquivFun K _)

private def lowDegree {b : ℕ} (_b0 : 0<b) :
    Low (ZMod 2) b ≃ {P : degreeLT (ZMod 2) b // P.val.coeff 0=1} where
  toFun P := ⟨⟨P.val,mem_degreeLT.mpr
    (lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr P.property.1))⟩,P.property.2⟩
  invFun P := ⟨P.val.val,⟨by
    have v := mem_degreeLT.mp P.val.property
    have nz : P.val.val≠0 := by intro z; have h := P.property; simp [z] at h
    rw [degree_eq_natDegree nz] at v
    exact_mod_cast v,P.property⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)

def lowDigits {b : ℕ} (b0 : 0<b) : Low (ZMod 2) b ≃ (Fin (b-1) → ZMod 2) :=
  ((lowDegree b0).trans (Char2Chowla.Part21a1.degreeLTCoeff0Equiv 1 b0)).trans
    (degreeLTEquivFun (ZMod 2) _)

@[simp] theorem lowDigits_coeff {b : ℕ} (b0 : 0<b) (P : Low (ZMod 2) b)
    (i : Fin (b-1)) : lowDigits b0 P i=P.val.coeff (i.val+1) := by
  change P.val.divX.coeff i.val = _
  exact coeff_divX

/-- The entire actual binary group has exactly the digit cardinal and
the low and high factors have sizes 2^(b-1), 2^(k-b+1). -/
def binaryDigits {k b : ℕ} (b0 : 0<b) (bk : b≤k) :
    oneUnits (K:=ZMod 2) k ≃ ((Fin (b-1)→ZMod 2) × (Fin (k-b+1)→ZMod 2)) :=
  (low_high_equiv b0 bk).symm.trans (Equiv.prodCongr (lowDigits b0) (highDigits bk))

/-- Canonical polynomial representative with the constant coefficient
fixed and the degree bounded by the truncation. -/
def fullLow {k : ℕ} : Low K (k+1) ≃ oneUnits (K:=K) k := by
  apply Equiv.ofBijective (fun P : Low K (k+1) => ofPoly k P.val P.property.2)
  constructor
  · intro P Q e
    have E : AdjoinRoot.mk (powerMod (K:=K) k) P.val=
        AdjoinRoot.mk (powerMod (K:=K) k) Q.val := by
      simpa only [ofPoly_coe] using congrArg
        (fun s : oneUnits (K:=K) k => (s.val:Trunc K k)) e
    apply Subtype.ext
    ext i
    by_cases hi : i≤k
    · exact Part53HayesPhase.coeff_eq_of_trunc E hi
    · have hP := P.property.1
      have hQ := Q.property.1
      rw [coeff_eq_zero_of_natDegree_lt (by omega : P.val.natDegree < i),
          coeff_eq_zero_of_natDegree_lt (by omega : Q.val.natDegree < i)]
  · intro u
    let M : K[X] := powerMod (K:=K) k
    let F := Part53HayesExpansion.polynomialRep u
    let P := F %ₘ M
    have PM : M.Monic := monic_X.pow _
    have Pe : AdjoinRoot.mk M P=(u.val:Trunc K k) :=
      (AdjoinRoot.mk_eq_mk.mpr (dvd_modByMonic_sub F M)).trans
        (Part53HayesExpansion.polynomialRep_spec u)
    have u1 : constant k (u.val:Trunc K k)=1 := by
      have C := u.property
      change Units.map (constant (K:=K) k).toMonoidHom u.val=1 at C
      exact congrArg (fun v : Kˣ => (v:K)) C
    have P1 : P.coeff 0=1 := by rw [←constant_mk k P,Pe,u1]
    have Pd : P.natDegree<k+1 := by
      have pn : P≠0 := fun h => by simp [h] at P1
      have H := degree_modByMonic_lt F PM
      rw [show F%ₘM=P from rfl,degree_eq_natDegree pn,show M.degree=((k+1:ℕ):WithBot ℕ) by simp [M,powerMod]] at H
      exact_mod_cast H
    refine ⟨⟨P,Pd,P1⟩,?_⟩
    apply Subtype.ext
    apply Units.ext
    simpa only [ofPoly_coe] using Pe

def fullBinaryDigits (k : ℕ) : oneUnits (K:=ZMod 2) k ≃ (Fin k→ZMod 2) :=
  (fullLow (K:=ZMod 2) (k:=k)).symm.trans
    ((lowDigits (Nat.succ_pos k)).trans (Equiv.cast (by simp)))

end
end SuperPolyChar2.Part53HayesCoordinates
#print axioms SuperPolyChar2.Part53HayesCoordinates.lowDigits_coeff
#print axioms SuperPolyChar2.Part53HayesCoordinates.binaryDigits
#print axioms SuperPolyChar2.Part53HayesCoordinates.fullBinaryDigits
