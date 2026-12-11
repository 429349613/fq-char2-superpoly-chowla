import SuperPolyChar2.Part53HayesCoset

/-! # Orthogonality on the actual square-zero high subgroup -/
namespace SuperPolyChar2.Part53HayesSurvivors
open Polynomial Finset Part53HayesUnits Part53HayesPhase Part53HayesCoset
open scoped Classical
noncomputable section
variable {K : Type*} [Field K]

private theorem high_const (b : ℕ) (b0 : 0<b) (U : K[X]) :
    (1+X^b*U).coeff 0=1 := by
  rw [coeff_add,mul_comm (X^b) U,coeff_mul_X_pow',ite_eq_right (by omega : ¬ b≤0)]
  simp

def highUnit (k b : ℕ) (b0 : 0<b) (U : K[X]) : oneUnits (K:=K) k :=
  ofPoly k (1+X^b*U) (high_const b b0 U)

theorem highUnit_add {k b : ℕ} (b0 : 0<b) (hb : k+1≤b+b) (U V : K[X]) :
    highUnit k b b0 (U+V)=highUnit k b b0 U * highUnit k b b0 V := by
  apply Subtype.ext
  apply Units.ext
  change ((highUnit k b b0 (U+V)).val:Trunc K k) =
    ((highUnit k b b0 U).val:Trunc K k)*((highUnit k b b0 V).val:Trunc K k)
  simp only [highUnit,ofPoly_coe,←map_mul]
  exact (Part53HayesMass.high_squarezero k b hb U V).symm

private theorem linear_add (k : ℕ) (beta : ℕ→K) (P Q : K[X]) :
    linearDigits k beta (P+Q)=linearDigits k beta P+linearDigits k beta Q := by
  simp only [linearDigits,coeff_add,mul_add,sum_add_distrib]

variable [Fintype K]
local instance tailFin (d : ℕ) : Fintype (degreeLT K d) :=
  Char2Chowla.Part27a1.fintypeDegreeLTK K d

def summand {k b d : ℕ} (b0 : 0<b) (psi : K→ℂ) (chi : oneUnits (K:=K) k→*ℂ)
    (beta : ℕ→K) (P : K[X]) (u : degreeLT K d) : ℂ :=
  psi (linearDigits k beta (P*X^b*u.val)) * chi (highUnit k b b0 u.val)

/-- Nonzero high-coset sum forces the induced character to be trivial. -/
theorem survivor_character {k b d : ℕ} (b0 : 0<b) (hb : k+1≤b+b)
    (psi : K→ℂ) (padd : ∀ x y,psi (x+y)=psi x*psi y)
    (chi : oneUnits (K:=K) k→*ℂ) (beta : ℕ→K) (P : K[X])
    (nz : (∑ u : degreeLT K d, summand b0 psi chi beta P u)≠0)
    (v : degreeLT K d) : summand b0 psi chi beta P v=1 := by
  classical
  let F : degreeLT K d→ℂ := summand b0 psi chi beta P
  have add (x y : degreeLT K d) : F (x+y)=F x*F y := by
    change summand b0 psi chi beta P (x+y)=F x*F y
    simp only [F,summand,Submodule.coe_add,mul_add,linear_add,padd,highUnit_add b0 hb,map_mul]
    ring
  have R : (∑ u,F (u+v))=∑ u,F u := Fintype.sum_equiv (Equiv.addRight v) _ _ (fun _ => rfl)
  simp_rw [add] at R
  rw [←sum_mul] at R
  exact mul_left_cancel₀ nz (by rwa [mul_one])

/-- Two actual surviving low representatives agree on all the high-digit
tests and therefore on the low prefix that drives the fourth bound. -/
theorem survivor_prefix {k b : ℕ} (b0 : 0<b) (bk : b≤k) (hb : k+1≤b+b)
    (psi : K→ℂ) (padd : ∀ x y,psi (x+y)=psi x*psi y)
    (nontrivial : ∃ x,psi x≠psi 0) (chi : oneUnits (K:=K) k→*ℂ)
    (beta : ℕ→K) (top : beta k≠0) (P R : K[X])
    (Pn : (∑ u : degreeLT K (k-b+1), summand b0 psi chi beta P u)≠0)
    (Rn : (∑ u : degreeLT K (k-b+1), summand b0 psi chi beta R u)≠0) :
    ∀ i≤k-b,P.coeff i=R.coeff i := by
  apply Part53HayesTriangular.matched_prefix_character P R beta (Nat.sub_le k b)
    top psi padd nontrivial
  intro i hi c
  let e : ℕ := k-i-b
  have en : e<k-b+1 := by dsimp [e]; omega
  let v : degreeLT K (k-b+1) := ⟨X^e*C c,mem_degreeLT.mpr
    (calc (X^e*C c : K[X]).degree ≤ (X^e : K[X]).degree + (C c).degree := degree_mul_le _ _
          _ ≤ (e:WithBot ℕ) + 0 := add_le_add (by simp) degree_C_le
          _ < _ := by rw [add_zero]; exact WithBot.coe_lt_coe.mpr en)⟩
  have P1 := survivor_character b0 hb psi padd chi beta P Pn v
  have R1 := survivor_character b0 hb psi padd chi beta R Rn v
  have ch : chi (highUnit k b b0 v.val)≠0 := by
    intro ez
    simp only [summand,ez,mul_zero] at P1
    exact zero_ne_one P1
  apply mul_right_cancel₀ ch
  have eqP (T : K[X]) : T*X^b*v.val=T*X^(k-i)*C c := by
    have be : b+e=k-i := by dsimp [e]; omega
    change T*X^b*(X^e*C c)=_
    rw [←be,pow_add]
    ring
  simpa only [summand,eqP] using P1.trans R1.symm

end
end SuperPolyChar2.Part53HayesSurvivors
#print axioms SuperPolyChar2.Part53HayesSurvivors.survivor_prefix