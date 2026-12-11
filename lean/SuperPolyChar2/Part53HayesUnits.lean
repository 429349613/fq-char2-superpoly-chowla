import SuperPolyChar2.Part53HayesClasses
import Mathlib.RingTheory.Nilpotent.Basic

/-! # Reversal as a point of the finite Hayes 1-unit group -/
namespace SuperPolyChar2.Part53HayesUnits
open Polynomial
open scoped Classical
noncomputable section
variable {K : Type*} [Field K]

abbrev powerMod (k : ℕ) : K[X] := X^(k+1)
abbrev Trunc (K : Type*) [Field K] (k : ℕ) := AdjoinRoot (powerMod (K:=K) k)

def constant (k : ℕ) : Trunc K k →+* K :=
  AdjoinRoot.lift (RingHom.id K) 0 (by simp [powerMod])

@[simp] theorem constant_mk (k : ℕ) (G : K[X]) :
    constant k (AdjoinRoot.mk (powerMod (K:=K) k) G)=G.coeff 0 := by
  unfold constant
  rw [AdjoinRoot.lift_mk]
  exact (coeff_zero_eq_eval_zero G).symm

def oneUnits (k : ℕ) : Subgroup (Trunc K k)ˣ :=
  (Units.map (constant (K:=K) k).toMonoidHom).ker

private theorem mulX_nil (k : ℕ) (G : K[X]) :
    IsNilpotent (AdjoinRoot.mk (powerMod (K:=K) k) (X*G)) := by
  refine ⟨k+1,?_⟩
  rw [←map_pow,mul_pow]
  change AdjoinRoot.mk (powerMod (K:=K) k) (powerMod (K:=K) k*G^(k+1))=0
  rw [map_mul,AdjoinRoot.mk_self,zero_mul]

theorem mk_isUnit {G : K[X]} (k : ℕ) (hG : G.coeff 0=1) :
    IsUnit (AdjoinRoot.mk (powerMod (K:=K) k) G) := by
  have hd : (X:K[X])∣G-1 := by rw [X_dvd_iff,coeff_sub,hG]; simp
  obtain ⟨D,e⟩ := hd
  have E : G=1+X*D := by
    rw [add_comm,←e,sub_add_cancel]
  rw [E,map_add,map_one]
  exact (mulX_nil k D).isUnit_one_add

noncomputable def reverseUnit {P : K[X]} (k : ℕ) (hp : P.Monic) : (oneUnits (K:=K) k) := by
  let g := mk_isUnit k (Part53HayesClasses.monic_reversal_one hp)
  refine ⟨g.unit,?_⟩
  change Units.map (constant (K:=K) k).toMonoidHom g.unit = 1
  apply Units.ext
  change constant k (g.unit : Trunc K k)=1
  rw [g.unit_spec,constant_mk,Part53HayesClasses.monic_reversal_one hp]

@[simp] theorem reverseUnit_coe {P : K[X]} (k : ℕ) (hp : P.Monic) :
    (((reverseUnit k hp).val : (Trunc K k)ˣ):Trunc K k)=
      AdjoinRoot.mk (powerMod (K:=K) k) P.reverse :=
  (mk_isUnit k (Part53HayesClasses.monic_reversal_one hp)).unit_spec

theorem reverseUnit_mul {P Q : K[X]} (k : ℕ) (hp : P.Monic) (hq : Q.Monic) :
    reverseUnit k (hp.mul hq)=reverseUnit k hp*reverseUnit k hq := by
  apply Subtype.ext
  apply Units.ext
  change (((reverseUnit k (hp.mul hq)).val : (Trunc K k)ˣ):Trunc K k)=
    (((reverseUnit k hp).val : (Trunc K k)ˣ):Trunc K k)*
    (((reverseUnit k hq).val : (Trunc K k)ˣ):Trunc K k)
  simp only [reverseUnit_coe,Part53HayesClasses.reversal_multiplicative]

end
end SuperPolyChar2.Part53HayesUnits
#print axioms SuperPolyChar2.Part53HayesUnits.mk_isUnit
#print axioms SuperPolyChar2.Part53HayesUnits.reverseUnit_mul

