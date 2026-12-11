import SuperPolyChar2.Part53HayesMass

/-! # Low--high factorization on the actual truncated polynomial ring -/
namespace SuperPolyChar2.Part53HayesCoset
open Polynomial Part53HayesUnits Part53HayesPhase
open scoped Classical
noncomputable section
variable {K : Type*} [Field K]

private theorem low_coeff (P U : K[X]) {b i : ℕ} (ib : i<b) :
    (P*(1+X^b*U)).coeff i=P.coeff i := by
  rw [mul_add,mul_one,coeff_add,show P*(X^b*U)=(P*U)*X^b by ring,coeff_mul_X_pow']
  simp [not_le.mpr ib]

/-- Distinct low representatives and high polynomial tails never
give the same actual ray-unit. -/
theorem low_high_injective {b k : ℕ} (_bk : b≤k+1) {P Q U V : K[X]}
    (Pb : P.natDegree<b) (Qb : Q.natDegree<b) (P1 : P.coeff 0=1)
    (Uk : U.natDegree+b≤k) (Vk : V.natDegree+b≤k)
    (eq : AdjoinRoot.mk (powerMod (K:=K) k) (P*(1+X^b*U)) =
        AdjoinRoot.mk (powerMod (K:=K) k) (Q*(1+X^b*V))) :
    P=Q ∧ U=V := by
  have pq : P=Q := by
    ext i
    by_cases ib : i<b
    · have C := coeff_eq_of_trunc eq (show i≤k by omega)
      rw [low_coeff _ _ ib,low_coeff _ _ ib] at C
      exact C
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i),
          coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < i)]
  subst Q
  refine ⟨rfl,?_⟩
  rw [map_mul,map_mul] at eq
  have high := (mk_isUnit k P1).mul_left_cancel eq
  ext i
  by_cases hi : i+b≤k
  · have H := coeff_eq_of_trunc high hi
    rw [coeff_add,coeff_add,mul_comm (X^b) U,mul_comm (X^b) V,coeff_mul_X_pow',coeff_mul_X_pow',
      ite_eq_left (by omega : b ≤ i + b),ite_eq_left (by omega : b ≤ i + b),Nat.add_sub_cancel] at H
    exact add_left_cancel H
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : U.natDegree < i),
        coeff_eq_zero_of_natDegree_lt (by omega : V.natDegree < i)]

/-- Construct the low-times-high factorization modulo the full depth:
first reduce modulo X^b, then invert that prefix at the remaining depth. -/
theorem low_high_exists {b k : ℕ} (b0 : 0<b) (bk : b≤k) (F : K[X])
    (F1 : F.coeff 0=1) :
    ∃ P U : K[X], P.natDegree<b ∧ P.coeff 0=1 ∧ U.natDegree+b≤k ∧
      AdjoinRoot.mk (powerMod (K:=K) k) F =
        AdjoinRoot.mk (powerMod (K:=K) k) (P*(1+X^b*U)) := by
  let M : K[X] := X^b
  let P := F%ₘM
  have Mm : M.Monic := monic_X.pow b
  have Pdeg := degree_modByMonic_lt F Mm
  have PD : P.natDegree < b := by
    by_cases z : P=0
    · simpa [z] using b0
    · rw [degree_eq_natDegree z,show M.degree=(b:WithBot ℕ) by simp [M]] at Pdeg
      exact WithBot.coe_lt_coe.mp Pdeg
  have diff : M∣F-P := by
    have E := dvd_neg.mpr (dvd_modByMonic_sub F M)
    simpa only [neg_sub,P] using E
  obtain ⟨V,e⟩ := diff
  have P1 : P.coeff 0=1 := by
    have h := congrArg (fun G : K[X] => G.coeff 0) e
    rw [coeff_sub,show M*V=V*X^b by simp [M,mul_comm],coeff_mul_X_pow',ite_eq_right (by omega : ¬b≤0),F1] at h
    exact (sub_eq_zero.mp h).symm
  let d := k-b
  let N : K[X] := powerMod (K:=K) d
  have Nm : N.Monic := monic_X.pow _
  let pu := mk_isUnit d P1
  obtain ⟨U0,hU0⟩ := AdjoinRoot.mk_surjective (((pu.unit⁻¹: (Trunc K d)ˣ):Trunc K d) * AdjoinRoot.mk N V)
  let U := U0%ₘN
  have Ueq : AdjoinRoot.mk N U=AdjoinRoot.mk N U0 :=
    AdjoinRoot.mk_eq_mk.mpr (dvd_modByMonic_sub U0 N)
  have Udeg : U.natDegree≤d := by
    by_cases z : U=0
    · simp [z]
    · have h := degree_modByMonic_lt U0 Nm
      rw [show U0%ₘN=U from rfl,degree_eq_natDegree z,
        show N.degree=((d+1:ℕ):WithBot ℕ) by simp [N,powerMod]] at h
      exact Nat.le_of_lt_succ (WithBot.coe_lt_coe.mp h)
  have PU : AdjoinRoot.mk N (P*U)=AdjoinRoot.mk N V := by
    rw [map_mul,Ueq,hU0,←mul_assoc]
    calc
      _ = ((pu.unit:Trunc K d)*(pu.unit⁻¹:(Trunc K d)ˣ))*AdjoinRoot.mk N V :=
        congrArg (fun x : Trunc K d => (x*(pu.unit⁻¹:(Trunc K d)ˣ))*AdjoinRoot.mk N V) pu.unit_spec.symm
      _ = _ := by simp
  have hd : N∣V-P*U := AdjoinRoot.mk_eq_mk.mp PU.symm
  obtain ⟨W,hW⟩ := hd
  refine ⟨P,U,PD,P1,by omega,AdjoinRoot.mk_eq_mk.mpr ?_⟩
  have E : F-P*(1+X^b*U)=M*(V-P*U) := by dsimp [M] at e ⊢; linear_combination e
  rw [E,hW,←mul_assoc,show M*N=powerMod (K:=K) k by
    dsimp [M,N,powerMod,d]; rw [←pow_add,show b+(k-b+1)=k+1 by omega]]
  exact dvd_mul_right .. 

abbrev Low (K : Type*) [Field K] (b : ℕ) :=
  {P : K[X] // P.natDegree < b ∧ P.coeff 0=1}
abbrev High (K : Type*) [Field K] (b k : ℕ) :=
  {U : K[X] // U.natDegree+b≤k}

/-- The polynomial point as an actual element of the 1-unit group. -/
def ofPoly (k : ℕ) (F : K[X]) (F1 : F.coeff 0=1) : oneUnits (K:=K) k := by
  let hu := mk_isUnit k F1
  refine ⟨hu.unit,?_⟩
  change Units.map (constant (K:=K) k).toMonoidHom hu.unit=1
  apply Units.ext
  change constant k (hu.unit:Trunc K k)=1
  rw [hu.unit_spec,constant_mk,F1]

@[simp] theorem ofPoly_coe (k : ℕ) (F : K[X]) (F1 : F.coeff 0=1) :
    (((ofPoly k F F1).val:(Trunc K k)ˣ):Trunc K k)=AdjoinRoot.mk (powerMod (K:=K) k) F :=
  (mk_isUnit k F1).unit_spec

private theorem pair_const {b k : ℕ} (b0 : 0<b) (x : Low K b × High K b k) :
    (x.1.val*(1+X^b*x.2.val)).coeff 0=1 :=
  (low_coeff _ _ b0).trans x.1.property.2

def pack {b k : ℕ} (b0 : 0<b) (x : Low K b × High K b k) : oneUnits (K:=K) k :=
  ofPoly k (x.1.val*(1+X^b*x.2.val)) (pair_const b0 x)

/-- The actual joint low--high coset decomposition, suitable for
reindexing the complete infinity Gauss sum. -/
def low_high_equiv {b k : ℕ} (b0 : 0<b) (bk : b≤k) :
    (Low K b × High K b k) ≃ oneUnits (K:=K) k := by
  apply Equiv.ofBijective (pack b0)
  constructor
  · intro x y e
    have ex := congrArg (fun u : oneUnits (K:=K) k => (u.val:Trunc K k)) e
    simp only [pack,ofPoly_coe] at ex
    obtain ⟨lp,hp⟩ := low_high_injective (bk.trans (Nat.le_succ k))
      x.1.property.1 y.1.property.1 x.1.property.2 x.2.property y.2.property ex
    exact Prod.ext (Subtype.ext lp) (Subtype.ext hp)
  · intro u
    obtain ⟨F,hF⟩ := AdjoinRoot.mk_surjective (u.val:Trunc K k)
    have u1 : constant k (u.val:Trunc K k)=1 := by
      have C := u.property
      change Units.map (constant (K:=K) k).toMonoidHom u.val=1 at C
      exact congrArg (fun v : Kˣ => (v:K)) C
    have F1 : F.coeff 0=1 := by rw [←constant_mk k F,hF,u1]
    obtain ⟨P,U,Pb,P1,Uk,eq⟩ := low_high_exists b0 bk F F1
    refine ⟨(⟨P,Pb,P1⟩,⟨U,Uk⟩),?_⟩
    apply Subtype.ext
    apply Units.ext
    simpa only [pack,ofPoly_coe] using eq.symm.trans hF

end
end SuperPolyChar2.Part53HayesCoset
#print axioms SuperPolyChar2.Part53HayesCoset.low_high_injective
#print axioms SuperPolyChar2.Part53HayesCoset.low_high_exists
#print axioms SuperPolyChar2.Part53HayesCoset.low_high_equiv
