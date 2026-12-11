import SuperPolyChar2.Part56StepanovAuxClearing

/-! # Polynomial evaluation of the denominator-cleared auxiliary at a regular branch -/
namespace SuperPolyChar2.Part56StepanovAuxEvaluation
open Polynomial Finset Part56StepanovNorm Part56StepanovAuxInfinity Part56StepanovAuxClearing
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [CharP K 2]
variable {R : Type*} [CommRing R] [CharP R 2]

def evalPair (φ : K[X] →+* R) (y : R) : (K[X] × K[X]) →+ R where
  toFun p := φ p.1 + φ p.2*y
  map_zero' := by simp
  map_add' a b := by simp only [Prod.fst_add,Prod.snd_add,map_add,add_mul]; ring

omit [CharP K 2] in
private theorem eval_trace (φ : K[X] →+* R) (U D : K[X]) (y : R)
    (hy : φ D*(y^2+y)=φ U) (r : ℕ) :
    (φ D)^(2^r)*y^(2^(r+1)) = φ (traceNum U D r)+(φ D)^(2^r)*y := by
  have H2 : (2:R)=0 := CharP.cast_eq_zero _ 2
  have H (n : ℕ) (hn : 0<n) :
      (φ D)^n*y^2 = φ U*(φ D)^(n-1)+(φ D)^n*y := by
    have T := congrArg (fun t : R => t*(φ D)^(n-1)) hy
    have E : (φ D)^(n-1)*φ D=(φ D)^n := by
      rw [←pow_succ, Nat.sub_add_cancel hn]
    calc
      _ = (φ D)^(n-1)*φ D*y^2 := by rw [E]
      _ = φ U*(φ D)^(n-1)+(φ D)^(n-1)*φ D*y := by
        linear_combination T - H2*((φ D)^(n-1)*φ D*y)
      _ = _ := by rw [E]
  induction r with
  | zero => simpa [traceNum] using H 1 (by decide)
  | succ r ih =>
    rw [pow_succ (2:ℕ) (r+1),pow_mul y,pow_succ (2:ℕ) r,pow_mul (φ D),
      ←mul_pow]
    rw [show (2:ℕ)^r*2=2^(r+1) by rw [pow_succ],ih,traceNum]
    simp only [map_add,map_mul,map_pow]
    have T := H (2^(r+1)) (by positivity)
    rw [pow_succ (2:ℕ) r,pow_mul (φ D)] at T
    have E : (2:ℕ)^r*2-1=2^(r+1)-1 := by rw [pow_succ]
    rw [E] at T
    linear_combination T+H2*(φ (traceNum U D r)*(φ D)^(2^r)*y)

omit [CharP K 2] in
theorem raw_term_evaluation {A B : ℕ} (φ : K[X] →+* R) (U D : K[X]) (y : R)
    (hy : φ D*(y^2+y)=φ U) (r : ℕ)
    (w : (Fin (A+1) × Fin (B+1) × Fin 2 × Fin 2) → K)
    (i : Fin (A+1) × Fin 2) :
    evalPair φ y (rawTerm U D r w i) =
      (φ D)^(2^r)*(φ (X:K[X]))^i.1.val*y^i.2.val*
        (φ (coeffPoly (fun j => w (i.1,j,i.2,0)))+
          φ (coeffPoly (fun j => w (i.1,j,i.2,1)))*y)^(2^(r+1)) := by
  have H := eval_trace φ U D y hy r
  have E : (φ D)^(2^r-1)*φ D=(φ D)^(2^r) := by
    rw [←pow_succ, Nat.sub_add_cancel (show 0<(2:ℕ)^r by positivity)]
  have M := congrArg (fun t : R => t*(φ D)^(2^r-1)) hy
  have Z : (φ D)^(2^r)*y^2=φ (U*D^(2^r-1))+(φ D)^(2^r)*y := by
    have htwo : (2:R)=0 := CharP.cast_eq_zero _ 2
    rw [←E]
    simp only [map_mul,map_pow]
    linear_combination M-htwo*((φ D)^(2^r-1)*φ D*y)
  rw [add_pow_char_pow (R:=R) (p:=2),mul_pow]
  simp only [rawTerm,evalPair,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  by_cases hi : i.2=0
  · have h0 : i.2.val = 0 := by rw [hi]; rfl
    rw [ite_eq_left hi,h0,pow_zero,mul_one]
    simp only [map_mul,map_add,map_pow]
    linear_combination -H * ((φ (X:K[X]))^i.1.val*
      (φ (coeffPoly (fun j => w (i.1,j,i.2,1))))^(2^(r+1)))
  · have h1 : i.2.val=1 := by
      have h' : i.2.val ≠ 0 := fun e => hi (Fin.ext e)
      have := i.2.isLt
      omega
    rw [ite_eq_right hi,h1,pow_one]
    simp only [map_mul,map_add,map_pow]
    have W := congrArg (fun t : R => t*y) H
    simp only [map_mul,map_pow] at Z
    let b := (φ (X:K[X]))^i.1.val*
      (φ (coeffPoly (fun j => w (i.1,j,i.2,1))))^(2^(r+1))
    linear_combination -W*b-Z*b

omit [CharP K 2] in
theorem raw_aux_evaluation_grouped {A B : ℕ} (φ : K[X] →+* R) (U D : K[X]) (y : R)
    (hy : φ D*(y^2+y)=φ U) (r : ℕ)
    (w : (Fin (A+1) × Fin (B+1) × Fin 2 × Fin 2) → K) :
    evalPair φ y (rawAux U D r w) =
      ∑ i : Fin (A+1) × Fin 2, (φ D)^(2^r)*(φ (X:K[X]))^i.1.val*y^i.2.val*
        (φ (coeffPoly (fun j => w (i.1,j,i.2,0)))+
          φ (coeffPoly (fun j => w (i.1,j,i.2,1)))*y)^(2^(r+1)) := by
  unfold rawAux
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  by_cases h : Part56StepanovAuxInfinity.coeffs w i=0
  · rw [ite_eq_left h,map_zero]
    have e0 : coeffPoly (fun j => w (i.1,j,i.2,0))=0 := by
      apply IsFractionRing.injective K[X] (RatFunc K)
      simpa [Part56StepanovAuxInfinity.coeffs] using congrArg Prod.fst h
    have e1 : coeffPoly (fun j => w (i.1,j,i.2,1))=0 := by
      apply IsFractionRing.injective K[X] (RatFunc K)
      simpa [Part56StepanovAuxInfinity.coeffs] using congrArg Prod.snd h
    simp [e0,e1]
  · rw [ite_eq_right h,raw_term_evaluation φ U D y hy]

omit [CharP K 2] in
theorem raw_aux_evaluation {A B : ℕ} (φ : K[X] →+* R) (U D : K[X]) (y : R)
    (hy : φ D*(y^2+y)=φ U) (r : ℕ)
    (w : (Fin (A+1) × Fin (B+1) × Fin 2 × Fin 2) → K)
    (hfix : ∀ c : K, (φ (C c))^(2^(r+1)) = φ (C c)) :
    evalPair φ y (rawAux U D r w) =
      (φ D)^(2^r)*
        (∑ z : Fin (A+1) × Fin (B+1) × Fin 2 × Fin 2,
          φ (C (w z))*((φ (X:K[X]))^z.1.val*y^z.2.2.1.val)*
            (((φ (X:K[X]))^z.2.1.val*y^z.2.2.2.val)^(2^(r+1)))) := by
  let I := Fin (A+1) × Fin 2
  let J := Fin (B+1) × Fin 2
  let E : I × J ≃ Fin (A+1) × Fin (B+1) × Fin 2 × Fin 2 :=
    ⟨fun z => (z.1.1,z.2.1,z.1.2,z.2.2),
     fun z => ((z.1,z.2.2.1),(z.2.1,z.2.2.2)),fun _=>rfl,fun _=>rfl⟩
  let x := φ (X:K[X])
  let q := 2^(r+1)
  let T (z : Fin (A+1) × Fin (B+1) × Fin 2 × Fin 2) :=
    φ (C (w z))*(x^z.1.val*y^z.2.2.1.val)*((x^z.2.1.val*y^z.2.2.2.val)^q)
  have S := Fintype.sum_equiv E (fun z=>T (E z)) T (fun _=>rfl)
  change _ = (φ D)^(2^r)*∑ z,T z
  rw [←S,Fintype.sum_prod_type,mul_sum,raw_aux_evaluation_grouped φ U D y hy]
  apply sum_congr rfl
  intro i _
  have JI : φ (coeffPoly (fun j => w (i.1,j,i.2,0)))+
      φ (coeffPoly (fun j => w (i.1,j,i.2,1)))*y =
      ∑ j : J, φ (C (w (i.1,j.1,i.2,j.2)))*(x^j.1.val*y^j.2.val) := by
    change _ = ∑ j : Fin (B+1) × Fin 2,
      φ (C (w (i.1,j.1,i.2,j.2)))*(x^j.1.val*y^j.2.val)
    rw [Fintype.sum_prod_type]
    simp only [coeffPoly, map_sum,← C_mul_X_pow_eq_monomial,map_mul,map_pow,
      Fin.sum_univ_two,Fin.val_zero,Fin.val_one,pow_zero,pow_one,mul_one,sum_mul,x]
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro j _
    ring
  rw [JI, sum_pow_char_pow (R:=R) (p:=2),mul_sum,mul_sum]
  apply sum_congr rfl
  intro j _
  change (φ D)^(2^r)*x^i.1.val*y^i.2.val*
      (φ (C (w (i.1,j.1,i.2,j.2)))*(x^j.1.val*y^j.2.val))^q =
    (φ D)^(2^r)*(φ (C (w (i.1,j.1,i.2,j.2)))*(x^i.1.val*y^i.2.val)*
      ((x^j.1.val*y^j.2.val)^q))
  rw [mul_pow,show (φ (C (w (i.1,j.1,i.2,j.2))))^q=φ (C (w (i.1,j.1,i.2,j.2))) from hfix _]
  ring

omit [CharP K 2] in
/-- The two branch values multiply to the same cleared polynomial norm,
with one extra copy of the phase denominator and no division in R. -/
theorem eval_cleared_norm (φ : K[X] →+* R) (U D A B : K[X]) (y : R)
    (hy : φ D*(y^2+y)=φ U) :
    φ (clearedNorm U D A B) =
      φ D*evalPair φ y (A,B)*evalPair φ (y+1) (A,B) := by
  simp only [clearedNorm,evalPair,AddMonoidHom.coe_mk,ZeroHom.coe_mk,map_mul,map_pow,map_add]
  have htwo : (2:R)=0 := CharP.cast_eq_zero _ 2
  linear_combination -hy*(φ B)^2 - htwo*(φ D*φ A*φ B*y)

def branchSum {A B : ℕ} (φ : K[X] →+* R) (y : R) (r : ℕ)
    (w : (Fin (A+1) × Fin (B+1) × Fin 2 × Fin 2) → K) : R :=
  ∑ z : Fin (A+1) × Fin (B+1) × Fin 2 × Fin 2,
    φ (C (w z))*((φ (X:K[X]))^z.1.val*y^z.2.2.1.val)*
      (((φ (X:K[X]))^z.2.1.val*y^z.2.2.2.val)^(2^(r+1)))

omit [CharP K 2] in
theorem eval_aux_norm_dvd_of_branches {A B : ℕ} (φ : K[X] →+* R)
    (U D : K[X]) (y t : R) (n r : ℕ)
    (hy : φ D*(y^2+y)=φ U)
    (w : (Fin (A+1) × Fin (B+1) × Fin 2 × Fin 2) → K)
    (hfix : ∀ c : K, (φ (C c))^(2^(r+1)) = φ (C c))
    (h0 : t^n∣branchSum φ y r w) (h1 : t^n∣branchSum φ (y+1) r w) :
    let P := rawAux U D r w
    t^(2*n)∣φ (clearedNorm U D P.1 P.2) := by
  let P := rawAux U D r w
  have hy' : φ D*((y+1)^2+(y+1))=φ U := by
    have two : (2:R)=0 := CharP.cast_eq_zero _ 2
    linear_combination hy+two*(φ D*(y+1))
  have E0 : evalPair φ y P=(φ D)^(2^r)*branchSum φ y r w :=
    raw_aux_evaluation φ U D y hy r w hfix
  have E1 : evalPair φ (y+1) P=(φ D)^(2^r)*branchSum φ (y+1) r w :=
    raw_aux_evaluation φ U D (y+1) hy' r w hfix
  change t^(2*n)∣φ (clearedNorm U D P.1 P.2)
  have X0 : t^n∣evalPair φ y P := E0 ▸ dvd_mul_of_dvd_right h0 _
  have X1 : t^n∣evalPair φ (y+1) P := E1 ▸ dvd_mul_of_dvd_right h1 _
  have G := mul_dvd_mul X0 X1
  rw [←pow_add,←two_mul] at G
  rw [eval_cleared_norm φ U D P.1 P.2 y hy]
  have H : (P.1,P.2)=P := rfl
  rw [H,mul_assoc]
  exact dvd_mul_of_dvd_right G _


end
end SuperPolyChar2.Part56StepanovAuxEvaluation
#print axioms SuperPolyChar2.Part56StepanovAuxEvaluation.raw_term_evaluation

#print axioms SuperPolyChar2.Part56StepanovAuxEvaluation.raw_aux_evaluation

#print axioms SuperPolyChar2.Part56StepanovAuxEvaluation.eval_cleared_norm

#print axioms SuperPolyChar2.Part56StepanovAuxEvaluation.eval_aux_norm_dvd_of_branches
