import SuperPolyChar2.Part56StepanovAuxInfinity

/-! # Scheme-free Frobenius reduction of the auxiliary pair -/
namespace SuperPolyChar2.Part56StepanovAuxClearing
open Polynomial Finset Part56StepanovNorm Part56StepanovAuxInfinity Part56StepanovRows
open scoped Classical
noncomputable section

variable {K : Type*} [Field K]

abbrev toRat (P : K[X]) : RatFunc K := algebraMap K[X] (RatFunc K) P
abbrev Pair (K : Type*) [Field K] := RatFunc K × RatFunc K

private theorem pair_mul_assoc (f : RatFunc K) (a b c : Pair K) :
    mulPair f (mulPair f a b) c=mulPair f a (mulPair f b c) := by
  apply Prod.ext <;> simp only [mulPair] <;> ring

private theorem one_pair_mul (f : RatFunc K) (a : Pair K) :
    mulPair f (1,0) a=a := by simp [mulPair]

theorem pow_pair_add (f : RatFunc K) (p : Pair K) (n m : ℕ) :
    powPair f p (n+m)=mulPair f (powPair f p n) (powPair f p m) := by
  induction n with
  | zero => rw [Nat.zero_add,powPair,one_pair_mul]
  | succ n ih => rw [Nat.succ_add,powPair,ih,powPair,pair_mul_assoc]

variable [CharP K 2]

def traceTerm (f : RatFunc K) : ℕ → RatFunc K
  | 0 => 0
  | r+1 => (traceTerm f r)^2+f

theorem pow_pair_two_pow (f A B : RatFunc K) (r : ℕ) :
    powPair f (A,B) (2^r) =
      (A^(2^r)+traceTerm f r * B^(2^r), B^(2^r)) := by
  induction r with
  | zero => simp [powPair,mulPair,traceTerm]
  | succ r ih =>
    rw [pow_succ (2:ℕ) r,mul_two,pow_pair_add,ih,traceTerm]
    rw [show (2^r+2^r)=(2^r)*2 by omega, pow_mul,pow_mul]
    apply Prod.ext
    · simp only [mulPair,sq]
      have hx : (2:RatFunc K)=0 := CharP.cast_eq_zero _ 2
      linear_combination hx*A^(2^r)*traceTerm f r*B^(2^r)
    · simp only [mulPair,sq]
      have hx : (2:RatFunc K)=0 := CharP.cast_eq_zero _ 2
      linear_combination hx*(A^(2^r)+traceTerm f r*B^(2^r))*B^(2^r)

omit [CharP K 2] in
theorem fraction_power (U D : K[X]) (hD : D≠0) {n : ℕ} (hn : 0<n) :
    toRat U/toRat D=toRat (U*D^(n-1))/(toRat D)^n := by
  have hD' : toRat D≠0 := fun h => hD ((IsFractionRing.injective K[X] (RatFunc K)) (by simpa using h))
  simp only [toRat,map_mul,map_pow]
  rw [div_eq_div_iff hD' (pow_ne_zero _ hD'),mul_assoc,
    ←pow_succ, Nat.sub_add_cancel hn]

/-- The trace term at q=2^(r+1) clears by D^(2^r). -/
def traceNum (U D : K[X]) : ℕ → K[X]
  | 0 => U
  | r+1 => (traceNum U D r)^2+U*D^(2^(r+1)-1)

omit [CharP K 2] in
theorem trace_term_clear (U D : K[X]) (hD : D≠0) (r : ℕ) :
    traceTerm (toRat U/toRat D) (r+1)=toRat (traceNum U D r)/(toRat D)^(2^r) := by
  have hD' : toRat D≠0 := fun h => hD ((IsFractionRing.injective K[X] (RatFunc K)) (by simpa using h))
  induction r with
  | zero => simp [traceTerm,traceNum]
  | succ r ih =>
    rw [traceTerm,ih,traceNum]
    rw [fraction_power U D hD (show 0<(2:ℕ)^(r+1) by positivity)]
    simp only [toRat,map_add,map_pow,div_pow,pow_succ (2:ℕ) r,pow_mul]
    rw [add_div]

def rawTerm {A B : ℕ} (U D : K[X]) (r : ℕ)
    (w : (Fin (A+1) × Fin (B+1) × Fin 2 × Fin 2) → K)
    (i : Fin (A+1) × Fin 2) : K[X] × K[X] :=
  let q := 2^(r+1)
  let S := D^(2^r)
  let T := traceNum U D r
  let J := U*D^(2^r-1)
  let a := (coeffPoly (fun j => w (i.1,j,i.2,0)))^q
  let b := (coeffPoly (fun j => w (i.1,j,i.2,1)))^q
  if i.2=0 then (X^i.1.val*(a*S+T*b), X^i.1.val*b*S)
  else (X^i.1.val*J*b, X^i.1.val*(a*S+T*b+b*S))

theorem raw_term_formula {A B : ℕ} (U D : K[X]) (hD : D≠0) (r : ℕ)
    (w : (Fin (A+1) × Fin (B+1) × Fin 2 × Fin 2) → K)
    (i : Fin (A+1) × Fin 2) :
    let f := toRat U/toRat D
    let S := (toRat D)^(2^r)
    let R := rawTerm U D r w i
    mulPair f (lowPair i.1.val i.2) (powPair f (coeffs w i) (2^(r+1))) =
      (toRat R.1/S,toRat R.2/S) := by
  dsimp only
  have hD' : toRat D≠0 := fun h => hD ((IsFractionRing.injective K[X] (RatFunc K)) (by simpa using h))
  rw [Part56StepanovAuxInfinity.coeffs,pow_pair_two_pow,trace_term_clear U D hD]
  simp only [rawTerm,lowPair,mulPair]
  by_cases hi : i.2=0
  · rw [ite_eq_left hi,ite_eq_left hi]
    apply Prod.ext <;> simp only [toRat,zero_mul,mul_zero,add_zero,map_mul,map_add,map_pow,RatFunc.algebraMap_X]
    · field_simp
    · field_simp
  · rw [ite_eq_right hi,ite_eq_right hi]
    apply Prod.ext <;> simp only [toRat,zero_mul,zero_add,map_mul,map_add,map_pow,RatFunc.algebraMap_X]
    · rw [fraction_power U D hD (show 0<(2:ℕ)^r by positivity)]
      simp only [toRat,map_mul,map_pow]
      ring
    · field_simp

def rawAux {A B : ℕ} (U D : K[X]) (r : ℕ)
    (w : (Fin (A+1) × Fin (B+1) × Fin 2 × Fin 2) → K) : K[X] × K[X] :=
  ∑ i : Fin (A+1) × Fin 2, if coeffs w i=0 then 0 else rawTerm U D r w i

private def pair_frac (S : K[X]) : (K[X] × K[X]) →+ Pair K where
  toFun p := (toRat p.1/toRat S,toRat p.2/toRat S)
  map_zero' := by simp
  map_add' p q := by apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add,map_add,add_div]

theorem raw_aux_formula {A B : ℕ} (U D : K[X]) (hD : D≠0) (r : ℕ)
    (w : (Fin (A+1) × Fin (B+1) × Fin 2 × Fin 2) → K) :
    let f := toRat U/toRat D
    let R := rawAux U D r w
    auxiliary f (2^(r+1)) w = (toRat R.1/(toRat D)^(2^r),toRat R.2/(toRat D)^(2^r)) := by
  dsimp only
  have Q : (toRat D)^(2^r)=toRat (D^(2^r)) := by simp
  rw [Q]
  change auxiliary _ _ w = pair_frac (D^(2^r)) (rawAux U D r w)
  unfold auxiliary rawAux
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  by_cases hi : coeffs w i=0
  · simp [hi]
  · rw [ite_eq_right hi,ite_eq_right hi]
    rw [raw_term_formula U D hD]
    simp only [toRat,pair_frac,AddMonoidHom.coe_mk,ZeroHom.coe_mk,map_pow]

theorem phase_cleared_aux_norm {A B r : ℕ} (hq : 2*(A+1)=2^(r+1))
    (a b c e : K) (hc : c≠0)
    {w : (Fin (A+1) × Fin (B+1) × Fin 2 × Fin 2) → K} (hw : w≠0) :
    let U := clearedPhase a b c e
    let D := denominator K
    let P := rawAux U D r w
    let N := clearedNorm U D P.1 P.2
    N≠0 ∧ N.natDegree≤ 2*A+3+2^(r+1)*(2*B+3) := by
  let U := clearedPhase a b c e
  let D := denominator K
  let C := D^(2^r)
  let P := rawAux U D r w
  let f := phase a b c e
  have hD : D≠0 := phase_denominator_monic.ne_zero
  have hC := pow_ne_zero (2^r) hD
  have hF := phase_degree_one a b c e hc
  have h := actual_auxiliary_norm hq hF hw
  have F := raw_aux_formula U D hD r w
  change auxiliary f (2^(r+1)) w = (toRat P.1/(toRat D)^(2^r),toRat P.2/(toRat D)^(2^r)) at F
  have Q : (toRat D)^(2^r)=toRat C := by simp [C]
  rw [Q] at F
  have hn : P.1≠0 ∨ P.2≠0 := by
    by_contra! E
    apply h.1
    rw [F,E.1,E.2]
    simp [Part56StepanovNorm.norm,toRat]
  have Z := cleared_norm_nonzero_degree U D P.1 P.2 C hD hC hF hn
  change clearedNorm U D P.1 P.2≠0 ∧ _ at Z
  have hd : D.natDegree=2 := phase_denominator_exact_degree
  have hcc : C.natDegree=2^(r+1) := by
    dsimp [C]
    rw [natDegree_pow,hd,pow_succ]
  rw [←F,hd,hcc] at Z
  refine ⟨Z.1,?_⟩
  have R : ((clearedNorm U D P.1 P.2).natDegree:ℤ) ≤
      (2*(A:ℤ)+1+(2^(r+1):ℕ)*(2*(B:ℤ)+1))+2+2*((2^(r+1):ℕ):ℤ) := by
    rw [Z.2]
    change (Part56StepanovNorm.norm f (auxiliary f (2^(r+1)) w)).intDegree + _ + _ ≤ _
    exact add_le_add_left (add_le_add_left h.2 _) _
  have E : ((clearedNorm U D P.1 P.2).natDegree:ℤ) ≤
      ((2*A+3+2^(r+1)*(2*B+3):ℕ):ℤ) := by
    refine R.trans_eq ?_
    push_cast
    ring
  change (clearedNorm U D P.1 P.2).natDegree ≤ _
  exact_mod_cast E

end
end SuperPolyChar2.Part56StepanovAuxClearing
#print axioms SuperPolyChar2.Part56StepanovAuxClearing.pow_pair_two_pow
#print axioms SuperPolyChar2.Part56StepanovAuxClearing.trace_term_clear

#print axioms SuperPolyChar2.Part56StepanovAuxClearing.phase_cleared_aux_norm
