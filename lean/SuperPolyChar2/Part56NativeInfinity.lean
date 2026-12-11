import SuperPolyChar2.Part56NativeDegreeAggregate

/-! # Polynomial cancellation of the apparent high pole at infinity -/
namespace SuperPolyChar2.Part56NativeInfinity

open Polynomial GCDMonoid Part56NativeFrobeniusPoles Part56NativeDegreeAggregate
open scoped Classical
variable {K : Type*} [Field K] [CharP K 2]

omit [CharP K 2] in
private theorem trace_addend (c : K) (q : ℕ) (hq : 0 < q) :
    X^(q*2-2)*(X^3+C c) =
      ((X:K[X])^q)^2*X + C c*(X^(q-1))^2 := by
  have e : (q*2-2)+3=q*2+1 := by omega
  have e' : (q-1)*2=q*2-2 := by omega
  rw [mul_add, ←pow_add, e, pow_add _ _ 1, pow_one, pow_mul,
    show ((X:K[X])^(q-1))^2 = X^(q*2-2) by rw [←pow_mul,e'],mul_comm _ (C c)]

theorem traceNum_telescope (c : K) (r : ℕ) :
    let q := 2^r
    let B := traceNum c r
    let Y : K[X] := X^q
    let Z : K[X] := X^(q-1)
    B^2+B*Y=Y^3+C (c^q)+Y^2*X+C c*Z^2 := by
  dsimp only
  induction r with
  | zero =>
    simp only [traceNum,pow_zero,pow_one,zero_pow (by decide : (2:ℕ) ≠ 0),
      zero_mul,zero_add,Nat.sub_self]
    rw [show (X:K[X])^2*X=X^3 by ring]
    linear_combination -(CharP.cast_eq_zero K[X] 2)*((X:K[X])^3+C c)
  | succ r ih =>
    let q := 2^r
    let Y : K[X] := X^q
    let Z : K[X] := X^(q-1)
    let B := traceNum c r
    let M := Y^2*X+C c*Z^2
    have q0 : 0 < q := by dsimp [q]; positivity
    have zE : Z*X=Y := by
      dsimp [Z,Y]
      rw [show X^(q-1)*X = (X:K[X])^(q-1+1) by rw [pow_add,pow_one],
        Nat.sub_add_cancel q0]
    have qE : q*2-1=(q-1)*2+1 := by omega
    have shift : traceNum c (r+1)=B^2+M := by
      rw [traceNum,pow_succ (2:ℕ) r, trace_addend c q q0]
    have hyp : B^2+B*Y=Y^3+C (c^q)+Y^2*X+C c*Z^2 := ih
    rw [shift, pow_succ (2:ℕ) r]
    change (B^2+M)^2+(B^2+M)*(X:K[X])^(q*2) =
      ((X:K[X])^(q*2))^3+C (c^(q*2))+((X:K[X])^(q*2))^2*X+
        C c*(X^(q*2-1))^2
    have Zpow : (X:K[X])^(q*2-1)=Z^2*X := by
      dsimp [Z]
      rw [qE,pow_add (X:K[X]) ((q-1)*2) 1,pow_one,pow_mul (X:K[X]) (q-1) 2]
    rw [Zpow,pow_mul (X:K[X]) q 2,pow_mul c q 2,map_pow]
    change (B^2+M)^2+(B^2+M)*Y^2 =
      (Y^2)^3+(C (c^q))^2+(Y^2)^2*X+C c*(Z^2*X)^2
    calc
      _ = (B^2+B*Y)^2+M^2+M*Y^2 := by
        simp only [CharTwo.add_sq,mul_pow]
        ring
      _ = _ := by
        rw [hyp,← zE]
        dsimp [M]
        rw [← zE]
        simp only [CharTwo.add_sq,mul_pow]
        ring_nf
        simp only [show (2:K[X])=0 from CharP.cast_eq_zero _ 2,mul_zero,add_zero]


omit [CharP K 2] in
theorem traceNum_degree_bound (c : K) (r : ℕ) :
    2*(traceNum c r).natDegree ≤ 3*2^r := by
  induction r with
  | zero => simp [traceNum]
  | succ r ih =>
    let B := traceNum c r
    let q := 2^r
    let R : K[X] := X^(q*2-2)*(X^3+C c)
    have q0 : 0<q := by dsimp [q]; positivity
    have dB : (B^2).natDegree ≤ 3*q := by rw [natDegree_pow]; exact ih
    have dC : ((X:K[X])^3+C c).natDegree ≤ 3 := by
      exact (natDegree_add_le _ _).trans (by simp)
    have dR : R.natDegree ≤ 3*q := by
      have H := natDegree_mul_le_of_le (p:=(X:K[X])^(q*2-2))
        (q:=(X:K[X])^3+C c) (m:=q*2-2) (n:=3) (by simp) dC
      change R.natDegree ≤ _ at H
      omega
    change 2*(traceNum c (r+1)).natDegree ≤ _
    rw [show traceNum c (r+1)=B^2+R by rfl,pow_succ (2:ℕ) r]
    have H := (natDegree_add_le (B^2) R).trans (max_le dB dR)
    change 2*(B^2+R).natDegree ≤ 3*(q*2)
    omega

/-- Exact cancellation of the would-be cubic rate at infinity. -/
theorem rawNum_expansion [Fintype K] (c : K) (r : ℕ)
    (hq : Fintype.card K=2^(r+1)) :
    let Y : K[X] := X^(2^(r+1))
    rawNum c r = Y^2*X+Y*X^2+Y*X+(traceNum c (r+1))*X := by
  let q := 2^(r+1)
  let Y : K[X] := X^q
  let Z : K[X] := X^(q-1)
  let B := traceNum c (r+1)
  have cq : c^q=c := by change c^(2^(r+1))=c; rw [← hq]; exact FiniteField.pow_card c
  have H : B^2+B*Y=Y^3+C (c^q)+Y^2*X+C c*Z^2 := traceNum_telescope c (r+1)
  rw [cq] at H
  change rawNum c r = Y^2*X+Y*X^2+Y*X+B*X
  have D : X*actualD K (r+1)=X+Y := by
    rw [unsquared_den_eq]
    change Y-X=X+Y
    simp [sub_eq_add_neg,CharTwo.neg_eq,add_comm]
  rw [rawNum,numerator,D]
  change Y*(X+Y)^2+C c*(1+Z)^2+(B+Y)^2+(B+Y)*(X+Y)=_
  simp only [CharTwo.add_sq,one_pow]
  linear_combination H + (CharP.cast_eq_zero K[X] 2)*(Y^3+C c+C c*Z^2+Y^2)

/-- Highest raw numerator term after cancellation: precisely one
degree more than the raw denominator. -/
theorem rawNum_degree [Fintype K] (c : K) (r : ℕ)
    (hq : Fintype.card K=2^(r+1)) :
    (rawNum c r).natDegree = 2*Fintype.card K+1 := by
  let q := 2^(r+1)
  let Y : K[X] := X^q
  let B := traceNum c (r+1)
  have hq2 : 2≤q := by
    dsimp [q]; rw [pow_succ]
    have h : 1≤2^r := Nat.one_le_pow _ _ (by decide)
    omega
  have db : 2*B.natDegree≤3*q := traceNum_degree_bound c (r+1)
  have dY : Y.natDegree=q := natDegree_X_pow q
  have dY2X : (Y^2*X).natDegree=q*2+1 := by
    dsimp [Y]; rw [←pow_mul,show (X:K[X])^(q*2)*X=X^(q*2+1) by rw [pow_add,pow_one],
      natDegree_X_pow]
  have dBX : (B*X).natDegree≤B.natDegree+1 :=
    natDegree_mul_le_of_le le_rfl (by simp)
  have dyX : (Y*X).natDegree≤q+1 := natDegree_mul_le_of_le dY.le (by simp)
  have dyX2 : (Y*X^2).natDegree≤q+2 := natDegree_mul_le_of_le dY.le (by simp)
  have H1 : ((Y*X+B*X)).natDegree<q*2+1 := by
    have H := natDegree_add_le (Y*X) (B*X)
    have H' : max (q+1) (B.natDegree+1) < q*2+1 := max_lt (by omega) (by omega)
    exact lt_of_le_of_lt (H.trans (max_le_max dyX dBX)) H'
  have H2 : (Y*X^2+(Y*X+B*X)).natDegree < q*2+1 := by
    exact lt_of_le_of_lt (natDegree_add_le _ _) (max_lt (by omega) H1)
  have E : rawNum c r = Y^2*X+(Y*X^2+(Y*X+B*X)) := by
    rw [rawNum_expansion c r hq]
    change Y^2*X+Y*X^2+Y*X+B*X=_
    ring
  rw [E,natDegree_add_eq_left_of_natDegree_lt (by rwa [dY2X]),dY2X,hq]
  change q*2+1=2*q+1
  omega


theorem reduced_degree_gap [Fintype K] (c : K) (r : ℕ)
    (hq : Fintype.card K=2^(r+1)) :
    (frobRational c r).num.natDegree=(frobRational c r).denom.natDegree+1 := by
  let N := rawNum c r
  let D := rawDen K r
  let g := gcd N D
  have d0 : D ≠ 0 := rawDen_nonzero r hq
  have n0 : N ≠ 0 := by
    intro E
    have h := rawNum_degree c r hq
    change N.natDegree = _ at h
    rw [E,natDegree_zero] at h
    omega
  have g0 : g ≠ 0 := fun e => d0 (zero_dvd_iff.mp (e ▸ gcd_dvd_right N D))
  have EgD : g*(D/g)=D := EuclideanDomain.mul_div_cancel' g0 (gcd_dvd_right N D)
  have EgN : g*(N/g)=N := EuclideanDomain.mul_div_cancel' g0 (gcd_dvd_left N D)
  have vd : D/g ≠ 0 := fun e => d0 (by rw [← EgD,e,mul_zero])
  have vn : N/g ≠ 0 := fun e => n0 (by rw [← EgN,e,mul_zero])
  have ed := congrArg Polynomial.natDegree EgD
  have en := congrArg Polynomial.natDegree EgN
  rw [natDegree_mul g0 vd, rawDen_degree r hq] at ed
  rw [natDegree_mul g0 vn, rawNum_degree c r hq] at en
  rw [frobRational,RatFunc.num_div,RatFunc.denom_div _ d0,
    natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr vd)),
    natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr vd))]
  change (N/g).natDegree=(D/g).natDegree+1
  omega

/-- Fully computed projective degree of the concrete rational quotient.
It is not yet an invocation of the curve point-count/cardinality bridge. -/
theorem projective_degree_formula [Fintype K] (c : K) (hc : c ≠ 0) (r : ℕ)
    (hq : Fintype.card K=2^(r+1)) :
    max (frobRational c r).num.natDegree (frobRational c r).denom.natDegree =
      2*Fintype.card K - (∑ a : K, cancelMass c r a) + 1 := by
  rw [reduced_degree_gap c r hq,max_eq_left (by omega),denominator_degree c hc r hq]

end SuperPolyChar2.Part56NativeInfinity
#print axioms SuperPolyChar2.Part56NativeInfinity.traceNum_telescope
#print axioms SuperPolyChar2.Part56NativeInfinity.rawNum_degree

#print axioms SuperPolyChar2.Part56NativeInfinity.projective_degree_formula
