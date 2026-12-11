import SuperPolyChar2.Part50FiniteBridge
import SuperPolyChar2.Part50InfinityBridge
import SuperPolyChar2.Part50SignDifferences
import SuperPolyChar2.Part50SwanBridge
import SuperPolyChar2.Part51VdC

open Polynomial
open scoped PowerSeries

namespace SuperPolyChar2.Part51InfinityDegree

open Char2Chowla.Part27a2A Char2Chowla.Part27a1
open Part50 Part50FiniteBridge Part50InfinityBridge

variable {K : Type*} [Field K]

local notation "ps" => Polynomial.toPowerSeries

private def Agree (n : ℕ) (a b : PowerSeries K) : Prop :=
  ∀ j < n, PowerSeries.coeff j a = PowerSeries.coeff j b

private theorem Agree.add {n : ℕ} {a b c d : PowerSeries K}
    (h : Agree n a b) (h' : Agree n c d) : Agree n (a+c) (b+d) := by
  intro j hj
  simp only [map_add, h j hj, h' j hj]

private theorem Agree.mul {n : ℕ} {a b c d : PowerSeries K}
    (h : Agree n a b) (h' : Agree n c d) : Agree n (a*c) (b*d) := by
  intro j hj
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro ⟨i,k⟩ hik
  have hs : i+k=j := by simpa using hik
  rw [h i (by omega), h' k (by omega)]

private theorem Agree.sq {n : ℕ} {a b : PowerSeries K}
    (h : Agree n a b) : Agree n (a^2) (b^2) := by
  simpa only [pow_two] using h.mul h

private theorem agree_refl (n : ℕ) (a : PowerSeries K) : Agree n a a :=
  fun _ _ => rfl

private theorem agree_trunc (n : ℕ) (a : PowerSeries K) :
    Agree n a (ps (PowerSeries.trunc n a)) := by
  intro j hj
  simp [PowerSeries.coeff_trunc, hj]

private noncomputable def inverseTrunc (n : ℕ) (R : K[X]) : K[X] :=
  PowerSeries.trunc n ((ps R)⁻¹)

private theorem inverseTrunc_dvd (n : ℕ) (R : K[X]) (hR : R.coeff 0 ≠ 0) :
    X^n ∣ R * inverseTrunc n R - 1 := by
  rw [Polynomial.X_pow_dvd_iff]
  intro j hj
  have h := (agree_refl n (ps R)).mul (agree_trunc n ((ps R)⁻¹)) j hj
  rw [PowerSeries.mul_inv_cancel _ (by simpa using hR)] at h
  rw [← Polynomial.coeff_coe, Polynomial.coe_sub, map_sub, Polynomial.coe_mul, inverseTrunc, ← h,
    Polynomial.coe_one, sub_self]

private theorem resInfK_X_pow (N : K[X]) (n : ℕ) (hn : 0 < n) :
    resInfK N (X^n) = N.coeff (n-1) := by
  rw [resInfK_of_monic _ (monic_X.pow n)]
  unfold Char2Chowla.Part11.resInf
  rw [natDegree_X_pow, ite_eq_right (by omega)]
  conv_rhs => rw [← Polynomial.modByMonic_add_div N (X^n)]
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul']
  simp [show ¬ n ≤ n-1 by omega]

variable [CharP K 2]

/-- The even reciprocal phase is the actual finite-prime expression at
the uniformizer X, with inverses read in the same truncated ring. -/
theorem evenInfinityResidue_eq_finite (e : ℕ) (he : 0 < e) (R Q : K[X]) :
    evenInfinityResidue e R Q =
      finiteZeroCarryResidue (X^e) Q R (inverseTrunc (2*e) R)
        (inverseTrunc (2*e) Q) := by
  rw [evenInfinityResidue_eq_zeroCarryBit e he]
  unfold zeroCarryBit finiteZeroCarryResidue
  dsimp only
  have hpow : ((X:K[X])^e)^2 = X^(2*e) := by rw [← pow_mul, Nat.mul_comm]
  rw [hpow, resInfK_X_pow _ _ (by omega)]
  have hder := primePower_derivative_factor (K := K) X e he
  simp only [derivative_X, mul_one] at hder
  rw [hder]
  let n := 2*e
  let T : PowerSeries K := PowerSeries.X
  let D := ps ((X:K[X])^e*Q)
  let dD := ps (((X:K[X])^e*Q).derivative)
  let a := ps R.derivative
  let b := (ps R)⁻¹
  let c := (ps Q)⁻¹
  let b' := ps (inverseTrunc n R)
  let c' := ps (inverseTrunc n Q)
  let U := PowerSeries.C (e:K) * T^(2*e-1) + c^2*(D*dD+T*dD^2)
  let U' := PowerSeries.C (e:K) * T^(2*e-1) + c'^2*(D*dD+T*dD^2)
  let y := T*(a*b) + (T^2*D*dD)*b^2
  let y' := T*(a*b') + (T^2*D*dD)*b'^2
  have hb : Agree n b b' := agree_trunc n b
  have hc : Agree n c c' := agree_trunc n c
  have hy : Agree n y y' := ((agree_refl n T).mul ((agree_refl n a).mul hb)).add
    ((agree_refl n (T^2*D*dD)).mul hb.sq)
  have hU : Agree n U U' := (agree_refl n _).add (hc.sq.mul (agree_refl n _))
  have h := (hy.add hy.sq).mul (hU.add (hc.sq.mul (agree_refl n (a^2)))) (2*e-1) (by
    dsimp [n]; omega)
  calc
    _ = PowerSeries.coeff (2*e-1) ((y+y^2)*(U+c^2*a^2)) := rfl
    _ = PowerSeries.coeff (2*e-1) ((y'+y'^2)*(U'+c'^2*a^2)) := h
    _ = _ := by
      rw [← Polynomial.coeff_coe]
      congr 1
      have hcoe : ((↑e:K[X]): PowerSeries K) = PowerSeries.C (e:K) := by
        change (Polynomial.coeToPowerSeries.ringHom (R := K)) (e:K[X]) = _
        rw [map_natCast, map_natCast]
      simp only [y', U', T, D, dD, a, b', c', n, Polynomial.coe_add, Polynomial.coe_mul,
        Polynomial.coe_pow, Polynomial.coe_X, hcoe]
      ring

/-- Boolean degree of the even term of the arithmetic infinity phase. -/
theorem evenInfinity_degree_bounds (e v : ℕ) (hv : 0<v) (R Q : K[X])
    (hR : R.coeff 0 ≠ 0) :
    let f := fun W : K[X] => trK (evenInfinityResidue e (R+X^v*W) Q)
    DiffDegree f (Nat.log2 ((2*e-1)/v)+3) ∧
      (e ≤ v → DiffDegree f 2) ∧ (2*e ≤ v → DiffDegree f 0) := by
  by_cases he : e = 0
  · subst e
    simpa only [evenInfinityResidue, ite_true, map_zero] using
      (show DiffDegree (fun _ : K[X] => (0:ZMod 2)) (Nat.log2 ((2*0-1)/v)+3) ∧
        (0 ≤ v → DiffDegree (fun _ : K[X] => (0:ZMod 2)) 2) ∧
        (2*0 ≤ v → DiffDegree (fun _ : K[X] => (0:ZMod 2)) 0) from
      ⟨DiffDegree.const _ _, fun _ => DiffDegree.const _ _, fun _ => DiffDegree.const _ _⟩)
  · have he' : 0 < e := Nat.pos_of_ne_zero he
    have hpow : ((X:K[X])^e)^2 = X^(2*e) := by rw [← pow_mul, Nat.mul_comm]
    have hRW (W : K[X]) : (R+X^v*W).coeff 0 ≠ 0 := by
      rw [coeff_add, coeff_X_pow_mul', ite_eq_right (by omega), add_zero]
      exact hR
    simp only [evenInfinityResidue_eq_finite e he']
    refine finiteZeroCarryResidue_degree_bounds X Q R (inverseTrunc (2*e) R)
      (inverseTrunc (2*e) Q) (fun W => inverseTrunc (2*e) (R+X^v*W)) e v
      monic_X (by simp) he' hv ?_ ?_
    · rw [hpow]
      exact inverseTrunc_dvd _ _ hR
    · intro W
      rw [hpow]
      exact inverseTrunc_dvd _ _ (hRW W)

/-- The trace of the genuine odd carry is quadratic at every shift depth. -/
theorem oddInfinity_trace_degree (e v : ℕ) (R Q : K[X]) (c : K) :
    DiffDegree (fun W : K[X] => trK (c*oddInfinityResidue e (R+X^v*W) Q)) 2 := by
  simp only [oddInfinityResidue_eq_carry]
  exact ((oddInfinityCarry_ddegree e _ R (X^v)).scale c).postcompose trK

/-- The actual reciprocal infinity bit, including the odd carry and
the fixed normalization, has logarithmic Boolean degree. -/
theorem reciprocalInfinity_trace_degree (e v : ℕ) (hv : 0<v) (R Q : K[X])
    (hR : R.coeff 0 ≠ 0) (c : K) (b : ZMod 2) :
    DiffDegree (fun W : K[X] =>
      trK (evenInfinityResidue e (R+X^v*W) Q + c*oddInfinityResidue e (R+X^v*W) Q) + b)
      (Nat.log2 ((2*e-1)/v)+3) := by
  rw [show (fun W : K[X] =>
      trK (evenInfinityResidue e (R+X^v*W) Q + c*oddInfinityResidue e (R+X^v*W) Q) + b)
      = (fun W => trK (evenInfinityResidue e (R+X^v*W) Q) +
          trK (c*oddInfinityResidue e (R+X^v*W) Q) + b) by
    funext W
    rw [map_add]]
  exact ((evenInfinity_degree_bounds e v hv R Q hR).1.add
    ((oddInfinity_trace_degree e v R Q c).mono (by omega))).add (DiffDegree.const _ _)

/-- Enough multiplicative differences remove the actual reciprocal
infinity sign. -/
theorem delta_reciprocalInfinity_eq_one (e v : ℕ) (hv : 0<v) (R Q : K[X])
    (hR : R.coeff 0 ≠ 0) (c : K) (b : ZMod 2) (ds : List K[X])
    (hlen : Nat.log2 ((2*e-1)/v)+3 < ds.length) (x : K[X]) :
    Char2Chowla.Part27a3A.deltaList ds (fun W =>
      Char2Chowla.Part1.signZ2
        (trK (evenInfinityResidue e (R+X^v*W) Q +
             c*oddInfinityResidue e (R+X^v*W) Q) + b)) x = 1 :=
  Part50SignDifferences.deltaList_signZ2_eq_one_of_diffDegree ds _
    (reciprocalInfinity_trace_degree e v hv R Q hR c b) hlen x

section Driver

open Part50SwanBridge
open Char2Chowla.Part27a2B
variable {V : Type*} [AddCommGroup V]

omit [CharP K 2] in
omit [CharP K 2] in
private theorem degree_comp_addHom {f : K[X] → ZMod 2} {n : ℕ}
    (hf : DiffDegree f n) (L : V →+ K[X]) : DiffDegree (fun x => f (L x)) n := by
  induction n generalizing f with
  | zero =>
    exact fun x y => hf (L x) (L y)
  | succ n ih =>
    intro h
    have hh := ih (hf (L h))
    convert hh using 1
    funext x
    simp [shiftDiff]

/-- The actual wild-infinity trace of an affine even-coordinate driver
has the required degree when its top coefficients are fixed. -/
theorem infinityTrace_degree_of_top_gap (E D : K[X]) (L : V →+ K[X])
    (e v : ℕ) (hv : 0 < v) (hD : D ≠ 0)
    (hrel : E.natDegree = D.natDegree + e + 1)
    (hgap : ∀ x, (L x).natDegree + v ≤ E.natDegree) :
    DiffDegree (fun x => infinityTrace (E+L x) D)
      (Nat.log2 ((2*e-1)/v)+3) := by
  let m := E.natDegree
  let d := D.natDegree
  have hm : 0 < m := by dsimp [m]; omega
  have hE : E ≠ 0 := by intro h; simp [h, m] at hm
  let W : V →+ K[X] := {
    toFun := fun x => (L x).reflect (m-v)
    map_zero' := by simp
    map_add' := fun a b => by rw [map_add, Polynomial.reflect_add] }
  let b : ZMod 2 :=
    trK ((m:K)*(1+(d:K))) +
      (if cnConst (2*m) = 1 then trK (1:K) else 0)
  have hR : E.reverse.coeff 0 ≠ 0 := by
    rw [coeff_zero_reverse]
    exact leadingCoeff_ne_zero.mpr hE
  have h := degree_comp_addHom
    (reciprocalInfinity_trace_degree e v hv E.reverse D.reverse hR (m:K) b) W
  convert h using 1
  funext x
  have hlt : (L x).natDegree < E.natDegree := by have := hgap x; omega
  have hdE : (E+L x).natDegree = m := natDegree_add_eq_left_of_natDegree_lt hlt
  have hNE : E+L x ≠ 0 := by
    intro hzero
    rw [hzero, natDegree_zero] at hdE
    omega
  have hr : (E+L x).reverse = E.reverse + X^v * W x := by
    have hmul := Polynomial.reflect_mul (1:K[X]) (L x) (F := v) (G := m-v)
      (by simp) (by dsimp [m]; have := hgap x; omega)
    have hh : (L x).reflect m = X^v * W x := by
      change (L x).reflect m = X^v * (L x).reflect (m-v)
      have hvle : v ≤ m := by dsimp [m]; have := hgap x; omega
      simpa only [one_mul, Polynomial.reflect_one,
        show v+(m-v)=m by omega] using hmul
    rw [Polynomial.reverse, hdE, Polynomial.reflect_add, hh]
    rfl
  have hdegree : ((E+L x)^2+X*D^2).natDegree = 2*m := by
    have hpow : ((E+L x)^2).natDegree = 2*m := by rw [natDegree_pow, hdE, Nat.mul_comm]
    have hprod : (X*D^2).natDegree = 1+d*2 := by
      rw [natDegree_mul X_ne_zero (pow_ne_zero _ hD),natDegree_X,natDegree_pow]
      simp [d, Nat.mul_comm]
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [hpow,hprod]; dsimp [d,m]; omega), hpow]
  rw [infinityTrace_eq_wildInfinityTrace m d e hNE hD hdE rfl hrel]
  simp only [wildInfinityTrace, hr, hdegree, map_add, b]
  ac_rfl

/-- The actual sign, not a phase placeholder, is erased by enough
directions in an anchored affine fibre. -/
theorem delta_infinityTrace_eq_one_of_top_gap (E D : K[X]) (L : V →+ K[X])
    (e v : ℕ) (hv : 0 < v) (hD : D ≠ 0)
    (hrel : E.natDegree = D.natDegree + e + 1)
    (hgap : ∀ x, (L x).natDegree + v ≤ E.natDegree)
    (ds : List V) (hlen : Nat.log2 ((2*e-1)/v)+3 < ds.length) (x : V) :
    Char2Chowla.Part27a3A.deltaList ds (fun t =>
      Char2Chowla.Part1.signZ2 (infinityTrace (E+L t) D)) x = 1 :=
  Part50SignDifferences.deltaList_signZ2_eq_one_of_diffDegree ds _
    (infinityTrace_degree_of_top_gap E D L e v hv hD hrel hgap) hlen x

variable [Fintype K]

open Part51VdC in
/-- Applying the infinity degree bound to the actual linearized
fibre driver, with the explicit degree loss on its increments. -/
theorem infinityTrace_evenDriver_degree (L : V →+ K[X]) (S Q B F U R D : K[X])
    {r : ℕ} (c : Fin r → K[X]) (e v : ℕ) (hv : 0<v) (hD : D ≠ 0)
    (hrel : (evenDriver L S Q B F U R c 0).natDegree = D.natDegree + e + 1)
    (hgap : ∀ h, (evenDriver L S Q B F U R c h -
      evenDriver L S Q B F U R c 0).natDegree + v ≤ (evenDriver L S Q B F U R c 0).natDegree) :
    DiffDegree (fun x => infinityTrace (evenDriver L S Q B F U R c x) D)
      (Nat.log2 ((2*e-1)/v)+3) := by
  let f := evenDriver L S Q B F U R c
  have htrans (x h : V) : f (x+h) = f x + (f h-f 0) := by
    have hx := evenDriver_shift_formula L S Q B F U R c x h
    have h0 := evenDriver_shift_formula L S Q B F U R c 0 h
    rw [zero_add] at h0
    change evenDriver L S Q B F U R c (x+h) =
      evenDriver L S Q B F U R c x +
        (evenDriver L S Q B F U R c h-evenDriver L S Q B F U R c 0)
    linear_combination hx - h0
  let A : V →+ K[X] := {
    toFun := fun x => f x - f 0
    map_zero' := sub_self _
    map_add' := fun x h => by
      change f (x+h)-f 0 = (f x-f 0)+(f h-f 0)
      rw [htrans]; ring }
  have h := infinityTrace_degree_of_top_gap (f 0) D A e v hv hD hrel hgap
  convert h using 1
  funext x
  change infinityTrace (f x) D = infinityTrace (f 0 + (f x-f 0)) D
  congr 1
  ring

open Part51VdC Part41a Part39a Char2Chowla.Part27b1A in
/-- The terminal two-bin estimate drops the genuine arithmetic infinity
phase on an anchored linearized fibre. -/
theorem bins_drop_actual_infinity [Fintype V]
    (bs : List (Bin V)) (k : ℕ) (g : V → ℝ)
    (L : V →+ K[X]) (S Q B F U R D : K[X]) {r : ℕ} (c : Fin r → K[X])
    (e v : ℕ) (hv : 0 < v) (hD : D ≠ 0)
    (hrel : (evenDriver L S Q B F U R c 0).natDegree = D.natDegree + e + 1)
    (hgap : ∀ h, (evenDriver L S Q B F U R c h -
      evenDriver L S Q B F U R c 0).natDegree + v ≤ (evenDriver L S Q B F U R c 0).natDegree)
    (hlen : Nat.log2 ((2*e-1)/v)+3 < 3*bs.length+k) :
    |wAvg (withBins bs (fun x =>
      (Char2Chowla.Part1.signZ2 (infinityTrace (evenDriver L S Q B F U R c x) D) : ℝ)
        * g x))|^(2^(3*bs.length+k)) ≤
      binPostMean bs [] (fun ds => fullPostMean k ds (fun ts => |wAvg (deltaListR ts g)|)) :=
  bins_with_extra_drop_infinity bs k _ g
    (infinityTrace_evenDriver_degree L S Q B F U R D c e v hv hD hrel hgap) hlen

end Driver

end SuperPolyChar2.Part51InfinityDegree
