import SuperPolyChar2.Part50
import Char2Chowla.Part27a2BStickelbergerGlobalFq
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.Inverse

open Polynomial
open scoped PowerSeries

namespace SuperPolyChar2.Part50InfinityBridge

variable {K : Type*} [Field K]

private noncomputable def series (f : K[X]) : PowerSeries K :=
  (f : PowerSeries K)

private theorem reflect_add_depth (f : K[X]) (n k : ℕ) (hf : f.natDegree ≤ n) :
    f.reflect (n + k) = X ^ k * f.reflect n := by
  have h := Polynomial.reflect_mul (1 : K[X]) f (F := k) (G := n)
    (by simp) hf
  simpa [Polynomial.reflect_one, Nat.add_comm k n] using h

/-- The same infinity residue used by the characteristic-two Möbius phase
can be read from a reciprocal power series, without a splitting field.
The reciprocal numerator is taken at a common bound, not its actual degree. -/
theorem resInf_of_reciprocal (N A : K[X]) (n k : ℕ) (hA : A.Monic)
    (hd : A.natDegree = n) (hn : 0 < n) (hN : N.natDegree ≤ n + k) :
    Char2Chowla.Part11.resInf N A =
      PowerSeries.coeff (k+1) (series (N.reflect (n+k)) * (series A.reverse)⁻¹) := by
  set R := N %ₘ A
  set Q := N /ₘ A
  have hR : R.natDegree ≤ n-1 := by
    change (N %ₘ A).natDegree ≤ n-1
    have h := Polynomial.natDegree_modByMonic_lt N hA (by
      intro h1
      have he := congrArg Polynomial.natDegree h1
      rw [hd, Polynomial.natDegree_one] at he
      omega)
    omega
  have hQ : Q.natDegree ≤ k := by
    change (N /ₘ A).natDegree ≤ k
    rw [Polynomial.natDegree_divByMonic N hA, hd]
    omega
  have hreflect : A.reflect n = A.reverse := by simp [Polynomial.reverse, hd]
  have hRreflect : R.reflect (n+k) = X^(k+1)*R.reflect (n-1) := by
    rw [show n+k = (n-1)+(k+1) by omega, reflect_add_depth R (n-1) (k+1) hR]
  have heq : N.reflect (n+k) = (R.reflect (n+k)) + A.reverse * Q.reflect k := by
    have hdecomp : R + A * Q = N := Polynomial.modByMonic_add_div _ _
    rw [← hreflect]
    conv_lhs => rw [← hdecomp, Polynomial.reflect_add]
    rw [Polynomial.reflect_mul _ _ (le_of_eq hd) hQ]
  have hconst : PowerSeries.constantCoeff (series A.reverse) = 1 := by
    change A.reverse.coeff 0 = 1
    rw [Polynomial.coeff_zero_reverse, hA.leadingCoeff]
  have hunit : series A.reverse * (series A.reverse)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by rw [hconst]; exact one_ne_zero)
  have hmapped : series (N.reflect (n+k)) * (series A.reverse)⁻¹ =
      (PowerSeries.X)^(k+1) * (series (R.reflect (n-1)) * (series A.reverse)⁻¹)
        + series (Q.reflect k) := by
    unfold series at *
    rw [heq, hRreflect]
    push_cast
    rw [add_mul]
    rw [show (A.reverse : PowerSeries K) *
        ((Q.reflect k : K[X]) : PowerSeries K) *
          ((A.reverse : PowerSeries K))⁻¹ =
        ((Q.reflect k : K[X]) : PowerSeries K) by
      rw [mul_right_comm, hunit, one_mul]]
    ring
  have hQ' : (Q.reflect k).natDegree ≤ k :=
    Polynomial.natDegree_reflect_le.trans (max_le le_rfl hQ)
  have hQ0 : PowerSeries.coeff (k+1) (series (Q.reflect k)) = 0 := by
    rw [series, Polynomial.coeff_coe]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hR0 : PowerSeries.constantCoeff (series (R.reflect (n-1))) = R.coeff (n-1) := by
    change (R.reflect (n-1)).coeff 0 = _
    rw [Polynomial.coeff_reflect, Polynomial.revAt_zero]
  rw [hmapped, map_add, hQ0, add_zero, PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl,
    Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, hR0,
    PowerSeries.constantCoeff_inv, hconst, inv_one, mul_one]
  unfold Char2Chowla.Part11.resInf
  rw [hd, ite_eq_right (by omega)]




/-- Reciprocal formula for the normalized residue, including nonmonic
denominators such as a reversed cofactor with arbitrary leading coefficient. -/
theorem resInfK_of_reciprocal (N A : K[X]) (n k : ℕ) (hA : A ≠ 0)
    (hd : A.natDegree = n) (hn : 0 < n) (hN : N.natDegree ≤ n + k) :
    Char2Chowla.Part27a2A.resInfK N A =
      PowerSeries.coeff (k+1) (series (N.reflect (n+k)) * (series A.reverse)⁻¹) := by
  let c : K := A.leadingCoeff
  have hc : c ≠ 0 := leadingCoeff_ne_zero.mpr hA
  let B := C c⁻¹ * A
  have hB : B.Monic := by
    change (C c⁻¹ * A).leadingCoeff = 1
    rw [leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hc]
  have hdB : B.natDegree = n := by
    change (C c⁻¹*A).natDegree = n
    rw [natDegree_C_mul (inv_ne_zero hc), hd]
  have hrev : B.reverse = C c⁻¹ * A.reverse := by
    unfold Polynomial.reverse
    rw [hdB, hd]
    exact Polynomial.reflect_C_mul A _ n
  have hs : series B.reverse = PowerSeries.C c⁻¹ * series A.reverse := by
    unfold series
    rw [hrev]
    push_cast
    rfl
  unfold Char2Chowla.Part27a2A.resInfK
  rw [ite_eq_right hA]
  change c⁻¹ * Char2Chowla.Part11.resInf N B = _
  rw [resInf_of_reciprocal N B n k hB hdB hn hN, hs, PowerSeries.mul_inv_rev,
    PowerSeries.C_inv, inv_inv, ← mul_assoc, PowerSeries.coeff_mul_C]
  calc
    _ = (c⁻¹ * c) * PowerSeries.coeff (k+1) (series (reflect (n+k) N)*(series A.reverse)⁻¹) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hc, one_mul]

/-- Exact reversed derivative with the degree term kept. This term is
responsible for the odd-degree infinity correction. -/
theorem reflect_derivative_exact (f : K[X]) (m : ℕ) (hm : f.natDegree ≤ m) :
    f.derivative.reflect (m-1) =
      C (m : K)*f.reflect m - X*(f.reflect m).derivative := by
  ext n
  by_cases hn : n < m
  · have h1 : n ≤ m-1 := by omega
    have h2 : n ≤ m := by omega
    rw [Polynomial.coeff_reflect, Polynomial.revAt_le h1, Polynomial.coeff_derivative,
      coeff_sub, coeff_C_mul, Polynomial.coeff_reflect, Polynomial.revAt_le h2]
    have hmul : (X * (reflect m f).derivative).coeff n =
        (n : K) * f.coeff (m-n) := by
      cases n with
      | zero => simp
      | succ n =>
        rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, Polynomial.coeff_reflect,
          Polynomial.revAt_le (by omega), Nat.cast_succ]
        ring
    have hh : (((m-1-n : ℕ) : K) + 1) = (m:K) - (n:K) := by
      rw [← Nat.cast_succ, show (m-1-n).succ = m-n by omega, Nat.cast_sub h2]
    rw [hmul, hh, show m-1-n+1=m-n by omega]
    ring
  · rcases Nat.eq_or_lt_of_le (Nat.le_of_not_gt hn) with heq | hgt
    · subst n
      have hD : (f.derivative.reflect (m-1)).coeff m = 0 := by
        by_cases hm0 : m=0
        · subst m
          have hfc : f = C (f.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hm
          rw [hfc, Polynomial.derivative_C, Polynomial.reflect_zero, coeff_zero]
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt ((Polynomial.natDegree_reflect_le.trans
            (max_le le_rfl ((Polynomial.natDegree_derivative_le f).trans (by omega)))).trans_lt (by omega))
      rw [hD, coeff_sub, coeff_C_mul, Polynomial.coeff_reflect, Polynomial.revAt_le le_rfl, Nat.sub_self]
      cases m with
      | zero => simp
      | succ m =>
        rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, Polynomial.coeff_reflect,
          Polynomial.revAt_le le_rfl, Nat.sub_self, Nat.cast_succ]
        ring
    · have hD : (f.derivative.reflect (m-1)).coeff n = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt ((Polynomial.natDegree_reflect_le.trans
          (max_le le_rfl ((Polynomial.natDegree_derivative_le f).trans (by omega)))).trans_lt (by omega))
      have hF : (f.reflect m).natDegree ≤ m := Polynomial.natDegree_reflect_le.trans (max_le le_rfl hm)
      have hR : (f.reflect m).coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hmul : (X * (reflect m f).derivative).coeff n = 0 := by
        cases n with
        | zero => simp
        | succ n => rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, hR, zero_mul]
      rw [hD, coeff_sub, coeff_C_mul, hR, hmul, mul_zero, sub_zero]


private theorem deg_le_mul {f g : K[X]} {a b : ℕ}
    (hf : f.natDegree ≤ a) (hg : g.natDegree ≤ b) :
    (f*g).natDegree ≤ a+b :=
  Polynomial.natDegree_mul_le.trans (Nat.add_le_add hf hg)

private theorem deg_le_pow {f : K[X]} {a : ℕ} (hf : f.natDegree ≤ a) (j : ℕ) :
    (f^j).natDegree ≤ a*j :=
  Polynomial.natDegree_pow_le.trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_right j hf)

private theorem reflect_pow_at (f : K[X]) (a j : ℕ) (hf : f.natDegree ≤ a) :
    (f^j).reflect (a*j) = (f.reflect a)^j := by
  induction j with
  | zero => simp [Polynomial.reflect_one]
  | succ j ih =>
    rw [Nat.mul_succ, pow_succ, Polynomial.reflect_mul _ _ (deg_le_pow hf j) hf, ih,
      pow_succ]

private theorem reflect_X_mul_at (f : K[X]) (a : ℕ) (hf : f.natDegree ≤ a) :
    (X*f).reflect (1+a) = f.reflect a := by
  rw [Polynomial.reflect_mul _ _ (F:=1) (G:=a) (by simp) hf,
    Polynomial.reflect_one_X, one_mul]

/-- Exact reversal of the numerator in the existing Möbius phase. Both
summands of the reversed derivative are retained, including its leading
degree parity at infinity. -/
theorem reflect_swan_numerator [CharP K 2] (E D : K[X]) (m d e : ℕ)
    (hm : E.natDegree ≤ m) (hd : D.natDegree ≤ d) (hrel : m=d+e+1) :
    let R := E.reflect m
    let Q := D.reflect d
    let A := E.derivative.reflect (m-1)
    let B := D.derivative.reflect (d-1)
    let J : K[X] := X^(2*e+1)
    (Char2Chowla.Part27a2A.numPsiK E D).reflect (4*m-2) =
       R*A^3+J*(R*A*B^2+Q*B*A^2+R*A*Q*B+ J*Q*B^3) := by
  dsimp only
  set R := E.reflect m
  set Q := D.reflect d
  set A := E.derivative.reflect (m-1)
  set B := D.derivative.reflect (d-1)
  set J : K[X] := X^(2*e+1)
  have hE' : E.derivative.natDegree ≤ m-1 :=
    (Polynomial.natDegree_derivative_le E).trans (by omega)
  have hD' : D.derivative.natDegree ≤ d-1 :=
    (Polynomial.natDegree_derivative_le D).trans (by omega)
  have hX : (X : K[X]).natDegree ≤ 1 := by simp
  set U := E.derivative^2 + X*D.derivative^2
  set V := E*E.derivative + X*D*D.derivative
  have hU : U.natDegree ≤ (m-1)*2 := by
    unfold U
    by_cases hdz : d=0
    · have hD0 : D.derivative = 0 := by
        rw [Polynomial.eq_C_of_natDegree_le_zero (show D.natDegree ≤ 0 by omega),
          Polynomial.derivative_C]
      simp only [hD0, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
      exact deg_le_pow hE' 2
    · exact (Polynomial.natDegree_add_le _ _).trans
        (max_le (deg_le_pow hE' 2) ((deg_le_mul hX (deg_le_pow hD' 2)).trans (by omega)))
  have hV : V.natDegree ≤ m+(m-1) := by
    unfold V
    apply (Polynomial.natDegree_add_le _ _).trans
    exact max_le (deg_le_mul hm hE') ((deg_le_mul (deg_le_mul hX hd) hD').trans (by omega))
  have hN : Char2Chowla.Part27a2A.numPsiK E D = X*(U*V) + X*((E*E.derivative)*(D*D.derivative)) := by
    unfold Char2Chowla.Part27a2A.numPsiK U V
    dsimp only
    ring
  rw [hN, Polynomial.reflect_add]
  by_cases hdz : d=0
  · have hD0 : D.derivative = 0 := by
      rw [Polynomial.eq_C_of_natDegree_le_zero (show D.natDegree ≤ 0 by omega),
        Polynomial.derivative_C]
    have hB : B=0 := by
      change D.derivative.reflect (d-1) = 0
      rw [hD0, Polynomial.reflect_zero]
    rw [hB, hD0]
    simp only [mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0),
      zero_pow (by decide : 3 ≠ 0), add_zero, Polynomial.reflect_zero]
    rw [show 4*m-2 = 1+((m-1)*2+(m+(m-1))) by omega,
      reflect_X_mul_at _ _ (deg_le_mul hU hV),
      Polynomial.reflect_mul _ _ hU hV]
    have hUe : U.reflect ((m-1)*2)=A^2 := by
      unfold U A
      simp only [hD0, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
      exact reflect_pow_at _ _ _ hE'
    have hVe : V.reflect (m+(m-1))=R*A := by
      unfold V R A
      simp only [hD0, mul_zero, add_zero]
      exact Polynomial.reflect_mul _ _ hm hE'
    rw [hUe, hVe]
    ring
  · have hdpos : 0<d := by omega
    have hUref : U.reflect ((m-1)*2) = A^2+J*B^2 := by
      unfold U
      rw [Polynomial.reflect_add, reflect_pow_at _ _ 2 hE',
        show (m-1)*2 = (1+(d-1)*2)+(2*e+1) by omega,
        reflect_add_depth _ _ _ (deg_le_mul hX (deg_le_pow hD' 2)),
        reflect_X_mul_at _ _ (deg_le_pow hD' 2), reflect_pow_at _ _ 2 hD']
    have hVref : V.reflect (m+(m-1)) = R*A+J*Q*B := by
      unfold V
      rw [Polynomial.reflect_add, Polynomial.reflect_mul _ _ hm hE',
        show m+(m-1) = (1+(d+(d-1)))+(2*e+1) by omega,
        show X*D*D.derivative=X*(D*D.derivative) by ring,
        reflect_add_depth _ _ _ (deg_le_mul hX (deg_le_mul hd hD')),
        reflect_X_mul_at _ _ (deg_le_mul hd hD'),
        Polynomial.reflect_mul _ _ hd hD']
      ring
    have hXV : (X*(U*V)).reflect (4*m-2) = (A^2+J*B^2)*(R*A+J*Q*B) := by
      rw [show 4*m-2 = 1+((m-1)*2+(m+(m-1))) by omega,
        reflect_X_mul_at _ _ (deg_le_mul hU hV),
        Polynomial.reflect_mul _ _ hU hV, hUref, hVref]
    have hXC : (X*((E*E.derivative)*(D*D.derivative))).reflect (4*m-2) = J*R*A*Q*B := by
      have hEF := deg_le_mul hm hE'
      have hDF := deg_le_mul hd hD'
      rw [show 4*m-2 = (1+((m+(m-1))+(d+(d-1)))) + (2*e+1) by omega,
        reflect_add_depth _ _ _ (deg_le_mul hX (deg_le_mul hEF hDF)),
        reflect_X_mul_at _ _ (deg_le_mul hEF hDF), Polynomial.reflect_mul _ _ hEF hDF,
        Polynomial.reflect_mul _ _ hm hE', Polynomial.reflect_mul _ _ hd hD']
      ring
    rw [hXV, hXC]
    ring



/-- Exact reciprocal denominator used in the global phase. -/
theorem reflect_swan_denominator (E D : K[X]) (m d e : ℕ)
    (hD : D ≠ 0)
    (hm : E.natDegree = m) (hd : D.natDegree = d) (hrel : m=d+e+1) :
    let F := E^2+X*D^2
    let M := F*D^2
    M.natDegree = 2*m+2*d ∧
    M.reverse = (E.reverse^2 + X^(2*e+1)*D.reverse^2)*D.reverse^2 := by
  dsimp only
  have hE2 : (E^2).natDegree = m*2 := by rw [Polynomial.natDegree_pow, hm, Nat.mul_comm]
  have hD2 : (D^2).natDegree = d*2 := by rw [Polynomial.natDegree_pow, hd, Nat.mul_comm]
  have hXD : (X*D^2).natDegree = 1+d*2 := by
    rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 hD),
      Polynomial.natDegree_X, hD2]
  have hF : (E^2+X*D^2).natDegree = m*2 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [hXD, hE2]; omega),hE2]
  have hF0 : E^2+X*D^2 ≠ 0 := by
    intro hz
    rw [hz, Polynomial.natDegree_zero] at hF
    omega
  have hM : ((E^2+X*D^2)*D^2).natDegree = m*2+d*2 := by
    rw [Polynomial.natDegree_mul hF0 (pow_ne_zero 2 hD), hF, hD2]
  constructor
  · omega
  · unfold Polynomial.reverse
    rw [hM, hm, hd, Polynomial.reflect_mul _ _ hF.le hD2.le, Polynomial.reflect_add,
      reflect_pow_at E m 2 hm.le, reflect_pow_at D d 2 hd.le]
    have hR : (X*D^2).reflect (m*2) = X^(2*e+1)*(D.reflect d)^2 := by
      rw [show m*2=(1+d*2)+(2*e+1) by omega, reflect_add_depth _ _ _ hXD.le,
        reflect_X_mul_at _ _ hD2.le, reflect_pow_at D d 2 hd.le]
    rw [hR]

private theorem natDegree_swan_numerator (E D : K[X]) (m d e : ℕ)
    (hm : E.natDegree ≤ m) (hd : D.natDegree ≤ d) (hrel : m=d+e+1) :
    (Char2Chowla.Part27a2A.numPsiK E D).natDegree ≤ 4*m-2 := by
  have hE' : E.derivative.natDegree ≤ m-1 :=
    (Polynomial.natDegree_derivative_le E).trans (by omega)
  have hD' : D.derivative.natDegree ≤ d-1 :=
    (Polynomial.natDegree_derivative_le D).trans (by omega)
  have hX : (X : K[X]).natDegree ≤ 1 := by simp
  have hU : (E.derivative^2 + X*D.derivative^2).natDegree ≤ (m-1)*2 := by
    by_cases hdz : d=0
    · have hD0 : D.derivative = 0 := by
        rw [Polynomial.eq_C_of_natDegree_le_zero (show D.natDegree ≤ 0 by omega),
          Polynomial.derivative_C]
      simpa [hD0] using deg_le_pow hE' 2
    · exact (Polynomial.natDegree_add_le _ _).trans
        (max_le (deg_le_pow hE' 2) ((deg_le_mul hX (deg_le_pow hD' 2)).trans (by omega)))
  have hV : (E*E.derivative+X*D*D.derivative).natDegree ≤ m+(m-1) :=
    (Polynomial.natDegree_add_le _ _).trans
      (max_le (deg_le_mul hm hE') ((deg_le_mul (deg_le_mul hX hd) hD').trans (by omega)))
  unfold Char2Chowla.Part27a2A.numPsiK
  dsimp only
  apply (Polynomial.natDegree_add_le _ _).trans
  exact max_le ((deg_le_mul (deg_le_mul hX hU) hV).trans (by omega))
    ((deg_le_mul (deg_le_mul (deg_le_mul (deg_le_mul hX hm) hE') hd) hD').trans (by omega))


section Series

variable [CharP K 2]

private theorem coeff_odd_sq (f : PowerSeries K) (e : ℕ) :
    PowerSeries.coeff (2*e+1) (f^2) = 0 := by
  rw [sq, PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc₂
    (a := 2*e+2) (b := 2*e+2) f f (by omega) (by omega), ← sq]
  rw [← Polynomial.coe_pow, Polynomial.coeff_coe]
  exact Char2Chowla.Part27a1.coeff_sq_odd_K (PowerSeries.trunc (2*e+2) f) e

omit [CharP K 2] in
private theorem constantCoeff_X_pow_pos (l : ℕ) (hl : 0 < l) :
    PowerSeries.constantCoeff ((PowerSeries.X : PowerSeries K)^l) = 0 := by
  rw [map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_X,
    zero_pow (by omega)]

/-- Exact first-order reciprocal division at the moving coefficient.
The omitted terms vanish by the coefficient index, not by estimates. -/
theorem coeff_reciprocal_first_order (N₀ N₁ U V : PowerSeries K) (l : ℕ)
    (hl : 0 < l) (hU : PowerSeries.constantCoeff U ≠ 0) :
    let J : PowerSeries K := PowerSeries.X^l
    let H := U + J*V
    PowerSeries.coeff l ((N₀ + J*N₁)*H⁻¹) =
      PowerSeries.coeff l (N₀*U⁻¹) +
        PowerSeries.constantCoeff (N₁*U⁻¹ + N₀*V*(U⁻¹)^2) := by
  let _ : CharP (PowerSeries K) 2 := charP_of_injective_ringHom PowerSeries.C_injective 2
  dsimp only
  set J : PowerSeries K := PowerSeries.X^l
  set H := U+J*V
  have hJ : PowerSeries.constantCoeff J = 0 := constantCoeff_X_pow_pos l hl
  have hH0 : PowerSeries.constantCoeff H = PowerSeries.constantCoeff U := by
    simp [H, hJ]
  have hH : PowerSeries.constantCoeff H ≠ 0 := hH0 ▸ hU
  have hu := PowerSeries.mul_inv_cancel U hU
  have hh := PowerSeries.mul_inv_cancel H hH
  have hrec : H⁻¹ = U⁻¹ + J*(V*U⁻¹*H⁻¹) := by
    apply (PowerSeries.inv_eq_iff_mul_eq_one hH).2
    rw [add_mul]
    have hcross : J*(V*U⁻¹*H⁻¹)*H = J*V*U⁻¹ := by
      rw [show J*(V*U⁻¹*H⁻¹)*H = J*V*U⁻¹*(H*H⁻¹) by ring, hh, mul_one]
    rw [hcross]
    have hhom : U⁻¹*H = 1+J*V*U⁻¹ := by
      rw [show U⁻¹*H = U*U⁻¹+ J*V*U⁻¹ by dsimp [H]; ring, hu]
    rw [hhom, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have hmul : (N₀+J*N₁)*H⁻¹ =
      N₀*U⁻¹ + J*(N₁*H⁻¹+N₀*V*U⁻¹*H⁻¹) := by
    rw [add_mul]
    nth_rw 1 [hrec]
    ring
  rw [hmul, map_add]
  have hread (p : PowerSeries K) : PowerSeries.coeff l (J*p) =
      PowerSeries.constantCoeff p := by
    change PowerSeries.coeff l (PowerSeries.X^l*p) = _
    rw [PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
  rw [hread]
  simp only [map_add, map_mul, PowerSeries.constantCoeff_inv, hH0, pow_two,
    mul_assoc]


/-- Exact coefficient of the reversed infinity fraction. The branch at
exponent zero avoids interpreting a negative coefficient index as zero. -/
theorem reversedInfinityCoefficient (R Q R' B : PowerSeries K) (e : ℕ)
    (m d : K) (hm : m=0 ∨ m=1) (hd : d=0 ∨ d=1)
    (hR : PowerSeries.constantCoeff R ≠ 0)
    (hQ : PowerSeries.constantCoeff Q ≠ 0)
    (hB : PowerSeries.constantCoeff B = d*PowerSeries.constantCoeff Q) :
    let l := 2*e+1
    let J : PowerSeries K := PowerSeries.X^l
    let A := PowerSeries.C m * R + PowerSeries.X * R'
    let N₀ := R*A^3
    let N₁ := R*A*B^2 + Q*B*A^2 + R*A*Q*B +
        PowerSeries.X^l*Q*B^3
    PowerSeries.coeff l ((N₀+J*N₁)*((R^2+J*Q^2)*Q^2)⁻¹) =
      (if e=0 then 0 else PowerSeries.coeff (2*e-2) (R'^3*R⁻¹*(Q⁻¹)^2))
      + m*PowerSeries.coeff (2*e) (R*R'*(Q⁻¹)^2) + m*(1+d) := by
  let _ : CharP (PowerSeries K) 2 := charP_of_injective_ringHom PowerSeries.C_injective 2
  dsimp only
  set l := 2*e+1
  set J : PowerSeries K := PowerSeries.X^l
  set A := PowerSeries.C m * R + PowerSeries.X * R'
  set N₀ := R*A^3
  set N₁ := R*A*B^2 + Q*B*A^2 + R*A*Q*B + PowerSeries.X^l*Q*B^3
  have hl : 0 < l := by simp [l]
  have hconst : PowerSeries.constantCoeff (R^2*Q^2) ≠ 0 := by
    simp [map_pow, hR, hQ]
  rw [show (R^2+J*Q^2)*Q^2 = R^2*Q^2+J*Q^4 by ring,
    coeff_reciprocal_first_order N₀ N₁ (R^2*Q^2) (Q^4) l hl hconst]
  have hA : PowerSeries.constantCoeff A = m*PowerSeries.constantCoeff R := by
    simp [A]
  have hlast : PowerSeries.constantCoeff (PowerSeries.X^l : PowerSeries K) = 0 :=
    constantCoeff_X_pow_pos _ (by omega)
  have hc : PowerSeries.constantCoeff
      (N₁*(R^2*Q^2)⁻¹+N₀*Q^4*((R^2*Q^2)⁻¹)^2) = m*(1+d) := by
    rw [show (R^2*Q^2)⁻¹ = (R⁻¹)^2*(Q⁻¹)^2 by
      rw [PowerSeries.mul_inv_rev, ← PowerSeries.inv_pow, ← PowerSeries.inv_pow, mul_comm]]
    simp only [N₀, N₁, map_add, map_mul, map_pow, hA, hB,
      PowerSeries.constantCoeff_inv, hlast, zero_mul, add_zero]
    rcases hm with hm | hm <;> rcases hd with hd | hd <;> rw [hm, hd] <;>
      simp only [one_mul, mul_one, zero_mul, mul_zero, zero_pow (by decide : 2 ≠ 0),
        zero_pow (by decide : 3 ≠ 0), zero_add, add_zero] <;>
      field_simp; simp_all [CharTwo.add_self_eq_zero]
  rw [hc]
  have hinv : N₀*(R^2*Q^2)⁻¹ = A^3*R⁻¹*(Q⁻¹)^2 := by
    rw [show (R^2*Q^2)⁻¹ = (R⁻¹)^2*(Q⁻¹)^2 by
      rw [PowerSeries.mul_inv_rev, ← PowerSeries.inv_pow, ← PowerSeries.inv_pow, mul_comm]]
    rw [show N₀*((R⁻¹)^2*(Q⁻¹)^2) =
      (R*R⁻¹)*(A^3*R⁻¹*(Q⁻¹)^2) by unfold N₀; ring,
      PowerSeries.mul_inv_cancel R hR, one_mul]
  rw [hinv]
  have hstep (p : PowerSeries K) (k : ℕ) :
      PowerSeries.coeff l (PowerSeries.X^k*p) =
        if k≤l then PowerSeries.coeff (l-k) p else 0 := PowerSeries.coeff_X_pow_mul' _ _ _
  have hthree : PowerSeries.coeff l
      (PowerSeries.X^3*(R'^3*R⁻¹*(Q⁻¹)^2)) =
      if e=0 then 0 else PowerSeries.coeff (2*e-2) (R'^3*R⁻¹*(Q⁻¹)^2) := by
    rw [hstep]
    by_cases he : e=0
    · simp [he, l]
    · rw [ite_eq_left (by omega), ite_eq_right he, show l-3=2*e-2 by omega]
  rcases hm with hm | hm
  · rw [hm]
    have hA' : A^3*R⁻¹*(Q⁻¹)^2 = PowerSeries.X^3*(R'^3*R⁻¹*(Q⁻¹)^2) := by
      simp [A, hm, mul_pow, mul_assoc]
    rw [hA', hthree]
    simp only [zero_mul, add_zero]
  · rw [hm]
    have hthree_scalar : (3 : PowerSeries K) = 1 := by
      calc
        3 = (2 : PowerSeries K) + 1 := by norm_num
        _ = 1 := by rw [show (2 : PowerSeries K) = 0 from CharP.cast_eq_zero _ 2, zero_add]
    have hA' : A^3*R⁻¹*(Q⁻¹)^2 =
        (R*Q⁻¹)^2 + PowerSeries.X^1*(R*R'*(Q⁻¹)^2) +
        (PowerSeries.X*R'*Q⁻¹)^2 + PowerSeries.X^3*(R'^3*R⁻¹*(Q⁻¹)^2) := by
      simp only [A, hm, map_one, one_mul]
      have hh := PowerSeries.mul_inv_cancel R hR
      linear_combination
        (R^2+PowerSeries.X*R*R'+PowerSeries.X^2*R'^2)*(Q⁻¹)^2*hh +
        (R^2*PowerSeries.X*R'+R*PowerSeries.X^2*R'^2)*R⁻¹*(Q⁻¹)^2*hthree_scalar
    rw [hA', map_add, map_add, map_add, coeff_odd_sq, coeff_odd_sq, zero_add, add_zero,
      hstep, ite_eq_left (by omega), show l-1=2*e by omega, hthree, one_mul]
    simp only [one_mul]
    abel


private theorem natCast_zero_or_one (j : ℕ) : (j:K)=0 ∨ (j:K)=1 := by
  rcases Nat.even_or_odd j with ⟨i, hi⟩ | ⟨i, hi⟩
  · left
    rw [hi, Nat.cast_add, CharTwo.add_self_eq_zero]
  · right
    rw [hi, Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero K 2, zero_mul,
      zero_add, Nat.cast_one]

/-- The canonical infinity residue driving the proven Möbius sign, in
terms of the ordinary even contribution and the parity-dependent carry.
This is an equality in the base field, before taking absolute trace. -/
theorem swan_infinity_residue_exact (E D : K[X]) (m d e : ℕ)
    (hE : E ≠ 0) (hD : D ≠ 0)
    (hm : E.natDegree = m) (hd : D.natDegree = d) (hrel : m=d+e+1) :
    let R := series E.reverse
    let Q := series D.reverse
    let R' := series E.reverse.derivative
    Char2Chowla.Part27a2A.resInfK (Char2Chowla.Part27a2A.numPsiK E D)
      ((E^2+X*D^2)*D^2) =
      (if e=0 then 0 else PowerSeries.coeff (2*e-2) (R'^3*R⁻¹*(Q⁻¹)^2)) +
      (m:K)*PowerSeries.coeff (2*e) (R*R'*(Q⁻¹)^2) + (m:K)*(1+(d:K)) := by
  dsimp only
  obtain ⟨hM, hMrev⟩ := reflect_swan_denominator E D m d e hD hm hd hrel
  have hM0 : (E^2+X*D^2)*D^2 ≠ 0 := by
    intro hz
    rw [hz, Polynomial.natDegree_zero] at hM
    omega
  have hnum : (Char2Chowla.Part27a2A.numPsiK E D).natDegree ≤
      (2*m+2*d)+(2*e) := (natDegree_swan_numerator E D m d e hm.le hd.le hrel).trans (by omega)
  rw [resInfK_of_reciprocal _ _ (2*m+2*d) (2*e) hM0 hM (by omega) hnum,
    hMrev, show 2*m+2*d+2*e=4*m-2 by omega,
    reflect_swan_numerator E D m d e hm.le hd.le hrel]
  have hRE : E.reflect m = E.reverse := by simp [Polynomial.reverse, hm]
  have hQD : D.reflect d = D.reverse := by simp [Polynomial.reverse, hd]
  have hA : reflect (m-1) E.derivative = C (m:K)*E.reverse + X*E.reverse.derivative := by
    rw [reflect_derivative_exact E m hm.le, hRE, CharTwo.sub_eq_add]
  have hB : reflect (d-1) D.derivative = C (d:K)*D.reverse + X*D.reverse.derivative := by
    rw [reflect_derivative_exact D d hd.le, hQD, CharTwo.sub_eq_add]
  rw [hRE, hQD, hA, hB]
  have hR0 : PowerSeries.constantCoeff (series E.reverse) ≠ 0 := by
    change E.reverse.coeff 0 ≠ 0
    rw [Polynomial.coeff_zero_reverse]
    exact leadingCoeff_ne_zero.mpr hE
  have hQ0 : PowerSeries.constantCoeff (series D.reverse) ≠ 0 := by
    change D.reverse.coeff 0 ≠ 0
    rw [Polynomial.coeff_zero_reverse]
    exact leadingCoeff_ne_zero.mpr hD
  have hB0 : PowerSeries.constantCoeff
      (PowerSeries.C (d:K)*series D.reverse + PowerSeries.X*series D.reverse.derivative) =
        (d:K)*PowerSeries.constantCoeff (series D.reverse) := by simp
  have h := reversedInfinityCoefficient (series E.reverse) (series D.reverse)
    (series E.reverse.derivative)
    (PowerSeries.C (d:K)*series D.reverse + PowerSeries.X*series D.reverse.derivative)
    e (m:K) (d:K) (natCast_zero_or_one m) (natCast_zero_or_one d) hR0 hQ0 hB0
  dsimp [series] at h ⊢
  push_cast
  exact h


/-- The even part vanishes when the reciprocal derivative factor has degree
one. The conditional prevents truncating a negative index to index zero. -/
noncomputable def evenInfinityResidue (e : ℕ) (R Q : K[X]) : K :=
  if e=0 then 0 else
    PowerSeries.coeff (2*e-2)
      ((series R.derivative)^3*(series R)⁻¹*((series Q)⁻¹)^2)

/-- The parity-dependent difference term in the exact arithmetic infinity
phase. -/
noncomputable def oddInfinityResidue (e : ℕ) (R Q : K[X]) : K :=
  PowerSeries.coeff (2*e) (series R*series R.derivative*((series Q)⁻¹)^2)

/-- The upstream infinity sign in the global Möbius identity is exactly
the trace of the reciprocal calculation, with its fixed normalization. -/
theorem infSignK_eq_explicit [Fintype K] (E D : K[X]) (m d e : ℕ)
    (hE : E ≠ 0) (hD : D ≠ 0)
    (hm : E.natDegree = m) (hd : D.natDegree = d) (hrel : m=d+e+1) :
    let F := E^2+X*D^2
    Char2Chowla.Part27a2B.infSignK E D =
      Char2Chowla.Part1.signZ2
        ((F.natDegree : ZMod 2) +
          Char2Chowla.Part27a1.trK (evenInfinityResidue e E.reverse D.reverse +
            (m:K)*oddInfinityResidue e E.reverse D.reverse + (m:K)*(1+(d:K))) +
          (if Char2Chowla.Part27a2A.cnConst F.natDegree = 1
            then Char2Chowla.Part27a1.trK (1:K) else 0)) := by
  dsimp only
  unfold Char2Chowla.Part27a2B.infSignK
  dsimp only
  rw [swan_infinity_residue_exact E D m d e hE hD hm hd hrel]
  rfl


omit [CharP K 2] in
private theorem coeff_mul_congr_through {f g f' g' : PowerSeries K} (n : ℕ)
    (hf : ∀ j ≤ n, PowerSeries.coeff j f = PowerSeries.coeff j f')
    (hg : ∀ j ≤ n, PowerSeries.coeff j g = PowerSeries.coeff j g') :
    PowerSeries.coeff n (f*g) = PowerSeries.coeff n (f'*g') := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro a ha
  have hh := Finset.mem_antidiagonal.mp ha
  rw [hf _ (by omega), hg _ (by omega)]

omit [CharP K 2] in
/-- The exact odd infinity term is the polynomial carry from Part 50,
using the coefficients of the inverse cofactor only up to degree 2e. -/
theorem oddInfinityResidue_eq_carry (e : ℕ) (R Q : K[X]) :
    oddInfinityResidue e R Q =
      SuperPolyChar2.Part50.oddInfinityCarry e
        (PowerSeries.trunc (2*e+1) ((series Q)⁻¹)) R := by
  let B := PowerSeries.trunc (2*e+1) ((series Q)⁻¹)
  have hB (i : ℕ) (hi : i ≤ 2*e) :
      PowerSeries.coeff i ((series Q)⁻¹) = PowerSeries.coeff i (series B) := by
    unfold series at ⊢
    rw [Polynomial.coeff_coe]
    unfold B
    rw [PowerSeries.coeff_trunc, ite_eq_left (by omega)]
    rfl
  have hB2 (i : ℕ) (hi : i ≤ 2*e) :
      PowerSeries.coeff i (((series Q)⁻¹)^2) = PowerSeries.coeff i ((series B)^2) := by
    rw [sq, sq]
    exact coeff_mul_congr_through i (fun j hj => hB j (by omega))
      (fun j hj => hB j (by omega))
  unfold oddInfinityResidue SuperPolyChar2.Part50.oddInfinityCarry
  rw [coeff_mul_congr_through _ (fun _ _ => rfl) hB2,
    show series R*series R.derivative*(series B)^2 = series (B^2*R*R.derivative) by
      simp only [series, Polynomial.coe_mul, Polynomial.coe_pow]; ring,
    series, Polynomial.coeff_coe]

/-- At the infinity prime X, Part 50's zero-carry expression, interpreted
in the reciprocal series and read only up to degree 2e-1, is exactly the
even contribution to the genuine Möbius infinity sign. -/
theorem evenInfinityResidue_eq_zeroCarryBit (e : ℕ) (he : 0<e) (R Q : K[X]) :
    let H := X^e*Q
    let T : PowerSeries K := PowerSeries.X
    let D := series H
    let dD := series H.derivative
    let qinv := ((series Q)⁻¹)^2
    evenInfinityResidue e R Q =
      SuperPolyChar2.Part50.zeroCarryBit
        (PowerSeries.coeff (2*e-1)).toAddMonoidHom T
        (T^2*D*dD) qinv (PowerSeries.C (e:K)*T^(2*e-1) + qinv*(D*dD+T*dD^2))
        (fun _ : Unit => series R.derivative) (fun _ : Unit => (series R)⁻¹) () := by
  let _ : CharP (PowerSeries K) 2 := charP_of_injective_ringHom PowerSeries.C_injective 2
  dsimp only
  let T : PowerSeries K := PowerSeries.X
  let H := X^e*Q
  let D := series H
  let dD := series H.derivative
  let Qs := series Q
  let Qd := series Q.derivative
  let a := series R.derivative
  let b := (series R)⁻¹
  let qinv := (Qs⁻¹)^2
  let c := PowerSeries.C (e:K)
  let B := c*Qs+T*Qd
  have hD : D = T^e*Qs := by simp [D, H, series, T, Qs]
  have hdD : dD = T^(e-1)*B := by
    have hP : H.derivative = X^(e-1)*(C (e:K)*Q+X*Q.derivative) := by
      unfold H
      rw [Polynomial.derivative_mul, Polynomial.derivative_X_pow]
      conv_lhs =>
        rw [show (X^e:K[X])=X^(e-1)*X by rw [← pow_succ, show e-1+1=e by omega]]
      ring
    simp only [dD, B, Qs, Qd, c, T, series, hP, Polynomial.coe_add,
      Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_X]
  have hc2 : c^2=c := by
    change (PowerSeries.C (e:K))^2=PowerSeries.C (e:K)
    rcases natCast_zero_or_one (K:=K) e with h | h <;> rw [h] <;> simp
  have hmix : Qs*B+B^2 = T*(Qs*Qd+T*Qd^2) := by
    unfold B
    rw [CharTwo.add_sq, mul_pow, mul_pow, hc2]
    have hz : c*Qs^2+c*Qs^2=0 := CharTwo.add_self_eq_zero _
    linear_combination hz
  have hprod : D*dD+T*dD^2 = T^(2*e)*(Qs*Qd+T*Qd^2) := by
    rw [hD, hdD, mul_pow, ← pow_mul]
    have h1 : T^e*T^(e-1)=T^(2*e-1) := by rw [← pow_add]; congr 1; omega
    have h2 : T*T^((e-1)*2)=T^(2*e-1) := by rw [← pow_succ']; congr 1; omega
    have hx : T^e*Qs*(T^(e-1)*B)+T*(T^((e-1)*2)*B^2) =
        (T^e*T^(e-1))*(Qs*B)+(T*T^((e-1)*2))*B^2 := by ring
    rw [hx, h1, h2, ← mul_add, hmix, ← mul_assoc, ← pow_succ,
      show 2*e-1+1=2*e by omega]
  have hy : T*(a*b) + (T^2*D*dD)*b^2 =
      T*(a*b) + T^(2*e)*(T*Qs*B*b^2) := by
    rw [hD, hdD]
    have hT : T^2*(T^e*T^(e-1)) = T^(2*e)*T := by
      rw [← pow_add, ← pow_add, ← pow_succ]
      congr 1
      omega
    calc
      _ = T*(a*b) + (T^2*(T^e*T^(e-1)))*(Qs*B*b^2) := by ring
      _ = _ := by rw [hT]; ring
  let J := T^(2*e)
  let W := a*b
  let P := T*Qs*B*b^2
  let U := qinv*a^2
  let V := c+T*(qinv*(Qs*Qd+T*Qd^2))
  have hu : (c*T^(2*e-1) + qinv*(D*dD+T*dD^2)) + qinv*a^2 =
      U+T^(2*e-1)*V := by
    rw [hprod, show T^(2*e)=T^(2*e-1)*T by rw [← pow_succ]; congr 1; omega]
    unfold U V
    ring
  let y := T*W+J*P
  have hfactor : (y+y^2)*(U+T^(2*e-1)*V) =
      (T*W+(T*W)^2)*U + J*((W+T*W^2)*V +
        (P+J*P^2)*(U+T^(2*e-1)*V)) := by
    unfold y
    rw [CharTwo.add_sq, mul_pow]
    have hT : T*T^(2*e-1)=J := by unfold J; rw [← pow_succ']; congr 1; omega
    linear_combination (W+T*W^2)*V*hT
  have hdrop (Z : PowerSeries K) :
      PowerSeries.coeff (2*e-1) (J*Z) = 0 := by
    unfold J T
    rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]
  have hread : PowerSeries.coeff (2*e-1) ((T*W+(T*W)^2)*U) =
      evenInfinityResidue e R Q := by
    have hex : (T*W+(T*W)^2)*U = T*(a^3*b*(Qs⁻¹)^2)+(T*a^2*b*Qs⁻¹)^2 := by
      unfold W U qinv
      ring
    rw [hex, map_add]
    have heodd : 2*e-1=2*(e-1)+1 := by omega
    rw [show PowerSeries.coeff (2*e-1) ((T*a^2*b*Qs⁻¹)^2)=0 by
      rw [heodd, coeff_odd_sq], add_zero]
    unfold T evenInfinityResidue Qs b a
    rw [ite_eq_right (by omega)]
    nth_rw 1 [← pow_one (PowerSeries.X:PowerSeries K)]
    rw [PowerSeries.coeff_X_pow_mul',
      ite_eq_left (by omega), show 2*e-1-1=2*e-2 by omega]
  unfold SuperPolyChar2.Part50.zeroCarryBit
  change evenInfinityResidue e R Q = PowerSeries.coeff (2*e-1)
    (((T*(a*b)+(T^2*D*dD)*b^2)+(T*(a*b)+(T^2*D*dD)*b^2)^2)*
      ((c*T^(2*e-1)+qinv*(D*dD+T*dD^2))+qinv*a^2))
  rw [hy, hu]
  change _ = PowerSeries.coeff (2*e-1) ((y+y^2)*(U+T^(2*e-1)*V))
  rw [hfactor, map_add, hdrop, add_zero, hread]


end Series

end SuperPolyChar2.Part50InfinityBridge