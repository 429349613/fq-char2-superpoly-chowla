import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Formula

/-! # Native Frobenius-minus-identity coordinate in characteristic two

These are the actual chord x-coordinate identities for the ordinary
Kloosterman cubic. They do not assert the pole count or Hasse.
-/
namespace SuperPolyChar2.Part56NativeFrobeniusCoordinate

variable {F : Type*} [Field F] [CharP F 2]

/-- Artin–Schreier Frobenius telescope, with no field-size premise on F. -/
theorem telescope (z f : F) (hz : z^2+z=f) (r : ℕ) :
    z^(2^r) = z + ∑ i ∈ Finset.range r, f^(2^i) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, pow_succ (2:ℕ), pow_mul (z:F)]
    have hpow : (z^(2^r))^2 + z^(2^r) = f^(2^r) := by
      rw [← hz, add_pow_char_pow, ← pow_mul z 2, Nat.mul_comm 2, pow_mul z (2^r) 2]
    linear_combination hpow + ih - (CharP.cast_eq_zero F 2)*(z^(2^r))

omit [CharP F 2] in
/-- On y²+xy=x³+c, put y=x*z. With S=z^q+z and
v=x^q(S+1)/(x+x^q), the slope joining P and -Fr(P) is z+v. -/
theorem chord_slope (x z S : F) (q : ℕ)
    (hden : x+x^q ≠ 0) (hz : z^q=z+S) :
    ((x*z)+(x*z)^q+x^q)/(x+x^q) =
      z+x^q*(S+1)/(x+x^q) := by
  rw [mul_pow,hz]
  field_simp
  ring

/-- The squared slope plus slope plus the two input x-coordinates is
the actual chord output x-coordinate; Artin–Schreier eliminates z. -/
theorem chord_output (x z c v : F) (q : ℕ)
    (hf : z^2+z=x+c/x^2) :
    (z+v)^2+(z+v)+x+x^q = x^q+c/x^2+v^2+v := by
  rw [CharTwo.add_sq]
  linear_combination hf + (CharP.cast_eq_zero F 2)*x

/-- At infinity it is the following equivalent rational expression
that makes the cancellation visible (the separate pole-order proof
will use that w is bounded at infinity). -/
theorem infinity_reexpression (x c S v w : F) (r : ℕ)
    (hS : S^2+S=(x+c/x^2)^(2^r)+(x+c/x^2))
    (hv : v=S+1+w) :
    x^(2^r)+c/x^2+v^2+v = x+c^(2^r)/x^(2*2^r)+w^2+w := by
  rw [hv, CharTwo.add_sq, CharTwo.add_sq, one_pow,
    add_pow_char_pow, div_pow, ← pow_mul] at *
  linear_combination hS + (CharP.cast_eq_zero F 2) * (x^(2^r)+c/x^2+1)


/-- Actual rational x-output of the chord joining P to -Fr(P).
This applies in the generic point field; the expression on the right
belongs to the base rational subfield whenever x and c do. -/
theorem frobenius_minus_id_x (x z c : F) (r : ℕ)
    (hf : z^2+z=x+c/x^2) (hden : x+x^(2^r) ≠ 0) :
    let q := 2^r
    let lam := ((x*z)+(x*z)^q+x^q)/(x+x^q)
    let S := ∑ i ∈ Finset.range r, (x+c/x^2)^(2^i)
    let v := x^q*(S+1)/(x+x^q)
    lam^2+lam+x+x^q = x^q+c/x^2+v^2+v := by
  dsimp only
  rw [chord_slope x z _ _ hden (telescope z _ hf r)]
  exact chord_output x z c _ _ hf


open WeierstrassCurve.Affine in
/-- Same rational output, now specialized from Mathlib's actual
Weierstrass affine addition formulas. For the Kloosterman cubic one
has a₁=1 and a₂=a₃=0. -/
theorem affine_frobenius_minus_id_x [DecidableEq F] (W : WeierstrassCurve.Affine F)
    (h1 : W.a₁=1) (h2 : W.a₂=0) (h3 : W.a₃=0)
    (x z c : F) (r : ℕ) (hf : z^2+z=x+c/x^2) (hden : x+x^(2^r) ≠ 0) :
    let q := 2^r
    let S := ∑ i ∈ Finset.range r, (x+c/x^2)^(2^i)
    let v := x^q*(S+1)/(x+x^q)
    W.addX x (x^q) (W.slope x (x^q) (x*z) (W.negY (x^q) ((x*z)^q))) =
      x^q+c/x^2+v^2+v := by
  dsimp only
  have hx : x ≠ x^(2^r) := by
    intro E
    exact hden (by rw [← E, CharTwo.add_self_eq_zero])
  rw [slope_of_X_ne hx]
  have slope_eq :
      (x*z-W.negY (x^(2^r)) ((x*z)^(2^r)))/(x-x^(2^r)) =
      ((x*z)+(x*z)^(2^r)+x^(2^r))/(x+x^(2^r)) := by
    simp [negY,h1,h3,sub_eq_add_neg,CharTwo.neg_eq,add_assoc]
  rw [slope_eq]
  simpa only [addX,h1,h2,one_mul,sub_eq_add_neg,CharTwo.neg_eq,add_zero] using
    frobenius_minus_id_x x z c r hf hden

end SuperPolyChar2.Part56NativeFrobeniusCoordinate

#print axioms SuperPolyChar2.Part56NativeFrobeniusCoordinate.telescope
#print axioms SuperPolyChar2.Part56NativeFrobeniusCoordinate.chord_slope
#print axioms SuperPolyChar2.Part56NativeFrobeniusCoordinate.chord_output
#print axioms SuperPolyChar2.Part56NativeFrobeniusCoordinate.infinity_reexpression
#print axioms SuperPolyChar2.Part56NativeFrobeniusCoordinate.frobenius_minus_id_x

#print axioms SuperPolyChar2.Part56NativeFrobeniusCoordinate.affine_frobenius_minus_id_x
