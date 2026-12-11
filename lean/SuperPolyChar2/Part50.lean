import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Finite differences of prime-power phase expressions -/

namespace SuperPolyChar2.Part50

variable {V R S : Type*}

/-- Additive differences in the parameter. -/
def shiftDiff [Add V] [Sub R] (h : V) (f : V → R) (x : V) : R :=
  f (x + h) - f x

/-- Degree at most n, in the finite-difference sense. For bit-valued functions
on a finite elementary abelian 2-group this is the Boolean algebraic degree. -/
def DiffDegree [Add V] [Sub R] (f : V → R) : ℕ → Prop
  | 0 => ∀ x y, f x = f y
  | n + 1 => ∀ h, DiffDegree (shiftDiff h f) n

section Degree
variable [AddCommGroup V] [CommRing R]

theorem DiffDegree.const (c : R) (n : ℕ) : DiffDegree (fun _ : V => c) n := by
  induction n generalizing c with
  | zero => intro x y; rfl
  | succ n ih =>
    intro h
    have heq : shiftDiff h (fun _ : V => c) = (fun _ : V => (0:R)) := by
      funext x
      exact sub_self c
    rw [heq]
    exact ih 0

theorem DiffDegree.succ {f : V → R} {n : ℕ} (hf : DiffDegree f n) :
    DiffDegree f (n + 1) := by
  induction n generalizing f with
  | zero =>
    intro h x y
    simp [shiftDiff, hf (x+h) x, hf (y+h) y]
  | succ n ih =>
    intro h
    exact ih (hf h)

theorem DiffDegree.mono {f : V → R} {m n : ℕ} (hf : DiffDegree f m) (h : m ≤ n) :
    DiffDegree f n := by
  induction h with
  | refl => exact hf
  | step h ih => exact ih.succ

theorem DiffDegree.add {f g : V → R} {n : ℕ}
    (hf : DiffDegree f n) (hg : DiffDegree g n) :
    DiffDegree (fun x => f x + g x) n := by
  induction n generalizing f g with
  | zero =>
    intro x y
    change f x + g x = f y + g y
    rw [hf x y, hg x y]
  | succ n ih =>
    intro h
    simpa [show shiftDiff h (fun x => f x + g x) =
      (fun x => shiftDiff h f x + shiftDiff h g x) by
      funext x; simp [shiftDiff]; ring] using ih (hf h) (hg h)

theorem DiffDegree.translate {f : V → R} {n : ℕ} (hf : DiffDegree f n) (a : V) :
    DiffDegree (fun x => f (x + a)) n := by
  induction n generalizing f with
  | zero => intro x y; exact hf (x+a) (y+a)
  | succ n ih =>
    intro h
    simpa [show shiftDiff h (fun x => f (x+a)) =
      (fun x => shiftDiff h f (x+a)) by
      funext x; simp only [shiftDiff]; rw [add_right_comm x h a]]
      using ih (hf h)

theorem DiffDegree.mul {f g : V → R} {m n : ℕ}
    (hf : DiffDegree f m) (hg : DiffDegree g n) :
    DiffDegree (fun x => f x * g x) (m + n) := by
  induction m generalizing f g n with
  | zero =>
    simp only [zero_add]
    induction n generalizing g with
    | zero =>
      intro x y
      change f x * g x = f y * g y
      rw [hf x y, hg x y]
    | succ n ih =>
      intro h
      have heq : shiftDiff h (fun x => f x * g x) =
          (fun x => f x * shiftDiff h g x) := by
        funext x
        simp only [shiftDiff]
        rw [hf (x + h) x]
        ring
      rw [heq]
      exact ih (hg h)
  | succ m ihm =>
    induction n generalizing g with
    | zero =>
      intro h
      have heq : shiftDiff h (fun x => f x * g x) =
          (fun x => shiftDiff h f x * g x) := by
        funext x
        simp only [shiftDiff]
        rw [hg (x + h) x]
        ring
      rw [heq]
      exact ihm (hf h) hg
    | succ n ihn =>
      intro h
      have heq : shiftDiff h (fun x => f x * g x) =
          (fun x => shiftDiff h f x * g (x + h) + f x * shiftDiff h g x) := by
        funext x
        simp only [shiftDiff]
        ring
      rw [heq]
      have h1 := ihm (hf h) ((hg).translate h)
      have h2 := ihn (hg h)
      change DiffDegree _ ((m+1)+n)
      rw [show (m+1)+n = m+(n+1) by omega]
      exact h1.add (by rwa [show m+(n+1) = (m+1)+n by omega])

theorem DiffDegree.sum {ι : Type*} (s : Finset ι) (f : ι → V → R) (n : ℕ)
    (hf : ∀ j ∈ s, DiffDegree (f j) n) :
    DiffDegree (fun x => ∑ j ∈ s, f j x) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using DiffDegree.const (V := V) (0 : R) n
  | insert j s hjs ih =>
    simpa only [Finset.sum_insert hjs] using
      (hf j (Finset.mem_insert_self j s)).add
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem DiffDegree.addHom (f : V →+ R) : DiffDegree f 1 := by
  intro h x y
  simp [shiftDiff, map_add]

theorem DiffDegree.affine (c : R) (f : V →+ R) :
    DiffDegree (fun x => c + f x) 1 :=
  (DiffDegree.const c 1).add (DiffDegree.addHom f)

theorem DiffDegree.scale {f : V → R} {n : ℕ} (hf : DiffDegree f n) (a : R) :
    DiffDegree (fun x => a * f x) n := by
  simpa only [zero_add] using (DiffDegree.const (V := V) a 0).mul hf

theorem DiffDegree.postcompose [CommRing S] {f : V → R} {n : ℕ}
    (hf : DiffDegree f n) (a : R →+ S) : DiffDegree (fun x => a (f x)) n := by
  induction n generalizing f with
  | zero =>
    intro x y
    change a (f x) = a (f y)
    rw [hf x y]
  | succ n ih =>
    intro h
    have heq : shiftDiff h (fun x => a (f x)) =
        (fun x => a (shiftDiff h f x)) := by
      funext x
      simp [shiftDiff]
    rw [heq]
    exact ih (hf h)

end Degree

section CharacteristicTwo
variable [AddCommGroup V] [CommRing R] [CharP R 2]

private theorem add_self_eq_zero (a : R) : a + a = 0 := by
  have ht : (2:R) = 0 := CharP.cast_eq_zero R 2
  rw [← two_mul, ht, zero_mul]

private def squareAddHom : R →+ R where
  toFun x := x ^ 2
  map_zero' := by simp
  map_add' a b := by
    rw [add_sq, show (2 : R) = 0 from CharP.cast_eq_zero R 2]
    simp

theorem DiffDegree.square {f : V → R} {n : ℕ} (hf : DiffDegree f n) :
    DiffDegree (fun x => (f x)^2) n :=
  hf.postcompose squareAddHom

theorem DiffDegree.pow_of_lt_two_pow {f : V → R} (hf : DiffDegree f 1)
    {k j : ℕ} (hj : j < 2^k) :
    DiffDegree (fun x => (f x)^j) k := by
  induction k generalizing j with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst j
    simp only [pow_zero]
    exact DiffDegree.const 1 0
  | succ k ih =>
    have hj' : j / 2 < 2^k := by
      rw [pow_succ] at hj
      omega
    have hs := (ih hj').square
    by_cases he : j % 2 = 0
    · have hexp : j = j / 2 * 2 := by omega
      have heq : (fun x => (f x)^j) = (fun x => ((f x)^(j/2))^2) := by
        funext x
        rw [← pow_mul, ← hexp]
      rw [heq]
      exact hs.succ
    · have hexp : j = j / 2 * 2 + 1 := by omega
      have heq : (fun x => (f x)^j) =
          (fun x => ((f x)^(j/2))^2 * f x) := by
        funext x
        rw [← pow_mul, ← pow_succ, ← hexp]
      rw [heq]
      exact hs.mul hf

private theorem lt_two_pow_log2_succ (a : ℕ) : a < 2^(a.log2+1) := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    rw [Nat.log2_def]
    split
    · rename_i h
      have hb := ih (a/2) (by omega)
      rw [pow_succ, pow_succ]
      omega
    · norm_num
      omega

private theorem one_add_mul_geom (a : R) (n : ℕ) :
    (1 + a) * (∑ i ∈ Finset.range n, a^i) = 1 + a^n := by
  induction n with
  | zero => simpa using (add_self_eq_zero (1 : R)).symm
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    have h : a^n + a^n = 0 := add_self_eq_zero _
    linear_combination h

/-- Truncated geometric inverse in a characteristic-two residue algebra. -/
def geometricInverse (b : R) (u : V → R) (J : ℕ) (x : V) : R :=
  b * (∑ j ∈ Finset.range (J+1), (b * u x)^j)

omit [AddCommGroup V] in
theorem geometricInverse_mul (a b : R) (u : V → R) (J : ℕ) (x : V)
    (hab : a*b = 1) (hnil : (b * u x)^(J+1) = 0) :
    (a + u x) * geometricInverse b u J x = 1 := by
  unfold geometricInverse
  rw [← mul_assoc, add_mul, hab, mul_comm (u x) b, one_add_mul_geom, hnil, add_zero]

theorem DiffDegree.geometricInverse (b : R) (u : V →+ R) (J : ℕ) :
    DiffDegree (geometricInverse b u J) (J.log2+1) := by
  apply DiffDegree.scale
  apply DiffDegree.sum
  intro j hj
  have hj' := Finset.mem_range.mp hj
  exact ((DiffDegree.addHom u).scale b).pow_of_lt_two_pow
    (lt_of_le_of_lt (by omega : j ≤ J) (lt_two_pow_log2_succ J))

/-- The bit computed by the zero-carry residue expression. The fixed pieces
encode the powers of the prime and the terms involving the fixed cofactor. -/
def zeroCarryBit [CommRing S] (residue : R →+ S) (T c qinv u₀ : R)
    (dE invE : V → R) (x : V) : S :=
  let y := T * (dE x * invE x) + c * (invE x)^2
  let u := u₀ + qinv * (dE x)^2
  residue ((y+y^2)*u)

theorem DiffDegree.zeroCarryBit [CommRing S] (residue : R →+ S) (T c qinv u₀ : R)
    {dE invE : V → R} {k : ℕ}
    (hd : DiffDegree dE 1) (hi : DiffDegree invE k) :
    DiffDegree (zeroCarryBit residue T c qinv u₀ dE invE) (k+2) := by
  let y : V → R := fun x => T * (dE x * invE x) + c * (invE x)^2
  let u : V → R := fun x => u₀ + qinv * (dE x)^2
  have hy : DiffDegree y (1+k) :=
    ((hd.mul hi).scale T).add ((hi.square.scale c).mono (by omega))
  have hu : DiffDegree u 1 :=
    (DiffDegree.const u₀ 1).add ((hd.square).scale qinv)
  have hprod := (hy.add hy.square).mul hu
  have hfinal := hprod.postcompose residue
  rw [show 1+k+1 = k+2 by omega] at hfinal
  exact hfinal


private theorem square_add (a b : R) : (a+b)^2 = a^2+b^2 :=
  (squareAddHom : R →+ R).map_add a b

/-- At depth at least half the truncation, the only potentially
higher-degree term is a single explicit cross term. -/
theorem zeroCarryBit_quadratic_of_cross [CommRing S] (residue : R →+ S)
    (T c qinv u₀ d₀ b : R) (u δ : V →+ R) (hU : ∀ W, (u W)^2 = 0)
    (hcross : DiffDegree (fun W => T*b^2*qinv*u W*(δ W)^3) 2) :
    DiffDegree (zeroCarryBit residue T c qinv u₀
      (fun W => d₀+δ W) (fun W => b+b^2*u W)) 2 := by
  let j : V → R := fun W => b^2*u W
  let y₀ := T*d₀*b+c*b^2
  let y₁ : V → R := fun W => T*(d₀*j W+b*δ W)
  let y₂ : V → R := fun W => T*(δ W*j W)
  let U₀ := u₀+qinv*d₀^2
  let U₁ : V → R := fun W => qinv*(δ W)^2
  let Z : V → R := fun W => (y₀+y₀^2)+(y₁ W+(y₁ W)^2)
  have hj := (DiffDegree.addHom u).scale (b^2)
  have hδ := DiffDegree.addHom δ
  have hy₁ : DiffDegree y₁ 1 := ((hj.scale d₀).add (hδ.scale b)).scale T
  have hy₂ : DiffDegree y₂ 2 := (hδ.mul hj).scale T
  have hU₁ : DiffDegree U₁ 1 := hδ.square.scale qinv
  have hZ : DiffDegree Z 1 := (DiffDegree.const (y₀+y₀^2) 1).add (hy₁.add hy₁.square)
  have h1 := hZ.mul ((DiffDegree.const U₀ 1).add hU₁)
  have h2 : DiffDegree (fun W => y₂ W*U₀) 2 := by
    simpa only [Nat.add_zero] using hy₂.mul (DiffDegree.const U₀ 0)
  have h3 := h1.add h2 |>.add hcross
  have heq : zeroCarryBit residue T c qinv u₀ (fun W => d₀+δ W) (fun W => b+b^2*u W)
      = fun W => residue (Z W*(U₀+U₁ W) + y₂ W*U₀ + T*b^2*qinv*u W*(δ W)^3) := by
    funext W
    unfold zeroCarryBit
    dsimp only
    congr 1
    have hj0 : (j W)^2 = 0 := by simp [j, mul_pow, hU W]
    have hy₂0 : (y₂ W)^2 = 0 := by simp [y₂, mul_pow, hj0]
    have hY : T*((d₀+δ W)*(b+b^2*u W))+ c*(b+b^2*u W)^2 = y₀+y₁ W+y₂ W := by
      change T*((d₀+δ W)*(b+j W))+ c*(b+j W)^2 = y₀+y₁ W+y₂ W
      rw [square_add, hj0, add_zero]
      dsimp [y₀,y₁,y₂]
      ring
    rw [hY, square_add, square_add, hy₂0, add_zero, square_add d₀ (δ W)]
    dsimp [Z,U₀,U₁,y₂,j]
    ring
  rw [heq]
  exact h3.postcompose residue

end CharacteristicTwo

section PolynomialCarry

open Polynomial
variable {K : Type*} [Field K] [CharP K 2]

/-- The odd reciprocal correction before composing with an absolute trace.
Here B is the truncation of the reciprocal of the fixed reversed D. -/
noncomputable def oddInfinityCarry (e : ℕ) (B E : K[X]) : K :=
  (B^2 * E * derivative E).coeff (2*e)

private noncomputable def polynomialAffineShift (M : K[X]) : K[X] →+ K[X] where
  toFun W := M * W
  map_zero' := by simp
  map_add' W W' := by simp [mul_add]

private noncomputable def polynomialDerivativeShift (M : K[X]) : K[X] →+ K[X] where
  toFun W := derivative (M * W)
  map_zero' := by simp
  map_add' W W' := by simp [mul_add]

omit [CharP K 2] in
/-- The explicit odd-infinity carry is quadratic in every affine shift. -/
theorem oddInfinityCarry_ddegree (e : ℕ) (B E₀ M : K[X]) :
    DiffDegree (fun W : K[X] => oddInfinityCarry e B (E₀+M*W)) 2 := by
  have hE : DiffDegree (fun W : K[X] => E₀+M*W) 1 :=
    DiffDegree.affine E₀ (polynomialAffineShift M)
  have hD : DiffDegree (fun W : K[X] => derivative (E₀+M*W)) 1 := by
    have hh := DiffDegree.affine (derivative E₀) (polynomialDerivativeShift M)
    change DiffDegree (fun W : K[X] => derivative E₀ + derivative (M*W)) 1 at hh
    simpa only [derivative_add] using hh
  have h := (hE.mul hD).scale (B^2)
  have hh := h.postcompose (lcoeff K (2*e)).toAddMonoidHom
  change DiffDegree (fun W : K[X] => (B^2*((E₀+M*W)*derivative (E₀+M*W))).coeff (2*e)) 2 at hh
  simpa only [oddInfinityCarry, mul_assoc] using hh

omit [CharP K 2] in
/-- The carry only reads the coefficients through index 2e+1. This is the
threshold 2e+2 for an odd reciprocal shift, not the even threshold 2e. -/
theorem oddInfinityCarry_congr (e : ℕ) (B E W : K[X]) :
    oddInfinityCarry e B (E + X^(2*e+2)*W) = oddInfinityCarry e B E := by
  let a : K[X] := X^(2*e+1)
  let b : K[X] := C ((2*e+2 : ℕ) : K)*W + X*derivative W
  have hshift : X^(2*e+2)*W = a*(X*W) := by
    simp only [a, ← mul_assoc, ← pow_succ]
  have hd : derivative (X^(2*e+2)*W) = a*b := by
    rw [derivative_mul, derivative_X_pow]
    simp only [a, b, show 2*e+2-1 = 2*e+1 by omega, mul_add, pow_succ]
    ring
  unfold oddInfinityCarry
  rw [derivative_add, hd, hshift]
  have heq : B^2 * (E+a*(X*W)) * (derivative E+a*b) =
      B^2 * E * derivative E +
        a * (B^2*(E*b+(X*W)*derivative E+a*(X*W)*b)) := by ring
  rw [heq, coeff_add]
  have hz : (a * (B^2*(E*b+(X*W)*derivative E+a*(X*W)*b))).coeff (2*e) = 0 := by
    rw [show a = X^(2*e+1) from rfl, coeff_X_pow_mul']
    simp [show ¬ 2*e+1 ≤ 2*e by omega]
  rw [hz, add_zero]

/-- In characteristic two the reversed derivative of the quadratic normal
form has a parity-dependent constant lift term. This polynomial identity is
stated over a general coefficient ring to expose the term before reduction. -/
theorem reciprocalDerivative_identity {A : Type*} [CommRing A] (m l : ℕ)
    (E Q : A[X]) :
    let H := E^2 + X^l * Q^2
    C (2*(m:A))*H-X*derivative H =
      C (2*(m:A))*E^2-X*(C 2*E*derivative E)
       + (C (2*(m:A)) * (X^l*Q^2) - X*derivative (X^l*Q^2)) := by
  dsimp
  rw [derivative_add, derivative_pow]
  simp only [pow_one, Nat.reduceSubDiff, Nat.cast_ofNat]
  ring

end PolynomialCarry

section PrimePower

open Polynomial
variable {K : Type*} [Field K] [CharP K 2]
variable [CommRing R] [CharP R 2] [CommRing S]

/-- The exponent of the explicit finite zero-carry expression, evaluated in
any residue algebra. The two inverse coefficients are supplied in that
algebra. This is the expression itself, not a global factorization theorem. -/
noncomputable def primePowerBit (π : K[X] →+* R) (readResidue : R →+ S)
    (P Q E₀ : K[X]) (e v : ℕ) (E₀inv QinvSq : R) (W : K[X]) : S :=
  let D := P^e * Q
  let c := π (X^2 * D * derivative D)
  let u₀ := π ((e : K[X]) * P^(2*e-1) * derivative P)
    + QinvSq * π (D * derivative D + X * (derivative D)^2)
  let vary := fun W : K[X] => π (P^v * W)
  let dE := fun W : K[X] => π (derivative (E₀ + P^v*W))
  zeroCarryBit readResidue (π X) c QinvSq u₀ dE
    (geometricInverse E₀inv vary ((2*e-1)/v)) W

omit [CharP K 2] in
/-- The geometric inverse used in the formula is an inverse in the residue
algebra, not just a formal substitution. -/
theorem primePower_geometricInverse (π : K[X] →+* R)
    (P E₀ : K[X]) (e v : ℕ) (W : K[X]) (b : R)
    (he : 0 < e) (hv : 0 < v) (hmod : π (P^(2*e)) = 0)
    (hinv : π E₀ * b = 1) :
    π (E₀+P^v*W) * geometricInverse b (fun W : K[X] => π (P^v*W))
      ((2*e-1)/v) W = 1 := by
  rw [map_add]
  apply geometricInverse_mul _ b _ _ _ hinv
  have hle : 2*e ≤ ((2*e-1)/v+1)*v := by
    have hh := (Nat.div_lt_iff_lt_mul hv).mp
      (Nat.lt_succ_self ((2*e-1)/v))
    have hh' : 2*e-1 < ((2*e-1)/v+1)*v := hh
    omega
  have hz : (π P)^(((2*e-1)/v+1)*v) = 0 := by
    rw [show ((2*e-1)/v+1)*v = 2*e + (((2*e-1)/v+1)*v - 2*e) by omega, pow_add]
    rw [show (π P)^(2*e) = 0 by simpa only [map_pow] using hmod, zero_mul]
  rw [map_mul, map_pow, mul_pow, mul_pow, ← pow_mul, Nat.mul_comm v, hz]
  ring

omit [CharP K 2] in
/-- The logarithmic finite-difference bound for the explicit finite
prime-power expression. -/
theorem primePowerBit_log_degree (π : K[X] →+* R) (readResidue : R →+ S)
    (P Q E₀ : K[X]) (e v : ℕ) (E₀inv QinvSq : R) :
    DiffDegree (primePowerBit π readResidue P Q E₀ e v E₀inv QinvSq)
      (Nat.log2 ((2*e-1)/v)+3) := by
  let u := π.toAddMonoidHom.comp (polynomialAffineShift (P^v))
  have hI := DiffDegree.geometricInverse E₀inv u ((2*e-1)/v)
  have hD : DiffDegree (fun W : K[X] => π (derivative (E₀+P^v*W))) 1 := by
    have hh := (DiffDegree.affine (derivative E₀) (polynomialDerivativeShift (P^v))).postcompose
        π.toAddMonoidHom
    change DiffDegree (fun W : K[X] => π (derivative E₀ + derivative (P^v*W))) 1 at hh
    simpa only [derivative_add] using hh
  unfold primePowerBit
  apply DiffDegree.zeroCarryBit _ _ _ _ _ hD
  exact hI


omit [CharP R 2] in
/-- Once the shift vanishes modulo the even prime-power truncation, so does
its derivative. The latter uses the characteristic-two square, not a
generic assertion that differentiation descends modulo every ideal. -/
theorem primePowerDerivative_eq_at_depth (π : K[X] →+* R) (P E₀ : K[X])
    (e v : ℕ) (hv : 2*e ≤ v) (hmod : π (P^(2*e)) = 0) (W : K[X]) :
    π (derivative (E₀+P^v*W)) = π (derivative E₀) := by
  have hSq : derivative ((P^e)^2) = 0 := by
    rw [pow_two, derivative_mul, mul_comm (P^e) (derivative (P^e))]
    exact add_self_eq_zero _
  have hP : π ((P^e)^2) = 0 := by
    rw [← pow_mul, Nat.mul_comm e 2]
    exact hmod
  have hs : P^v*W = (P^e)^2 * (P^(v-2*e)*W) := by
    rw [← pow_mul, ← mul_assoc, ← pow_add]
    congr 2
    omega
  rw [hs, derivative_add, derivative_mul, hSq]
  simp [hP]

omit [CharP R 2] in
theorem primePowerBit_constant_at_depth (π : K[X] →+* R) (readResidue : R →+ S)
    (P Q E₀ : K[X]) (e v : ℕ) (E₀inv QinvSq : R)
    (he : 0 < e) (hv : 2*e ≤ v) (hmod : π (P^(2*e)) = 0) :
    DiffDegree (primePowerBit π readResidue P Q E₀ e v E₀inv QinvSq) 0 := by
  have hJ : (2*e-1)/v = 0 := Nat.div_eq_of_lt (by omega)
  intro W₁ W₂
  unfold primePowerBit
  simp only [primePowerDerivative_eq_at_depth π P E₀ e v hv hmod, hJ,
    zeroCarryBit, geometricInverse, zero_add, Finset.sum_range_one, pow_zero, mul_one]


omit [CharP R 2] in
private theorem pow_zero_of_pow_zero_of_le (p : R) {a b : ℕ}
    (ha : p^a = 0) (hab : a ≤ b) : p^b = 0 := by
  rw [show b = a+(b-a) by omega, pow_add, ha, zero_mul]

/-- The sharp high-depth bound for the finite residue expression. In the
simple-prime boundary case the apparent cubic cross term is a fourth
Frobenius power, hence additive. -/
theorem primePowerBit_quadratic_at_half_depth (π : K[X] →+* R)
    (readResidue : R →+ S) (P Q E₀ : K[X]) (e v : ℕ) (b qinv : R)
    (he : 0 < e) (hv : e ≤ v) (hmod : π (P^(2*e)) = 0) :
    DiffDegree (primePowerBit π readResidue P Q E₀ e v b qinv) 2 := by
  by_cases hlarge : 2*e ≤ v
  · exact (primePowerBit_constant_at_depth π readResidue P Q E₀ e v b qinv
      he hlarge hmod).mono (by decide)
  · have hv0 : 0 < v := by omega
    have hJ : (2*e-1)/v=1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    let u := π.toAddMonoidHom.comp (polynomialAffineShift (P^v))
    let δ := π.toAddMonoidHom.comp (polynomialDerivativeShift (P^v))
    let D := P^e*Q
    let c := π (X^2*D*derivative D)
    let u₀ := π ((e:K[X])*P^(2*e-1)*derivative P) +
      qinv*π (D*derivative D + X*(derivative D)^2)
    have hp : (π P)^(2*e)=0 := by simpa only [map_pow] using hmod
    have hu₁ (W : K[X]) : u W = (π P)^v*π W := by
      change π (P^v*W)=_
      rw [map_mul,map_pow]
    have hu (W : K[X]) : (u W)^2=0 := by
      rw [hu₁,mul_pow,← pow_mul,pow_zero_of_pow_zero_of_le _ hp (by omega : 2*e ≤ v*2),
        zero_mul]
    have hδ₁ (W : K[X]) : δ W =
        (π P)^(v-1)*π (C (v:K)*derivative P*W+P*derivative W) := by
      change π (derivative (P^v*W)) = _
      have heq : derivative (P^v*W) =
          P^(v-1)*(C (v:K)*derivative P*W+P*derivative W) := by
        rw [derivative_mul,derivative_pow,show P^v = P^(v-1)*P by rw [←pow_succ]; congr 1; omega]
        ring
      rw [heq,map_mul,map_pow]
    have hcross : DiffDegree (fun W : K[X] => (π X)*b^2*qinv*u W*(δ W)^3) 2 := by
      by_cases he₂ : 2 ≤ e
      · have hz : (π P)^(v+(v-1)*3)=0 :=
          pow_zero_of_pow_zero_of_le _ hp (by omega)
        have hz' (W : K[X]) : (π X)*b^2*qinv*u W*(δ W)^3=0 := by
          rw [hu₁,hδ₁,mul_pow,←pow_mul]
          calc
            _ = (π X)*b^2*qinv*(π P)^(v+(v-1)*3)*π W*
                (π (C (v:K)*derivative P*W+P*derivative W))^3 := by rw [pow_add]; ring
            _ = 0 := by simp [hz]
        rw [show (fun W : K[X] => (π X)*b^2*qinv*u W*(δ W)^3) = (fun _ => 0) by
          funext W; exact hz' W]
        exact DiffDegree.const 0 2
      · have he1 : e=1 := by omega
        have hv1 : v=1 := by omega
        have ha : (π P)^2=0 := by simpa only [he1,mul_one] using hp
        have hsimple (W : K[X]) : δ W = π (derivative P)*π W+π P*π (derivative W) := by
          change π (derivative (P^v*W))=_
          simp only [hv1,pow_one,derivative_mul,map_add,map_mul]
        have hf := ((DiffDegree.addHom π.toAddMonoidHom).square.square).scale
          ((π X)*b^2*qinv*(π P)*(π (derivative P))^3)
        have hs (W : K[X]) : (π X)*b^2*qinv*u W*(δ W)^3 =
            ((π X)*b^2*qinv*(π P)*(π (derivative P))^3)*((π W)^2)^2 := by
          rw [hu₁,hsimple,hv1,pow_one]
          linear_combination ((π X)*b^2*qinv*
            (3*(π (derivative P))^2*(π W)^3*(π (derivative W))+
             3*(π P)*(π (derivative P))*(π W)^2*(π (derivative W))^2+
             (π P)^2*π W*(π (derivative W))^3))*ha
        have hfun : (fun W : K[X] => (π X)*b^2*qinv*u W*(δ W)^3) =
            (fun W => ((π X)*b^2*qinv*(π P)*(π (derivative P))^3)*((π W)^2)^2) := by
          funext W; exact hs W
        rw [hfun]
        exact hf.mono (by decide)
    have hi : geometricInverse b (fun W : K[X] => π (P^v*W)) ((2*e-1)/v)
        = (fun W => b+b^2*u W) := by
      funext W
      rw [hJ]
      unfold geometricInverse
      rw [show (1:ℕ)+1=2 by decide, Finset.sum_range_succ, Finset.sum_range_one]
      change b*((b*π (P^v*W))^0+(b*u W)^1)=_
      simp only [pow_zero,pow_one]
      ring
    have hd : (fun W : K[X] => π (derivative (E₀+P^v*W))) =
        fun W => π (derivative E₀)+δ W := by
      funext W
      change π (derivative (E₀+P^v*W))=π (derivative E₀)+π (derivative (P^v*W))
      rw [derivative_add,map_add]
    unfold primePowerBit
    dsimp only
    rw [hi,hd]
    exact zeroCarryBit_quadratic_of_cross readResidue (π X) c qinv u₀ (π (derivative E₀))
      b u δ hu hcross

/-- The odd reciprocal expression uses the even residue term plus the
explicit carry. The latter uses an inverse of the fixed reversed cofactor
through depth 2e+2, independently of the varied polynomial. -/
noncomputable def oddInfinityBit (π : K[X] →+* R) (readResidue : R →+ S) (readCarry : K →+ S)
    (Q E₀ B : K[X]) (e v : ℕ) (E₀inv QinvSq : R) (W : K[X]) : S :=
  primePowerBit π readResidue X Q E₀ e v E₀inv QinvSq W
    + readCarry (oddInfinityCarry e B (E₀+X^v*W))

omit [CharP K 2] in
theorem oddInfinityBit_log_degree (π : K[X] →+* R) (readResidue : R →+ S)
    (readCarry : K →+ S) (Q E₀ B : K[X]) (e v : ℕ) (E₀inv QinvSq : R) :
    DiffDegree (oddInfinityBit π readResidue readCarry Q E₀ B e v E₀inv QinvSq)
      (Nat.log2 ((2*e-1)/v)+3) := by
  exact (primePowerBit_log_degree π readResidue X Q E₀ e v E₀inv QinvSq).add
    (((oddInfinityCarry_ddegree e B E₀ (X^v)).postcompose readCarry).mono (by omega))


theorem oddInfinityBit_quadratic_at_half_depth (π : K[X] →+* R)
    (readResidue : R →+ S) (readCarry : K →+ S) (Q E₀ B : K[X])
    (e v : ℕ) (E₀inv QinvSq : R) (he : 0 < e) (hv : e ≤ v)
    (hmod : π (X^(2*e)) = 0) :
    DiffDegree (oddInfinityBit π readResidue readCarry Q E₀ B e v E₀inv QinvSq) 2 :=
  (primePowerBit_quadratic_at_half_depth π readResidue X Q E₀ e v E₀inv QinvSq
    he hv hmod).add ((oddInfinityCarry_ddegree e B E₀ (X^v)).postcompose readCarry)

omit [CharP R 2] in
theorem oddInfinityBit_constant_at_depth (π : K[X] →+* R) (readResidue : R →+ S)
    (readCarry : K →+ S) (Q E₀ B : K[X]) (e v : ℕ) (E₀inv QinvSq : R)
    (he : 0 < e) (hv : 2*e+2 ≤ v) (hmod : π (X^(2*e)) = 0) :
    DiffDegree (oddInfinityBit π readResidue readCarry Q E₀ B e v E₀inv QinvSq) 0 := by
  have hC (W : K[X]) : oddInfinityCarry e B (E₀+X^v*W) = oddInfinityCarry e B E₀ := by
    rw [show v = (2*e+2)+(v-(2*e+2)) by omega, pow_add, mul_assoc, oddInfinityCarry_congr]
  apply (primePowerBit_constant_at_depth π readResidue X Q E₀ e v E₀inv QinvSq
    he (by omega) hmod).add
  intro W₁ W₂
  change readCarry (oddInfinityCarry e B (E₀+X^v*W₁)) =
    readCarry (oddInfinityCarry e B (E₀+X^v*W₂))
  rw [hC, hC]

end PrimePower


section NormExpansion

variable {A : Type*} [CommRing A]

private def rootSum : List A → A
  | [] => 0
  | a :: xs => a + rootSum xs

private def rootSquareSum : List A → A
  | [] => 0
  | a :: xs => a^2 + rootSquareSum xs

private def rootPairSum : List A → A
  | [] => 0
  | a :: xs => a * rootSum xs + rootPairSum xs

private def rootProduct : List A → A
  | [] => 1
  | a :: xs => (1+2*a)*rootProduct xs

private theorem newton_pair_sum (xs : List A) :
    2*rootPairSum xs = (rootSum xs)^2-rootSquareSum xs := by
  induction xs with
  | nil => simp [rootPairSum,rootSum,rootSquareSum]
  | cons x xs ih =>
    simp only [rootPairSum,rootSum,rootSquareSum]
    linear_combination ih

private theorem expand_rootProduct (xs : List A) (h8 : (8:A)=0) :
    rootProduct xs = 1+2*rootSum xs+4*rootPairSum xs := by
  induction xs with
  | nil => simp [rootProduct,rootSum,rootPairSum]
  | cons x xs ih =>
    simp only [rootProduct,rootSum,rootPairSum]
    rw [ih]
    linear_combination (x*rootPairSum xs)*h8

/-- The zero-carry Newton step in the mod-eight norm calculation. The
result uses the even first and second root traces, and holds in arbitrary
commutative coefficient rings with eight zero; it does not divide by two. -/
theorem zeroCarryNorm_of_even_traces (xs : List A) (a b : A)
    (h8 : (8:A)=0) (h1 : rootSum xs=2*a) (h2 : rootSquareSum xs=2*b) :
    rootProduct xs = 1+4*(a-b) := by
  rw [expand_rootProduct xs h8,h1]
  have hN := newton_pair_sum xs
  rw [h1,h2] at hN
  linear_combination 2*hN+a^2*h8

end NormExpansion

end SuperPolyChar2.Part50
