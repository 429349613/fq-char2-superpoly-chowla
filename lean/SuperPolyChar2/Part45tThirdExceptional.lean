import SuperPolyChar2.Part45aWitnessCollision
import SuperPolyChar2.Part42m3SharedTargets
import SuperPolyChar2.Part37lAlmostPrimeExceptions

/-! # Exceptional slopes and primitive squarefull rows near one third -/

namespace SuperPolyChar2.Part45t

open Polynomial Finset Filter
open Char2Chowla.Part27a1 Char2Chowla.Part27a3A Char2Chowla.Part27b1A
open Char2Chowla.Part27b2A Char2Chowla.Part29b
open SuperPolyChar2.Part32a SuperPolyChar2.Part32c SuperPolyChar2.Part42m
open scoped Classical Topology

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance layer (B : ℕ) : Fintype (MonicDegK K B) := fintypeMonicDegK K B

/-- When the axis does not divide the squarefree slope, the gcd of the
whole slope with the affine intercept divides the square-part root alone.
This holds also for a translated intercept on the even axis. -/
theorem primitive_intercept_gcd_dvd {π S R h : K[X]} (hS : S.Monic) (hR : R.Monic)
    (hsq : Squarefree S) (hπ : IsCoprime S π) (hh : IsCoprime S h) (u : K[X]) :
    monicGcdK (S*R) (axisD π (S*h)+(S*R)*u) ∣ R := by
  let g := monicGcdK (S*R) (axisD π (S*h)+(S*R)*u)
  have hg : g ∣ S*R := monicGcdK_dvd_left (Or.inl (hS.mul hR).ne_zero)
  have hi : g ∣ axisD π (S*h)+(S*R)*u := monicGcdK_dvd_right (Or.inl (hS.mul hR).ne_zero)
  have hD : g ∣ axisD π (S*h) := (dvd_add_left (dvd_mul_of_dvd_left hg u)).mp hi
  have hcop := (Part45a.coprime_axis_numerator hsq hπ hh).of_isCoprime_of_dvd_right hD
  exact hcop.symm.dvd_of_dvd_mul_left hg

/-- Squarefull probability for a retained slope in either of the two
parities. Only the square-part root degree J, and not the axis degree r,
enters the cutoff H+2J. The squarefull error is uniform in the intercept. -/
theorem primitive_row_squarefull {A r d m B J H : ℕ} {π S R h : K[X]}
    (hπm : π.Monic) (hπi : Irreducible π) (hr : π.natDegree=r) (hsplit : d+m=A)
    (hA : 0<A) (hd : 0<d) (hSm : S.Monic) (hRm : R.Monic) (hS : Squarefree S)
    (hπ : IsCoprime S π) (hc : IsCoprime S h) (hB : (S*R).natDegree ≤ B) (hfit : B ≤ d)
    (hJ : R.natDegree ≤ J)
    (hcase : (A+r=2*d+1 ∧ (S*h).natDegree<A+2*(S*R).natDegree) ∨
      (A+r=2*d ∧ (S*h).Monic ∧ (S*h).natDegree=A+2*(S*R).natDegree+1)) :
    probMonicDegK K A (fun a => H+2*J < (sqfullPartK (axisD π ((S*R)^2*a+S*h))).natDegree) ≤
      squarefullError K d B H := by
  let P (W : K[X]) := H+2*J < (sqfullPartK W).natDegree
  have hg (u : K[X]) :
      (monicGcdK (S*R) (axisD π (S*h)+(S*R)*u)).natDegree ≤ J :=
    (natDegree_le_of_dvd (primitive_intercept_gcd_dvd hSm hRm hS hπ hc u) hRm.ne_zero).trans hJ
  rcases hcase with ⟨ho,hlo⟩ | ⟨he,hm,hhi⟩
  · refine (Part39x.odd_affine_projection hπm hπi hr ho hsplit hA (S*R) (S*h) P).trans ?_
    apply monic_AP_tail (H:=H) (L:=J) (hSm.mul hRm) hB hfit hd
      (Part39x.odd_intercept_lt hr ho hd hlo)
    simpa using hg 0
  · refine (Part39q.prob_even_dilated_axis_le hπm hπi hr he hsplit (S*R) (S*h) P).trans ?_
    exact monic_AP_tail (H:=H) (L:=J) (hSm.mul hRm) hB hfit hd
      (Part39q.moving_intercept_lt hπm hr he hd (hSm.mul hRm) hm hhi) (hg (X^d))

/-- Rankin removal of a large common divisor together with removal of a
large square factor for uniformly moving shifts. The cutoff may shrink to
any fixed positive multiple of the square root of the total degree. -/
theorem exceptional_slope_sqrt (C : ℕ) (hC : 0<C) :
    ∀ᶠ n : ℕ in atTop, ∀ B : ℕ, ∀ h : K[X], h ≠ 0 → h.natDegree ≤ 2*n+2 →
      probMonicDegK K B (Part37k.exceptSlope h (n.sqrt/C)) ≤
        2*Real.exp (-(Real.log (9/8)/2)*(n.sqrt/C:ℕ)) := by
  classical
  filter_upwards [Part37k.exceptional_slope_density (K:=K),
    eventually_ge_atTop ((C*C)*(C*C))] with n hn large
  intro B h hh dh
  have h1 : C*C ≤ n.sqrt := Nat.le_sqrt'.mpr (by simpa [pow_two] using large)
  have h2 : C ≤ n.sqrt.sqrt := Nat.le_sqrt'.mpr (by simpa [pow_two] using h1)
  have h3 : n.sqrt.sqrt ≤ n.sqrt/C := (Nat.le_div_iff_mul_le hC).mpr
    ((Nat.mul_le_mul_left n.sqrt.sqrt h2).trans (Nat.sqrt_le _))
  rw [probMonicDegK_eq_div]
  exact hn B _ h3 h hh dh

/-- After extracting a common g and square root R in a slope class, the
raw determinant has the same zero set as the reduced determinant. -/
theorem raw_class_determinant {π h g R S₀ S₁ : K[X]} :
    (g*(S₁*R^2))*axisD π ((g*(S₀*R^2))*(g*h)) +
    (g*(S₀*R^2))*axisD π ((g*(S₁*R^2))*(g*h)) =
      g^2*R^3*(S₁*axisD π (S₀*h)+S₀*axisD π (S₁*h)) := by
  have row (S : K[X]) : axisD π ((g*(S*R^2))*(g*h)) = (g*R)*axisD π (S*h) := by
    rw [show (g*(S*R^2))*(g*h)=(g*R)^2*(S*h)+0 by ring, Part34.axisD_dil]
    simp [axisD_eq]
  rw [row, row]
  ring

/-- Joint exceptional set on the original long row after the two short
variables have been restricted to the same extracted (g,R) class.
The two squarefull events, two axis divisibilities, and the shared
degree-t witness are all charged without row-independence assumptions. -/
theorem primitive_pair_bad_rows {A r d m B t J H : ℕ} {π R g h : K[X]}
    (S : Fin 2 → K[X]) (hπm : π.Monic) (hi : Irreducible π) (hr : π.natDegree=r)
    (hs : d+m=A) (hA : 0<A) (hd : 0<d) (hrd : r≤d) (ht : 0<t) (htd : t≤d)
    (hR : R.Monic) (hg : g.Monic) (hSm : ∀ i, (S i).Monic)
    (hSq : ∀ i, Squarefree (S i)) (hc : ∀ i, IsCoprime (S i) h)
    (haxis : ∀ i, ¬π∣S i) (hRr : R.natDegree < r) (hJ : R.natDegree≤J)
    (hB : ∀ i, ((S i)*R).natDegree≤B) (hfit : B≤d)
    (hraw : (g*(S 0*R^2)).natDegree<t) (hne : S 0 ≠ S 1)
    (hcase : ∀ i, (A+r=2*d+1 ∧ ((S i)*h).natDegree<A+2*((S i)*R).natDegree) ∨
      (A+r=2*d ∧ ((S i)*h).Monic ∧ ((S i)*h).natDegree=A+2*((S i)*R).natDegree+1)) :
    let b := fun i => g*(S i*R^2)
    let D := b 1*axisD π (b 0*(g*h))+b 0*axisD π (b 1*(g*h))
    probMonicDegK K A (badRows π (g*h) b (fun i => S i*R) (fun i => S i*h) t (H+2*J)) ≤
      ((D.natDegree / t : ℕ) : ℝ)*((qK K:ℝ)^t)⁻¹ +
        2*(squarefullError K d B H + ((qK K:ℝ)^r)⁻¹) := by
  intro b D
  have hp (i) := (hi.coprime_iff_not_dvd.mpr (haxis i)).symm
  have hdet : D ≠ 0 := by
    dsimp [D,b]
    rw [raw_class_determinant]
    apply mul_ne_zero (mul_ne_zero (pow_ne_zero _ hg.ne_zero) (pow_ne_zero _ hR.ne_zero))
    exact fun e => hne ((Part45a.witness_collision_iff (hSm 0) (hSm 1)
      (hSq 0) (hSq 1) (hp 0) (hp 1) (hc 0) (hc 1)).mp e)
  have hpr : ¬π∣R := fun e => hRr.not_ge (hr ▸ natDegree_le_of_dvd e hR.ne_zero)
  have hpi := UniqueFactorizationMonoid.irreducible_iff_prime.mp hi
  have par : A+r=2*d+1 ∨ A+r=2*d := (hcase 0).imp And.left And.left
  exact badRows_density b _ _ hπm hi hr par hs hA hrd ht htd
    (hg.mul ((hSm 0).mul (hR.pow 2))).ne_zero hraw hdet
    (fun i e => (hpi.dvd_mul.mp e).elim (haxis i) hpr)
    (fun i => primitive_row_squarefull hπm hi hr hs hA hd (hSm i) hR (hSq i) (hp i)
      (hc i) (hB i) hfit hJ (hcase i))

/-- With g = n − 3B, the actual cutoff floor(g/100) pays twice
the square-part degree, and leaves an explicit exponential saving
q^(-floor(g/400)) in the squarefull error. -/
theorem third_squarefull_margin {A B n g r d : ℕ}
    (hn : A+B=n) (hg : 3*B+g=n) (hpar : A+r≤2*d+1) :
    4*(g/400) ≤ g/100 ∧
    squarefullError K d B (2*(g/400)) ≤
      (1-(qK K:ℝ)^(-(1/2:ℝ)))⁻¹^2*(1+B)*(qK K:ℝ)^(-(g/400:ℕ):ℝ) := by
  constructor
  · omega
  have hq := qK_cast_ge_two (K:=K)
  have hdb : 2*(g/400) ≤ d-B := by omega
  have hpower : (qK K:ℝ)^(-((d-B:ℕ):ℝ)/2) ≤ (qK K:ℝ)^(-((g/400:ℕ):ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    have hc : 2*((g/400:ℕ):ℝ) ≤ ((d-B:ℕ):ℝ) := by exact_mod_cast hdb
    linarith
  unfold squarefullError
  push_cast
  have he : -(2*((g/400:ℕ):ℝ))/2 = -((g/400:ℕ):ℝ) := by ring
  rw [he, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [add_mul, one_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hpower (Nat.cast_nonneg B))

/-- At fixed h a common divisor is bounded by deg h deterministically.
Only the large-square tail has to be discarded. -/
theorem fixed_slope_exceptions {h : K[X]} (hh : h ≠ 0) (B J : ℕ) :
    probMonicDegK K B (fun b => h.natDegree < (monicGcdK b h).natDegree ∨
      ∃ s : K[X], s.Monic ∧ J < s.natDegree ∧ s^2 ∣ b) ≤
      ((qK K:ℝ)⁻¹)^(J+1)/(1-(qK K:ℝ)⁻¹) := by
  classical
  apply (probMonicDegK_mono (K:=K) (P₂ := fun b : K[X] => ∃ s : K[X], s.Monic ∧ J+1 ≤ s.natDegree ∧ s^2 ∣ b)
    (fun b he => he.elim (fun e => (e.not_ge (natDegree_le_of_dvd
      (monicGcdK_dvd_right (Or.inr hh)) hh)).elim) id)).trans
  rw [probMonicDegK_eq_div]
  exact Part37b.density_large_square_divisor_le B (J+1)

end SuperPolyChar2.Part45t
