import SuperPolyChar2.Part42aFiniteLargeSieve

/-! # Finite prefixes of proper fractions with prime polynomial denominators

The first D Laurent digits at infinity of u/P are represented by the
polynomial quotient of X^D u by P. No completion of the rational function
field is needed for the separation and multiplicity estimates.
-/

namespace SuperPolyChar2.Part42b

open Polynomial Finset
open Char2Chowla.Part27a1
open scoped Classical
variable {K : Type*} [Field K]

noncomputable def frequencyWord (d : ℕ) (p u : K[X]) := (X^d*u)/ₘp

private noncomputable def tailDigits (d k : ℕ) (p u : K[X]) :=
  (X^k*((X^d*u)%ₘp))/ₘp

private theorem prefix_add {p : K[X]} (hp : p.Monic) (u : K[X]) (d k : ℕ) :
    frequencyWord (d+k) p u = X^k*frequencyWord d p u + tailDigits d k p u := by
  have he : X^(d+k)*u = p*(X^k*frequencyWord d p u) + X^k*((X^d*u)%ₘp) := by
    rw [pow_add]
    unfold frequencyWord
    linear_combination -X^k*(Polynomial.modByMonic_add_div (X^d*u) p)
  change (X^(d+k)*u)/ₘ p = _
  rw [he,Polynomial.add_divByMonic,Polynomial.mul_divByMonic_cancel_left _ hp]
  rfl

private theorem tailDigits_lt {p : K[X]} (hp : p.Monic) (u : K[X]) (d k : ℕ) :
    (tailDigits d k p u).degree < (↑k:WithBot ℕ) := by
  let R := (X^d*u)%ₘp
  have hR : R.degree<p.degree := Polynomial.degree_modByMonic_lt _ hp
  change ((X^k*R)/ₘp).degree < _
  by_cases hk : k=0
  · subst k
    simp only [pow_zero,one_mul,(Polynomial.divByMonic_eq_zero_iff hp).mpr hR,degree_zero]
    exact WithBot.bot_lt_coe _
  by_cases hq : (X^k*R)/ₘp = 0
  · simp [hq]
  have hr : R ≠ 0 := fun hz => hq (by simp [hz])
  rw [degree_eq_natDegree hr,degree_eq_natDegree hp.ne_zero] at hR
  have hd : R.natDegree < p.natDegree := by exact_mod_cast hR
  rw [degree_eq_natDegree hq,natDegree_divByMonic _ hp,natDegree_mul (pow_ne_zero _ X_ne_zero) hr,natDegree_X_pow]
  exact_mod_cast (by omega : k+R.natDegree-p.natDegree < k)

/-- Separation at two denominator degrees, including equality at the endpoint. -/
theorem prime_prefix_injective {p q u v : K[X]} {t D : ℕ}
    (hp : p.Monic) (hq : q.Monic) (hip : Irreducible p) (hiq : Irreducible q)
    (htp : p.natDegree=t) (htq : q.natDegree=t)
    (hu : u≠0) (hdu : u.natDegree<t) (hD : 2*t≤D)
    (h : frequencyWord D p u = frequencyWord D q v) : p=q ∧ u=v := by
  let U := (X^D*u)%ₘp
  let V := (X^D*v)%ₘq
  have hU : U.degree < (↑t:WithBot ℕ) := by
    change ((X^D*u)%ₘp).degree < _
    rw [←htp,←degree_eq_natDegree hp.ne_zero]
    exact degree_modByMonic_lt _ hp
  have hV : V.degree < (↑t:WithBot ℕ) := by
    change ((X^D*v)%ₘq).degree < _
    rw [←htq,←degree_eq_natDegree hq.ne_zero]
    exact degree_modByMonic_lt _ hq
  have hmul {R b : K[X]} (he : R.degree < (↑t:WithBot ℕ)) (hb : b≠0) (hd : b.natDegree=t) :
      (R*b).degree < (↑(2*t):WithBot ℕ) := by
    by_cases h0 : R=0
    · rw [h0,zero_mul,degree_zero]; exact WithBot.bot_lt_coe _
    rw [degree_eq_natDegree h0] at he
    rw [degree_eq_natDegree (mul_ne_zero h0 hb),natDegree_mul h0 hb,hd]
    have he' : R.natDegree<t := by exact_mod_cast he
    exact_mod_cast (by omega : R.natDegree+t < 2*t)
  have heU : U+p*frequencyWord D p u=X^D*u := modByMonic_add_div _ _
  have heV : V+q*frequencyWord D q v=X^D*v := modByMonic_add_div _ _
  rw [h] at heU
  have he : X^D*(u*q-v*p) = U*q-V*p := by linear_combination -q*heU+p*heV
  have hl := (degree_sub_le (U*q) (V*p)).trans_lt (max_lt (hmul hU hq.ne_zero htq) (hmul hV hp.ne_zero htp))
  have hc : u*q-v*p=0 := by
    by_contra hne
    rw [←he,degree_eq_natDegree (mul_ne_zero (pow_ne_zero _ X_ne_zero) hne),
      natDegree_mul (pow_ne_zero _ X_ne_zero) hne,natDegree_X_pow] at hl
    have hfalse : D+(u*q-v*p).natDegree < 2*t := by exact_mod_cast hl
    omega
  have hcross := sub_eq_zero.mp hc
  have hdvq : p ∣ q := by
    have hpr := UniqueFactorizationMonoid.irreducible_iff_prime.mp hip
    have hd : p ∣ u*q := hcross ▸ dvd_mul_left ..
    exact (hpr.dvd_or_dvd hd).resolve_left
      (fun hdv => Nat.not_le_of_lt hdu (htp ▸ Polynomial.natDegree_le_of_dvd hdv hu))
  have hpq : p=q := by
    exact monic_prime_dvd_prime_eq hp hq (UniqueFactorizationMonoid.irreducible_iff_prime.mp hip)
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp hiq) hdvq
  refine ⟨hpq,?_⟩
  exact mul_right_cancel₀ hq.ne_zero (hpq ▸ hcross)

end SuperPolyChar2.Part42b
namespace SuperPolyChar2.Part42b

open Polynomial Finset
open Char2Chowla.Part27a1
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]
noncomputable local instance (n : ℕ) : Fintype (degreeLT K n) := fintypeDegreeLTK K n

/-- Sharp ultrametric prefix multiplicity for any finite selection of
nonzero reduced prime fractions of a common denominator degree. -/
theorem word_fiber_bound (S : Finset (K[X] × K[X])) (d t : ℕ)
    (hm : ∀ z∈S, z.1.Monic) (hi : ∀ z∈S, Irreducible z.1)
    (hd : ∀ z∈S, z.1.natDegree=t) (hn : ∀ z∈S, z.2≠0)
    (hpr : ∀ z∈S, z.2.natDegree<t) (word : K[X]) :
    (S.filter (fun z => frequencyWord d z.1 z.2=word)).card ≤ (qK K)^(2*t-d) := by
  classical
  let k := 2*t-d
  let U := S.filter (fun z => frequencyWord d z.1 z.2=word)
  have hmem (x : ↥U) : x.1∈S := (mem_filter.mp x.2).1
  have he (x : ↥U) : frequencyWord d x.1.1 x.1.2 = word := (mem_filter.mp x.2).2
  let f (x : ↥U) : degreeLT K k := ⟨tailDigits d k x.1.1 x.1.2,
    mem_degreeLT.mpr (tailDigits_lt (hm x.1 (hmem x)) _ _ _)⟩
  have hf : Function.Injective f := by
    intro x y hxy
    have hz := congrArg Subtype.val hxy
    change tailDigits d k x.1.1 x.1.2 = tailDigits d k y.1.1 y.1.2 at hz
    have hg : frequencyWord (d+k) x.1.1 x.1.2 = frequencyWord (d+k) y.1.1 y.1.2 := by
      rw [prefix_add (hm x.1 (hmem x)),prefix_add (hm y.1 (hmem y)),he x,he y,hz]
    obtain ⟨h₁,h₂⟩ := prime_prefix_injective (hm _ (hmem x)) (hm _ (hmem y))
      (hi _ (hmem x)) (hi _ (hmem y)) (hd _ (hmem x)) (hd _ (hmem y))
      (hn _ (hmem x)) (hpr _ (hmem x)) (show 2*t≤d+k by dsimp [k]; omega) hg
    exact Subtype.ext (Prod.ext h₁ h₂)
  have hc := Fintype.card_le_of_injective f hf
  rw [card_degreeLTK] at hc
  rw [Fintype.card_coe] at hc
  exact hc

end SuperPolyChar2.Part42b
namespace SuperPolyChar2.Part42b
open Polynomial Finset
open Char2Chowla.Part27a1
open scoped Classical
variable {K : Type*} [Field K]

/-- Multipliers of degree less than d evaluate the reciprocal additive character
using only the d-digit word. The one-digit evaluation is defined on every
polynomial, so no choice of residue representative is required. -/
theorem word_pairing {p : K[X]} (hp : p.Monic) (u x : K[X]) {d : ℕ}
    (hd : 0<d) (hx : x.degree<(↑d:WithBot ℕ)) :
    ((frequencyWord d p u)*x).coeff (d-1) = (frequencyWord 1 p (u*x)).coeff 0 := by
  let R := (X^d*u)%ₘp
  have hR : R.degree<p.degree := degree_modByMonic_lt _ hp
  have he : X^d*(u*x) = p*(frequencyWord d p u*x)+R*x := by
    dsimp [frequencyWord,R]
    linear_combination -x*(modByMonic_add_div (X^d*u) p)
  have hex : frequencyWord d p (u*x) = frequencyWord d p u*x+(R*x)/ₘp := by
    change (X^d*(u*x))/ₘp=_
    rw [he,add_divByMonic,mul_divByMonic_cancel_left _ hp]
  have small : ((R*x)/ₘp).coeff (d-1) = 0 := by
    by_cases hz : (R*x)/ₘp = 0
    · simp [hz]
    have hr : R≠0 := fun h => hz (by simp [h])
    have hx' : x≠0 := fun h => hz (by simp [h])
    have hle : p.degree ≤ (R*x).degree := le_of_not_gt (fun h => hz ((divByMonic_eq_zero_iff hp).mpr h))
    rw [degree_eq_natDegree hr,degree_eq_natDegree hp.ne_zero] at hR
    rw [degree_eq_natDegree hx'] at hx
    rw [degree_eq_natDegree hp.ne_zero,degree_eq_natDegree (mul_ne_zero hr hx'),natDegree_mul hr hx'] at hle
    have h₁ : R.natDegree<p.natDegree := by exact_mod_cast hR
    have h₂ : x.natDegree<d := by exact_mod_cast hx
    have h₃ : p.natDegree≤R.natDegree+x.natDegree := by exact_mod_cast hle
    apply coeff_eq_zero_of_natDegree_lt
    rw [natDegree_divByMonic _ hp,natDegree_mul hr hx']; omega
  have hb := prefix_add hp (u*x) 1 (d-1)
  rw [show 1+(d-1)=d by omega] at hb
  have htop := congrArg (fun F:K[X] => F.coeff (d-1)) hb
  rw [hex,coeff_add,small,add_zero,coeff_add,
    coeff_eq_zero_of_degree_lt (tailDigits_lt hp (u*x) 1 (d-1)),add_zero] at htop
  simpa only [Polynomial.coeff_X_pow_mul',le_refl,ite_true,Nat.sub_self] using htop

end SuperPolyChar2.Part42b
