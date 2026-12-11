import SuperPolyChar2.Part52ConditionedDensityMain
import SuperPolyChar2.Part52BinaryExactOnce

/-! # The exact binary factors have relative density one half per place -/
namespace SuperPolyChar2.Part52BinaryConditionalDensity
open Polynomial Finset Filter Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part47e Part52BinaryExactOnce Part52ConditionedDensityMain
open Part52LocalDensity Part52ConditionedDensity Part52DyadicDenominator
open scoped Topology Classical

private theorem prime_band_witness {K : Type*} [Field K] [Fintype K]
    {P : K[X]} {z : ℕ} (hp : P∈primeBand K 1 z) :
    ∃ d∈Icc 1 z, P∈monicIrredFinsetK K d := mem_biUnion.mp hp

private theorem linear_square_coprime {h P : F[X]} {z : ℕ} (x : F)
    (hp : P∈densityPrimes h z) : IsCoprime ((X-C x)^2) P := by
  have hd := mem_filter.mp hp
  have hq : qK F=2 := ZMod.card 2
  have h2 := hd.2.2
  rw [hq] at h2
  have ge : 2≤P.natDegree := by
    by_contra! low
    have E : P.natDegree=0 ∨ P.natDegree=1 := by omega
    rcases E with E|E <;> simp [E] at h2
  obtain ⟨d,_,hP⟩ := prime_band_witness hd.1
  obtain ⟨pm,pi,_⟩ := mem_monicIrredFinsetK_iff.mp hP
  have lm := monic_X_sub_C x
  have li := irreducible_X_sub_C x
  have c : IsCoprime (X-C x : F[X]) P := li.coprime_iff_not_dvd.mpr (fun hd => by
    have eq := monic_prime_dvd_prime_eq lm pm li.prime pi.prime hd
    have e := congrArg natDegree eq
    rw [natDegree_X_sub_C] at e
    omega)
  exact c.pow_left

theorem one_place (h : F[X]) (h0 : h≠0) (x : F) (hx : h.eval x=1)
    (R z k : ℕ→ℕ)
    (rp : ∀ᶠ n in atTop, 0<R n) (room : ∀ᶠ n in atTop, 6*(R n+2)≤n)
    (sup : ∀ᶠ n in atTop, 4*(k n+2)*z n≤R n) (hz : ∀ᶠ n in atTop, max 2 (h.natDegree+1)≤z n)
    (zn : ∀ᶠ n in atTop,z n≤n) (kg : Tendsto k atTop atTop) :
    Tendsto (fun n => (conditionedCount h (fun P =>
      (X-C x)∣P+h ∧ ¬ (X-C x)^2∣P+h) n (z n):ℝ)/
        (roughPrimeCount h n (z n):ℝ)) atTop (𝓝 (1/2:ℝ)) := by
  have gm := (monic_X_sub_C x).pow 2
  have gd : ((X-C x)^2 : F[X]).natDegree=2 := by
    rw [(monic_X_sub_C x).natDegree_pow,natDegree_X_sub_C,mul_one]
  have H := conditional_density gm (exact_once_reduced h x hx) h0 R z k rp
    (by rw [gd]; exact room) sup hz zn kg
    (fun _ _ hp => linear_square_coprime x hp)
  have E (P : F[X]) : ((X-C x)∣P+h ∧ ¬ (X-C x)^2∣P+h) ↔
      (X-C x)^2∣P-(-h+(X-C x)) := exact_once_iff P h x
  simpa only [←E,one_place_totient,Nat.cast_ofNat,one_div] using H

theorem two_places (h : F[X]) (h0 : h≠0) (x y : F) (xy : x≠y)
    (hx : h.eval x=1) (hy : h.eval y=1) (R z k : ℕ→ℕ)
    (rp : ∀ᶠ n in atTop, 0<R n) (room : ∀ᶠ n in atTop, 6*(R n+4)≤n)
    (sup : ∀ᶠ n in atTop, 4*(k n+2)*z n≤R n) (hz : ∀ᶠ n in atTop, max 2 (h.natDegree+1)≤z n)
    (zn : ∀ᶠ n in atTop,z n≤n) (kg : Tendsto k atTop atTop) :
    Tendsto (fun n => (conditionedCount h (fun P =>
      ((X-C x)∣P+h ∧ ¬ (X-C x)^2∣P+h) ∧
      ((X-C y)∣P+h ∧ ¬ (X-C y)^2∣P+h)) n (z n):ℝ)/
        (roughPrimeCount h n (z n):ℝ)) atTop (𝓝 (1/4:ℝ)) := by
  obtain ⟨a,ha,E⟩ := two_place_class h x y xy hx hy
  have mx := (monic_X_sub_C x).pow 2
  have my := (monic_X_sub_C y).pow 2
  have gd : ((X-C x)^2*(X-C y)^2 : F[X]).natDegree=4 := by
    rw [natDegree_mul mx.ne_zero my.ne_zero,
      (monic_X_sub_C x).natDegree_pow,(monic_X_sub_C y).natDegree_pow,
      natDegree_X_sub_C,natDegree_X_sub_C]
  have H := conditional_density (mx.mul my) ha h0 R z k rp
    (by rw [gd]; exact room) sup hz zn kg
    (fun _ _ hp => (linear_square_coprime x hp).mul_left (linear_square_coprime y hp))
  simpa only [←E,two_place_totient x y xy,Nat.cast_ofNat,one_div] using H

end SuperPolyChar2.Part52BinaryConditionalDensity
#print axioms SuperPolyChar2.Part52BinaryConditionalDensity.one_place
#print axioms SuperPolyChar2.Part52BinaryConditionalDensity.two_places
