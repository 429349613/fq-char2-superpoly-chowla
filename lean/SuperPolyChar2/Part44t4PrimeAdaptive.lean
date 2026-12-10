import SuperPolyChar2.Part44t4aPrimeCollisionCost
import SuperPolyChar2.Part44t2bMovingRectangles
import SuperPolyChar2.Part44t3BalancedAdaptive

/-! # Prime-pair averages with both complex weights selected after the shift -/
namespace SuperPolyChar2.Part44t
open Filter Finset Polynomial Char2Chowla.Part27a1 Char2Chowla.Part27b2A Part39a
open scoped Classical Topology
universe u
variable {K : Type u} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK fintypeDegreeLTK

private def asMonic {d : ℕ} (p : Primes K d) : MonicDegK K d :=
  ⟨p.1,(mem_monicIrredFinsetK_iff.mp p.2).1,(mem_monicIrredFinsetK_iff.mp p.2).2.2⟩

omit [CharP K 2] in
private theorem asMonic_injective (d : ℕ) : Function.Injective (asMonic (K:=K) (d:=d)) :=
  fun _ _ e => Subtype.ext (congrArg (fun t : MonicDegK K d => t.1) e)

/-- If the short degree grows, both inverse prime densities vanish even
when its proportion of the total degree tends to zero. -/
theorem prime_collision_short {A B : ℕ} (hB : 1≤B) (hBA : B≤A) :
    3/(Iq K A:ℝ)+1/(Iq K B:ℝ) ≤ 8*(B:ℝ)/(qK K:ℝ)^B := by
  have hq := two_le_qK (K:=K)
  have inc (n : ℕ) (hn : B≤n) : n*(qK K)^B ≤ B*(qK K)^n := by
    induction n,hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      have hs : n+1≤n*qK K := by
        have h := Nat.mul_le_mul_left n hq
        omega
      calc (n+1)*(qK K)^B ≤ (n*qK K)*(qK K)^B := Nat.mul_le_mul_right _ hs
           _ = (n*(qK K)^B)*qK K := by ring
           _ ≤ (B*(qK K)^n)*qK K := Nat.mul_le_mul_right _ ih
           _ = B*(qK K)^(n+1) := by ring
  have qpos : 0<(qK K:ℝ) := by exact_mod_cast qK_pos (K:=K)
  have comp : 2*(A:ℝ)/(qK K:ℝ)^A ≤ 2*(B:ℝ)/(qK K:ℝ)^B := by
    apply (div_le_div_iff₀ (pow_pos qpos A) (pow_pos qpos B)).mpr
    have hx : (A:ℝ)*(qK K:ℝ)^B ≤ (B:ℝ)*(qK K:ℝ)^A := by exact_mod_cast inc A hBA
    linarith
  have h1 := (inverse_prime_count (K:=K) (hB.trans hBA)).trans comp
  have h2 := inverse_prime_count (K:=K) hB
  rw [div_eq_mul_one_div (3:ℝ)]
  rw [show 8*(B:ℝ)/(qK K:ℝ)^B=4*(2*(B:ℝ)/(qK K:ℝ)^B) by ring]
  linarith

/-- The denominator on each input is the number of primes of its degree.
There is no density factor depending on the long degree. -/
theorem prime_rectangles_of_both {n A B : ℕ} {E : ℝ} {f : K[X]→ℤ}
    (H : BothRectangles.{u,u} K f n E) (hs : A+B=n) (hB : 1≤B) (hBA : B≤A) :
    let R := E + 8*(B:ℝ)/(qK K:ℝ)^B
    (wAvg (fun h : degreeLT K n => rectangle (primeKernel f A B h.1)) ≤ R) ∧
    (wAvg (fun h : MonicDegK K (n+1) => rectangle (primeKernel f A B h.1)) ≤ R) := by
  let _ : Nonempty (Primes K A) := prime_samples_nonempty (hB.trans hBA)
  let _ : Nonempty (Primes K B) := prime_samples_nonempty hB
  obtain ⟨lo,hi⟩ := H (Primes K A) (Primes K B) asMonic asMonic (asMonic_injective A) (asMonic_injective B) hs
  rw [prime_card,prime_card] at lo hi
  have hc := prime_collision_short (K:=K) hB hBA
  exact ⟨lo.trans (by linarith),hi.trans (by linarith)⟩

/-- At each shift an arbitrary pair of bounded complex prime weights can
witness badness. Its frequency decays exponentially in the short degree. -/
def PrimeAdaptive (K : Type*) [Field K] [Fintype K] (f : K[X]→ℤ) (C c : ℝ) : Prop :=
  ∀ᶠ B : ℕ in atTop, ∀ A : ℕ, B≤A →
    let n := A+B
    let t := (qK K:ℝ)^(-c*(B:ℝ))
    (wAvg (fun h : degreeLT K n => if adaptiveBad (fun z : degreeLT K n => primeKernel f A B z.1) t h then (1:ℝ) else 0)≤C*t) ∧
    (wAvg (fun h : MonicDegK K (n+1) => if adaptiveBad (fun z : MonicDegK K (n+1) => primeKernel f A B z.1) t h then (1:ℝ) else 0)≤C*t)

theorem prime_adaptive_of_both {f : K[X]→ℤ} {C δ : ℝ} (hC : 0<C) (hδ : 0<δ)
    (H : ∀ᶠ n : ℕ in atTop, BothRectangles.{u,u} K f n (C*(qK K:ℝ)^(-δ*n))) :
    PrimeAdaptive K f (C+1) (min δ (1/2)/5) := by
  let q : ℝ := qK K
  let u := min δ (1/2)
  have hq : 1<q := by dsimp only [q];exact_mod_cast (show 1<qK K by have := two_le_qK (K:=K);omega)
  obtain ⟨n₀,H₀⟩ := eventually_atTop.mp H
  have hg := Part41k.absorb_q_polynomial hq (show (1/2:ℝ)<1 by norm_num) (by norm_num : 0<(8:ℝ)) 1
  filter_upwards [eventually_ge_atTop (max n₀ 1),hg] with B hn hpow A hBA
  let _ : Nonempty (Primes K A) := prime_samples_nonempty (by omega)
  let _ : Nonempty (Primes K B) := prime_samples_nonempty (by omega)
  obtain ⟨lo,hi⟩ := prime_rectangles_of_both (K:=K) (H₀ (A+B) (by omega)) rfl (show 1≤B by omega) hBA
  let V := q^(-u*(B:ℝ))
  have he : q^(-δ*((A+B:ℕ):ℝ))≤V := by
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    have hu : u≤δ := min_le_left ..
    have hd := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) B)
    push_cast
    nlinarith [mul_nonneg hδ.le (Nat.cast_nonneg (α:=ℝ) A)]
  have hInv : 8*(B:ℝ)/q^B ≤ V := by
    rw [div_eq_mul_one_div,Part41k.inv_nat_pow q (zero_lt_one.trans hq)]
    have hh : 8*(B:ℝ)*q^(-(B:ℝ)) ≤ q^(-(1/2:ℝ)*B) := by simpa only [pow_one,neg_one_mul] using hpow
    apply hh.trans (Real.rpow_le_rpow_of_exponent_le hq.le _)
    exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right δ (1/2))) (Nat.cast_nonneg _)
  have rate : C*q^(-δ*((A+B:ℕ):ℝ))+8*(B:ℝ)/q^B ≤ (C+1)*q^(-(5*(u/5))*(B:ℝ)) := by
    rw [show 5*(u/5)=u by ring]
    have hv := mul_le_mul_of_nonneg_left he hC.le
    change _ ≤ (C+1)*V
    linarith only [hv,hInv]
  exact ⟨adaptive_bad_exponential (fun h : degreeLT K (A+B) => primeKernel f A B h.1)
    (zero_lt_one.trans hq) (lo.trans rate),
    adaptive_bad_exponential (fun h : MonicDegK K (A+B+1) => primeKernel f A B h.1)
    (zero_lt_one.trans hq) (hi.trans rate)⟩

theorem prime_adaptive_mobius :
    PrimeAdaptive K muK 2 (min (848/1000000000) (1/2)/5) := by
  convert! (prime_adaptive_of_both (K:=K) (f:=muK) (C:=1) (δ:=848/1000000000)
    (by norm_num) (by norm_num) (by simpa only [one_mul] using (mobius_rectangles.{u,u,u} (K:=K)))) using 2
  norm_num


theorem prime_adaptive_liouville :
    ∃ C c : ℝ,0<C ∧ 0<c ∧ PrimeAdaptive K lambdaK C c := by
  obtain ⟨C,hC,H⟩ := liouville_rectangles.{u,u,u} (K:=K)
  have rate := Part41n.lambdaRate_pos (by decide : 0<4) (half_pos (Part41n6.rate_pos 4))
  exact ⟨C+1,_,by positivity,div_pos (lt_min rate (by norm_num)) (by norm_num),
    prime_adaptive_of_both hC rate H⟩

end SuperPolyChar2.Part44t
