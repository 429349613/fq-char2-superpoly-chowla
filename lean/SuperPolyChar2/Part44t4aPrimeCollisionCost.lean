import SuperPolyChar2.Part44tAdaptiveRectangle
import SuperPolyChar2.Part41kExponentialAbsorption

/-! # Prime-sampled rectangles with shift-dependent complex weights -/
namespace SuperPolyChar2.Part44t
open Finset Polynomial Filter Char2Chowla.Part27a1
open SuperPolyChar2.Part39a SuperPolyChar2.Part39s
open scoped Classical Topology

variable {K : Type*} [Field K] [Fintype K]

abbrev Primes (K : Type*) [Field K] [Fintype K] (n : ℕ) := ↥(monicIrredFinsetK K n)

theorem prime_card (d : ℕ) : Fintype.card (Primes K d)=Iq K d := by
  simp only [Primes,Fintype.card_coe,Iq]

variable [CharP K 2]

private theorem prime_card_pos {d : ℕ} (hd : 1≤d) : 0<Iq K d := by
  have H := Iq_lower_bound (K:=K) hd
  by_contra! he
  rw [Nat.eq_zero_of_le_zero he,mul_zero,mul_zero] at H
  exact (Nat.not_le_of_gt (pow_pos (qK_pos (K:=K)) _)) H

theorem prime_samples_nonempty {d : ℕ} (hd : 1≤d) : Nonempty (Primes K d) :=
  Fintype.card_pos_iff.mp ((prime_card (K:=K) d).symm ▸ prime_card_pos hd)

noncomputable def primeKernel (f : K[X]→ℤ) (A B : ℕ) (h : K[X]) (p : Primes K A) (q : Primes K B) : ℝ :=
  f (p.1*q.1+h)

omit [CharP K 2] in
/-- This normalization is by the two prime counts and permits separate
complex coefficients on the two primes. -/
theorem prime_weighted_sum (f : K[X]→ℤ) (A B : ℕ) (h : K[X])
    (α β : K[X] → ℂ) :
    weightedMean (primeKernel f A B h) (fun p => α p.1) (fun q => β q.1) =
    (∑ p∈monicIrredFinsetK K A, ∑ q∈monicIrredFinsetK K B, α p*β q*(f (p*q+h):ℂ))/
      ((Iq K A:ℂ)*(Iq K B:ℂ)) := by
  unfold weightedMean
  rw [complex_bilinear_eq_sum]
  simp only [primeKernel,Complex.ofReal_intCast,prime_card]
  congr 1
  rw [Finset.sum_coe_sort (monicIrredFinsetK K A) (fun p => ∑ q : Primes K B, α p*β q.1*(f (p*q.1+h):ℂ))]
  exact Finset.sum_congr rfl (fun p _ => Finset.sum_coe_sort _ (fun q => α p*β q*(f (p*q+h):ℂ)))

theorem inverse_prime_count {d : ℕ} (hd : 1≤d) :
    1/(Iq K d:ℝ) ≤ 2*d/(qK K:ℝ)^d := by
  have hp : 0<(Iq K d:ℝ) := by exact_mod_cast prime_card_pos (K:=K) hd
  have hq : 0<(qK K:ℝ) := by exact_mod_cast qK_pos (K:=K)
  apply (div_le_div_iff₀ hp (pow_pos hq d)).mpr
  rw [one_mul]
  exact_mod_cast (by rw [mul_assoc];exact Iq_lower_bound (K:=K) hd : qK K^d ≤ 2*d*Iq K d)

/-- The prime counts pay only a linear factor in the degree when the short
and long factors each occupy a fixed positive fraction of the total degree. -/
theorem prime_collision_exponential {θ : ℝ} (hθ : 0<θ) :
    ∀ᶠ n : ℕ in atTop, ∀ A B : ℕ, 1≤A → 1≤B → A+B=n → θ*(n:ℝ)≤A → θ*(n:ℝ)≤B →
      3/(Iq K A:ℝ)+1/(Iq K B:ℝ) ≤ (qK K:ℝ)^(-(θ/2)*n) := by
  let q : ℝ := qK K
  have hq : 1<q := by dsimp [q];exact_mod_cast two_le_qK (K:=K)
  have htail := Part41k.absorb_q_polynomial hq (show θ/2<θ by linarith) (by norm_num : 0<(8:ℝ)) 1
  filter_upwards [htail] with n hn A B hA hB hs hθA hθB
  let W := q^(-θ*n)
  have hh (d : ℕ) (hd : 1≤d) (hdn : d≤n) (hx : θ*(n:ℝ)≤d) :
      1/(Iq K d:ℝ) ≤ 2*(n:ℝ)*W := by
    apply (inverse_prime_count hd).trans
    rw [div_eq_mul_one_div,Part41k.inv_nat_pow (qK K:ℝ) (zero_lt_one.trans hq)]
    apply mul_le_mul (by exact_mod_cast Nat.mul_le_mul_left 2 hdn) _ (by positivity) (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le hq.le (by linarith)
  have ha := hh A hA (by omega) hθA
  have hb := hh B hB (by omega) hθB
  apply le_trans _ hn
  change 3/(Iq K A:ℝ)+1/(Iq K B:ℝ) ≤ 8*(n:ℝ)^1*W
  rw [pow_one,div_eq_mul_one_div (3:ℝ)]
  linarith

end SuperPolyChar2.Part44t
