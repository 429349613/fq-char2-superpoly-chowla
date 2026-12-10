import SuperPolyChar2.Part42mRetainedSlopes
import SuperPolyChar2.Part42jPrimeWitnessMoments
import SuperPolyChar2.Part42dBandwidthBudgets
import SuperPolyChar2.Part41kExponentialAbsorption

/-! # Weighted exceptional sets for the same raw prime witness as in the large sieve -/
namespace SuperPolyChar2.Part42m

open Polynomial Finset Filter
open Char2Chowla.Part27a1 Char2Chowla.Part27b1A Char2Chowla.Part27b2A
open SuperPolyChar2.Part32a SuperPolyChar2.Part33a SuperPolyChar2.Part37k
open SuperPolyChar2.Part39a SuperPolyChar2.Part42j
open scoped Classical Topology

private abbrev F := ZMod 2
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance (n : ℕ) : Fintype (MonicDegK F n) := fintypeMonicDegK F n

/-- In the quarter-band, the squarefull error is truly exponential at any
linear cutoff. Both allowed choices of the axis parity are covered. -/
theorem squarefull_quarter_rate (L : ℕ) (hL : 0<L) :
    ∀ᶠ n : ℕ in atTop, ∀ A B d r H : ℕ, A+B=n → 4*B ≤ n → A+r ≤ 2*d+1 →
      n ≤ L*H → squarefullError K d B H ≤ (qK K:ℝ)^(-(1/(4*(max L 16:ℕ):ℝ))*(n:ℝ)) := by
  let M := max L 16
  let q : ℝ := qK K
  let c : ℝ := (1-q^(-(1/2:ℝ)))⁻¹^2
  have hq : 1<q := lt_of_lt_of_le (by norm_num : (1:ℝ)<2) (qK_cast_ge_two (K:=K))
  have hc : 0<c := by
    have he : q^(-(1/2:ℝ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq (by norm_num)
    dsimp [c];positivity
  have hM : 0<(M:ℝ) := by dsimp [M]; positivity
  have ha : 1/(4*(M:ℝ))<1/(2*(M:ℝ)) := by
    apply one_div_lt_one_div_of_lt <;> linarith
  filter_upwards [Part41k.absorb_q_polynomial hq ha (mul_pos (by norm_num : 0<(2:ℝ)) hc) 1,
    eventually_ge_atTop 16] with n habs hn
  intro A B d r H hnAB hband ho hH
  have hm : n ≤ 16*(d-B) := by omega
  have hm₁ : n ≤ M*H := hH.trans (Nat.mul_le_mul_right _ (le_max_left _ _))
  have hm₂ : n ≤ M*(d-B) := hm.trans (Nat.mul_le_mul_right _ (le_max_right _ _))
  have powers (j : ℕ) (hj : n ≤ M*j) : q^(-(j:ℝ)/2) ≤ q^(-(1/(2*(M:ℝ)))*(n:ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    have he : (n:ℝ) ≤ M*(j:ℝ) := by exact_mod_cast hj
    field_simp
    linarith
  change c*(q^(-(H:ℝ)/2)+(B:ℝ)*q^(-((d-B:ℕ):ℝ)/2)) ≤ _
  calc _ ≤ c*(q^(-(1/(2*(M:ℝ)))*(n:ℝ))+(B:ℝ)*q^(-(1/(2*(M:ℝ)))*(n:ℝ))) := by
          exact mul_le_mul_of_nonneg_left (add_le_add (powers H hm₁)
            (mul_le_mul_of_nonneg_left (powers _ hm₂) (Nat.cast_nonneg B))) hc.le
       _ ≤ 2*c*(n:ℝ)^1*q^(-(1/(2*(M:ℝ)))*(n:ℝ)) := by
          have he : 1+(B:ℝ) ≤ 2*(n:ℝ) := by exact_mod_cast (show 1+B ≤ 2*n by omega)
          nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hc.le)
            (Real.rpow_nonneg (by linarith : 0 ≤ q) (-(1/(2*(M:ℝ)))*(n:ℝ)))]
       _ ≤ _ := habs

/-- The actual prime witness is the divisor count of the primitive conductor. -/
theorem primeWitness_primitive {b h g S R H : F[X]} {t : ℕ}
    (hb : b=g*(S*R^2)) (hh : h=g*H) (hgm : g.Monic) (hSm : S.Monic) (hRm : R.Monic)
    (ht : b.natDegree<t) (π x : F[X]) :
    primeWitness t π b h x =
      (((monicIrredFinsetK F t).filter (fun p => p ∣ (S*R)*x+axisD π (S*H))).card:ℝ) := by
  classical
  rw [primeWitness,Finset.sum_coe_sort (monicIrredFinsetK F t)
    (fun p => if p ∣ b*x+axisD π (b*h) then (1:ℝ) else 0)]
  have he (p : F[X]) (hp : p ∈ monicIrredFinsetK F t) :
      (p ∣ b*x+axisD π (b*h)) ↔ (p ∣ (S*R)*x+axisD π (S*H)) := by
    obtain ⟨_,hi,hd⟩ := mem_monicIrredFinsetK_iff.mp hp
    exact retained_witness_iff hb hh hgm hSm hRm π x hi (hd ▸ ht)
  calc _ = ∑ p ∈ monicIrredFinsetK F t, if p ∣ (S*R)*x+axisD π (S*H) then (1:ℝ) else 0 :=
          Finset.sum_congr rfl (fun p hp => if_congr (he p hp) rfl rfl)
       _ = _ := by simp

/-- Arbitrary signed weights pay the original uniform probability of a bad
event, even when the weights and event are dependent. -/
theorem weighted_bad_le {X : Type*} [Fintype X] (E : X → Prop) [DecidablePred E]
    (f : X → ℝ) {M : ℝ} (hf : ∀ x, E x → |f x| ≤ M) :
    |wAvg (fun x => if E x then f x else 0)| ≤
      M*(((univ : Finset X).filter E).card:ℝ)/Fintype.card X := by
  classical
  rw [wAvg,abs_div,abs_of_nonneg (Nat.cast_nonneg (Fintype.card X) : (0:ℝ) ≤ _),← Finset.sum_filter]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
       _ ≤ ∑ _x ∈ univ.filter E, M :=
          Finset.sum_le_sum (fun x hx => hf x (Finset.mem_filter.mp hx).2)
       _ = _ := by simp [mul_comm]

/-- The raw two-slope witness and the signed original integrand can be discarded
on a bad set of axis inputs, at their actual normalized cost. -/
theorem raw_pair_bad_le {A t D : ℕ} (ht : 1 ≤ t) (π h : F[X]) (b : Fin 2 → F[X])
    (f : MonicDegK F A → ℝ) (hf : ∀ a, |f a|≤1)
    (E : MonicDegK F A → Prop) [DecidablePred E]
    (hn : ∀ a, E a → ∀ i, b i*axisD π a.1+axisD π (b i*h) ≠ 0)
    (hd : ∀ a, E a → ∀ i, (b i*axisD π a.1+axisD π (b i*h)).natDegree ≤ D) :
    |wAvg (fun a => if E a then
      primeWitness t π (b 0) h (axisD π a.1)*primeWitness t π (b 1) h (axisD π a.1)*f a else 0)| ≤
      (((D/t:ℕ):ℝ)^2)*((((univ : Finset (MonicDegK F A)).filter E).card:ℝ)/(2:ℝ)^A) := by
  classical
  have hcount (a) (ha : E a) (i) :
      |primeWitness t π (b i) h (axisD π a.1)| ≤ ((D/t:ℕ):ℝ) := by
    rw [primeWitness,Finset.sum_coe_sort (monicIrredFinsetK F t)
      (fun p => if p ∣ b i*axisD π a.1+axisD π (b i*h) then (1:ℝ) else 0),← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.abs_cast]
    exact_mod_cast (card_irred_dvd_le (hn a ha i) ht).trans (Nat.div_le_div_right (hd a ha i))
  have he := weighted_bad_le E
    (fun a => primeWitness t π (b 0) h (axisD π a.1)*primeWitness t π (b 1) h (axisD π a.1)*f a)
    (M:=((D/t:ℕ):ℝ)^2) (fun a ha => by
      rw [abs_mul,abs_mul, sq]
      exact (mul_le_mul_of_nonneg_left (hf a) (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans
        (by rw [mul_one];exact mul_le_mul (hcount a ha 0) (hcount a ha 1) (abs_nonneg _) (by positivity)))
  have hcard : (Fintype.card (MonicDegK F A):ℝ)=(2:ℝ)^A := by
    rw [card_monicDegK,show qK F=2 by decide,Nat.cast_pow,Nat.cast_ofNat]
  simpa only [hcard,mul_div_assoc] using he

end SuperPolyChar2.Part42m
