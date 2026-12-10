import SuperPolyChar2.Part37jAlmostPrimes
import SuperPolyChar2.Part39tFixedShiftTypeII
import SuperPolyChar2.Part37kGcdRankinTail
import SuperPolyChar2.Part37bSquareTails

/-! # Exceptional short slopes with ordered almost-prime weights -/

namespace SuperPolyChar2.Part37l

open Polynomial Finset Filter
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open SuperPolyChar2.Part39f SuperPolyChar2.Part37j
open scoped Classical

attribute [local instance] fintypeMonicDegK
variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {s : ℕ}

omit [CharP K 2] in
/-- Count bad tuples by their products. The particular exceptional set is
arbitrary and can depend on every parameter, including the moving shift. -/
theorem tuple_exception_count (t : Fin s → ℕ) (bad : K[X] → Prop) :
    (((primeTuples K t).filter fun p => bad (∏ i,p i)).card : ℝ) ≤
      (s.factorial:ℝ)*(((univ : Finset (MonicDegK K (∑ i,t i))).filter
        (fun b => bad b.1)).card:ℝ) := by
  classical
  have h := short_tuple_sum t (fun b => if bad b then (1:ℝ) else 0)
  rw [Finset.sum_boole] at h
  rw [h]
  calc _ ≤ ∑ b : MonicDegK K (∑ i,t i), (s.factorial:ℝ)*(if bad b.1 then (1:ℝ) else 0) :=
             Finset.sum_le_sum (fun b _ => mul_le_mul_of_nonneg_right
              (by exact_mod_cast tupleMultiplicity_le t b.1) (by split_ifs <;> norm_num))
       _ = _ := by rw [← Finset.mul_sum, Finset.sum_boole]

/-- The prime-tuple exceptional density costs at most the exact factorial
and the usual product of degree losses against the uniform monic density. -/
theorem tuple_exception_density (t : Fin s → ℕ) (ht : ∀ i, 1 ≤ t i) (bad : K[X] → Prop) :
    (((primeTuples K t).filter fun p => bad (∏ i,p i)).card:ℝ)/((primeTuples K t).card:ℝ) ≤
      (s.factorial:ℝ)*(∏ i, ((2*t i : ℕ):ℝ)) *
      ((((univ : Finset (MonicDegK K (∑ i,t i))).filter (fun b => bad b.1)).card:ℝ) /
        (qK K : ℝ)^(∑ i,t i)) := by
  classical
  let S := primeTuples K t
  let P := ∏ i, ((2*t i : ℕ):ℝ)
  let R := (((univ : Finset (MonicDegK K (∑ i,t i))).filter (fun b => bad b.1)).card:ℝ)
  let Q := (qK K : ℝ)^(∑ i,t i)
  have hQ : 0<Q := pow_pos (qK_cast_pos (K := K)) _
  have hR : 0 ≤ R := Nat.cast_nonneg _
  have hp : Q ≤ P*(S.card:ℝ) := by dsimp only [Q,P,S]; exact_mod_cast tuple_density (K := K) t ht
  have hS : 0 < (S.card:ℝ) := by
    by_contra! hz
    rw [le_antisymm hz (Nat.cast_nonneg _),mul_zero] at hp
    exact hQ.not_ge hp
  calc _ ≤ ((s.factorial:ℝ)*R)/(S.card:ℝ) :=
            div_le_div_of_nonneg_right (tuple_exception_count t bad) hS.le
       _ ≤ ((s.factorial:ℝ)*P)*(R/Q) := by
         rw [← mul_div_assoc,div_le_div_iff₀ hS hQ]
         exact (mul_le_mul_of_nonneg_left hp (mul_nonneg (Nat.cast_nonneg _) hR)).trans_eq (by ring)

omit [CharP K 2] in
private theorem restricted_error {A : ℕ} (t : Fin s → ℕ) (bad : K[X] → Prop)
    (f : K[X] → K[X] → ℝ) (hf : ∀ x b, |f x b| ≤ 1) :
    |almostPrimeAvg A t (fun a b => if bad b then f a b else 0)| ≤
      (((primeTuples K t).filter fun p => bad (∏ i,p i)).card:ℝ)/((primeTuples K t).card:ℝ) := by
  classical
  let S := primeTuples K t
  let Bad := S.filter (fun p => bad (∏ i,p i))
  have hpt (a : K[X]) : |∑ p ∈ S, if bad (∏ i,p i) then f a (∏ i,p i) else 0| ≤ (Bad.card:ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ p ∈ S, if bad (∏ i,p i) then (1:ℝ) else 0 := Finset.sum_le_sum fun p _ => by
              split_ifs <;> simp_all
         _ = _ := by rw [Finset.sum_boole]
  have hnum := (Finset.abs_sum_le_sum_abs (fun a => ∑ p ∈ S, if bad (∏ i,p i) then f a (∏ i,p i) else 0)
    (monicIrredFinsetK K A)).trans (Finset.sum_le_sum fun a _ => hpt a)
  rw [Finset.sum_const,nsmul_eq_mul] at hnum
  have hnorm : |(Iq K A:ℝ) * ((primeTuples K t).card:ℝ)| =
      (Iq K A:ℝ) * ((primeTuples K t).card:ℝ) := abs_of_nonneg (by positivity)
  unfold almostPrimeAvg; rw [abs_div,hnorm]
  change |∑ a ∈ monicIrredFinsetK K A, ∑ p ∈ S, if bad (∏ i,p i) then f a (∏ i,p i) else 0| /
    ((Iq K A:ℝ)*(S.card:ℝ)) ≤ (Bad.card:ℝ)/(S.card:ℝ)
  calc _ ≤ (Iq K A:ℝ)*(Bad.card:ℝ)/((Iq K A:ℝ)*(S.card:ℝ)) :=
            div_le_div_of_nonneg_right hnum (by positivity)
       _ ≤ _ := by
         by_cases h : (Iq K A:ℝ) = 0
         · simp only [h,zero_mul,zero_div]; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
         · rw [mul_div_mul_left _ _ h]

/-- A pointwise off-diagonal estimate is needed only on good *products*.
Bad products are charged once in L¹ after counting their full multiplicities. -/
theorem almostPrime_exception_transfer {A : ℕ} (hA : 1≤A) (t : Fin s → ℕ)
    (ht : ∀ i, 1≤t i) (bad : K[X] → Prop) (f : K[X] → K[X] → ℝ)
    (hf : ∀ a b, |f a b| ≤ 1) {E : ℝ} (hE : 0≤E)
    (hoff : ∀ p ∈ primeTuples K t, ∀ q ∈ primeTuples K t,
      ¬bad (∏ i,p i) → ¬bad (∏ i,q i) → (∏ i,p i) ≠ (∏ i,q i) →
      |(∑ a : MonicDegK K A, f a.1 (∏ i,p i)*f a.1 (∏ i,q i))/(qK K : ℝ)^A| ≤ E) :
    |almostPrimeAvg A t f| ≤
      Real.sqrt (2*(A:ℝ)*((s.factorial:ℝ)*(∏ i, ((2*t i:ℕ):ℝ))/(qK K : ℝ)^(∑ i,t i)+E)) +
      (s.factorial:ℝ)*(∏ i, ((2*t i:ℕ):ℝ)) *
        ((((univ : Finset (MonicDegK K (∑ i,t i))).filter (fun b => bad b.1)).card:ℝ) /
          (qK K : ℝ)^(∑ i,t i)) := by
  classical
  let G := fun a b => if bad b then 0 else f a b
  let H := fun a b => if bad b then f a b else 0
  have he : almostPrimeAvg A t f = almostPrimeAvg A t G + almostPrimeAvg A t H := by
    unfold almostPrimeAvg
    rw [← add_div, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ => by dsimp only [G,H]; split_ifs <;> simp
  have hG := almostPrime_kernel_transfer hA t ht G
    (fun a b => by dsimp [G]; split_ifs <;> simp_all) hE
    (fun p hp q hq hne => by
      by_cases h1 : bad (∏ i,p i)
      · simpa [G,h1] using hE
      by_cases h2 : bad (∏ i,q i)
      · simpa [G,h2] using hE
      simpa [G,h1,h2] using hoff p hp q hq h1 h2 hne)
  rw [he]
  exact (abs_add_le ..).trans (add_le_add hG ((restricted_error t bad f hf).trans (tuple_exception_density t ht bad)))

/-- Both tails are measured by degree. Small common primes are retained, even
when they divide the shift on every ordered tuple in the averaging set. -/
theorem monic_gcd_square_exception (h : K[X]) (hh : h ≠ 0) (B T J L : ℕ)
    (hL : h.natDegree ≤ 2^L) :
    (((univ : Finset (MonicDegK K B)).filter (fun b =>
      T < (Char2Chowla.Part29b.monicGcdK b.1 h).natDegree ∨
        ∃ z : K[X], z.Monic ∧ J ≤ z.natDegree ∧ z^2 ∣ b.1)).card:ℝ)/(qK K:ℝ)^B ≤
      Real.exp (30*(9/8:ℝ)^L-Real.log (9/8)*T) +
        ((qK K:ℝ)⁻¹)^J/(1-(qK K:ℝ)⁻¹) := by
  classical
  let G := fun b : MonicDegK K B => T < (Char2Chowla.Part29b.monicGcdK b.1 h).natDegree
  let S := fun b : MonicDegK K B => ∃ z : K[X], z.Monic ∧ J ≤ z.natDegree ∧ z^2 ∣ b.1
  have H : (univ.filter (fun b => G b ∨ S b)) = (univ.filter G) ∪ (univ.filter S) := by ext; simp
  rw [H]
  have hcard : (((univ.filter G) ∪ (univ.filter S)).card:ℝ) ≤ ((univ.filter G).card:ℝ)+((univ.filter S).card:ℝ) :=
    by exact_mod_cast (Finset.card_union_le (univ.filter G) (univ.filter S))
  refine (div_le_div_of_nonneg_right hcard (by positivity : (0:ℝ)≤(qK K:ℝ)^B)).trans ?_
  rw [add_div]
  exact add_le_add (Part37k.gcd_tail_rankin hh B T L hL) (Part37b.density_large_square_divisor_le B J)

/-- Unconditional almost-prime Möbius estimate for every fixed nonzero binary
shift. The free long degree is `n`; the original long prime has degree
`n + deg(h²)`. The only excluded slopes have a large square divisor. -/
theorem almostPrime_fixed_mu_offdiag (s : ℕ) (h : (ZMod 2)[X]) (hh : h ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ t : Fin s → ℕ, (∀ i, 1≤t i) →
      (∑ i,t i)+h.natDegree ≤ n/1000 →
      |almostPrimeAvg (n+(h^2).natDegree) t (fun a b => (muK (a*b+h):ℝ))| ≤
      Real.sqrt (2*((n+(h^2).natDegree:ℕ):ℝ)*
        ((s.factorial:ℝ)*(∏ i, ((2*t i:ℕ):ℝ))/(2:ℝ)^(∑ i,t i)+Real.exp (-c*Real.sqrt n))) +
        (s.factorial:ℝ)*(∏ i, ((2*t i:ℕ):ℝ)) * (2*(1/2:ℝ)^(4*Part39d.witnessRadius 2 n+1)) := by
  classical
  obtain ⟨c,hc,hpair⟩ := Part39s.fixed_shift_retained_pair_F2 h hh
  refine ⟨c,hc,?_⟩
  filter_upwards [hpair,eventually_ge_atTop (1:ℕ)] with n hp hn t ht hB
  let A := n+(h^2).natDegree
  let J := 4*Part39d.witnessRadius 2 n+1
  let bad := fun b : (ZMod 2)[X] => ∃ z : (ZMod 2)[X], z.Monic ∧ J≤z.natDegree ∧ z^2 ∣ b
  let f := fun a b : (ZMod 2)[X] => (muK (a*b+h):ℝ)
  have hoff (p) (hp' : p ∈ primeTuples (ZMod 2) t) (q) (hq' : q ∈ primeTuples (ZMod 2) t)
      (hg : ¬bad (∏ i,p i)) (hg' : ¬bad (∏ i,q i)) (hne : (∏ i,p i) ≠ (∏ i,q i)) :
      |(∑ a : MonicDegK (ZMod 2) A, f a.1 (∏ i,p i)*f a.1 (∏ i,q i))/(qK (ZMod 2):ℝ)^A| ≤
        Real.exp (-c*Real.sqrt n) := by
    let b : Fin 2 → (ZMod 2)[X] := ![∏ i,p i, ∏ i,q i]
    have hm (i : Fin 2) : (b i).Monic := by
      fin_cases i
      · exact (tuple_factors hp').1
      · exact (tuple_factors hq').1
    have hd (i : Fin 2) : (b i).natDegree ≤ ∑ j,t j := by
      fin_cases i
      · exact (primeTuple_degree hp').le
      · exact (primeTuple_degree hq').le
    have hb := hp (∑ i,t i) hB b hm hd hne (fun i => by
      fin_cases i
      · exact hg
      · exact hg')
    unfold Part39a.wAvg at hb
    rw [card_monicDegK,Nat.cast_pow] at hb
    simpa only [f,A,b, Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one, Int.cast_mul,
      mul_comm (∏ i,p i), mul_comm (∏ i,q i)] using hb
  have hraw := almostPrime_exception_transfer (A := A) (by dsimp [A]; omega) t ht bad f
    (fun _ _ => by dsimp [f]; exact_mod_cast abs_muK_le_one _) (Real.exp_pos _).le hoff
  have hTail := Part37b.density_large_square_divisor_le (K := ZMod 2) (∑ i,t i) J
  have hq : (qK (ZMod 2):ℝ) = 2 := by exact_mod_cast (show qK (ZMod 2)=2 by decide)
  rw [hq] at hTail hraw
  have hTail' : (((univ : Finset (MonicDegK (ZMod 2) (∑ i,t i))).filter (fun b => bad b.1)).card:ℝ) /
      (2:ℝ)^(∑ i,t i) ≤ 2*(1/2:ℝ)^J := hTail.trans_eq (by norm_num; ring)
  exact hraw.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hTail' (by positivity)))

end SuperPolyChar2.Part37l
