import Char2Chowla.Part27a1FrobSplitAndMobiusFq
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Factorization.Basic

/-! # Parity of the number of binary irreducibles

The count is odd in precisely the degrees twice or four times an odd
squarefree number. The proof uses the degree-weighted polynomial prime
identity, followed by ordinary integral Möbius inversion.
-/
namespace SuperPolyChar2.Part43b

open Finset Char2Chowla.Part27a1 ArithmeticFunction
open scoped ArithmeticFunction.Moebius

local notation "I₂" => Iq (ZMod 2)

theorem necklace {n : ℕ} (hn : 0<n) :
    (n:ℤ)*(I₂ n:ℤ) = ∑ x ∈ n.divisorsAntidiagonal, μ x.1 * (2:ℤ)^x.2 := by
  have H (k : ℕ) (hk : 0<k) : ∑ i ∈ k.divisors, (i:ℤ)*(I₂ i:ℤ) = (2:ℤ)^k := by
    have h := sum_divisors_mul_Iq_eq_pow (K:=ZMod 2) k hk
    have hq : qK (ZMod 2)=2 := by decide
    rw [hq] at h; exact_mod_cast h
  simpa only [Int.cast_id] using (sum_eq_iff_sum_mul_moebius_eq.mp H n hn).symm

private theorem necklace_singleton {n M : ℕ} (hn : 0<n) (p : ℕ × ℕ)
    (hp : p ∈ n.divisorsAntidiagonal)
    (hrest : ∀ x ∈ n.divisorsAntidiagonal, x≠p → (M:ℤ) ∣ μ x.1 * (2:ℤ)^x.2) :
    (M:ℤ) ∣ (n:ℤ)*(I₂ n:ℤ) - μ p.1*(2:ℤ)^p.2 := by
  rw [necklace hn,← Finset.sum_erase_add _ _ hp,add_sub_cancel_right]
  exact Finset.dvd_sum (fun x hx => hrest x (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hx).1)

private theorem odd_of_contribution {s i : ℕ} (hs : Odd s)
    (h : (2:ℤ) ∣ (s:ℤ)*i-μ (2*s)) : Odd i ↔ Squarefree s := by
  obtain ⟨t,ht⟩ := hs
  have hcast : (s:ℤ)=2*(t:ℤ)+1 := by exact_mod_cast ht
  have hprod : (s:ℤ)*i=2*((t:ℤ)*i)+i := by rw [hcast]; ring
  have hsq : Squarefree (2*s) ↔ Squarefree s := by
    rw [Nat.squarefree_mul (show Nat.Coprime 2 s from Nat.coprime_two_left.mpr ⟨t,ht⟩)]
    simp [Nat.prime_two.squarefree]
  obtain ⟨z,hz⟩ := h
  rw [hprod] at hz
  rw [←hsq,←moebius_ne_zero_iff_squarefree,Nat.odd_iff]
  rcases moebius_eq_or (2*s) with h0|h1|h1 <;> omega

theorem odd_Iq_twice {s : ℕ} (hs : Odd s) : Odd (I₂ (2*s)) ↔ Squarefree s := by
  have hs0 : 0<s := by obtain ⟨_,h⟩ := hs; omega
  have h := necklace_singleton (n:=2*s) (M:=4) (by omega) (2*s,1)
    (by simp [Nat.mem_divisorsAntidiagonal,show 2*s ≠ 0 by omega]) (fun x hx he => by
      have hmul := (Nat.mem_divisorsAntidiagonal.mp hx).1
      have hlt : 2 ≤ x.2 := by
        by_contra! hlt; have hh : x.2=0 ∨ x.2=1 := by omega
        rcases hh with ht|ht
        · rw [ht,mul_zero] at hmul; omega
        · rw [ht,mul_one] at hmul; exact he (Prod.ext hmul ht)
      exact dvd_mul_of_dvd_right (show (2:ℤ)^2 ∣ (2:ℤ)^x.2 from pow_dvd_pow _ hlt) _)
  apply odd_of_contribution hs
  obtain ⟨z,hz⟩ := h
  refine ⟨z,?_⟩
  push_cast at hz
  linarith only [hz]

theorem odd_Iq_fourfold {s : ℕ} (hs : Odd s) : Odd (I₂ (4*s)) ↔ Squarefree s := by
  have hs0 : 0<s := by obtain ⟨_,h⟩ := hs; omega
  have h := necklace_singleton (n:=4*s) (M:=8) (by omega) (2*s,2)
    (by rw [Nat.mem_divisorsAntidiagonal]; exact ⟨by dsimp; omega,by omega⟩)
    (fun x hx he => by
      have hmul := (Nat.mem_divisorsAntidiagonal.mp hx).1
      by_cases hbig : 3 ≤ x.2
      · exact dvd_mul_of_dvd_right (show (2:ℤ)^3 ∣ (2:ℤ)^x.2 from pow_dvd_pow _ hbig) _
      have hh : x.2=0 ∨ x.2=1 ∨ x.2=2 := by omega
      rcases hh with ht|ht|ht
      · rw [ht,mul_zero] at hmul; omega
      · rw [ht,mul_one] at hmul
        have hsf : ¬ Squarefree x.1 := by
          intro hsf
          exact (Nat.squarefree_iff_prime_squarefree.mp hsf) 2 Nat.prime_two ⟨s,by omega⟩
        simp [moebius_eq_zero_of_not_squarefree hsf]
      · rw [ht] at hmul; exact (he (Prod.ext (by omega) ht)).elim)
  apply odd_of_contribution hs
  obtain ⟨z,hz⟩ := h
  refine ⟨z,?_⟩
  push_cast at hz
  linarith only [hz]

theorem even_Iq_of_odd {s : ℕ} (hs : Odd s) : ¬ Odd (I₂ s) := by
  obtain ⟨t,ht⟩ := hs
  have hs0 : 0<s := by omega
  have hd : (2:ℤ) ∣ (s:ℤ)*(I₂ s:ℤ) := by
    rw [necklace hs0]
    apply Finset.dvd_sum
    intro x hx
    have hnx := (Nat.mem_divisorsAntidiagonal.mp hx).1
    have hpos : 1≤x.2 := by by_contra! hz; rw [show x.2=0 by omega,mul_zero] at hnx; omega
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega : x.2≠0)) _
  obtain ⟨z,hz⟩ := hd
  have ht' : (s:ℤ)=2*(t:ℤ)+1 := by exact_mod_cast ht
  have hr : (s:ℤ)*(I₂ s:ℤ) = 2*((t:ℤ)*I₂ s)+I₂ s := by rw [ht']; ring
  rw [hr] at hz
  rw [Nat.odd_iff]; omega

private theorem two_power_dvd_right {a b k : ℕ} (ha : Squarefree a)
    (hd : 2^(k+3) ∣ a*b) : 2^(k+2) ∣ b := by
  by_cases he : 2∣a
  · obtain ⟨u,hu⟩ := he
    have ho : Odd u := by
      apply Nat.not_even_iff_odd.mp
      rintro ⟨v,hv⟩
      exact Nat.squarefree_iff_prime_squarefree.mp ha 2 Nat.prime_two ⟨v,by omega⟩
    apply (ho.coprime_two_left.pow_left (k+2)).dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2)
    convert hd using 1
    · rw [pow_succ]; ring
    · rw [hu]; ring
  · have ho : Odd a := Nat.not_even_iff_odd.mp (fun h => he h.two_dvd)
    exact (ho.coprime_two_left.pow_left (k+2)).dvd_of_dvd_mul_left
      ((pow_dvd_pow 2 (by omega : k+2≤k+3)).trans hd)

private theorem succ_exponent_le_pow (k : ℕ) : k+4 ≤ 2^(k+2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    change k+1+4≤2^(k+2+1)
    rw [pow_succ]; omega

theorem even_Iq_eightfold (k : ℕ) {s : ℕ} (hs : Odd s) :
    ¬ Odd (I₂ (2^(k+3)*s)) := by
  obtain ⟨t,ht⟩ := hs
  have hs0 : 0<s := by omega
  let n := 2^(k+3)*s
  have hn : 0<n := Nat.mul_pos (by positivity) hs0
  have hk := succ_exponent_le_pow k
  have hlarge : (2:ℤ)^(k+4) ∣ (n:ℤ)*(I₂ n:ℤ) := by
    rw [necklace hn]
    apply Finset.dvd_sum
    intro x hx
    by_cases hmu : μ x.1 = 0
    · simp [hmu]
    · have hprod := (Nat.mem_divisorsAntidiagonal.mp hx).1
      have hdiv := two_power_dvd_right (k:=k) (moebius_ne_zero_iff_squarefree.mp hmu)
        (show 2^(k+3) ∣ x.1*x.2 by rw [hprod]; exact Nat.dvd_mul_right _ _)
      have hb : 0 < x.2 := by by_contra! hz; rw [show x.2=0 by omega,mul_zero] at hprod; omega
      exact dvd_mul_of_dvd_right (pow_dvd_pow (2:ℤ) (hk.trans (Nat.le_of_dvd hb hdiv))) _
  obtain ⟨z,hz⟩ := hlarge
  have hcast : (n:ℤ) = (2:ℤ)^(k+3)*(s:ℤ) := by dsimp [n]
  rw [hcast,show (2:ℤ)^(k+4) = 2^(k+3)*2 from pow_succ _ _] at hz
  have he : (s:ℤ)*I₂ n = 2*z := by
    apply mul_left_cancel₀ (by positivity : (2:ℤ)^(k+3)≠0)
    simpa only [mul_assoc] using hz
  have ht' : (s:ℤ)=2*(t:ℤ)+1 := by exact_mod_cast ht
  rw [show (s:ℤ)*I₂ n = 2*((t:ℤ)*I₂ n)+I₂ n by rw [ht']; ring] at he
  change ¬Odd (I₂ n); rw [Nat.odd_iff]; omega

/-- Exact parity law for all positive degrees, including degree one. -/
theorem odd_Iq_iff {n : ℕ} (hn : 0<n) :
    Odd (I₂ n) ↔ ∃ s : ℕ, Odd s ∧ Squarefree s ∧ (n=2*s ∨ n=4*s) := by
  constructor
  · intro hi
    obtain ⟨k,s,hs,h⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
    subst n
    rcases k with _|k
    · simp only [pow_zero,one_mul] at hi; exact (even_Iq_of_odd hs hi).elim
    rcases k with _|k
    · exact ⟨s,hs,(odd_Iq_twice hs).mp hi,Or.inl rfl⟩
    rcases k with _|k
    · exact ⟨s,hs,(odd_Iq_fourfold hs).mp hi,Or.inr rfl⟩
    exact (even_Iq_eightfold k hs hi).elim
  · rintro ⟨s,hs,hf,h|h⟩
    · exact h ▸ (odd_Iq_twice hs).mpr hf
    · exact h ▸ (odd_Iq_fourfold hs).mpr hf

/-- Arbitrarily far-out terms of the irreducible parity bit break each
putative positive period. -/
theorem irreducible_parity_not_eventually_periodic :
    ¬ ∃ N P : ℕ, 0<P ∧ ∀ n ≥ N, Odd (I₂ (n+P)) ↔ Odd (I₂ n) := by
  rintro ⟨N,P,hP,hper⟩
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (N+3)
  have hodd : Odd p := hprime.odd_of_ne_two (by omega)
  have hgood := (odd_Iq_twice hodd).mpr hprime.squarefree
  have hstep (k : ℕ) : Odd (I₂ (2*p+P*k)) := by
    induction k with
    | zero => simpa using hgood
    | succ k ih =>
      rw [Nat.mul_succ,←Nat.add_assoc]; exact (hper _ (by omega)).mpr ih
  let t := 2*P+1
  have ht : Odd t := ⟨P,rfl⟩
  have hbad : ¬ Squarefree (p*t^2) := by
    intro hs
    have hu := hs t (show t*t ∣ p*t^2 by rw [←sq]; exact dvd_mul_left _ _)
    have := Nat.isUnit_iff.mp hu; dsimp [t] at this; omega
  have hidx : 2*p+P*(8*p*(P+1)) = 2*(p*t^2) := by dsimp [t]; ring
  have hres := hstep (8*p*(P+1))
  rw [hidx] at hres
  exact hbad ((odd_Iq_twice (hodd.mul ht.pow)).mp hres)

/-- Repeating each irreducible parity bit at the two consecutive indices
`2m+1` and `2m+2` also gives a non-eventually-periodic sequence. -/
theorem paired_parity_not_eventually_periodic :
    ¬ ∃ N P : ℕ, 0<P ∧ ∀ n≥N,
      Odd (I₂ ((n+P-1)/2)) ↔ Odd (I₂ ((n-1)/2)) := by
  rintro ⟨N,P,hP,hper⟩
  apply irreducible_parity_not_eventually_periodic
  refine ⟨N,P,hP,fun n hn => ?_⟩
  have he := (hper (2*n+1+P) (by omega)).trans (hper (2*n+1) (by omega))
  rwa [show (2*n+1+P+P-1)/2=n+P by omega,show (2*n+1-1)/2=n by omega] at he

end SuperPolyChar2.Part43b
