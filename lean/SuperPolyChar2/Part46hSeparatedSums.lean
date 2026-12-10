import SuperPolyChar2.Part46gBuchstabLevels
import SuperPolyChar2.Part46h1MarkedSwap

/-! # Separation of the two Buchstab sums into actual prime and cofactor layers -/

namespace SuperPolyChar2.Part46h

open Polynomial UniqueFactorizationMonoid Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part46a Part46c Part46f Part46g Part46h1
open scoped Classical

variable {K : Type*} [Field K] [Fintype K]

noncomputable def roughSum (φ : K[X] → ℤ) (n z : ℕ) : ℤ :=
  ∑ F ∈ monics K n, roughIndicator z F * φ F

noncomputable def lowSum (φ : K[X] → ℤ) (n d : ℕ) : ℤ :=
  ∑ Q ∈ monicIrredFinsetK K d, ∑ a ∈ monics K (n-d), roughIndicator (d+1) a * φ (Q*a)

noncomputable def tieSum (φ : K[X] → ℤ) (n z0 z : ℕ) : ℤ :=
  ∑ F ∈ monics K n, tieIndicator K n z0 z F * φ F

/-- Distinct eligible large divisors of the long variable after removal of
the short degree-d prime. The roughness condition is tested on the quotient. -/
noncomputable def alphaB (z y d : ℕ) (a : K[X]) : ℤ :=
  (((band z y a).filter (fun P => Rough (d+1) (a/P))).card : ℤ)

noncomputable def primeLayerSum (f : K[X] → ℤ) (h : K[X]) (n d : ℕ) (α : K[X] → ℤ) : ℤ :=
  ∑ Q ∈ monicIrredFinsetK K d, ∑ a ∈ monics K (n-d), α a * f (Q*a+h)

noncomputable def baseRough (f : K[X] → ℤ) (h : K[X]) (n z0 : ℕ) : ℤ :=
  roughSum (fun a => f (a+h)) n z0

noncomputable def markedBaseRough (f : K[X] → ℤ) (h : K[X]) (n z0 z y : ℕ) : ℤ :=
  ∑ k ∈ Icc z y, ∑ P ∈ monicIrredFinsetK K k, roughSum (fun a => f (P*a+h)) (n-k) z0

noncomputable def markedTieSum (f : K[X] → ℤ) (h : K[X]) (n z0 z y : ℕ) : ℤ :=
  ∑ k ∈ Icc z y, ∑ P ∈ monicIrredFinsetK K k, tieSum (fun a => f (P*a+h)) (n-k) z0 z

omit [Fintype K] in
private theorem count_quotients (s : Finset K[X]) (F : K[X]) {t : ℕ} (φ : K[X] → ℤ)
    (hs : ∀ P ∈ s, P.Monic ∧ P ∣ F) :
    (((s.filter (fun P => Rough t (F/P))).card : ℤ) * φ F) =
      ∑ P ∈ s, roughIndicator t (F/P) * φ (P*(F/P)) := by
  classical
  calc
    _ = ∑ P ∈ s.filter (fun P => Rough t (F/P)), φ F := by simp
    _ = _ := by
      rw [sum_filter]
      apply sum_congr rfl
      intro P hP
      obtain ⟨hm,G,hF⟩ := hs P hP
      have he : P*(F/P)=F := by rw [hF,mul_div_cancel_left₀ _ hm.ne_zero]
      by_cases hh : Rough t (F/P) <;> simp [roughIndicator,hh,he]

omit [Fintype K] in
private theorem band_spec {F P : K[X]} {z y : ℕ} (h : P ∈ band z y F) (hF : F.Monic) :
    P.Monic ∧ P∣F := ((Polynomial.mem_normalizedFactors_iff hF.ne_zero).mp
      (Multiset.mem_toFinset.mp (mem_filter.mp h).1)).2

private theorem strict_sum (φ : K[X] → ℤ) {n d : ℕ} (hd : d≤n) :
    (∑ F ∈ monics K n, ((strictPrimes d F).card : ℤ) * φ F) = lowSum φ n d := by
  classical
  have H (F : K[X]) (hF : F ∈ monics K n) :
      ((strictPrimes d F).card : ℤ) * φ F =
        ∑ P ∈ band d d F, roughIndicator (d+1) (F/P)*φ (P*(F/P)) := by
    have hm := (mem_monic_layer.mp hF).1
    have he : strictPrimes d F = (band d d F).filter (fun P => Rough (d+1) (F/P)) := by
      ext P
      simp only [strictPrimes,band,mem_filter,Multiset.mem_toFinset,mem_monicIrredFinsetK_iff,
        Polynomial.mem_normalizedFactors_iff hm.ne_zero]
      constructor
      · rintro ⟨⟨hp,hi,hd⟩,hdv,hr⟩
        exact ⟨⟨⟨hi,hp,hdv⟩,hd.ge,hd.le⟩,hr⟩
      · rintro ⟨⟨⟨hi,hp,hdv⟩,hlo,hhi⟩,hr⟩
        exact ⟨⟨hp,hi,by omega⟩,hdv,hr⟩
    rw [he]
    exact count_quotients _ _ φ (fun _ hp => band_spec hp hm)
  rw [sum_congr rfl H, marked_swap (lo:=d) (hi:=d) (fun P a => roughIndicator (d+1) a * φ (P*a)) hd]
  simp [lowSum]

/-- Exact first-cutoff decomposition for any signed test function. -/
theorem roughSum_levels (φ : K[X] → ℤ) {n z0 z : ℕ} (hz : z0≤z) (hzn : z≤n) :
    roughSum φ n z = roughSum φ n z0 - (∑ d ∈ Ico z0 z, lowSum φ n d) - tieSum φ n z0 z := by
  classical
  unfold roughSum tieSum
  have h (F : K[X]) (hF : F∈monics K n) :
      roughIndicator z F * φ F = roughIndicator z0 F * φ F -
        (∑ d ∈ Ico z0 z, ((strictPrimes d F).card : ℤ) * φ F) - tieIndicator K n z0 z F * φ F := by
    rw [rough_levels (mem_monic_layer.mp hF).1 (mem_monic_layer.mp hF).2 hz,sub_mul,sub_mul,sum_mul]
  rw [sum_congr rfl h, sum_sub_distrib, sum_sub_distrib]
  congr 2
  rw [sum_comm]
  exact sum_congr rfl fun d hd => strict_sum φ (by have := (mem_Ico.mp hd).2; omega)

private theorem marked_low_sum (f : K[X]→ℤ) (h : K[X]) {n z y d : ℕ} (hfit : d+y≤n) :
    (∑ k ∈ Icc z y, ∑ P ∈ monicIrredFinsetK K k, lowSum (fun a => f (P*a+h)) (n-k) d) =
      primeLayerSum f h n d (alphaB z y d) := by
  classical
  unfold primeLayerSum
  have one (Q : K[X]) :
      (∑ a ∈ monics K (n-d), alphaB z y d a * f (Q*a+h)) =
        ∑ k ∈ Icc z y, ∑ P ∈ monicIrredFinsetK K k, ∑ r ∈ monics K ((n-d)-k),
          roughIndicator (d+1) r * f (Q*(P*r)+h) := by
    have he (a : K[X]) (ha : a ∈ monics K (n-d)) :=
      count_quotients (band z y a) a (t:=d+1) (fun x => f (Q*x+h))
        (fun _ hp => band_spec hp (mem_monic_layer.mp ha).1)
    simp only [alphaB, sum_congr rfl he]
    exact marked_swap (fun P r => roughIndicator (d+1) r * f (Q*(P*r)+h)) (by omega)
  simp_rw [one]
  rw [sum_comm (s:=monicIrredFinsetK K d) (t:=Icc z y)]
  apply sum_congr rfl
  intro k _
  rw [sum_comm (s:=monicIrredFinsetK K d) (t:=monicIrredFinsetK K k)]
  apply sum_congr rfl
  intro P _
  unfold lowSum
  apply sum_congr rfl
  intro Q _
  rw [show n-k-d=n-d-k by omega]
  apply sum_congr rfl
  intro r _
  dsimp only
  rw [mul_left_comm P Q r]

/-- Exact separated form: the two Type II terms use a single short prime,
and their long coefficients depend only on the cofactor. -/
theorem separated_sieve (f : K[X] → ℤ) (h : K[X]) {n z0 z y : ℕ}
    (hz : z0≤z) (hfit : z+y≤n) :
    sieveSum f h n z y =
      baseRough f h n z0 - markedBaseRough f h n z0 z y -
      (∑ d ∈ Ico z0 z, primeLayerSum f h n d (roughIndicator (K:=K) (d+1))) +
      (∑ d ∈ Ico z0 z, primeLayerSum f h n d (alphaB z y d)) -
      tieSum (fun a => f (a+h)) n z0 z + markedTieSum f h n z0 z y := by
  classical
  let φ := fun a : K[X] => f (a+h)
  have start : sieveSum f h n z y = roughSum φ n z -
      ∑ k ∈ Icc z y, ∑ P ∈ monicIrredFinsetK K k, roughSum (fun a => φ (P*a)) (n-k) z := by
    unfold sieveSum roughSum
    rw [← marked_swap (fun P a => roughIndicator z a * φ (P*a)) (by omega : y≤n), ← sum_sub_distrib]
    apply sum_congr rfl
    intro F hF
    have hm := (mem_monic_layer.mp hF).1
    rw [weight_eq_difference hm.ne_zero,sub_mul,← count_quotients (band z y F) F φ
      (fun _ hp => band_spec hp hm)]
    rfl
  rw [start,roughSum_levels φ hz (by omega)]
  have split (k : ℕ) (hk : k∈Icc z y) (P : K[X]) :=
    roughSum_levels (fun a => φ (P*a)) hz (by have := (mem_Icc.mp hk).2; omega : z≤n-k)
  have expn := sum_congr rfl (fun k hk => sum_congr (s₁:=monicIrredFinsetK K k) rfl
    (fun P _ => split k hk P))
  rw [expn]
  simp only [sum_sub_distrib]
  have rev : (∑ k ∈ Icc z y, ∑ P ∈ monicIrredFinsetK K k,
      ∑ d ∈ Ico z0 z, lowSum (fun a => φ (P*a)) (n-k) d) =
      ∑ d ∈ Ico z0 z, primeLayerSum f h n d (alphaB z y d) := by
    simp_rw [sum_comm (s:=monicIrredFinsetK K _) (t:=Ico z0 z)]
    rw [sum_comm]
    exact sum_congr rfl (fun d hd => marked_low_sum f h (by have := (mem_Ico.mp hd).2; omega))
  rw [rev]
  change _ = roughSum φ n z0 -
    (∑ k ∈ Icc z y, ∑ P ∈ monicIrredFinsetK K k, roughSum (fun a => φ (P*a)) (n-k) z0) -
    (∑ d ∈ Ico z0 z, lowSum φ n d) + _ - _ + _
  dsimp only [markedTieSum,φ]
  ring

/-- The long-side weights meet the polynomial bound on every degree layer,
including repeated prime factors in the cofactor. -/
theorem long_weights_le {n d z y : ℕ} {a : K[X]} (ha : a ∈ monics K (n-d)) :
    |roughIndicator (d+1) a| ≤ (n+1 : ℕ) ∧ |alphaB z y d a| ≤ (n+1 : ℕ) := by
  classical
  have h := mem_monic_layer.mp ha
  have hpos : ∀ x ∈ (normalizedFactors a).map natDegree, 1 ≤ x := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp hx
    exact (irreducible_of_normalized_factor p hp).natDegree_pos
  have hc := Multiset.card_nsmul_le_sum hpos
  simp only [Multiset.card_map,nsmul_eq_mul,Nat.cast_id,mul_one,sum_natDegree_normalizedFactors] at hc
  have hb : ((band z y a).filter (fun P => Rough (d+1) (a/P))).card ≤ (normalizedFactors a).card :=
    (card_filter_le ..).trans ((card_filter_le ..).trans (Multiset.toFinset_card_le _))
  constructor
  · unfold roughIndicator
    split
    · simp
    · simp; omega
  · rw [alphaB,abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (hb.trans (hc.trans (by omega : a.natDegree ≤ n+1)))

private theorem tieSum_abs_le (φ : K[X]→ℤ) (hφ : ∀ a, |φ a|≤1) (n z0 z : ℕ) :
    |tieSum φ n z0 z| ≤ ((firstTie K n z0 (z-z0)).card : ℤ) := by
  classical
  let T := firstTie K n z0 (z-z0)
  have he : tieSum φ n z0 z = ∑ F ∈ (monics K n).filter (· ∈ T), φ F := by
    rw [sum_filter]
    unfold tieSum
    apply sum_congr rfl
    intro F _
    change (if F ∈ T then (1:ℤ) else 0) * φ F = _
    by_cases hf : F ∈ T <;> simp [hf]
  rw [he]
  apply (abs_sum_le_sum_abs ..).trans
  have hc : ((monics K n).filter (· ∈ T)).card ≤ T.card :=
    card_le_card (fun _ hp => (mem_filter.mp hp).2)
  calc
    _ ≤ ∑ _a ∈ (monics K n).filter (· ∈ T), (1:ℤ) := sum_le_sum (fun a _ => hφ a)
    _ = (((monics K n).filter (· ∈ T)).card : ℤ) := by simp
    _ ≤ _ := by exact_mod_cast hc

private theorem markedTie_abs_le (f : K[X]→ℤ) (hf : ∀ a, |f a|≤1) (h : K[X]) (n z0 z y : ℕ) :
    |markedTieSum f h n z0 z y| ≤ (secondTieMarks K n z0 (z-z0) z y : ℤ) := by
  classical
  apply (abs_sum_le_sum_abs ..).trans
  unfold secondTieMarks
  push_cast
  apply sum_le_sum
  intro k _
  apply (abs_sum_le_sum_abs ..).trans
  have ht := sum_le_sum (s:=monicIrredFinsetK K k)
    (fun P _ => tieSum_abs_le (fun a => f (P*a+h)) (fun a => hf _) (n-k) z0 z)
  simpa [card_product] using ht

/-- Finite error bound at the input to the small-modulus and bilinear
estimates. The errors count actual degree ties on the two sieve levels. -/
theorem separated_sieve_error (f : K[X] → ℤ) (hf : ∀ a, |f a|≤1) (h : K[X])
    {n z0 z y : ℕ} (hz : z0≤z) (hfit : z+y≤n) :
    |sieveSum f h n z y -
      (baseRough f h n z0 - markedBaseRough f h n z0 z y -
      (∑ d ∈ Ico z0 z, primeLayerSum f h n d (roughIndicator (K:=K) (d+1))) +
      (∑ d ∈ Ico z0 z, primeLayerSum f h n d (alphaB z y d)))| ≤
      ((firstTie K n z0 (z-z0)).card : ℤ) + (secondTieMarks K n z0 (z-z0) z y : ℤ) := by
  rw [separated_sieve f h hz hfit]
  have heq (s a b : ℤ) : s-a+b-s = b-a := by ring
  rw [heq]
  apply (abs_sub _ _).trans
  have h₁ := tieSum_abs_le (fun a => f (a+h)) (fun a => hf _) n z0 z
  have h₂ := markedTie_abs_le f hf h n z0 z y
  linarith

end SuperPolyChar2.Part46h
