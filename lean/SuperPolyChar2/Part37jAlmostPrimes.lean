import SuperPolyChar2.Part39fWitnessTuples
import SuperPolyChar2.Part39qBilinearChowla
import SuperPolyChar2.Part37dSemiprimeTransfer
import Mathlib.Data.List.Permutation

/-! # Ordered products of prime polynomials and their bilinear transfer -/

namespace SuperPolyChar2.Part37j

open Polynomial Finset Filter
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open SuperPolyChar2.Part34 SuperPolyChar2.Part39f SuperPolyChar2.Part39q
open scoped Classical

attribute [local instance] fintypeMonicDegK
variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {s : ℕ}

omit [Fintype K] [CharP K 2] in
private theorem prime_list_factors (l : List K[X]) (hp : ∀ p ∈ l, p.Monic ∧ Irreducible p) :
    l.prod.Monic ∧ UniqueFactorizationMonoid.normalizedFactors l.prod = (l : Multiset K[X]) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨hm,hi⟩ := hp p (by simp)
    obtain ⟨hLm,hLf⟩ := ih (fun x hx => hp x (by simp [hx]))
    refine ⟨hm.mul hLm,?_⟩
    rw [List.prod_cons, UniqueFactorizationMonoid.normalizedFactors_mul hm.ne_zero hLm.ne_zero,
      UniqueFactorizationMonoid.normalizedFactors_irreducible hi, hm.normalize_eq_self, hLf]
    simp

omit [CharP K 2] in
theorem tuple_factors {t : Fin s → ℕ} {p : Fin s → K[X]} (hp : p ∈ primeTuples K t) :
    (∏ i, p i).Monic ∧ UniqueFactorizationMonoid.normalizedFactors (∏ i, p i) =
      (List.ofFn p : Multiset K[X]) := by
  rw [← Fin.prod_ofFn]
  exact prime_list_factors (List.ofFn p) fun z hz => by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    exact ⟨(primeTuple_spec hp i).1,(primeTuple_spec hp i).2.1⟩

/-- Number of ordered factorizations into primes of the prescribed degrees.
The degree pattern may repeat. -/
noncomputable def tupleMultiplicity (t : Fin s → ℕ) (b : K[X]) : ℕ :=
  ((primeTuples K t).filter (fun p => ∏ i, p i = b)).card

omit [CharP K 2] in
theorem tupleMultiplicity_le (t : Fin s → ℕ) (b : K[X]) : tupleMultiplicity t b ≤ s.factorial := by
  classical
  let S := (primeTuples K t).filter (fun p => ∏ i, p i = b)
  change S.card ≤ _
  rcases S.eq_empty_or_nonempty with hs|⟨w,hw⟩
  · simp [hs]
  have hw' := Finset.mem_filter.mp hw
  have he : S.card ≤ (List.ofFn w).permutations.toFinset.card := by
    apply Finset.card_le_card_of_injOn List.ofFn _ List.ofFn_injective.injOn
    intro v hv
    obtain ⟨hv',hb⟩ := Finset.mem_filter.mp hv
    apply List.mem_toFinset.mpr
    apply List.mem_permutations.mpr
    apply Multiset.coe_eq_coe.mp
    rw [← (tuple_factors hv').2, ← (tuple_factors hw'.1).2, hb,hw'.2]
  exact he.trans ((List.toFinset_card_le ..).trans_eq (by simp [List.length_permutations]))

omit [CharP K 2] in
/-- At zero shift the Möbius sign is present exactly on distinct tuples. -/
theorem mu_prime_tuple {t : Fin s → ℕ} {p : Fin s → K[X]} (hp : p ∈ primeTuples K t) :
    muK (∏ i, p i) = if Function.Injective p then (-1:ℤ)^s else 0 := by
  obtain ⟨hm,hd⟩ := tuple_factors hp
  simp [muK, UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hm.ne_zero,
    hd,Multiset.coe_nodup,List.nodup_ofFn]

omit [CharP K 2] in
/-- Liouville retains the same zero-shift sign when prime factors repeat. -/
theorem lambda_prime_tuple {t : Fin s → ℕ} {p : Fin s → K[X]} (hp : p ∈ primeTuples K t) :
    lamK (∏ i, p i) = (-1:ℤ)^s := by
  obtain ⟨hm,hd⟩ := tuple_factors hp
  simp [lamK,hm.ne_zero,hd]

/-- Average over a long prime and an ordered tuple of short prime factors,
normalized by the exact number of independent prime choices. -/
noncomputable def almostPrimeAvg (A : ℕ) (t : Fin s → ℕ) (f : K[X] → K[X] → ℝ) : ℝ :=
  (∑ p ∈ monicIrredFinsetK K A, ∑ q ∈ primeTuples K t, f p (∏ i, q i)) /
    ((Iq K A : ℝ) * ((primeTuples K t).card : ℝ))

/-- Coincident short products contribute a factorial over the true tuple
population. All other ordered pairs use the stated off-diagonal bound. -/
theorem almostPrimeAvg_sq_le {A : ℕ} (hA : 1 ≤ A) (t : Fin s → ℕ)
    (f : K[X] → K[X] → ℝ) (hf : ∀ x b, |f x b| ≤ 1) {E : ℝ} (hE : 0 ≤ E)
    (hoff : ∀ p ∈ primeTuples K t, ∀ q ∈ primeTuples K t, (∏ i,p i) ≠ (∏ i,q i) →
      |(∑ x : MonicDegK K A, f x.1 (∏ i,p i) * f x.1 (∏ i,q i)) / (qK K : ℝ)^A| ≤ E) :
    almostPrimeAvg A t f ^ 2 ≤ (qK K : ℝ)^A / (Iq K A : ℝ) *
      ((s.factorial : ℝ) / ((primeTuples K t).card : ℝ) + E) := by
  classical
  let S := primeTuples K t
  let G (x : K[X]) := ∑ q ∈ S, f x (∏ i, q i)
  let Q := (qK K : ℝ)^A
  have hQ : 0 < Q := pow_pos (qK_cast_pos (K := K)) _
  have hI : (0:ℝ) < Iq K A := by
    have h := Iq_lower_bound (K := K) hA
    exact_mod_cast (show 0 < Iq K A by
      by_contra! hz
      rw [Nat.le_zero.mp hz] at h
      simp only [Nat.mul_zero] at h
      exact (not_le_of_gt (Nat.pow_pos qK_pos)) h)
  by_cases hs : S.card = 0
  · change (_/((Iq K A : ℝ)*(S.card:ℝ)))^2 ≤ Q/(Iq K A:ℝ)*((s.factorial:ℝ)/(S.card:ℝ)+E)
    rw [hs]; simp; positivity
  have hS : (0:ℝ) < S.card := by exact_mod_cast Nat.pos_of_ne_zero hs
  have hsub : monicIrredFinsetK K A ⊆ univ.image (Subtype.val : MonicDegK K A → K[X]) := by
    intro p hp
    obtain ⟨hm, _, hd⟩ := mem_monicIrredFinsetK_iff.mp hp
    exact mem_image.mpr ⟨⟨p,hm,hd⟩,mem_univ _,rfl⟩
  have hcs : (∑ p ∈ monicIrredFinsetK K A, G p)^2 ≤
      (Iq K A : ℝ) * ∑ x : MonicDegK K A, (G x.1)^2 := by
    have hc := Finset.sum_mul_sq_le_sq_mul_sq (monicIrredFinsetK K A) (fun _ => (1:ℝ)) G
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hc
    apply hc.trans
    apply mul_le_mul_of_nonneg_left _ hI.le
    have hh := sum_le_sum_of_subset_of_nonneg (f := fun p => (G p)^2) hsub (fun _ _ _ => sq_nonneg _)
    rwa [sum_image (fun _ _ _ _ e => Subtype.ext e)] at hh
  let C (p q : Fin s → K[X]) := ∑ x : MonicDegK K A, f x.1 (∏ i, p i) * f x.1 (∏ i, q i)
  have hex : (∑ x : MonicDegK K A, (G x.1)^2) = ∑ p ∈ S, ∑ q ∈ S, C p q := by
    unfold G C; simp_rw [sq,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  have hc (p) (hp : p ∈ S) (q) (hq : q ∈ S) : C p q ≤
      Q * ((if (∏ i, q i) = (∏ i, p i) then 1 else 0) + E) := by
    split_ifs with he
    · have hdiag : C p q ≤ ∑ _x : MonicDegK K A, (1:ℝ) := by
        dsimp [C]; rw [he]
        apply Finset.sum_le_sum; intro x _
        have h1 := abs_le.mp (hf x.1 (∏ i,p i))
        nlinarith only [mul_nonneg (sub_nonneg.mpr h1.2) (by linarith [h1.1] : 0 ≤ 1+f x.1 (∏ i,p i))]
      simp only [sum_const,card_univ,card_monicDegK,nsmul_eq_mul,mul_one,Nat.cast_pow] at hdiag
      exact hdiag.trans (le_mul_of_one_le_right hQ.le (by linarith))
    · rw [zero_add]
      exact (div_le_iff₀ hQ).mp ((le_abs_self _).trans (hoff p hp q hq (Ne.symm he))) |>.trans_eq (mul_comm _ _)
  have hrow (p) (hp : p ∈ S) :
      (∑ q ∈ S, C p q) ≤ Q * ((s.factorial : ℝ) + (S.card:ℝ)*E) := by
    apply (Finset.sum_le_sum (fun q hq => hc p hp q hq)).trans
    rw [← Finset.mul_sum, Finset.sum_add_distrib,sum_const,nsmul_eq_mul,Finset.sum_boole]
    apply mul_le_mul_of_nonneg_left _ hQ.le
    exact add_le_add (by exact_mod_cast tupleMultiplicity_le t (∏ i,p i)) le_rfl
  have hgram := (Finset.sum_le_sum (fun p hp => hrow p hp))
  rw [Finset.sum_const, nsmul_eq_mul] at hgram
  rw [← hex] at hgram
  change ((∑ p ∈ monicIrredFinsetK K A, G p) / ((Iq K A:ℝ)*(S.card:ℝ)))^2 ≤ _
  rw [div_pow, div_le_iff₀ (sq_pos_of_pos (mul_pos hI hS))]
  exact (hcs.trans (mul_le_mul_of_nonneg_left hgram hI.le)).trans_eq (by
    change (Iq K A:ℝ) * ((S.card:ℝ) * (Q * ((s.factorial:ℝ)+(S.card:ℝ)*E))) =
      Q / (Iq K A:ℝ)*((s.factorial:ℝ)/(S.card:ℝ)+E)*((Iq K A:ℝ)*(S.card:ℝ))^2
    field_simp)

/-- The exact product of the individual degree losses keeps a short prime of
small degree from being charged the full aggregate bandwidth. -/
theorem tuple_density (t : Fin s → ℕ) (ht : ∀ i, 1 ≤ t i) :
    (qK K)^(∑ i, t i) ≤ (∏ i, 2*t i) * (primeTuples K t).card := by
  have hp (i : Fin s) : (qK K)^t i ≤ (2*t i)*Iq K (t i) := by
    simpa only [Nat.mul_assoc] using (Iq_lower_bound (K := K) (ht i))
  have h := Finset.prod_le_prod (s := univ) (fun i _ => hp i)
  simpa [primeTuples, Fintype.card_piFinset, Finset.prod_pow_eq_pow_sum,
    Finset.prod_mul_distrib, Iq] using h

theorem almostPrime_kernel_transfer {A : ℕ} (hA : 1 ≤ A) (t : Fin s → ℕ)
    (ht : ∀ i, 1 ≤ t i) (f : K[X] → K[X] → ℝ) (hf : ∀ x b, |f x b| ≤ 1)
    {E : ℝ} (hE : 0 ≤ E) (hoff : ∀ p ∈ primeTuples K t, ∀ q ∈ primeTuples K t,
      (∏ i,p i) ≠ (∏ i,q i) →
      |(∑ x : MonicDegK K A, f x.1 (∏ i,p i)*f x.1 (∏ i,q i)) / (qK K : ℝ)^A| ≤ E) :
    |almostPrimeAvg A t f| ≤
      Real.sqrt (2*(A:ℝ)*((s.factorial:ℝ)*(∏ i, ((2*t i:ℕ):ℝ))/(qK K : ℝ)^(∑ i,t i)+E)) := by
  let S := primeTuples K t
  have hT := tuple_density (K := K) t ht
  have hS : (0:ℝ) < S.card := by
    exact_mod_cast (show 0 < S.card by
      by_contra! hz
      change _ ≤ _ * S.card at hT
      rw [Nat.le_zero.mp hz,Nat.mul_zero] at hT
      exact (not_le_of_gt (Nat.pow_pos qK_pos)) hT)
  have hI := Iq_lower_bound (K := K) hA
  have hp : (qK K:ℝ)^A ≤ 2*(A:ℝ)*(Iq K A:ℝ) := by exact_mod_cast (by simpa [Nat.mul_assoc] using hI : qK K^A ≤ 2*A*Iq K A)
  have hIA : 0 < (Iq K A:ℝ) := by
    by_contra! hz
    rw [le_antisymm hz (Nat.cast_nonneg _),mul_zero] at hp
    exact (not_le_of_gt (pow_pos (qK_cast_pos (K := K)) _)) hp
  have h1 := almostPrimeAvg_sq_le hA t f hf hE hoff
  have hmate : (s.factorial : ℝ)/(S.card:ℝ) ≤
      (s.factorial:ℝ)*(∏ i, ((2*t i:ℕ):ℝ))/(qK K : ℝ)^(∑ i,t i) := by
    rw [div_le_div_iff₀ hS (pow_pos (qK_cast_pos (K := K)) _),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact_mod_cast hT
  apply (Real.le_sqrt (abs_nonneg _) (by positivity)).mpr
  rw [sq_abs]
  exact h1.trans (mul_le_mul ((div_le_iff₀ hIA).mpr hp) (add_le_add hmate le_rfl)
    (by positivity) (by positivity))

theorem almostPrime_shift_transfer {A : ℕ} (hA : 1 ≤ A) (t : Fin s → ℕ)
    (ht : ∀ i, 1 ≤ t i) (N : K[X]) (g : K[X] → ℝ) (hg : ∀ x, |g x| ≤ 1)
    {E : ℝ} (hE : 0 ≤ E) (hoff : ∀ p ∈ primeTuples K t, ∀ q ∈ primeTuples K t,
      (∏ i,p i) ≠ (∏ i,q i) →
      |(∑ x : MonicDegK K A, g (N+x.1*(∏ i,p i))*g (N+x.1*(∏ i,q i))) / (qK K : ℝ)^A| ≤ E) :
    |almostPrimeAvg A t (fun a b => g (N+a*b))| ≤
      Real.sqrt (2*(A:ℝ)*((s.factorial:ℝ)*(∏ i, ((2*t i:ℕ):ℝ))/(qK K : ℝ)^(∑ i,t i)+E)) :=
  almostPrime_kernel_transfer hA t ht _ (fun _ _ => hg _) hE hoff

omit [CharP K 2] in
theorem short_tuple_sum (t : Fin s → ℕ) (f : K[X] → ℝ) :
    ∑ p ∈ primeTuples K t, f (∏ i,p i) =
      ∑ b : MonicDegK K (∑ i,t i), (tupleMultiplicity t b.1 : ℝ) * f b.1 := by
  classical
  let B := ∑ i, t i
  let V := univ.image (Subtype.val : MonicDegK K B → K[X])
  have hmaps : ∀ p ∈ primeTuples K t, (∏ i,p i) ∈ V := by
    intro p hp
    exact Finset.mem_image.mpr ⟨⟨_,(tuple_factors hp).1,primeTuple_degree hp⟩,mem_univ _,rfl⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun p => f (∏ i,p i))]
  calc _ = ∑ b ∈ V, (tupleMultiplicity t b:ℝ)*f b := by
          apply Finset.sum_congr rfl
          intro b _
          calc _ = ∑ _p ∈ (primeTuples K t).filter (fun p => ∏ i,p i=b), f b :=
                  Finset.sum_congr rfl fun p hp => congrArg f (Finset.mem_filter.mp hp).2
               _ = _ := by simp [tupleMultiplicity,nsmul_eq_mul]
       _ = _ := by dsimp [V]; rw [Finset.sum_image (fun _ _ _ _ eq => Subtype.ext eq)]

private theorem compress_binary_sum {A : ℕ} (t : Fin s → ℕ) :
    ∑ p ∈ monicIrredFinsetK (ZMod 2) A, ∑ q ∈ primeTuples (ZMod 2) t,
      (muK (p*(∏ i,q i)+1):ℝ) =
    ∑ a : MonicDegK (ZMod 2) A, ∑ b : MonicDegK (ZMod 2) (∑ i,t i),
      (if a.1 ∈ monicIrredFinsetK (ZMod 2) A then (1:ℝ) else 0) *
        (tupleMultiplicity t b.1:ℝ)*(muK (a.1*b.1+1):ℝ) := by
  classical
  let V := univ.image (Subtype.val : MonicDegK (ZMod 2) A → (ZMod 2)[X])
  have hsub : monicIrredFinsetK (ZMod 2) A ⊆ V := by
    intro p hp
    obtain ⟨hm, _, hd⟩ := mem_monicIrredFinsetK_iff.mp hp
    exact mem_image.mpr ⟨⟨p,hm,hd⟩,mem_univ _,rfl⟩
  let F := fun p : (ZMod 2)[X] => ∑ b : MonicDegK (ZMod 2) (∑ i,t i),
    (tupleMultiplicity t b.1:ℝ)*(muK (p*b.1+1):ℝ)
  have hc (p : (ZMod 2)[X]) :
      (∑ q ∈ primeTuples (ZMod 2) t, (muK (p*(∏ i,q i)+1):ℝ)) = F p :=
    short_tuple_sum t (fun b => (muK (p*b+1):ℝ))
  simp_rw [hc]
  have hf : V.filter (· ∈ monicIrredFinsetK (ZMod 2) A) = monicIrredFinsetK (ZMod 2) A := by
    ext x; simp only [Finset.mem_filter]; exact ⟨And.right,fun h => ⟨hsub h,h⟩⟩
  rw [← hf,Finset.sum_filter,Finset.sum_image (fun _ _ _ _ eq => Subtype.ext eq)]
  apply Finset.sum_congr rfl
  intro p _
  rw [hf]
  split_ifs <;> simp [F, *]

/-- Unconditional specialization for `μ(1+P₁⋯Pᵣ)` in the certified linear
band over the binary field, including repeated degrees and repeated small factors. -/
theorem almostPrime_one_linear :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ A : ℕ in atTop, ∀ t : Fin s → ℕ, (∑ i,t i) ≤ A/1000 →
      (almostPrimeAvg (K := ZMod 2) A t (fun p b => (muK (p*b+1) : ℝ)) :
        ℝ)^2 ≤
        (((2:ℝ)^A*(2:ℝ)^(∑ i,t i)*(s.factorial:ℝ))/
          ((Iq (ZMod 2) A:ℝ)*((primeTuples (ZMod 2) t).card:ℝ)))^2 *
          (Real.exp (-c*Real.sqrt A)+(1/2:ℝ)^(∑ i,t i)+
            4*(1/2:ℝ)^(4*SuperPolyChar2.Part39d.witnessRadius 2 A+1)) := by
  classical
  obtain ⟨c,hc,hb⟩ := bilinearMuOne_linear_bound
  refine ⟨c,hc,?_⟩
  filter_upwards [hb] with A hB t ht
  let B := ∑ i,t i
  let α (p : (ZMod 2)[X]) : ℝ := if p ∈ monicIrredFinsetK (ZMod 2) A then 1 else 0
  let β (b : (ZMod 2)[X]) : ℝ := (tupleMultiplicity t b:ℝ)/(s.factorial:ℝ)
  have hfac : (0:ℝ)<s.factorial := by exact_mod_cast Nat.factorial_pos s
  have hbound := hB B ht α β (fun p => by dsimp [α]; split_ifs <;> norm_num) (fun b => by
    rw [abs_of_nonneg (show 0≤β b by dsimp [β]; positivity)]
    exact (div_le_one hfac).mpr (by exact_mod_cast tupleMultiplicity_le t b))
  let scale := (2:ℝ)^A*(2:ℝ)^B*(s.factorial:ℝ)/
    ((Iq (ZMod 2) A:ℝ)*((primeTuples (ZMod 2) t).card:ℝ))
  have hid : almostPrimeAvg A t (fun (p b : (ZMod 2)[X]) => (muK (p*b+1):ℝ)) =
      scale * bilinearMuOne A B α β := by
    rw [almostPrimeAvg,compress_binary_sum,bilinearMuOne]
    let raw := ∑ a : MonicDegK (ZMod 2) A, ∑ b : MonicDegK (ZMod 2) B,
      α a.1 * (tupleMultiplicity t b.1 : ℝ) * (muK (a.1*b.1+1):ℝ)
    have hn : (∑ a : MonicDegK (ZMod 2) A, ∑ b : MonicDegK (ZMod 2) B,
      α a.1 * β b.1 * (muK (a.1*b.1+1):ℝ)) = raw/(s.factorial:ℝ) := by
      simp only [raw,Finset.sum_div,β]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hn]
    change raw / _ = scale * ((raw / (s.factorial:ℝ)) / _)
    dsimp [scale]
    by_cases hz : (Iq (ZMod 2) A:ℝ)*((primeTuples (ZMod 2) t).card:ℝ) = 0
    · simp [hz]
    · field_simp
  rw [hid,mul_pow]
  rw [sq_abs] at hbound
  exact mul_le_mul_of_nonneg_left hbound (sq_nonneg scale)

/-- For each fixed number of prime factors, the entire square-root-to-linear
band has square-root exponential cancellation with the full prime normalization. -/
theorem almostPrime_one_sqrt_to_linear (s : ℕ) :
    ∃ v : ℝ, 0 < v ∧ ∀ᶠ A : ℕ in atTop, ∀ t : Fin s → ℕ, (∀ i, 1 ≤ t i) →
      Real.sqrt A ≤ (∑ i,t i : ℕ) → (∑ i,t i) ≤ A/1000 →
      |almostPrimeAvg (K := ZMod 2) A t (fun p b => (muK (p*b+1):ℝ))| ≤
        Real.exp (-v*Real.sqrt A) := by
  obtain ⟨c,hc,hmain⟩ := almostPrime_one_linear (s := s)
  let v := min c (Real.log 2 / 6000)
  have hv : 0 < v := lt_min hc (by positivity)
  let C := (s.factorial:ℝ)^2*(2:ℝ)^(2*(s+1))*6
  refine ⟨v/4,by positivity,?_⟩
  filter_upwards [hmain, SuperPolyChar2.Part39d.witnessRadius_eventually 2 1,
    SuperPolyChar2.Part39d.absorb_polynomial (P := 2*(s+1)+1) hv,
    eventually_ge_atTop (max 1 ⌈C⌉₊)] with A h0 hr hab hlarge t ht hlow hband
  let S := primeTuples (ZMod 2) t
  let B := ∑ i, t i
  let R := SuperPolyChar2.Part39d.witnessRadius 2 A
  let E := Real.exp (-v*Real.sqrt A)
  have hE : 0 < E := Real.exp_pos _
  have hA : 1 ≤ A := (le_max_left ..).trans hlarge
  have hAr : 0 < (A:ℝ) := by exact_mod_cast hA
  have hBA : B ≤ A := by dsimp [B]; omega
  have hqi : qK (ZMod 2) = 2 := by decide
  have htuple := primeTuple_density_lb (K := ZMod 2) (n := A) ht
    (fun i => (Finset.single_le_sum (fun j _ => Nat.zero_le (t j)) (Finset.mem_univ i)).trans hBA)
  have hi := Iq_lower_bound (K := ZMod 2) hA
  rw [hqi] at htuple hi
  have hraw : 2^A * 2^B ≤ (2*A)^(s+1) * (Iq (ZMod 2) A * S.card) := by
    refine (Nat.mul_le_mul hi htuple).trans_eq ?_
    rw [pow_succ]; ring
  have hdenNat : 0 < Iq (ZMod 2) A * S.card := by
    by_contra! h
    rw [Nat.le_zero.mp h, Nat.mul_zero] at hraw
    exact (not_le_of_gt (by positivity)) hraw
  have hden : 0 < (Iq (ZMod 2) A:ℝ)*(S.card:ℝ) := by exact_mod_cast hdenNat
  have hqr : (2:ℝ)^A * 2^B ≤ (2*(A:ℝ))^(s+1) * ((Iq (ZMod 2) A:ℝ)*(S.card:ℝ)) := by
    exact_mod_cast hraw
  have hsc : ((2:ℝ)^A*2^B*(s.factorial:ℝ))/((Iq (ZMod 2) A:ℝ)*(S.card:ℝ)) ≤
      (s.factorial:ℝ)*(2*(A:ℝ))^(s+1) := by
    rw [div_le_iff₀ hden]
    exact (mul_le_mul_of_nonneg_right hqr (Nat.cast_nonneg _)).trans_eq (by ring)
  have hr' : Real.sqrt A ≤ 6000*(R:ℝ) := by simpa only [R, Nat.cast_ofNat, show (2000:ℝ)*(2+1) = 6000 by norm_num, mul_assoc] using hr.2.2
  have hhalf (j : ℕ) (hj : v*Real.sqrt A ≤ (j:ℝ)*Real.log 2) : (1/2:ℝ)^j ≤ E := by
    rw [one_div_pow, one_div, ← Real.exp_log (by norm_num : (0:ℝ)<2),
      ← Real.exp_nat_mul, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith)
  have hvlog : v ≤ Real.log 2 := (min_le_right ..).trans (by linarith [Real.log_two_gt_d9])
  have hB := hhalf B (mul_le_mul hvlog hlow (Real.sqrt_nonneg _) (by positivity) |>.trans_eq (mul_comm ..))
  have hR := hhalf (4*R+1) (by
    have h := mul_le_mul (min_le_right c (Real.log 2/6000)) hr' (Real.sqrt_nonneg _) (by positivity)
    change min c (Real.log 2/6000) * Real.sqrt A ≤ _
    push_cast
    nlinarith only [h, Real.log_two_gt_d9, mul_nonneg (Nat.cast_nonneg R)
      (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))])
  have he : Real.exp (-c*Real.sqrt A) ≤ E := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left ..)) (Real.sqrt_nonneg _))
  have hall : Real.exp (-c*Real.sqrt A)+(1/2:ℝ)^B+4*(1/2:ℝ)^(4*R+1) ≤ 6*E := by
    linarith only [he,hB,hR]
  have HB := (h0 t hband).trans (mul_le_mul (pow_le_pow_left₀ (by positivity) hsc 2) hall
    (by positivity) (sq_nonneg _))
  have hCA : C ≤ A := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right ..).trans hlarge)
  have hh : ((s.factorial:ℝ)*(2*(A:ℝ))^(s+1))^2*(6*E) ≤ (A:ℝ)^(2*(s+1)+1)*E := by
    calc _ = (A:ℝ)^(2*(s+1))*C*E := by
          dsimp only [C]; simp only [mul_pow,← pow_mul]; rw [Nat.mul_comm 2 (s+1)]; ring
         _ ≤ (A:ℝ)^(2*(s+1))*A*E := mul_le_mul_of_nonneg_right
           (mul_le_mul_of_nonneg_left hCA (by positivity)) hE.le
         _ = _ := by rw [pow_succ]
  have hfinal := (HB.trans hh).trans hab
  apply (sq_le_sq₀ (abs_nonneg _) (Real.exp_pos _).le).mp
  rw [sq_abs, ← Real.exp_nat_mul]
  convert hfinal using 2
  ring

end SuperPolyChar2.Part37j
