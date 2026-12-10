import SuperPolyChar2.Part36b1aCompositeApDensities
import SuperPolyChar2.Part46aBuchstab

/-! # Same-degree pairs in a rough factorization

The degree-zero cofactor only occurs at the single split n=2d. Its
contribution has two inverse degree factors rather than three.
-/

namespace SuperPolyChar2.Part46c

open Finset Char2Chowla.Part27a1

/-- A normalized rough-count sequence is at most 1/d in positive degrees
if its logarithmic-derivative recurrence is majorized by the unrestricted
prime-power count. -/
theorem rough_recurrence_upper {d : ℕ} (hd : 0 < d) (r : ℕ → ℝ)
    (hzero : r 0 = 1)
    (hrec : ∀ m : ℕ, 0 < m → (m : ℝ) * r m ≤ ∑ j ∈ range (m + 1 - d), r j) :
    ∀ m, 0 < m → r m ≤ 1 / (d : ℝ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    have h := hrec m hm
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    by_cases hdm : d ≤ m
    · rw [show m+1-d = (m-d)+1 by omega, sum_range_succ', hzero] at h
      have hs : (∑ j ∈ range (m-d), r (j+1)) ≤ (m-d : ℕ) * (1/(d:ℝ)) := by
        calc
          _ ≤ ∑ _j ∈ range (m-d), 1/(d:ℝ) := sum_le_sum fun j hj =>
            ih (j+1) (by have := mem_range.mp hj; omega) (by omega)
          _ = _ := by simp
      rw [Nat.cast_sub hdm] at hs
      apply (le_div_iff₀ hd').mpr
      have h' : (m:ℝ) * r m ≤ ((m:ℝ)-d) * (1/d) + 1 := by linarith
      have h'' := (mul_le_mul_of_nonneg_right h' hd'.le)
      field_simp at h''
      nlinarith
    · rw [show m+1-d=0 by omega, sum_range_zero] at h
      exact (nonpos_of_mul_nonpos_right h hm').trans (by positivity)

private theorem inv_cube_step (k : ℝ) (hk : 1 ≤ k) :
    1 / k^3 ≤ 2/k^2 - 2/(k+1)^2 := by
  have hk' : 0 < k := by linarith
  have hk1 : 0 < k+1 := by linarith
  field_simp
  nlinarith [sq_nonneg (k-1), mul_nonneg (sq_nonneg k) (sq_nonneg (k-1)),
    mul_nonneg (sq_nonneg k) (by linarith : 0 ≤ k-1),
    mul_nonneg (sq_nonneg (k^2)) (by linarith : 0 ≤ k-1)]

/-- Explicit finite tail bound for the positive-cofactor terms. -/
theorem inverse_degree_cube_sum (z : ℕ) (hz : 1 ≤ z) (L : ℕ) :
    ∑ i ∈ range L, 1 / ((z+i : ℕ) : ℝ)^3 ≤ 2/(z:ℝ)^2 := by
  have step (N : ℕ) :
      ∑ i ∈ range N, 1 / ((z+i : ℕ) : ℝ)^3 ≤
        2/(z:ℝ)^2 - 2/((z+N : ℕ) : ℝ)^2 := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ]
      have h := inv_cube_step (((z+N:ℕ):ℝ)) (by exact_mod_cast (show 1 ≤ z+N by omega))
      push_cast at h ih ⊢
      rw [← add_assoc (z:ℝ) N 1]
      linarith
  exact (step L).trans (sub_le_self _ (by positivity))

variable (K : Type*) [Field K] [Fintype K] [CharP K 2]

/-- The number of ordered pairs of degree-d prime factors times the
number of eligible cofactors, normalized by the size of the monic layer.
The input R is the normalized cofactor count. -/
noncomputable def pairContribution (n d : ℕ) (R : ℕ → ℕ → ℝ) : ℝ :=
  if 2*d ≤ n then ((Iq K d : ℝ) / (qK K : ℝ)^d)^2 * R d (n-2*d) else 0

private theorem prime_density_le {d : ℕ} (hd : 0 < d) :
    ((Iq K d : ℝ) / (qK K : ℝ)^d)^2 ≤ (1/(d:ℝ))^2 := by
  have hq : 0 < (qK K : ℝ) := by have := qK_cast_ge_two (K:=K); linarith
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  apply pow_le_pow_left₀ (by positivity)
  apply (div_le_div_iff₀ (pow_pos hq _) hd').mpr
  have h : (d : ℝ) * (Iq K d : ℝ) ≤ (qK K : ℝ)^d := by exact_mod_cast Iq_upper_bound (K:=K) hd
  linarith

/-- The exact degree-pair sum has order 1/z². The cofactor recurrence
is the only sieve input; the boundary term is charged at most once. -/
theorem tie_degree_sum_of_cofactor_bound (n z L : ℕ) (hz : 0 < z) (R : ℕ → ℕ → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hzero : ∀ d, R d 0 ≤ 1)
    (hbound : ∀ d m : ℕ, 0 < d → 0 < m → R d m ≤ C/d) :
    ∑ i ∈ range L, pairContribution K n (z+i) R ≤ (2*C+1)/(z:ℝ)^2 := by
  classical
  let boundary (i : ℕ) : ℝ := if i = n/2-z then 1/(z:ℝ)^2 else 0
  have hb : ∑ i ∈ range L, boundary i ≤ 1/(z:ℝ)^2 := by
    simp only [boundary, sum_ite_eq', Finset.mem_range]
    split <;> first | exact le_rfl | positivity
  have single (i : ℕ) : pairContribution K n (z+i) R ≤
      C * (1/((z+i : ℕ):ℝ)^3) + boundary i := by
    set d := z+i with hdi
    have hd : 0 < d := by omega
    have hd' : (0:ℝ) < d := by exact_mod_cast hd
    have pb := prime_density_le K hd
    have hb0 : 0 ≤ boundary i := by dsimp [boundary]; split <;> positivity
    unfold pairContribution
    split
    next hs =>
      by_cases he : n = 2*d
      · have hi : i = n/2-z := by omega
        rw [show n-2*d=0 by omega]
        have ht := mul_le_mul_of_nonneg_left (hzero d) (sq_nonneg ((Iq K d : ℝ) / (qK K : ℝ)^d))
        rw [mul_one] at ht
        have hz' : (0:ℝ) < z := by exact_mod_cast hz
        have hzle : (z:ℝ) ≤ d := by exact_mod_cast (show z ≤ d by omega)
        have hij : 1/(d:ℝ)^2 ≤ 1/(z:ℝ)^2 := by gcongr
        rw [show boundary i = 1/(z:ℝ)^2 by simp [boundary, hi]]
        rw [show (1/(d:ℝ))^2 = 1/(d:ℝ)^2 by rw [div_pow, one_pow]] at pb
        exact ht.trans (pb.trans (hij.trans (le_add_of_nonneg_left (by positivity))))
      · have hR := hbound d (n-2*d) hd (by omega)
        calc
          _ ≤ ((Iq K d : ℝ) / (qK K : ℝ)^d)^2 * (C/(d:ℝ)) :=
            mul_le_mul_of_nonneg_left hR (sq_nonneg _)
          _ ≤ (1/(d:ℝ))^2 * (C/(d:ℝ)) := mul_le_mul_of_nonneg_right pb (by positivity)
          _ = C * (1/(d:ℝ)^3) := by field_simp
          _ ≤ _ := le_add_of_nonneg_right hb0
    next => positivity
  calc
    _ ≤ ∑ i ∈ range L, (C * (1/((z+i : ℕ):ℝ)^3) + boundary i) :=
      sum_le_sum fun i _ => single i
    _ ≤ C * (2/(z:ℝ)^2) + 1/(z:ℝ)^2 := by
      rw [sum_add_distrib, ← mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left (inverse_degree_cube_sum z hz L) hC) hb
    _ = _ := by ring

/-- The sharper constant for any normalized rough sequence with the
prime-power recurrence. -/
theorem tie_degree_sum_bound (n z L : ℕ) (hz : 0 < z) (R : ℕ → ℕ → ℝ)
    (hzero : ∀ d, R d 0 = 1)
    (hrec : ∀ d m : ℕ, 0 < d → 0 < m →
      (m : ℝ) * R d m ≤ ∑ j ∈ range (m + 1 - d), R d j) :
    ∑ i ∈ range L, pairContribution K n (z+i) R ≤ 3/(z:ℝ)^2 := by
  simpa only [show (2*(1:ℝ)+1) = 3 by norm_num] using
    tie_degree_sum_of_cofactor_bound K n z L hz R (C:=1) zero_le_one
    (fun d => (hzero d).le) (fun d m hd hm =>
      rough_recurrence_upper hd _ (hzero d) (fun j hj => hrec d j hd hj) m hm)

open Polynomial UniqueFactorizationMonoid
open SuperPolyChar2.Part33a SuperPolyChar2.Part36b1a SuperPolyChar2.Part46a
open Char2Chowla.Part27b2A
open scoped Classical

/-- Uniform probability that a monic degree-m polynomial has no prime
factor of degree less than d. -/
noncomputable def roughDensity (d m : ℕ) : ℝ :=
  let _ := fintypeDegreeLTK K m
  (((univ : Finset (degreeLT K m)).filter
    (fun a => Rough d ((degreeLTEquivMonicDegK K m) a).1)).card : ℝ) / (qK K : ℝ)^m

theorem rough_density_upper {d m : ℕ} (hd : 0 < d) (hm : 0 < m) :
    roughDensity K d m ≤ 4/(d:ℝ) := by
  classical
  let _ := fintypeDegreeLTK K m
  let z := (d-1)/2
  let S := (univ : Finset (degreeLT K m)).filter
    (fun a => Rough d ((degreeLTEquivMonicDegK K m) a).1)
  change (S.card : ℝ)/(qK K : ℝ)^m ≤ _
  by_cases hdm : m < d
  · have he : S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      let F := degreeLTEquivMonicDegK K m a
      have hF : F.1 ≠ 0 := F.2.1.ne_zero
      have hu : ¬ IsUnit F.1 := by
        intro hu
        have : F.1.natDegree = 0 := natDegree_eq_zero_of_isUnit hu
        rw [F.2.2] at this
        omega
      obtain ⟨P, hi, hPF⟩ := WfDvdMonoid.exists_irreducible_factor hu hF
      let Q := normalize P
      have hmQ : Q.Monic := Polynomial.monic_normalize hi.ne_zero
      have hdQ : Q ∣ F.1 := (normalize_dvd_iff).mpr hPF
      have hQ : Q ∈ normalizedFactors F.1 :=
        (Polynomial.mem_normalizedFactors_iff hF).mpr ⟨irreducible_normalize_iff.mpr hi, hmQ, hdQ⟩
      have hl := (mem_filter.mp ha).2 Q hQ
      have hh := natDegree_le_of_dvd hdQ hF
      rw [F.2.2] at hh
      omega
    rw [he]; simp; positivity
  · have hs := selberg1_ap_sifted_card_le_composite (K:=K)
        (N:=m) (z:=z) (by dsimp [z]; omega) (Q:=1) (monic_one (R:=K)) (X^m)
    have hsub : S ⊆ (univ : Finset (degreeLT K m)).filter (fun t =>
        ∀ P ∈ sieve1PrimesK K z 1, ¬ P ∣ 1*t.1+X^m) := by
      intro a ha
      let F := degreeLTEquivMonicDegK K m a
      have he : F.1 = X^m + a.1 := rfl
      refine mem_filter.mpr ⟨mem_univ _, fun P hP hdiv => ?_⟩
      obtain ⟨hpM, hpI, hpD⟩ := mem_smoothPrimesK_iff.mp (mem_filter.mp hP).1
      have hPF : P ∣ F.1 := by simpa [he, add_comm] using hdiv
      have hQ := (Polynomial.mem_normalizedFactors_iff F.2.1.ne_zero).mpr ⟨hpI,hpM,hPF⟩
      have := (mem_filter.mp ha).2 P hQ
      dsimp [z] at hpD
      omega
    have hf : fBadModK (K:=K) 1 = 1 := by simp [fBadModK, irredSuppK]
    rw [hf, mul_one] at hs
    have hc := (Nat.cast_le.mpr (card_le_card hsub) : (S.card:ℝ) ≤ _).trans hs
    have hq := qK_cast_pos (K:=K)
    have hq' : 0 < (qK K : ℝ)^m := by positivity
    have hz : (0:ℝ) < ((z+1:ℕ):ℝ) := by positivity
    have hd' : (0:ℝ) < d := by exact_mod_cast hd
    have hzd : (d:ℝ) ≤ 2*((z+1:ℕ):ℝ) := by
      exact_mod_cast (show d ≤ 2*(z+1) by dsimp [z]; omega)
    calc
      _ ≤ (2 * (qK K:ℝ)^m / ((z+1:ℕ):ℝ)) / (qK K:ℝ)^m :=
        div_le_div_of_nonneg_right hc hq'.le
      _ = 2/((z+1:ℕ):ℝ) := by field_simp
      _ ≤ _ := (div_le_div_iff₀ hz hd').mpr (by linarith)

/-- Unconditional count of degree-tie witnesses. Every ordered pair of
degree-d prime factors is followed by a cofactor with no smaller factor.
The sum includes repeated primes and can overcount an actual tie. -/
theorem rough_tie_degree_sum (n z L : ℕ) (hz : 0 < z) :
    ∑ i ∈ range L, pairContribution K n (z+i) (roughDensity K) ≤ 9/(z:ℝ)^2 := by
  have hzero (d : ℕ) : roughDensity K d 0 ≤ 1 := by
    let _ := fintypeDegreeLTK K 0
    have h := card_le_card (filter_subset (fun a : degreeLT K 0 =>
      Rough d ((degreeLTEquivMonicDegK K 0) a).1) univ)
    simpa [roughDensity, card_degreeLTK] using (Nat.cast_le.mpr h : (_ : ℝ) ≤ _)
  simpa only [show (2*(4:ℝ)+1) = 9 by norm_num] using
    tie_degree_sum_of_cofactor_bound K n z L hz (roughDensity K) (C:=4) (by norm_num)
      hzero (fun _ _ hd hm => rough_density_upper K hd hm)

/-- Polynomials with a pair of least factors of the given degree. The pair
can be a repeated factor. The image forgets the ordering and the witness. -/
noncomputable def leastPairLayer (n d : ℕ) : Finset K[X] :=
  if 2*d ≤ n then
    let m := n-2*d
    let _ := fintypeDegreeLTK K m
    let cof := (univ : Finset (degreeLT K m)).filter
      (fun a => Rough d ((degreeLTEquivMonicDegK K m) a).1)
    (((monicIrredFinsetK K d ×ˢ monicIrredFinsetK K d) ×ˢ cof).image
      (fun t => t.1.1*t.1.2*((degreeLTEquivMonicDegK K m) t.2).1))
  else ∅

/-- The union of all ties between the lower cutoff and the last of L
successive degrees. A tie in the first Buchstab removal is counted once. -/
noncomputable def firstTie (n z L : ℕ) : Finset K[X] :=
  (range L).biUnion (fun i => leastPairLayer K n (z+i))

omit [CharP K 2] in
/-- A repeated least factor is a tie too. There is no arbitrary ordering of
irreducibles inside a single degree in this characterization. -/
theorem mem_leastPairLayer_iff {F : K[X]} (hF : F.Monic) {n d : ℕ} (hn : F.natDegree = n) :
    F ∈ leastPairLayer K n d ↔ Rough d F ∧
      ∃ P ∈ monicIrredFinsetK K d, ∃ Q ∈ monicIrredFinsetK K d, P*Q ∣ F := by
  classical
  constructor
  · intro h
    unfold leastPairLayer at h
    split_ifs at h with hfit
    · obtain ⟨⟨⟨P,Q⟩,a⟩,hmem,rfl⟩ := mem_image.mp h
      obtain ⟨hPQ,ha⟩ := mem_product.mp hmem
      obtain ⟨hP,hQ⟩ := mem_product.mp hPQ
      obtain ⟨hmP,hdP,hiP⟩ := mem_monicIrredFinsetK.mp hP
      obtain ⟨hmQ,hdQ,hiQ⟩ := mem_monicIrredFinsetK.mp hQ
      let G := degreeLTEquivMonicDegK K (n-2*d) a
      refine ⟨?_, P,hP,Q,hQ,dvd_mul_right _ _⟩
      intro H hH
      change H ∈ normalizedFactors (P*Q*G.1) at hH
      simp only [normalizedFactors_mul (mul_ne_zero hmP.ne_zero hmQ.ne_zero) G.2.1.ne_zero,
        normalizedFactors_mul hmP.ne_zero hmQ.ne_zero, normalizedFactors_irreducible hiP,
        normalizedFactors_irreducible hiQ, hmP.normalize_eq_self, hmQ.normalize_eq_self,
        Multiset.mem_add, Multiset.mem_singleton] at hH
      rcases hH with (rfl|rfl)|hr
      · exact hdP.ge
      · exact hdQ.ge
      · exact (mem_filter.mp ha).2 H hr
    · simp at h
  · rintro ⟨hr,P,hP,Q,hQ,G,rfl⟩
    obtain ⟨hmP,hdP,_⟩ := mem_monicIrredFinsetK.mp hP
    obtain ⟨hmQ,hdQ,_⟩ := mem_monicIrredFinsetK.mp hQ
    have hmG := Monic.of_mul_monic_left (hmP.mul hmQ) hF
    rw [natDegree_mul (hmP.mul hmQ).ne_zero hmG.ne_zero,
      natDegree_mul hmP.ne_zero hmQ.ne_zero, hdP, hdQ] at hn
    let aG : MonicDegK K (n-2*d) := ⟨G,hmG,by omega⟩
    let a := (degreeLTEquivMonicDegK K (n-2*d)).symm aG
    let _ := fintypeDegreeLTK K (n-2*d)
    unfold leastPairLayer
    rw [ite_eq_left (by omega)]
    apply mem_image.mpr
    refine ⟨((P,Q),a),mem_product.mpr ⟨mem_product.mpr ⟨hP,hQ⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩,?_⟩
    · change Rough d ((degreeLTEquivMonicDegK K (n-2*d)) ((degreeLTEquivMonicDegK K _).symm aG)).1
      rw [Equiv.apply_symm_apply]
      intro H hH
      apply hr H
      rw [normalizedFactors_mul (hmP.mul hmQ).ne_zero hmG.ne_zero]
      exact Multiset.mem_add.mpr (Or.inr hH)
    · change P*Q*((degreeLTEquivMonicDegK K _) ((degreeLTEquivMonicDegK K _).symm aG)).1 = _
      rw [Equiv.apply_symm_apply]

private theorem layer_density (n d : ℕ) :
    ((leastPairLayer K n d).card : ℝ) / (qK K:ℝ)^n ≤
      pairContribution K n d (roughDensity K) := by
  classical
  unfold leastPairLayer pairContribution
  split_ifs with h
  · let m := n-2*d
    let _ := fintypeDegreeLTK K m
    let cof := (univ : Finset (degreeLT K m)).filter
      (fun a => Rough d ((degreeLTEquivMonicDegK K m) a).1)
    have hc := card_image_le (s := ((monicIrredFinsetK K d ×ˢ monicIrredFinsetK K d) ×ˢ cof))
      (f := fun t => t.1.1*t.1.2*((degreeLTEquivMonicDegK K m) t.2).1)
    rw [card_product, card_product] at hc
    have hp : (qK K:ℝ)^n = ((qK K:ℝ)^d)^2 * (qK K:ℝ)^m := by
      rw [← pow_mul, ← pow_add]; congr 1; dsimp [m]; omega
    have hq := qK_cast_pos (K:=K)
    apply (div_le_iff₀ (pow_pos hq _)).mpr
    calc
      _ ≤ (Iq K d : ℝ) * Iq K d * cof.card := by exact_mod_cast hc
      _ = _ := by
        rw [hp]
        change _ =
          ((Iq K d:ℝ)/(qK K:ℝ)^d)^2 * ((cof.card:ℝ)/(qK K:ℝ)^m) *
            (((qK K:ℝ)^d)^2 * (qK K:ℝ)^m)
        field_simp
  · simp

theorem first_tie_card (n z L : ℕ) (hz : 0 < z) :
    ((firstTie K n z L).card : ℝ) / (qK K:ℝ)^n ≤ 9/(z:ℝ)^2 := by
  classical
  have h := card_biUnion_le (s:=range L) (t:=fun i => leastPairLayer K n (z+i))
  have hc : ((firstTie K n z L).card : ℝ) ≤
      ∑ i ∈ range L, ((leastPairLayer K n (z+i)).card:ℝ) := by exact_mod_cast h
  have hq := qK_cast_pos (K:=K)
  calc
    _ ≤ (∑ i ∈ range L, ((leastPairLayer K n (z+i)).card:ℝ)) / (qK K:ℝ)^n :=
      div_le_div_of_nonneg_right hc (by positivity)
    _ = _ := Finset.sum_div ..
    _ ≤ _ := (sum_le_sum (s:=range L) fun i _ => layer_density K n (z+i)).trans
      (rough_tie_degree_sum K n z L hz)

/-- Multiplicity of the error after removing a marked prime. In contrast to
the first error, two different marked primes can contribute for the same F.
The count keeps each mark, which also majorizes the number of affected F. -/
noncomputable def secondTieMarks (n z L lo hi : ℕ) : ℕ :=
  ∑ k ∈ Icc lo hi, ((monicIrredFinsetK K k) ×ˢ firstTie K (n-k) z L).card

omit [CharP K 2] in
/-- For a specified output F, counting marked (P,G) pairs in the error
equals counting prime divisors P for which the actual quotient F/P has a
tie. A prime is counted once even when its square divides F. -/
theorem quotient_marks_eq_fiber (F : K[X]) (n k z L : ℕ) :
    ((monicIrredFinsetK K k).filter
      (fun P => P ∣ F ∧ F /ₘ P ∈ firstTie K (n-k) z L)).card =
    (((monicIrredFinsetK K k) ×ˢ firstTie K (n-k) z L).filter
      (fun t => t.1*t.2 = F)).card := by
  classical
  apply card_bij (fun P _ => (P,F /ₘ P))
  · intro P hP
    obtain ⟨hp,hd,hG⟩ := mem_filter.mp hP
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hp,hG⟩,?_⟩
    obtain ⟨G,rfl⟩ := hd
    rw [mul_divByMonic_cancel_left _ (mem_monicIrredFinsetK.mp hp).1]
  · intro P _ Q _ h
    exact congrArg Prod.fst h
  · rintro ⟨P,G⟩ h
    obtain ⟨hPG,hF⟩ := mem_filter.mp h
    obtain ⟨hP,hG⟩ := mem_product.mp hPG
    change P*G=F at hF
    subst F
    have he := mul_divByMonic_cancel_left G (mem_monicIrredFinsetK.mp hP).1
    exact ⟨P,mem_filter.mpr ⟨hP,dvd_mul_right _ _, by simpa [he] using hG⟩,
      Prod.ext rfl he⟩

omit [CharP K 2] in
/-- The sum over polynomials of the actual quotient tie multiplicities
is bounded by the number of marks, without any injectivity assumption
on multiplication. -/
theorem sum_quotient_ties_le_marks (S : Finset K[X]) (n z L lo hi : ℕ) :
    (∑ F ∈ S, ∑ k ∈ Icc lo hi, ((monicIrredFinsetK K k).filter
      (fun P => P ∣ F ∧ F /ₘ P ∈ firstTie K (n-k) z L)).card) ≤
        secondTieMarks K n z L lo hi := by
  classical
  rw [sum_comm]
  unfold secondTieMarks
  apply sum_le_sum
  intro k _
  simp_rw [quotient_marks_eq_fiber]
  rw [sum_card_fiberwise_eq_card_filter]
  exact card_filter_le ..

/-- If the marked degrees start at lo>0 and end at hi≤n, the second error
costs at most the number of degree layers divided by lo. Thus the implied
constant is uniform for lo≥c*n with c>0 fixed. -/
theorem second_tie_marks_bound (n z L lo hi : ℕ) (hz : 0 < z)
    (hlo : 0 < lo) (hhi : hi ≤ n) :
    (secondTieMarks K n z L lo hi : ℝ)/(qK K:ℝ)^n ≤
      ((Icc lo hi).card:ℝ) / (lo:ℝ) * (9/(z:ℝ)^2) := by
  have hq := qK_cast_pos (K:=K)
  unfold secondTieMarks
  push_cast
  rw [Finset.sum_div]
  calc
    _ ≤ ∑ _k ∈ Icc lo hi, 1/(lo:ℝ)*(9/(z:ℝ)^2) := by
      apply sum_le_sum
      intro k hk
      obtain ⟨hkl,hkh⟩ := mem_Icc.mp hk
      have hkn : k≤n := by omega
      have hkpos : 0<k := by omega
      have hprime := Iq_upper_bound (K:=K) hkpos
      have hcoef : (Iq K k : ℝ)/(qK K:ℝ)^k ≤ 1/(lo:ℝ) := by
        apply (div_le_div_iff₀ (pow_pos hq _) (by exact_mod_cast hlo)).mpr
        rw [one_mul, mul_comm]
        exact_mod_cast (Nat.mul_le_mul_right (Iq K k) hkl).trans hprime
      have hsplit : (qK K:ℝ)^n = (qK K:ℝ)^k*(qK K:ℝ)^(n-k) := by
        rw [← pow_add, Nat.add_sub_of_le hkn]
      rw [card_product, Nat.cast_mul, hsplit, mul_div_mul_comm]
      exact mul_le_mul hcoef (first_tie_card K (n-k) z L hz) (by positivity) (by positivity)
    _ = _ := by simp; ring

end SuperPolyChar2.Part46c
