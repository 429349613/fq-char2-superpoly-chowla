import SuperPolyChar2.Part53BinaryGeneralRatio

/-! # Degree multisets of rough binary polynomials

The Boolean flag selects either the entire class or just its squarefree members.
Class sizes are bounded from below by counting ordered tuples of actual primes
and discarding repeated factors before applying the factorial fibre bound.
-/
namespace SuperPolyChar2.ExtensionPatterns
open Finset Filter Polynomial Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open UniqueFactorizationMonoid Part53RoughRayProducts Part53FixedRoughBinPrime
open Part53GeneralRoughPopulation Part53GeneralPooledLimit
open Part53ArithmeticBoxes (B)
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1200000

abbrev Pattern := Multiset ℕ × Bool

def patterns (u : ℝ) (n : ℕ) : Finset Pattern :=
  ((range (⌈u⌉₊ + 1)).biUnion fun r =>
    (degreeSimplex n (strictCut u n) r).image (fun d => (List.ofFn d : Multiset ℕ))) ×ˢ
    (univ : Finset Bool)

variable {K : Type*} [Field K] [Fintype K]

omit [Fintype K] in
def factorDegrees (F : K[X]) : Multiset ℕ := (normalizedFactors F).map natDegree

def patternClass (K : Type*) [Field K] [Fintype K] (n : ℕ) (p : Pattern) : Finset K[X] :=
  (monics n).filter (fun F => factorDegrees F = p.1 ∧ (p.2 = true → Squarefree F))

def weight (n : ℕ) (p : Pattern) (F : K[X]) : ℝ := if F ∈ patternClass K n p then 1 else 0

theorem patterns_spec {u : ℝ} (hu : 1 < u) (n : ℕ) (p : Pattern) :
    p ∈ patterns u n ↔ p.1.sum = n ∧ ∀ d ∈ p.1, strictCut u n ≤ d := by
  rw [patterns, mem_product, mem_biUnion]
  constructor
  · rintro ⟨⟨r, _, h⟩, _⟩
    obtain ⟨d, hd, e⟩ := mem_image.mp h
    rw [← e]
    obtain ⟨lo,eq⟩ := mem_degreeSimplex.mp hd
    constructor
    · simpa only [Multiset.sum_coe, List.sum_ofFn] using eq
    · intro t ht
      rw [Multiset.mem_coe, List.mem_ofFn] at ht
      obtain ⟨i, rfl⟩ := ht
      exact lo i
  · rintro ⟨eq,lo⟩
    let l := p.1.toList
    have h : (List.ofFn l.get : Multiset ℕ) = p.1 := by
      rw [List.ofFn_get, Multiset.coe_toList]
    have hl (i : Fin l.length) : strictCut u n ≤ l.get i := by
      apply lo
      rw [← h, Multiset.mem_coe, List.mem_ofFn]
      exact ⟨i, rfl⟩
    have hs : ∑ i, l.get i = n := by
      rw [← List.sum_ofFn, ← Multiset.sum_coe, h, eq]
    have cap : l.length ≤ n / strictCut u n := by
      apply (Nat.le_div_iff_mul_le (by unfold strictCut; omega : 0 < strictCut u n)).mpr
      calc
        _ = ∑ _ : Fin l.length, strictCut u n := by simp
        _ ≤ ∑ i, l.get i := sum_le_sum fun i _ => hl i
        _ = _ := hs
    exact ⟨⟨l.length, mem_range.mpr (Nat.lt_succ_of_le
      (cap.trans (strictCut_factor_cap (by linarith) n))),
      mem_image.mpr ⟨l.get, mem_degreeSimplex.mpr ⟨hl, hs⟩, h⟩⟩, mem_univ _⟩

theorem patterns_card (u : ℝ) (n : ℕ) :
    (patterns u n).card ≤ (⌈u⌉₊ + 1) * (n+1)^⌈u⌉₊ * 2 := by
  rw [patterns, card_product, card_univ, Fintype.card_bool]
  apply Nat.mul_le_mul_right
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _ ∈ range (⌈u⌉₊ + 1), (n+1)^⌈u⌉₊ := by
      refine sum_le_sum fun r hr => card_image_le.trans ?_
      have h := Nat.le_of_lt_succ (mem_range.mp hr)
      unfold degreeSimplex
      refine (card_filter_le _ _).trans ?_
      rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Nat.card_Icc]
      exact (Nat.pow_le_pow_left (Nat.sub_le _ _) _).trans (Nat.pow_le_pow_right (by omega) h)
    _ = _ := by simp

theorem pattern_rough {u : ℝ} (hu : 1 < u) {n : ℕ} {p : Pattern} (hp : p ∈ patterns u n)
    {F : K[X]} (h : F ∈ patternClass K n p) : F ∈ roughMonics n (strictCut u n) := by
  obtain ⟨hm, hd, _⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨hm, ?_⟩
  intro P hP
  apply ((patterns_spec hu n p).mp hp).2
  rw [← hd]
  exact Multiset.mem_map.mpr ⟨P,hP,rfl⟩

theorem weight_sum (K : Type*) [Field K] [Fintype K] (n : ℕ) (p : Pattern) :
    (∑ F ∈ monics (K:=K) n, weight n p F) = ((patternClass K n p).card : ℝ) := by
  have eq : (monics (K:=K) n).filter (fun F => F ∈ patternClass K n p) = patternClass K n p := by
    ext F
    rw [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨(mem_filter.mp h).1,h⟩⟩
  unfold weight
  rw [← sum_filter, eq]
  simp

/-- Each degree row can lose at most the total number of repeated tuples of
its length. Distinct tuples lying over one polynomial have at most r! orders. -/
theorem row_count (K : Type*) [Field K] [Fintype K] {n z r : ℕ} {d : Fin r → ℕ} (hd : d ∈ degreeSimplex n z r) (b : Bool) :
    (∏ i, Iq K (d i)) ≤
      r.factorial * (patternClass K n ((List.ofFn d : Multiset ℕ), b)).card +
      r.factorial * ((n+1)*qK K^(n-z)) := by
  let S := Fintype.piFinset (fun i => monicIrredFinsetK K (d i))
  let A := patternClass K n ((List.ofFn d : Multiset ℕ), b)
  have data (t) (ht : t ∈ S) : ∀ i, (t i).Monic ∧ Irreducible (t i) ∧ (t i).natDegree = d i :=
    fun i => mem_monicIrredFinsetK_iff.mp ((Fintype.mem_piFinset.mp ht) i)
  have sub : S ⊆ ordered n z r := by
    intro t ht
    have H := data t ht
    obtain ⟨lo,eq⟩ := mem_degreeSimplex.mp hd
    refine mem_ordered.mpr ⟨fun i => ⟨(H i).1, (H i).2.1, (H i).2.2 ▸ lo i⟩, ?_⟩
    exact (sum_congr rfl (fun i _ => (H i).2.2)).trans eq
  let D := S.filter Function.Injective
  have subD : D ⊆ distinct n z r :=
    fun _ ht => mem_filter.mpr ⟨sub (mem_filter.mp ht).1, (mem_filter.mp ht).2⟩
  have maps : Set.MapsTo tupleProduct (D : Set (Fin r → K[X])) (A : Set K[X]) := by
    intro t ht
    obtain ⟨hr, hs, _⟩ := mem_filter.mp (distinct_product_mem (subD ht))
    refine mem_filter.mpr ⟨(mem_filter.mp hr).1, ?_, fun _ => hs⟩
    have h := data t (mem_filter.mp ht).1
    change factorDegrees (tupleProduct t) = (List.ofFn d : Multiset ℕ)
    rw [factorDegrees, normalizedFactors_orderedTuple t (fun i => ⟨(h i).1, (h i).2.1⟩),
      Multiset.map_coe, List.map_ofFn, show natDegree ∘ t = d from funext (fun i => (h i).2.2)]
  have low : D.card ≤ r.factorial * A.card := by
    rw [card_eq_sum_card_fiberwise maps]
    calc
      _ ≤ ∑ _ ∈ A, r.factorial := by
        apply sum_le_sum
        intro F _
        by_cases H : F ∈ squarefreeLayer n z r
        · rw [← factorial_fibre H]
          exact card_le_card (filter_subset_filter _ subD)
        · have e : D.filter (fun t => tupleProduct t = F) = ∅ := by
            ext t
            simp only [mem_filter, notMem_empty, iff_false]
            rintro ⟨ht, rfl⟩
            exact H (distinct_product_mem (subD ht))
          rw [e, card_empty]
          exact Nat.zero_le _
      _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]
  have high : (S.filter (fun t => ¬Function.Injective t)).card ≤ r.factorial * ((n+1)*qK K^(n-z)) := by
    have hs : S.filter (fun t => ¬ Function.Injective t) ⊆ orderedRepeated n z r :=
      fun _ ht => mem_filter.mpr ⟨sub (mem_filter.mp ht).1,(mem_filter.mp ht).2⟩
    apply (card_le_card hs).trans
    exact ordered_repeated_count_le (K:=K) n z r
  have hc : S.card = ∏ i, Iq K (d i) := by unfold S; rw [Fintype.card_piFinset]; rfl
  rw [← hc, ← card_filter_add_card_filter_not Function.Injective]
  exact Nat.add_le_add low high


private theorem collision_small {u : ℝ} (hu : 1 < u) (r : ℕ) :
    ∀ᶠ n : ℕ in atTop, 4 * n^r * (r.factorial * ((n+1)*2^(n-strictCut u n))) ≤ 2^n := by
  have up : 0 < u := by linarith
  let C := 4 * (u+1)^r * (r.factorial : ℝ) * (u+2)
  have q := (tendsto_pow_const_mul_const_pow_of_lt_one (r+1)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).comp (strictCut_tendsto up)
  have e := q.const_mul C
  rw [mul_zero] at e
  filter_upwards [e.eventually (ge_mem_nhds (show (0:ℝ) < 1 by norm_num)),
    (strictCut_ratio_tendsto up).eventually (eventually_le_nhds (show u < u+1 by linarith)),
    eventually_ge_atTop (1:ℕ)] with n he hr hn
  let z := strictCut u n
  have zp : (1 : ℝ) ≤ z := by exact_mod_cast (Nat.succ_pos _ : 0 < z)
  have N : (n:ℝ) ≤ (u+1)*z := (div_le_iff₀ (by linarith : 0 < (z:ℝ))).mp hr
  have N1 : (n:ℝ)+1 ≤ (u+2)*z := by linarith only [N,zp]
  have bound : 4 * (n:ℝ)^r * ((r.factorial:ℝ) * ((n:ℝ)+1)) ≤ 2^z := by
    change C * ((z:ℝ)^(r+1)*(1/2:ℝ)^z) ≤ 1 at he
    rw [one_div, inv_pow, ← div_eq_mul_inv, ← mul_div_assoc, div_le_iff₀ (by positivity),
      one_mul] at he
    calc
      _ ≤ 4 * ((u+1)*z)^r * ((r.factorial:ℝ) * ((u+2)*z)) := by gcongr
      _ = C * (z:ℝ)^(r+1) := by unfold C; rw [mul_pow,pow_succ]; ring
      _ ≤ _ := he
  have h : 4 * n^r * (r.factorial * (n+1)) ≤ 2^z := by exact_mod_cast bound
  have zn : z ≤ n := Part53GeneralRoughRay.strictCut_le_degree hu hn
  calc
    _ = (4 * n^r * (r.factorial * (n+1))) * 2^(n-z) := by unfold z; ring
    _ ≤ 2^z * 2^(n-z) := Nat.mul_le_mul_right _ h
    _ = _ := by rw [←pow_add,Nat.add_sub_of_le zn]

private theorem prime_row_large {u : ℝ} (hu : 1 < u) (r : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ d ∈ degreeSimplex n (strictCut u n) r,
      2^n ≤ 2 * n^r * ∏ i, Iq B (d i) := by
  have e := (strictCut_tendsto (show 0 < u by linarith)).eventually
    (primeRatio_prod_uniform B r (show (0:ℝ)<1/2 by norm_num))
  filter_upwards [e] with n he d hd
  obtain ⟨hl,hs⟩ := mem_degreeSimplex.mp hd
  have pr := (abs_lt.mp (he d hl)).1
  have e' : (1:ℝ)/2 ≤ ∏ i, primeRatio B (d i) := by linarith
  simp only [primeRatio, qK, ZMod.card, Nat.cast_ofNat, prod_div_distrib, prod_mul_distrib,
    prod_pow_eq_pow_sum, hs] at e'
  have size : (∏ i, (d i : ℝ)) ≤ (n:ℝ)^r := by
    calc
      _ ≤ ∏ _ : Fin r, (n:ℝ) := by
        have hn : (∏ i, d i) ≤ ∏ _ : Fin r, n := by
          apply Finset.prod_le_prod
          intro i _
          exact (single_le_sum (f:=d) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq hs
        exact_mod_cast hn
      _ = _ := by simp
  have hi := mul_le_mul_of_nonneg_right size
    (show (0:ℝ) ≤ ∏ i, (Iq B (d i):ℝ) by positivity)
  have e'' := (le_div_iff₀ (by positivity)).mp e'
  have real : (2:ℝ)^n ≤ 2 * (n:ℝ)^r * ∏ i, (Iq B (d i):ℝ) := by
    linarith only [e'', hi]
  exact_mod_cast real


/-- Uniform quantitative size bound for one factor length, including repeated
degrees. The lower bound already holds in the squarefree subclass. -/
theorem fixed_length_size {u : ℝ} (hu : 1 < u) (r : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ d ∈ degreeSimplex n (strictCut u n) r, ∀ b : Bool,
      2^n ≤ 4 * n^r * (r.factorial * (patternClass B n ((List.ofFn d : Multiset ℕ), b)).card) := by
  filter_upwards [prime_row_large hu r, collision_small hu r] with n hp hc d hd b
  have h := row_count B hd b
  rw [show qK B = 2 by simp [qK,B]] at h
  have total := (hp d hd).trans (Nat.mul_le_mul_left (2 * n^r) h)
  linarith only [total,hc]

theorem pattern_size {u : ℝ} (hu : 1 < u) :
    ∀ᶠ n : ℕ in atTop, ∀ p ∈ patterns u n,
      2^n ≤ 4 * n^p.1.card * (p.1.card.factorial * (patternClass B n p).card) := by
  have uniform : ∀ᶠ n : ℕ in atTop, ∀ r ∈ range (⌈u⌉₊+1),
      ∀ d ∈ degreeSimplex n (strictCut u n) r, ∀ b : Bool,
      2^n ≤ 4 * n^r * (r.factorial * (patternClass B n ((List.ofFn d : Multiset ℕ), b)).card) :=
    (eventually_all_finset _).mpr fun r _ => fixed_length_size hu r
  filter_upwards [uniform] with n hn p hp
  obtain ⟨r,hr,hp'⟩ := mem_biUnion.mp (mem_product.mp hp).1
  obtain ⟨d,hd,e⟩ := mem_image.mp hp'
  have ec : p.1.card = r := by rw [←e, Multiset.coe_card, List.length_ofFn]
  rw [ec]
  simpa only [e,Prod.mk.eta] using hn r hr d hd p.2

/-- A single polynomial loss valid for every class on the same degree layer. -/
theorem uniform_size {u : ℝ} (hu : 1 < u) :
    ∀ᶠ n : ℕ in atTop, ∀ p ∈ patterns u n,
      2^n ≤ 4 * n^⌈u⌉₊ * (⌈u⌉₊.factorial * (patternClass B n p).card) := by
  filter_upwards [pattern_size hu, eventually_ge_atTop (1:ℕ)] with n hn hn1 p hp
  obtain ⟨r,hr,hp'⟩ := mem_biUnion.mp (mem_product.mp hp).1
  obtain ⟨d,_,e⟩ := mem_image.mp hp'
  have le : p.1.card ≤ ⌈u⌉₊ := by
    rw [←e, Multiset.coe_card, List.length_ofFn]
    exact Nat.le_of_lt_succ (mem_range.mp hr)
  exact (hn p hp).trans (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 le))
    (Nat.mul_le_mul_right _ (Nat.factorial_le le)))

end
end SuperPolyChar2.ExtensionPatterns

#print axioms SuperPolyChar2.ExtensionPatterns.patterns_spec
#print axioms SuperPolyChar2.ExtensionPatterns.patterns_card
#print axioms SuperPolyChar2.ExtensionPatterns.pattern_rough
#print axioms SuperPolyChar2.ExtensionPatterns.weight_sum
#print axioms SuperPolyChar2.ExtensionPatterns.row_count
#print axioms SuperPolyChar2.ExtensionPatterns.fixed_length_size
#print axioms SuperPolyChar2.ExtensionPatterns.pattern_size
#print axioms SuperPolyChar2.ExtensionPatterns.uniform_size
