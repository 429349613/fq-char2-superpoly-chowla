import SuperPolyChar2.Part56SquarefreeHasseCRT
import SuperPolyChar2.Part56KloostermanDegenerate

/-! # Part54C strip: actual binary Laurent CRT bound for arbitrary residues -/
namespace SuperPolyChar2.Part54CStripHasseCRT

open Polynomial Finset Part53GaussShell Part56KloostermanCRT
open Part53FiniteGaussBinary (phase)
open Part56KloostermanDegenerate
open UniqueFactorizationMonoid Char2Chowla.Part27a1
open scoped Classical
noncomputable section

abbrev F := ZMod 2

/-- Both local frequencies zero incur one extra square-root factor. -/
def localBound (p a b : F[X]) : ℝ :=
  2 * Real.sqrt ((2:ℝ)^p.natDegree) *
    (if p ∣ a ∧ p ∣ b then Real.sqrt ((2:ℝ)^p.natDegree) else 1)

theorem localBound_nonneg (p a b : F[X]) : 0 ≤ localBound p a b := by
  unfold localBound
  split <;> positivity

theorem prime_bound {p : F[X]} (pm : p.Monic) (pi : Irreducible p)
    [Fintype (AdjoinRoot p)ˣ] (a b : F[X]) :
    |complete (phase (m:=p)) (AdjoinRoot.mk p a) (AdjoinRoot.mk p b)| ≤
      localBound p a b := by
  let _ : Fact (Irreducible p) := ⟨pi⟩
  let _ : Fintype (AdjoinRoot p) := Part46l4.residueFintype pm
  let _ : CharP (AdjoinRoot p) 2 := charP_of_injective_algebraMap
    (algebraMap F (AdjoinRoot p)).injective 2
  have card : (Fintype.card (AdjoinRoot p):ℝ) = (2:ℝ)^p.natDegree := by
    rw [Char2Chowla.Part27a3A.card_adjoinRootK p,
      show Char2Chowla.Part27a1.qK F=2 by simp [Char2Chowla.Part27a1.qK], Nat.cast_pow]
    norm_num
  obtain ⟨c, cn, hc⟩ := Part56PrimePhaseAdapter.prime_complete_as_kloosterman pm pi.natDegree_pos
  rw [hc]
  unfold localBound
  by_cases hab : p ∣ a ∧ p ∣ b
  · have ha : AdjoinRoot.mk p a = 0 := AdjoinRoot.mk_eq_zero.mpr hab.1
    have hb : AdjoinRoot.mk p b = 0 := AdjoinRoot.mk_eq_zero.mpr hab.2
    simp only [ite_eq_left hab, ha, hb, mul_zero]
    rw [kloosterman_both_zero,
      Int.cast_sub, Int.cast_natCast, Int.cast_one, card, mul_assoc, Real.mul_self_sqrt (by positivity)]
    have hq : (1:ℝ) ≤ (2:ℝ)^p.natDegree := one_le_pow₀ (by norm_num)
    rw [abs_of_nonneg (sub_nonneg.mpr hq)]
    linarith
  · rw [ite_eq_right hab, mul_one, ← card]
    apply sharp_or_one_zero
    by_contra! hn
    exact hab ⟨AdjoinRoot.mk_eq_zero.mp ((mul_eq_zero.mp hn.1).resolve_left cn),
      AdjoinRoot.mk_eq_zero.mp ((mul_eq_zero.mp hn.2).resolve_left cn)⟩

private theorem scale_dvd_iff {p A B s t x : F[X]}
    (hp : p ∣ A) (bez : s*A+t*B=1) : p ∣ t*x ↔ p ∣ x := by
  refine ⟨fun h => ?_, fun h => dvd_mul_of_dvd_right h t⟩
  have hd : p ∣ (s*A)*x + (t*x)*B :=
    dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp s) x)
      (dvd_mul_of_dvd_left h B)
  have he : (s*A)*x + (t*x)*B = x := by
    calc
      _ = (s*A+t*B)*x := by ring
      _ = x := by rw [bez,one_mul]
  rwa [he] at hd

private theorem factor_scale {p A B s t a b : F[X]} (hp : p ∣ A)
    (bez : s*A+t*B=1) : localBound p (t*a) (t*b) = localBound p a b := by
  simp only [localBound, scale_dvd_iff hp bez]

/-- Laurent CRT bound on a product of distinct monic irreducibles. -/
theorem prime_product_bound (S : Finset F[X])
    (hs : ∀ p∈S, p.Monic ∧ Irreducible p) :
    ∀ (ft : Fintype (AdjoinRoot (∏ p∈S,p))ˣ) (a b : F[X]),
      |@complete (AdjoinRoot (∏ p∈S,p)) ℝ _ _ ft (phase (m:=∏ p∈S,p))
        (AdjoinRoot.mk (∏ p∈S,p) a) (AdjoinRoot.mk (∏ p∈S,p) b)| ≤
          ∏ p∈S, localBound p a b := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    intro ft a b
    have h : ∀ x : AdjoinRoot (1:F[X]), IsUnit x := by
      intro x
      have hz : (1:AdjoinRoot (1:F[X])) = 0 := by
        simpa only [map_one] using (AdjoinRoot.mk_self : AdjoinRoot.mk (1:F[X]) 1 = 0)
      have he : x = 1 := by
        rw [← one_mul x, hz, zero_mul]
      exact he.symm ▸ isUnit_one
    exact Part56SquarefreeHasseCRT.unitBound_one ft _ _ (h _) (h _)
  | @insert p S hp ih =>
    obtain ⟨pm,pi⟩ := hs p (mem_insert_self p S)
    have hS (u : F[X]) (hu : u∈S) := hs u (mem_insert_of_mem hu)
    let D := ∏ u∈S,u
    have dm : D.Monic := monic_prod_of_monic S id (fun u hu => (hS u hu).1)
    have cop : IsCoprime p D := IsCoprime.prod_right (fun u hu =>
      pi.coprime_iff_not_dvd.mpr (fun dv =>
        hp ((monic_prime_dvd_prime_eq pm (hS u hu).1 pi.prime (hS u hu).2.prime dv) ▸ hu)))
    obtain ⟨s,t,bez⟩ := cop
    let cop' : IsCoprime p D := ⟨s,t,bez⟩
    have hmod : (∏ u∈insert p S,u) = p*D := prod_insert hp
    generalize he : (∏ u∈insert p S,u) = M
    rw [he] at hmod
    subst M
    intro ft a b
    rw [prod_insert hp]
    let _ : Fintype (AdjoinRoot (p*D))ˣ := ft
    let _ : Fintype (AdjoinRoot p) := Part46l4.residueFintype pm
    let _ : Fintype (AdjoinRoot D) := Part46l4.residueFintype dm
    let _ : Fintype (AdjoinRoot p)ˣ := Fintype.ofFinite _
    let _ : Fintype (AdjoinRoot D)ˣ := Fintype.ofFinite _
    rw [binary_complete_crt pm dm cop' bez, crt_mk, crt_mk, abs_mul]
    simp only [← map_mul]
    have H := prime_bound pm pi (t*a) (t*b)
    rw [factor_scale (dvd_refl p) bez] at H
    have T := ih hS inferInstance (s*a) (s*b)
    have bez' : t*D+s*p=1 := by rw [add_comm,bez]
    rw [Finset.prod_congr rfl (fun u hu => factor_scale
      (Finset.dvd_prod_of_mem (fun v => v) hu) bez')] at T
    exact mul_le_mul H T (abs_nonneg _) (localBound_nonneg _ _ _)

/-- Actual binary Laurent sum, arbitrary polynomial frequency
representatives. The explicit product retains exactly the primes at which
both frequency residues vanish. -/
theorem squarefree_bound {M : F[X]} (hm : M.Monic) (hs : Squarefree M)
    [ft : Fintype (AdjoinRoot M)ˣ] (a b : F[X]) :
    |complete (phase (m:=M)) (AdjoinRoot.mk M a) (AdjoinRoot.mk M b)| ≤
      ∏ p∈(normalizedFactors M).toFinset, localBound p a b := by
  let S := (normalizedFactors M).toFinset
  have n := (squarefree_iff_nodup_normalizedFactors hm.ne_zero).mp hs
  have E : (∏ p∈S,p)=M := by
    unfold S Finset.prod
    rw [Multiset.toFinset_val, Multiset.map_id', Multiset.dedup_eq_self.mpr n]
    exact (UniqueFactorizationMonoid.prod_normalizedFactors_eq hm.ne_zero).trans hm.normalize_eq_self
  have H (p : F[X]) (hp : p∈S) : p.Monic ∧ Irreducible p := by
    obtain ⟨hi,hp',_⟩ := (Polynomial.mem_normalizedFactors_iff hm.ne_zero).mp
      (Multiset.mem_toFinset.mp hp)
    exact ⟨hp',hi⟩
  have T := prime_product_bound S H
  rw [E] at T
  exact T ft a b

/-- The part of the squarefree modulus that divides both frequencies. -/
def commonFactor (M a b : F[X]) : F[X] :=
  ∏ p ∈ (normalizedFactors M).toFinset.filter (fun p => p ∣ a ∧ p ∣ b), p

/-- The additional loss is the square root of the norm of the product of
the common vanishing primes, rather than the full ambient modulus. -/
theorem squarefree_bound_compact {M : F[X]} (hm : M.Monic) (hs : Squarefree M)
    [Fintype (AdjoinRoot M)ˣ] (a b : F[X]) :
    |complete (phase (m:=M)) (AdjoinRoot.mk M a) (AdjoinRoot.mk M b)| ≤
      (2:ℝ)^(normalizedFactors M).toFinset.card * Real.sqrt ((2:ℝ)^M.natDegree) *
        Real.sqrt ((2:ℝ)^(commonFactor M a b).natDegree) := by
  let S := (normalizedFactors M).toFinset
  have mon (p : F[X]) (hp : p∈S) : p.Monic :=
    ((Polynomial.mem_normalizedFactors_iff hm.ne_zero).mp (Multiset.mem_toFinset.mp hp)).2.1
  have prodM : (∏ p∈S,p)=M := by
    have n := (squarefree_iff_nodup_normalizedFactors hm.ne_zero).mp hs
    unfold S Finset.prod
    rw [Multiset.toFinset_val, Multiset.map_id', Multiset.dedup_eq_self.mpr n]
    exact (UniqueFactorizationMonoid.prod_normalizedFactors_eq hm.ne_zero).trans hm.normalize_eq_self
  have bound := squarefree_bound hm hs a b
  change _ ≤ ∏ p∈S, localBound p a b at bound
  unfold localBound at bound
  rw [Finset.prod_mul_distrib, ← Finset.prod_filter] at bound
  change _ ≤ (∏ p∈S, Part56SquarefreeHasseCRT.primeFactorBound p) * _ at bound
  rw [Part56SquarefreeHasseCRT.factorBound_product_eq S mon, prodM,
    ← Real.sqrt_prod _ (fun p _ => by positivity),
    Finset.prod_pow_eq_pow_sum] at bound
  have hdeg : (commonFactor M a b).natDegree =
      ∑ p ∈ S.filter (fun p => p ∣ a ∧ p ∣ b), p.natDegree :=
    natDegree_prod_of_monic _ id (fun p hp => mon p (Finset.mem_of_mem_filter p hp))
  rw [hdeg]
  exact bound


set_option maxHeartbeats 400000 in
/-- The filtered product is the usual normalized, hence monic, common GCD. -/
theorem commonFactor_eq_gcd {M : F[X]} (hm : M.Monic) (hs : Squarefree M)
    (a b : F[X]) : commonFactor M a b = gcd M (gcd a b) := by
  let G := gcd M (gcd a b)
  have Gdvd : G ∣ M := gcd_dvd_left _ _
  have Gn : G ≠ 0 := gcd_ne_zero_of_left hm.ne_zero
  have Gs : Squarefree G := Squarefree.squarefree_of_dvd Gdvd hs
  have GnD := (squarefree_iff_nodup_normalizedFactors Gn).mp Gs
  have E : (normalizedFactors M).toFinset.filter (fun p => p ∣ a ∧ p ∣ b) =
      (normalizedFactors G).toFinset := by
    ext p
    simp only [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_normalizedFactors_iff
      hm.ne_zero, Polynomial.mem_normalizedFactors_iff Gn, G, _root_.dvd_gcd_iff]
    tauto
  unfold commonFactor
  rw [E]
  change (∏ p∈(normalizedFactors G).toFinset,p)=G
  unfold Finset.prod
  rw [Multiset.toFinset_val, Multiset.map_id', Multiset.dedup_eq_self.mpr GnD]
  exact (UniqueFactorizationMonoid.prod_normalizedFactors_eq Gn).trans (normalize_gcd _ _)

theorem squarefree_bound_gcd {M : F[X]} (hm : M.Monic) (hs : Squarefree M)
    [Fintype (AdjoinRoot M)ˣ] (a b : F[X]) :
    |complete (phase (m:=M)) (AdjoinRoot.mk M a) (AdjoinRoot.mk M b)| ≤
      (2:ℝ)^(normalizedFactors M).toFinset.card * Real.sqrt ((2:ℝ)^M.natDegree) *
        Real.sqrt ((2:ℝ)^(gcd M (gcd a b)).natDegree) := by
  simpa only [commonFactor_eq_gcd hm hs] using squarefree_bound_compact hm hs a b


end
end SuperPolyChar2.Part54CStripHasseCRT

#print axioms SuperPolyChar2.Part54CStripHasseCRT.squarefree_bound




#print axioms SuperPolyChar2.Part54CStripHasseCRT.squarefree_bound_compact

#print axioms SuperPolyChar2.Part54CStripHasseCRT.squarefree_bound_gcd
