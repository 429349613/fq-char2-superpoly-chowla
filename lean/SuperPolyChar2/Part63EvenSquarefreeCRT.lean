import SuperPolyChar2.Part63EvenLaurentCRT
import Char2Chowla.Part27b2ABinPackAndRankinFq

/-! Actual squarefree Laurent Kloosterman bound over any fixed finite
field of characteristic two, including both vanishing frequencies. -/

namespace SuperPolyChar2.Part63

open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A Part56KloostermanCRT
open UniqueFactorizationMonoid
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

def evenLocalCompleteBound (p a b : K[X]) : ℝ :=
  2 * Real.sqrt ((Fintype.card K:ℝ)^p.natDegree) *
    (if p ∣ a ∧ p ∣ b then Real.sqrt ((Fintype.card K:ℝ)^p.natDegree) else 1)

omit [CharP K 2] in
theorem evenLocalCompleteBound_nonneg (p a b : K[X]) :
    0 ≤ evenLocalCompleteBound p a b := by
  unfold evenLocalCompleteBound
  split <;> positivity

omit [Fintype K] [CharP K 2] in
private theorem even_scale_dvd_iff {p A B s t x : K[X]}
    (hp : p ∣ A) (bez : s*A+t*B=1) : p ∣ t*x ↔ p ∣ x := by
  refine ⟨fun h => ?_, fun h => dvd_mul_of_dvd_right h t⟩
  have hd : p ∣ (s*A)*x + (t*x)*B :=
    dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp s) x)
      (dvd_mul_of_dvd_left h B)
  have he : (s*A)*x + (t*x)*B = x := by
    calc
      _ = (s*A+t*B)*x := by ring
      _ = _ := by rw [bez, one_mul]
  simpa only [he] using hd

omit [CharP K 2] in
private theorem even_local_scale {p A B s t a b : K[X]} (hp : p ∣ A)
    (bez : s*A+t*B=1) : evenLocalCompleteBound p (t*a) (t*b) = evenLocalCompleteBound p a b := by
  simp only [evenLocalCompleteBound, even_scale_dvd_iff hp bez]

omit [Fintype K] in
private theorem even_complete_one (ft : Fintype (AdjoinRoot (1:K[X]))ˣ)
    (a b : AdjoinRoot (1:K[X])) :
    |@complete (AdjoinRoot (1:K[X])) ℝ _ _ ft (evenPrimePhase monic_one) a b| ≤ 1 := by
  let _ : Fintype (AdjoinRoot (1:K[X]))ˣ := ft
  have hz : (1:AdjoinRoot (1:K[X])) = 0 := by
    simpa only [map_one] using (AdjoinRoot.mk_self : AdjoinRoot.mk (1:K[X]) 1 = 0)
  have ss : Subsingleton (AdjoinRoot (1:K[X])) := by
    constructor
    intro x y
    rw [←one_mul x,←one_mul y,hz,zero_mul,zero_mul]
  let _ : Subsingleton (AdjoinRoot (1:K[X]))ˣ := ⟨fun u v => Units.ext (ss.elim _ _)⟩
  let _ : Unique (AdjoinRoot (1:K[X]))ˣ := uniqueOfSubsingleton 1
  unfold complete
  rw [Fintype.sum_unique]
  simp only [show a*(↑(default : (AdjoinRoot (1:K[X]))ˣ))+b*↑(default : (AdjoinRoot (1:K[X]))ˣ)⁻¹=0
    from ss.elim _ _, evenPrimePhase, map_zero, AddChar.map_zero_eq_one, abs_one, le_refl]

omit [Fintype K] in
private theorem even_complete_le_transport {P Q : K[X]} (e : P=Q)
    (hp : P.Monic) (hq : Q.Monic) (C : K[X] → K[X] → ℝ)
    (f : ∀ (u : Fintype (AdjoinRoot P)ˣ) (x y : K[X]),
      |@complete (AdjoinRoot P) ℝ _ _ u (evenPrimePhase hp)
        (AdjoinRoot.mk P x) (AdjoinRoot.mk P y)| ≤ C x y) :
    ∀ (u : Fintype (AdjoinRoot Q)ˣ) (x y : K[X]),
      |@complete (AdjoinRoot Q) ℝ _ _ u (evenPrimePhase hq)
        (AdjoinRoot.mk Q x) (AdjoinRoot.mk Q y)| ≤ C x y := by
  subst Q
  exact f

theorem even_prime_product_bound (S : Finset K[X])
    (hs : ∀ p∈S, p.Monic ∧ Irreducible p) :
    ∀ (ft : Fintype (AdjoinRoot (∏ p∈S,p))ˣ) (a b : K[X]),
      |@complete (AdjoinRoot (∏ p∈S,p)) ℝ _ _ ft
        (evenPrimePhase (monic_prod_of_monic S (fun p => p) (fun p hp => (hs p hp).1)))
        (AdjoinRoot.mk (∏ p∈S,p) a) (AdjoinRoot.mk (∏ p∈S,p) b)| ≤
          ∏ p∈S, evenLocalCompleteBound p a b := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    intro ft a b
    exact even_complete_one ft _ _
  | @insert p S hp ih =>
    obtain ⟨pm,pi⟩ := hs p (mem_insert_self p S)
    have hS (u : K[X]) (hu : u∈S) := hs u (mem_insert_of_mem hu)
    by_cases hSn : S.Nonempty
    · let D := ∏ u∈S,u
      have dm : D.Monic := monic_prod_of_monic S (fun u => u) (fun u hu => (hS u hu).1)
      have dpos : 0 < D.natDegree := by
        obtain ⟨q,hq⟩ := hSn
        exact ((hS q hq).2.natDegree_pos).trans_le
          (natDegree_le_of_dvd (Finset.dvd_prod_of_mem (fun v => v) hq) dm.ne_zero)
      have cop : IsCoprime p D := IsCoprime.prod_right (fun u hu =>
        pi.coprime_iff_not_dvd.mpr (fun dv =>
          hp ((monic_prime_dvd_prime_eq pm (hS u hu).1 pi.prime (hS u hu).2.prime dv) ▸ hu)))
      obtain ⟨s,t,bez⟩ := cop
      let cop' : IsCoprime p D := ⟨s,t,bez⟩
      have hmod : (∏ u∈insert p S,u) = p*D := prod_insert hp
      have U : ∀ (ft : Fintype (AdjoinRoot (p*D))ˣ) (a b : K[X]),
          |@complete (AdjoinRoot (p*D)) ℝ _ _ ft (evenPrimePhase (pm.mul dm))
            (AdjoinRoot.mk (p*D) a) (AdjoinRoot.mk (p*D) b)| ≤
              evenLocalCompleteBound p a b * ∏ u∈S, evenLocalCompleteBound u a b := by
        intro ft a b
        let _ : Fintype (AdjoinRoot (p*D))ˣ := ft
        let _ : Fintype (AdjoinRoot p) := Part46l4.residueFintype pm
        let _ : Fintype (AdjoinRoot D) := Part46l4.residueFintype dm
        let _ : Fintype (AdjoinRoot p)ˣ := Fintype.ofFinite _
        let _ : Fintype (AdjoinRoot D)ˣ := Fintype.ofFinite _
        rw [even_laurent_complete_crt pm dm pi.natDegree_pos dpos cop' bez,
          evenResidueCRT_mk, evenResidueCRT_mk, abs_mul]
        simp only [← map_mul]
        have H : _ ≤ evenLocalCompleteBound p (t*a) (t*b) :=
          even_prime_complete_bound_all pm pi (t*a) (t*b)
        rw [even_local_scale (dvd_refl p) bez] at H
        have T := ih hS inferInstance (s*a) (s*b)
        have bez' : t*D+s*p=1 := by rw [add_comm,bez]
        rw [Finset.prod_congr rfl (fun u hu => even_local_scale
          (Finset.dvd_prod_of_mem (fun v => v) hu) bez')] at T
        exact mul_le_mul H T (abs_nonneg _) (evenLocalCompleteBound_nonneg _ _ _)
      intro ft a b
      have hr : (∏ u∈insert p S, evenLocalCompleteBound u a b) =
          evenLocalCompleteBound p a b * ∏ u∈S, evenLocalCompleteBound u a b :=
        Finset.prod_insert hp
      exact (even_complete_le_transport hmod.symm (pm.mul dm) _
        (fun a b => evenLocalCompleteBound p a b * ∏ u∈S, evenLocalCompleteBound u a b) U ft a b).trans_eq hr.symm
    · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSn
      subst S
      have hmod : (∏ u∈insert p (∅ : Finset K[X]),u) = p := by simp
      have U : ∀ (ft : Fintype (AdjoinRoot p)ˣ) (a b : K[X]),
          |@complete (AdjoinRoot p) ℝ _ _ ft (evenPrimePhase pm)
            (AdjoinRoot.mk p a) (AdjoinRoot.mk p b)| ≤ evenLocalCompleteBound p a b := by
        intro ft a b
        let _ : Fintype (AdjoinRoot p)ˣ := ft
        exact even_prime_complete_bound_all pm pi a b
      intro ft a b
      simpa only [Finset.prod_insert hp, Finset.prod_empty, mul_one] using
        (even_complete_le_transport hmod.symm pm _ (evenLocalCompleteBound p) U ft a b)

theorem even_squarefree_complete_bound {M : K[X]} (hm : M.Monic) (hs : Squarefree M)
    [ft : Fintype (AdjoinRoot M)ˣ] (a b : K[X]) :
    |complete (evenPrimePhase hm) (AdjoinRoot.mk M a) (AdjoinRoot.mk M b)| ≤
      ∏ p∈(normalizedFactors M).toFinset, evenLocalCompleteBound p a b := by
  let S := (normalizedFactors M).toFinset
  have n := (squarefree_iff_nodup_normalizedFactors hm.ne_zero).mp hs
  have E : (∏ p∈S,p)=M := by
    unfold S Finset.prod
    rw [Multiset.toFinset_val, Multiset.map_id', Multiset.dedup_eq_self.mpr n]
    exact (UniqueFactorizationMonoid.prod_normalizedFactors_eq hm.ne_zero).trans hm.normalize_eq_self
  have H (p : K[X]) (hp : p∈S) : p.Monic ∧ Irreducible p := by
    obtain ⟨hi,hp',_⟩ := (Polynomial.mem_normalizedFactors_iff hm.ne_zero).mp
      (Multiset.mem_toFinset.mp hp)
    exact ⟨hp',hi⟩
  let pm := monic_prod_of_monic S (fun p => p) (fun p hp => (H p hp).1)
  have T := even_prime_product_bound S H
  exact even_complete_le_transport E pm hm (fun x y => ∏ p∈S, evenLocalCompleteBound p x y) T ft a b


/-- Simultaneous zero frequencies are measured by their actual common
factor; no full-modulus square-root penalty is charged when one is nonzero. -/
def evenCommonFactor (M a b : K[X]) : K[X] :=
  ∏ p ∈ (normalizedFactors M).toFinset.filter (fun p => p ∣ a ∧ p ∣ b), p

omit [Fintype K] [CharP K 2] in
theorem evenCommonFactor_eq_gcd {M : K[X]} (hm : M.Monic) (hs : Squarefree M)
    (a b : K[X]) : evenCommonFactor M a b = gcd M (gcd a b) := by
  let G := gcd M (gcd a b)
  have Gdvd : G ∣ M := gcd_dvd_left _ _
  have Gn : G ≠ 0 := gcd_ne_zero_of_left hm.ne_zero
  have GnD := (squarefree_iff_nodup_normalizedFactors Gn).mp (Squarefree.squarefree_of_dvd Gdvd hs)
  have E : (normalizedFactors M).toFinset.filter (fun p => p ∣ a ∧ p ∣ b) =
      (normalizedFactors G).toFinset := by
    ext p
    simp only [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_normalizedFactors_iff
      hm.ne_zero, Polynomial.mem_normalizedFactors_iff Gn, G, _root_.dvd_gcd_iff]
    tauto
  unfold evenCommonFactor
  rw [E]
  change (∏ p∈(normalizedFactors G).toFinset,p)=G
  unfold Finset.prod
  rw [Multiset.toFinset_val, Multiset.map_id', Multiset.dedup_eq_self.mpr GnD]
  exact (UniqueFactorizationMonoid.prod_normalizedFactors_eq Gn).trans (normalize_gcd _ _)

theorem even_squarefree_complete_bound_gcd {M : K[X]} (hm : M.Monic) (hs : Squarefree M)
    [Fintype (AdjoinRoot M)ˣ] (a b : K[X]) :
    |complete (evenPrimePhase hm) (AdjoinRoot.mk M a) (AdjoinRoot.mk M b)| ≤
      (2:ℝ)^(normalizedFactors M).toFinset.card * Real.sqrt ((Fintype.card K:ℝ)^M.natDegree) *
        Real.sqrt ((Fintype.card K:ℝ)^(gcd M (gcd a b)).natDegree) := by
  let S := (normalizedFactors M).toFinset
  have mon (p : K[X]) (hp : p∈S) : p.Monic :=
    ((Polynomial.mem_normalizedFactors_iff hm.ne_zero).mp (Multiset.mem_toFinset.mp hp)).2.1
  have prodM : (∏ p∈S,p)=M := by
    have n := (squarefree_iff_nodup_normalizedFactors hm.ne_zero).mp hs
    unfold S Finset.prod
    rw [Multiset.toFinset_val, Multiset.map_id', Multiset.dedup_eq_self.mpr n]
    exact (UniqueFactorizationMonoid.prod_normalizedFactors_eq hm.ne_zero).trans hm.normalize_eq_self
  have hdegM : (∑ p∈S, p.natDegree) = M.natDegree :=
    (natDegree_prod_of_monic S (fun p => p) mon).symm.trans (congrArg natDegree prodM)
  have hdegG : (∑ p ∈ S.filter (fun p => p ∣ a ∧ p ∣ b), p.natDegree) =
      (gcd M (gcd a b)).natDegree := by
    have h := (natDegree_prod_of_monic (S.filter (fun p => p ∣ a ∧ p ∣ b)) (fun p => p)
      (fun p hp => mon p (Finset.mem_of_mem_filter p hp))).symm
    exact h.trans (congrArg natDegree (evenCommonFactor_eq_gcd hm hs a b))
  have hb := even_squarefree_complete_bound hm hs a b
  change _ ≤ ∏ p∈S, evenLocalCompleteBound p a b at hb
  unfold evenLocalCompleteBound at hb
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.prod_const,
    ← Real.sqrt_prod _ (fun p _ => by positivity),
    ← Real.sqrt_prod _ (fun p _ => by positivity),
    Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, hdegM, hdegG] at hb
  exact hb

end
end SuperPolyChar2.Part63