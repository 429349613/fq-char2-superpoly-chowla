import SuperPolyChar2.Part52PrimeStripTuples
import SuperPolyChar2.Part52RealFractionalSieve

/-! # Lifting the ordered strip bounds to the actual Buchstab errors -/
namespace SuperPolyChar2.Part52ActualStrips
open Finset Polynomial UniqueFactorizationMonoid
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part46a Part46f Part52DyadicCoefficients Part52DyadicBrackets
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]

private theorem image_domination {α β : Type*} [DecidableEq β] (s : Finset α) (t : Finset β)
    (g : α→β) (W : β→ℝ) (W0 : ∀ i,0≤W i) (sub : t⊆s.image g) :
    (∑ i∈t,W i)≤∑ x∈s,W (g x) := by
  classical
  apply (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => W0 i)).trans
  have fiber := sum_fiberwise_of_maps_to (t:=s.image g)
    (fun x hx => mem_image_of_mem g hx) (W∘g)
  simp only [Function.comp_apply] at fiber
  rw [←fiber]
  apply sum_le_sum
  intro j hj
  obtain ⟨x,hx,ex⟩ := mem_image.mp hj
  have hh : x∈s.filter (fun a => g a=j) := mem_filter.mpr ⟨hx,ex⟩
  have H := single_le_sum (f:=W∘g) (fun i _ => W0 (g i)) hh
  simpa only [Function.comp_apply,ex] using H

theorem actual_pair_domination (n y : ℕ) (W : K[X]→ℝ) (W0 : ∀ i,0≤W i) :
    (∑ F∈Part46d.stripPolynomials K n y,W F) ≤
      ∑ d∈Icc (y+1) (n/2),∑ P∈monicIrredFinsetK K d,∑ Q∈monicIrredFinsetK K (n-d),
        W (P*Q) := by
  classical
  let S := (Icc (y+1) (n/2)).sigma (fun d => monicIrredFinsetK K d ×ˢ monicIrredFinsetK K (n-d))
  let g (x : Σ _ : ℕ, K[X] × K[X]) := x.2.1*x.2.2
  have sub : Part46d.stripPolynomials K n y⊆S.image g := by
    intro F hF
    unfold Part46d.stripPolynomials at hF
    obtain ⟨d,hd,hF⟩ := mem_biUnion.mp hF
    obtain ⟨pq,hpq,he⟩ := mem_image.mp hF
    exact mem_image.mpr ⟨⟨d,pq⟩,mem_sigma.mpr ⟨hd,hpq⟩,he⟩
  simpa only [S,sum_sigma,sum_product,g] using image_domination S _ g W W0 sub

/-- The two first degrees of any rough triple with total degree n. -/
def tripleDegrees (n b : ℕ) : Finset (ℕ×ℕ) :=
  ((Icc b (n-2*b)) ×ˢ (Icc b (n-2*b))).filter fun ds => ds.1+ds.2+b≤n

theorem triple_width (n b : ℕ) :
    (tripleDegrees n b).card≤(n-3*b+1)^2 := by
  unfold tripleDegrees
  apply (card_filter_le ..).trans
  rw [card_product,Nat.card_Icc,pow_two]
  exact Nat.mul_le_mul (by omega) (by omega)

omit [Fintype K] in
private theorem rough_count {F : K[X]} {b : ℕ} (hr : Rough b F) :
    (normalizedFactors F).card*b≤F.natDegree := by
  have H (j) (hj : j∈(normalizedFactors F).map natDegree) : b≤j := by
    obtain ⟨P,hP,rfl⟩ := Multiset.mem_map.mp hj
    exact hr P hP
  simpa only [Multiset.card_map,nsmul_eq_mul,Nat.cast_id,sum_natDegree_normalizedFactors]
    using Multiset.card_nsmul_le_sum H

omit [Fintype K] in
private theorem remainder_rough_triple {F : K[X]} {b y n : ℕ} (dF : F.natDegree=n)
    (n4 : n<4*b) (y2 : 2*y<n) (hr : 0<remainder b y F) :
    Rough b F ∧ (normalizedFactors F).card=3 := by
  unfold remainder at hr
  split at hr
  · rename_i H
    refine ⟨H.1,?_⟩
    have lb := rough_count H.1
    have t : (normalizedFactors F).card<4 := by
      by_contra! x
      have L := Nat.mul_le_mul_right b x
      omega
    have fc : (band b y F).card≤(normalizedFactors F).card :=
      (card_filter_le ..).trans (Multiset.toFinset_card_le _)
    by_contra! ne
    have hc : (normalizedFactors F).card=2 := by omega
    have lc : 2≤(band b y F).card := by omega
    have full : band b y F=(normalizedFactors F).toFinset := by
      apply eq_of_subset_of_card_le (filter_subset _ _)
      exact (Multiset.toFinset_card_le _).trans ((Nat.le_of_eq hc).trans lc)
    obtain ⟨P,Q,e⟩ := Multiset.card_eq_two.mp hc
    have mp : P∈normalizedFactors F := by simp [e]
    have mq : Q∈normalizedFactors F := by simp [e]
    have p := (mem_filter.mp (show P∈band b y F from full ▸ Multiset.mem_toFinset.mpr mp)).2.2
    have q := (mem_filter.mp (show Q∈band b y F from full ▸ Multiset.mem_toFinset.mpr mq)).2.2
    have E := sum_natDegree_normalizedFactors F
    simp [e,dF] at E
    omega
  · omega

omit [Fintype K] in
private theorem full_rough {F : K[X]} {b y : ℕ} (hF : FullTriple b y F) :
    Rough b F := by
  have eq : band b y F=(normalizedFactors F).toFinset := by
    apply eq_of_subset_of_card_le (filter_subset _ _)
    exact (Multiset.toFinset_card_le _).trans (hF.1.trans hF.2.symm).le
  intro P hp
  exact (mem_filter.mp (show P∈band b y F from eq ▸ Multiset.mem_toFinset.mpr hp)).2.1

private theorem actual_triple_domination (n b : ℕ) (W : K[X]→ℝ) (W0 : ∀ i,0≤W i)
    (T : Finset K[X])
    (hh : ∀ F∈T,F.Monic ∧ F.natDegree=n ∧ Rough b F ∧ (normalizedFactors F).card=3) :
    (∑ F∈T,W F) ≤
      ∑ a∈tripleDegrees n b,∑ P∈monicIrredFinsetK K a.1,∑ Q∈monicIrredFinsetK K a.2,
        ∑ S∈monicIrredFinsetK K (n-(a.1+a.2)), W (P*Q*S) := by
  let S := (tripleDegrees n b).sigma (fun a => (monicIrredFinsetK K a.1 ×ˢ
    monicIrredFinsetK K a.2) ×ˢ monicIrredFinsetK K (n-(a.1+a.2)))
  let g (x : Σ _ : ℕ×ℕ, (K[X]×K[X])×K[X]) := x.2.1.1*x.2.1.2*x.2.2
  have sub : T⊆S.image g := by
    intro F hF
    obtain ⟨fm,fd,fr,fc⟩ := hh F hF
    obtain ⟨P,Q,L,e⟩ := Multiset.card_eq_three.mp fc
    have p : P∈normalizedFactors F := by simp [e]
    have q : Q∈normalizedFactors F := by simp [e]
    have l : L∈normalizedFactors F := by simp [e]
    obtain ⟨pi,pm,_⟩ := (Polynomial.mem_normalizedFactors_iff fm.ne_zero).mp p
    obtain ⟨qi,qm,_⟩ := (Polynomial.mem_normalizedFactors_iff fm.ne_zero).mp q
    obtain ⟨li,lm,_⟩ := (Polynomial.mem_normalizedFactors_iff fm.ne_zero).mp l
    have pb := fr P p
    have qb := fr Q q
    have lb := fr L l
    have D : P.natDegree+Q.natDegree+L.natDegree=n := by
      have J := sum_natDegree_normalizedFactors F
      simpa [e,fd,add_assoc] using J
    have E : P*Q*L=F := by
      simpa [fm.leadingCoeff,e,mul_assoc] using leadingCoeff_mul_prod_normalizedFactors F
    apply mem_image.mpr
    refine ⟨⟨(P.natDegree,Q.natDegree),((P,Q),L)⟩,mem_sigma.mpr ⟨?_,?_⟩,E⟩
    · change (P.natDegree,Q.natDegree)∈tripleDegrees n b
      apply mem_filter.mpr
      exact ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨pb,by omega⟩,mem_Icc.mpr ⟨qb,by omega⟩⟩,
        by change P.natDegree+Q.natDegree+b≤n; omega⟩
    · exact mem_product.mpr ⟨mem_product.mpr
        ⟨mem_monicIrredFinsetK_iff.mpr ⟨pm,pi,rfl⟩,mem_monicIrredFinsetK_iff.mpr ⟨qm,qi,rfl⟩⟩,
        mem_monicIrredFinsetK_iff.mpr ⟨lm,li,by change L.natDegree=n-(P.natDegree+Q.natDegree); omega⟩⟩
  simpa only [S,sum_sigma,sum_product,g] using image_domination S T g W W0 sub

/-- The actual signed cubic terms are both dominated by the same
ordered thin-strip weight, including repeated irreducibles. -/
theorem combined_triple_domination (n b y : ℕ) (n4 : n<4*b) (y2 : 2*y<n)
    (w W : K[X]→ℝ) (hw : ∀ F,|w F|≤W F) :
    |2*(∑ F∈fullTriprimes K n b y,w F)+(∑ F∈monics K n,(remainder b y F:ℝ)*w F)| ≤
      3*(∑ a∈tripleDegrees n b,∑ P∈monicIrredFinsetK K a.1,
        ∑ Q∈monicIrredFinsetK K a.2,∑ S∈monicIrredFinsetK K (n-(a.1+a.2)),W (P*Q*S)) := by
  have W0 (F) := (abs_nonneg (w F)).trans (hw F)
  let T := (monics K n).filter (fun F => 0<remainder b y F)
  have full := actual_triple_domination n b W W0 (fullTriprimes K n b y) (by
    intro F hF
    have H := mem_filter.mp hF
    have m := Part46h1.mem_monic_layer.mp H.1
    exact ⟨m.1,m.2,full_rough H.2,H.2.1⟩)
  have tail := actual_triple_domination n b W W0 T (by
    intro F hF
    have H := mem_filter.mp hF
    have m := Part46h1.mem_monic_layer.mp H.1
    exact ⟨m.1,m.2,remainder_rough_triple m.2 n4 y2 H.2⟩)
  have a := ((abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun F _ => hw F))).trans full
  have eq : (∑ F∈monics K n,(remainder b y F:ℝ)*w F) =
      ∑ F∈T,(remainder b y F:ℝ)*w F := by
    rw [show T=(monics K n).filter (fun F => 0<remainder b y F) from rfl,sum_filter]
    apply sum_congr rfl
    intro F _
    by_cases h : 0<remainder b y F
    · rw [ite_eq_left h]
    · rw [ite_eq_right h,show remainder b y F=0 by omega]; norm_num
  have e : |∑ F∈T,(remainder b y F:ℝ)*w F|≤∑ F∈T,W F :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s:=T) (fun F hF => by
    have m := Part46h1.mem_monic_layer.mp (mem_filter.mp hF).1
    have r := remainder_le_one (y:=y) (by simpa only [m.2] using n4 : F.natDegree<4*b)
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    calc
      _ ≤ 1*W F := mul_le_mul (by exact_mod_cast r) (hw F) (abs_nonneg _) (by norm_num)
      _ = _ := one_mul _))
  rw [eq]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  have L := add_le_add (mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ)≤2)) (e.trans tail)
  linarith only [L]

end SuperPolyChar2.Part52ActualStrips
#print axioms SuperPolyChar2.Part52ActualStrips.actual_pair_domination
#print axioms SuperPolyChar2.Part52ActualStrips.combined_triple_domination
