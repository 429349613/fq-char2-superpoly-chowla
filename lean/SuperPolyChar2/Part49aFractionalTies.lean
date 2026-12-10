import SuperPolyChar2.Part46hSeparatedSums
import SuperPolyChar2.Part37bSquareTails

/-! # Fractional marking of all least factors of the same degree

Dividing each cofactor weight by its number of degree-d occurrences
plus one makes the mark independent of the selected prime. Distinct
least factors then give total mass one, no matter how many there are.
Only a repeated least prime can lose mass.
-/

namespace SuperPolyChar2.Part49a

open Polynomial Finset UniqueFactorizationMonoid
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part46a Part46f Part46g Part46h1
open scoped Classical
attribute [local instance] fintypeMonicDegK

variable {K : Type*} [Field K] [Fintype K]

noncomputable def occurrences (d : ℕ) (F : K[X]) :=
  (normalizedFactors F).filter (fun p => p.natDegree=d)

noncomputable def cofactorWeight (d : ℕ) (a : K[X]) : ℝ :=
  if Rough d a then ((occurrences d a).card + 1 : ℝ)⁻¹ else 0

noncomputable def stepMass (d : ℕ) (F : K[X]) : ℝ :=
  ∑ P ∈ band d d F, cofactorWeight d (F/P)

omit [Fintype K] in
theorem cofactorWeight_mem_unit (d : ℕ) (a : K[X]) :
    0 ≤ cofactorWeight d a ∧ cofactorWeight d a ≤ 1 := by
  unfold cofactorWeight
  split
  · exact ⟨by positivity,inv_le_one_of_one_le₀ (by have := Nat.cast_nonneg (α:=ℝ) (occurrences d a).card; linarith)⟩
  · norm_num

omit [Fintype K] in
private theorem occurrence_set (d : ℕ) (F : K[X]) :
    (occurrences d F).toFinset = band d d F := by
  ext p
  simp only [occurrences,band,Multiset.mem_toFinset,Multiset.mem_filter,mem_filter]
  constructor
  · rintro ⟨h,e⟩; exact ⟨h,e.ge,e.le⟩
  · rintro ⟨h,lo,hi⟩; exact ⟨h, by omega⟩

omit [Fintype K] in
private theorem mark_value {F : K[X]} (hF : F.Monic) {d : ℕ} {P : K[X]} (hP : P∈band d d F) :
    cofactorWeight d (F/P) = if Rough d F then ((occurrences d F).card:ℝ)⁻¹ else 0 := by
  classical
  have hr := rough_div_band_iff hF.ne_zero hP
  obtain ⟨h₁,lo,hi⟩ := mem_filter.mp hP
  have dp : P.natDegree=d := by omega
  obtain ⟨pi,pm,G,eq⟩ := (Polynomial.mem_normalizedFactors_iff hF.ne_zero).mp (Multiset.mem_toFinset.mp h₁)
  have gm := pm.of_mul_monic_left (eq ▸ hF)
  have hc : (occurrences d F).card=(occurrences d (F/P)).card+1 := by
    rw [eq,mul_div_cancel_left₀ G pm.ne_zero]
    simp [occurrences,normalizedFactors_mul pm.ne_zero gm.ne_zero,
      normalizedFactors_irreducible pi,pm.normalize_eq_self,dp,add_comm]
  simp only [cofactorWeight,hr,hc,Nat.cast_add,Nat.cast_one]

omit [Fintype K] in
theorem stepMass_eq_ratio (d : ℕ) {F : K[X]} (hF : F.Monic) :
    stepMass d F = if Rough d F then (band d d F).card / ((occurrences d F).card:ℝ) else 0 := by
  unfold stepMass
  rw [sum_congr rfl (fun P h => mark_value hF h),sum_const,nsmul_eq_mul]
  split_ifs <;> simp [div_eq_mul_inv]

omit [Fintype K] in
/-- Exact one-degree remainder, nonnegative and at most the indicator of
a squared prime of degree d, including every tied multiplicity pattern. -/
theorem step_remainder (d : ℕ) {F : K[X]} (hF : F.Monic) :
    let e := (roughIndicator d F : ℝ) - roughIndicator (d+1) F - stepMass d F
    0 ≤ e ∧ e ≤ if ∃ P ∈ band d d F, P^2 ∣ F then 1 else 0 := by
  classical
  dsimp only
  have ratio := stepMass_eq_ratio d hF
  rw [ratio]
  by_cases hr : Rough d F
  · by_cases hn : Rough (d+1) F
    · have hem : (occurrences d F)=0 := by
        apply Multiset.eq_zero_of_forall_notMem
        intro p hp
        obtain ⟨hh,dp⟩ := Multiset.mem_filter.mp hp
        have := hn p hh
        omega
      simp only [roughIndicator,hr,hn,ite_true,Int.cast_one,sub_self,hem,
        Multiset.card_zero,Nat.cast_zero,div_zero,le_refl,true_and]
      split <;> norm_num
    · have non : 0<(occurrences d F).card := by
        unfold Rough at hn; push Not at hn
        obtain ⟨p,hp,hd⟩ := hn
        apply Multiset.card_pos.mpr
        intro e
        have hh : p ∈ occurrences d F := Multiset.mem_filter.mpr ⟨hp,by have := hr p hp; omega⟩
        simp [e] at hh
      have hle := Multiset.toFinset_card_le (occurrences d F)
      rw [occurrence_set] at hle
      have pos : (0:ℝ)<(occurrences d F).card := by exact_mod_cast non
      have hr1 := (div_le_one pos).mpr (show ((band d d F).card:ℝ) ≤ (occurrences d F).card by exact_mod_cast hle)
      simp only [roughIndicator,hr,hn,ite_true,ite_false,Int.cast_one,Int.cast_zero,sub_zero]
      refine ⟨by linarith,?_⟩
      split_ifs with hex
      · exact sub_le_self _ (by positivity)
      · have nd : (occurrences d F).Nodup := by
          apply Multiset.nodup_iff_count_le_one.mpr
          intro p
          by_cases hp : p∈occurrences d F
          · have bp := (occurrence_set d F) ▸ Multiset.mem_toFinset.mpr hp
            obtain ⟨hpF,dp⟩ := Multiset.mem_filter.mp hp
            obtain ⟨pi,pm,_⟩ := (Polynomial.mem_normalizedFactors_iff hF.ne_zero).mp hpF
            change (Multiset.filter _ (normalizedFactors F)).count p ≤ 1
            rw [Multiset.count_filter_of_pos (p:=fun p : K[X] => p.natDegree=d) dp]
            by_contra! high
            exact hex ⟨p,bp,(pow_dvd_iff_multK_le pm pi.prime hF.ne_zero 2).mpr high⟩
          · simp [Multiset.count_eq_zero.mpr hp]
        have eq := Multiset.toFinset_card_of_nodup nd
        rw [occurrence_set] at eq
        rw [eq,div_self pos.ne',sub_self]
  · have hn : ¬ Rough (d+1) F := fun h => hr (fun p hp => (Nat.le_succ d).trans (h p hp))
    simp only [roughIndicator,hr,hn,ite_false,Int.cast_zero,sub_zero,le_refl,true_and]
    split <;> norm_num

/-- The positive mass omitted across all least-degree layers. -/
noncomputable def tieLoss (z₀ z : ℕ) (F : K[X]) : ℝ :=
  (roughIndicator z₀ F:ℝ) - roughIndicator z F - ∑ d ∈ Ico z₀ z, stepMass d F

omit [Fintype K] in
theorem loss_sandwich {z₀ z : ℕ} (hz : z₀≤z) {F : K[X]} (hF : F.Monic) :
    0≤tieLoss z₀ z F ∧ tieLoss z₀ z F ≤
      if ∃ P : K[X], P.Monic ∧ z₀≤P.natDegree ∧ P^2∣F then 1 else 0 := by
  classical
  let I (d : ℕ) := (roughIndicator d F:ℝ)
  have tele : (∑ d ∈ Ico z₀ z, (I d-I (d+1)))=I z₀-I z := by
    induction z, hz using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      rw [sum_Ico_succ_top hj,ih]; ring
  have form : tieLoss z₀ z F = ∑ d ∈ Ico z₀ z, (I d-I (d+1)-stepMass d F) := by
    rw [sum_sub_distrib,tele]
    rfl
  constructor
  · rw [form]
    exact sum_nonneg fun d _ => (step_remainder d hF).1
  · split_ifs with hsq
    · have hs : 0≤∑ d ∈ Ico z₀ z,stepMass d F :=
        sum_nonneg fun d _ => sum_nonneg fun p _ => (cofactorWeight_mem_unit d (F/p)).1
      have bounds (d) : 0≤I d ∧ I d≤1 := by
        dsimp [I,roughIndicator]; split <;> norm_num
      change I z₀-I z-_≤1
      linarith [(bounds z₀).2,(bounds z).1]
    · rw [form]
      apply sum_nonpos
      intro d hd
      have he : ¬∃ P ∈ band d d F, P^2∣F := by
        rintro ⟨P,hb,hp⟩
        obtain ⟨hpF,lo,hi⟩ := mem_filter.mp hb
        obtain ⟨_,hm,_⟩ := (Polynomial.mem_normalizedFactors_iff hF.ne_zero).mp (Multiset.mem_toFinset.mp hpF)
        exact hsq ⟨P,hm,(mem_Ico.mp hd).1.trans lo,hp⟩
      simpa only [he,ite_false] using (step_remainder d hF).2

noncomputable def squareTail (K : Type*) [Field K] [Fintype K] (z₀ : ℕ) : ℝ :=
  ((qK K:ℝ)⁻¹)^z₀ / (1-(qK K:ℝ)⁻¹)

/-- No factor n is lost in the union over the possible least degrees. -/
theorem loss_layer_bound [CharP K 2] {z₀ z : ℕ} (hz : z₀≤z) (n : ℕ) :
    (∑ F ∈ monics K n, tieLoss z₀ z F) ≤ (qK K:ℝ)^n * squareTail K z₀ := by
  classical
  rw [monics,sum_image (fun a _ b _ he => Subtype.ext he)]
  apply (sum_le_sum (fun a _ => (loss_sandwich hz a.2.1).2)).trans
  rw [Finset.sum_boole]
  have h := Part37b.density_large_square_divisor_le (K:=K) n z₀
  have hq := qK_cast_pos (K:=K)
  exact ((div_le_iff₀ (pow_pos hq _)).mp h).trans_eq (mul_comm ..)

noncomputable def weightedPrimeSum (φ : K[X]→ℝ) (n d : ℕ) : ℝ :=
  ∑ P ∈ monicIrredFinsetK K d, ∑ a ∈ monics K (n-d), cofactorWeight d a * φ (P*a)

private theorem step_sum (φ : K[X]→ℝ) {n d : ℕ} (hd : d≤n) :
    (∑ F ∈ monics K n, stepMass d F*φ F) = weightedPrimeSum φ n d := by
  classical
  have eq (F : K[X]) (hF : F∈monics K n) :
      stepMass d F*φ F = ∑ P ∈ band d d F, cofactorWeight d (F/P) * φ (P*(F/P)) := by
    rw [stepMass,sum_mul]
    apply sum_congr rfl
    intro P hp
    obtain ⟨pi,_,G,eq⟩ := (Polynomial.mem_normalizedFactors_iff (mem_monic_layer.mp hF).1.ne_zero).mp
      (Multiset.mem_toFinset.mp (mem_filter.mp hp).1)
    rw [eq,mul_div_cancel_left₀ G pi.ne_zero]
  rw [sum_congr rfl eq,marked_swap (lo:=d) (hi:=d) (fun P a => cofactorWeight d a * φ (P*a)) hd]
  simp [weightedPrimeSum]

/-- Sharp first least-factor removal for a signed test function,
retaining a single prime of the original degree on the short side. -/
theorem weighted_rough_levels [CharP K 2] (φ : K[X]→ℝ) (hφ : ∀ F, |φ F|≤1)
    {z₀ z n : ℕ} (hz : z₀≤z) (hzn : z≤n) :
    |(∑ F ∈ monics K n, (((roughIndicator z₀ F:ℝ)-roughIndicator z F)*φ F)) -
      ∑ d ∈ Ico z₀ z, weightedPrimeSum φ n d| ≤ (qK K:ℝ)^n * squareTail K z₀ := by
  classical
  have sumEq : (∑ d ∈ Ico z₀ z, weightedPrimeSum φ n d) =
      ∑ F ∈ monics K n, (∑ d ∈ Ico z₀ z,stepMass d F)*φ F := by
    simp_rw [sum_mul]
    rw [sum_comm (s:=monics K n)]
    apply sum_congr rfl
    intro d hd
    exact (step_sum φ (by have := mem_Ico.mp hd; omega)).symm
  rw [sumEq,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum (g:=tieLoss z₀ z) ?_).trans (loss_layer_bound hz n)
  intro F hF
  rw [← sub_mul,abs_mul]
  have pos := (loss_sandwich hz (mem_monic_layer.mp hF).1).1
  change |tieLoss z₀ z F| * |φ F| ≤ _
  rw [abs_of_nonneg pos]
  exact mul_le_of_le_one_right pos (hφ _)

end SuperPolyChar2.Part49a
