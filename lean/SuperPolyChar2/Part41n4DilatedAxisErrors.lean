import SuperPolyChar2.Part41n3DilatedAxisLift
import SuperPolyChar2.Part41bDistinctWitnessMoments

/-! # Averaged exceptional sets on a marked unequal-slope axis -/

namespace SuperPolyChar2.Part41n

open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27a2A Char2Chowla.Part27a3A Char2Chowla.Part27b1A
open Char2Chowla.Part27b2A Char2Chowla.Part27b2C Char2Chowla.Part27b2D
open SuperPolyChar2.Part32a SuperPolyChar2.Part32c SuperPolyChar2.Part32d SuperPolyChar2.Part34
open SuperPolyChar2.Part37f SuperPolyChar2.Part39a SuperPolyChar2.Part39b SuperPolyChar2.Part39c
open SuperPolyChar2.Part39f SuperPolyChar2.Part39j SuperPolyChar2.Part41e
open scoped Classical

attribute [local instance] fintypeDegreeLTK fintypeMonicDegK
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- Integer budgets for the full lower-offset axis. The other marks may
have any degrees distinct from the distinguished one and from one another. -/
structure DilatedSchedule (k n r d m B H J : ℕ) (i₀ : Fin k) (t : Fin k → ℕ) : Prop where
  odd : n+r=2*d+1
  split : d+m=n
  d_pos : 0<d
  r_le : r≤d
  B_le : B≤J
  J_lt : J<r
  distinct : Function.Injective t
  separate : ∀ i, 2*r<t i
  mark_pos : ∀ i, 1<t i
  square_gap : ∀ i, H+2*B<t i
  mark_le : ∀ i, t i≤n
  capacity : ∑ i, t i ≤ m
  double_mark : 2*t i₀+(2+2*k*(H+2*B)) ≤ m
  row_fit : ∀ i, d+B+J+(2+2*k*(H+2*B)) ≤ m+t i
  other_fit : (∑ i ∈ univ.erase i₀,t i)+J+(2+2*k*(H+2*B)) ≤ m

theorem weighted_dilated_exponential_walsh {k n r d m B H J : ℕ} {i₀ : Fin k} {t : Fin k → ℕ}
    (b : DilatedSchedule k n r d m B H J i₀ t) (c z : Fin k → K[X]) (γ : K[X] →+ ZMod 2)
    (hc : ∀ i, (c i).Monic) (hB : ∀ i, (c i).natDegree ≤ B)
    (hz : ∀ i, (z i).natDegree < n+2*(c i).natDegree)
    (π : K[X]) (hp : π∈coreAxes r (rowCore c z)) :
    |wAvg (fun x : degreeLT K n => conductorWeight t (rows π c z (monicOfDegLT n x).1) *
      dilWalsh c z n γ x)| ≤ ((d+B:ℕ):ℝ)^k *
      (dilatedRate K k (t i₀) J +
        (k:ℝ)*(12*(qK K:ℝ)^(-(H:ℝ)/2)+12*(B:ℝ)*(qK K:ℝ)^(-((d-B:ℕ):ℝ)/2)+((qK K:ℝ)^J)⁻¹) +
        (k:ℝ)^2*((r+n+4*B:ℕ):ℝ)*((qK K:ℝ)^J)⁻¹) := by
  classical
  obtain ⟨hm,hi,hr⟩ := mem_monicIrredFinsetK_iff.mp (Finset.mem_filter.mp hp).1
  have hn : 0<n := by have := b.d_pos; have := b.split; omega
  have hjd : J≤d := b.J_lt.le.trans b.r_le
  let D := rows π c z
  let X (x : degreeLT K n) := (monicOfDegLT n x).1
  let Y (x : degreeLT K n) := conductorWeight t (D (X x))
  let f := dilWalsh c z n γ
  let S := axisSubgroupK π (n:=n) (mW:=m) (by have := b.odd; have := b.split; omega)
  let U (F : K[X]) := ∃ i, H+2*B < (sqfullPartK (D F i)).natDegree ∨ π ∣ D F i
  let I (x : degreeLT K n) : ℝ := if U (X x) then 1 else 0
  let V (x : degreeLT K n) : ℝ := if commonPrime π c z J (X x) then 1 else 0
  let E := dilatedRate K k (t i₀) J
  let M := ((d+B:ℕ):ℝ)^k
  have hM : 0≤M := by dsimp [M]; positivity
  have hE : 0≤E := by
    unfold E dilatedRate
    have : 0 ≤ (2:ℝ)^(3*(k+1))-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    positivity
  have unit (i : Fin k) (P : K[X]) (hdeg : J<P.natDegree) : ¬P ∣ c i := by
    intro h
    have he := Polynomial.natDegree_le_of_dvd h (hc i).ne_zero
    have := hB i; have := b.B_le; omega
  have hI : wAvg I ≤ (k:ℝ)*(12*(qK K:ℝ)^(-(H:ℝ)/2)+12*(B:ℝ)*(qK K:ℝ)^(-((d-B:ℕ):ℝ)/2)+
      ((qK K:ℝ)^J)⁻¹) := by
    have eq : wAvg I=probMonicDegK K n U := by rw [probMonicDegK_eq_avg_degLT];unfold wAvg I X;congr!
    rw [eq]
    apply tail_union_le (n:=n) (fun i F => H+2*B < (sqfullPartK (D F i)).natDegree)
      (fun i F => π ∣ D F i)
    · intro i
      exact squarefull_dilated_lower hm hi hr b.odd b.split hn b.d_pos (hc i) (hB i)
        (b.B_le.trans hjd) (hz i)
    · intro i
      exact Part39x.odd_large_hit_le hm hi hr b.odd b.split hn hjd hm hi (hr ▸ b.J_lt) (unit i π (hr ▸ b.J_lt))
  have hV : wAvg V ≤ (k:ℝ)^2*((r+n+4*B:ℕ):ℝ)*((qK K:ℝ)^J)⁻¹ := by
    have eq : wAvg V=probMonicDegK K n (commonPrime π c z J) := by
      rw [probMonicDegK_eq_avg_degLT];unfold wAvg V X;congr!
    rw [eq]
    apply Part39x.odd_commonPrime_le c z hm hi hr b.odd b.split hn hjd (Finset.mem_filter.mp hp).2
    · intro i j _
      apply (axisD_natDegree_le hr.le (Hmax:=n+4*B) ?_).trans (by omega)
      apply (Polynomial.natDegree_add_le _ _).trans
      apply max_le
      · exact Polynomial.natDegree_mul_le.trans ((Nat.add_le_add Polynomial.natDegree_pow_le (hz i).le).trans
          (by have := hB i; have := hB j; omega))
      · exact Polynomial.natDegree_mul_le.trans ((Nat.add_le_add Polynomial.natDegree_pow_le (hz j).le).trans
          (by have := hB i; have := hB j; omega))
    · intro i _ P _ _ hP _; exact unit i P hP
  have hshape (x : degreeLT K n) (i : Fin k) :
      (D (X x) i).Monic ∧ (D (X x) i).natDegree=d+(c i).natDegree := by
    have h := Part39x.odd_leading_shape hm hr b.odd (hc i) (hz i) (monicOfDegLT n x)
    exact ⟨h.1,h.2.1⟩
  have hpnt (x : degreeLT K n) : |Y x*fibreMean S f x| ≤ M*(E+I x+V x) := by
    have hI₀ : 0 ≤ I x := by dsimp [I]; split_ifs <;> norm_num
    have hV₀ : 0 ≤ V x := by dsimp [V]; split_ifs <;> norm_num
    by_cases hY : Y x = 0
    · simp only [hY,zero_mul,abs_zero]; positivity
    rw [abs_mul]
    have hw : |Y x| ≤ M := abs_conductorWeight_le (d:=d+B) (fun i => (hshape x i).1)
      (fun i => (hshape x i).2.le.trans (Nat.add_le_add_left (hB i) d))
    apply (mul_le_mul_of_nonneg_right hw (abs_nonneg _)).trans
    apply mul_le_mul_of_nonneg_left _ hM
    have hone := abs_fibreMean_le_one S f (abs_dilWalsh c z n γ) x
    by_cases hu : U (X x)
    · rw [show I x=1 from ite_eq_left hu]; linarith
    by_cases hv : commonPrime π c z J (X x)
    · rw [show V x=1 from ite_eq_left hv]; linarith
    rw [show I x=0 from ite_eq_right hu,show V x=0 from ite_eq_right hv,add_zero,add_zero]
    choose P hPm hir hdvd hPT using conductorWeight_has_marker hY
    have hinj : Function.Injective P := fun i j h => b.distinct ((hPT i).symm.trans
      ((congrArg Polynomial.natDegree h).trans (hPT j)))
    have hsq (i) : (sqfullPartK (D (X x) i)).natDegree ≤ H+2*B :=
      le_of_not_gt (fun h => hu ⟨i,Or.inl h⟩)
    have hsimple (i) : ¬(P i)^2 ∣ D (X x) i :=
      Part41h.simple_of_sqfull (hshape x i).1.ne_zero (hPm i) (hir i) ((hsq i).trans_lt
        ((b.square_gap i).trans_eq (hPT i).symm))
    have hmark (i) : P i∈irredSuppK (sqfreePartK (D (X x) i)) := by
      have hh := (mem_irredSuppK_iff (hshape x i).1.ne_zero).mpr ⟨hPm i,hir i,hdvd i⟩
      apply mem_irredSuppK_sqfreePartK.mpr
      refine ⟨hh,?_⟩
      have hpos := multK_pos_of_mem_irredSuppK hh
      have h2 : ¬ 2 ≤ multK (D (X x) i) (P i) := fun hh =>
        hsimple i ((pow_dvd_iff_multK_le (hPm i) (hir i).prime (hshape x i).1.ne_zero 2).mpr hh)
      omega
    let R := freezeMod (D (X x))
    have hRd : R.natDegree ≤ 2+2*k*(H+2*B) := freeze_degree _ hsq
    have hJmark : J < (P i₀).natDegree := by have := b.separate i₀; have := b.J_lt; rw [hPT];omega
    have hisol (i) (hne : i≠i₀) : ¬P i₀ ∣ D (X x) i := fun h =>
      hv ⟨i₀,i,hne.symm,P i₀,hPm i₀,hir i₀,hJmark,hdvd i₀,h⟩
    have hunit : ¬P i₀ ∣ (π*c i₀)*R := by
      intro h
      have prime := (hir i₀).prime
      rcases prime.dvd_or_dvd h with ha | ha
      · rcases prime.dvd_or_dvd ha with ha | ha
        · have hdeg := Polynomial.natDegree_le_of_dvd ha hm.ne_zero; have := b.separate i₀; rw [hPT] at hdeg;omega
        · exact unit i₀ _ hJmark ha
      · rcases prime.dvd_or_dvd (show P i₀ ∣ Polynomial.X^2 * ∏ i,(sqfullPartK (D (X x) i))^2 from ha) with hs | hs
        · have hdeg := Polynomial.natDegree_le_of_dvd (prime.dvd_of_dvd_pow hs) Polynomial.X_ne_zero
          rw [Polynomial.natDegree_X,hPT] at hdeg; exact (not_le_of_gt (b.mark_pos i₀)) hdeg
        · obtain ⟨i,_,h⟩ := (prime.dvd_finsetProd_iff _).mp hs
          have hd := Polynomial.natDegree_le_of_dvd (prime.dvd_of_dvd_pow h) (sqfullPartK_monic _).ne_zero
          have := hsq i; have := b.square_gap i₀; rw [hPT] at hd; omega
    rw [show E=dilatedRate K k (P i₀).natDegree J by dsimp [E]; rw [hPT]]
    apply dilated_marked_axis_walsh i₀ π c z P γ hi hm hr b.odd b.split b.d_pos hc hz x
      (fun i hd => hu ⟨i,Or.inr hd⟩) hPm hir hinj hJmark.le
    refine ⟨hmark,hisol,hdvd i₀,hsimple i₀,hunit,?_,?_,?_⟩
    · change 2*(P i₀).natDegree+R.natDegree ≤ m; rw [hPT]; have := b.double_mark; omega
    · intro i;change (D (X x) i).natDegree+J+R.natDegree ≤ m+(P i).natDegree
      rw [(hshape x i).2,hPT]; have := hB i;have := b.row_fit i;omega
    · change (∑ i ∈ univ.erase i₀,(P i).natDegree)+J+R.natDegree ≤ m
      simp_rw [hPT];have := b.other_fit;omega
  have hinv (x v : degreeLT K n) (hv : v∈S) : Y (x+v)=Y x := by
    obtain ⟨w,rfl⟩ := hv
    apply congrArg (conductorWeight t)
    funext i
    exact (by simp only [X,D,rows,monicOfDegLT_add];exact axisD_dil_shift π (c i) _ (z i) w.1)
  have he := Part41h.weighted_exception (fibreMean S f) Y I V M E hpnt
  change |wAvg (fun x => Y x*f x)| ≤ _
  unfold wAvg at he ⊢
  rw [←sum_weighted_fibreMean S f Y hinv]
  exact he.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hI) hV) hM)


theorem weighted_dilated_exponential {k n r d m B H J : ℕ} {i₀ : Fin k} {t : Fin k → ℕ}
    (b : DilatedSchedule k n r d m B H J i₀ t) (c z : Fin k → K[X])
    (hc : ∀ i, (c i).Monic) (hB : ∀ i, (c i).natDegree ≤ B)
    (hz : ∀ i, (z i).natDegree < n+2*(c i).natDegree)
    (π : K[X]) (hp : π∈coreAxes r (rowCore c z)) :
    |wAvg (fun x : degreeLT K n => conductorWeight t (rows π c z (monicOfDegLT n x).1) *
      dilCorrIntegrandK c z n x)| ≤ ((d+B:ℕ):ℝ)^k *
      (dilatedRate K k (t i₀) J +
        (k:ℝ)*(12*(qK K:ℝ)^(-(H:ℝ)/2)+12*(B:ℝ)*(qK K:ℝ)^(-((d-B:ℕ):ℝ)/2)+((qK K:ℝ)^J)⁻¹) +
        (k:ℝ)^2*((r+n+4*B:ℕ):ℝ)*((qK K:ℝ)^J)⁻¹) := by
  simpa only [dilWalsh_zero] using weighted_dilated_exponential_walsh b c z 0 hc hB hz π hp

end SuperPolyChar2.Part41n
