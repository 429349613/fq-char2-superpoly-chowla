import SuperPolyChar2.Part41bDistinctWitnessMoments
import SuperPolyChar2.Part39iMovingWitness
import SuperPolyChar2.Part36b1aCompositeApDensities

/-! # Integrated errors for a marked conductor axis -/
namespace SuperPolyChar2.Part41h
open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27b1A Char2Chowla.Part27b2A
open SuperPolyChar2.Part32a SuperPolyChar2.Part32d SuperPolyChar2.Part39a
open SuperPolyChar2.Part39b SuperPolyChar2.Part39c SuperPolyChar2.Part41b
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {k : ℕ}
noncomputable local instance (d : ℕ) : Fintype (degreeLT K d) := fintypeDegreeLTK K d

/-- Frozen conductor data required for a single marked local estimate. -/
structure MarkedRows (T H : ℕ) (π : K[X]) (h p : Fin k → K[X]) (i₀ : Fin k) (F : K[X]) : Prop where
  tuple : p ∈ distinctPrimeTuples K k T
  divides : ∀ i, p i ∣ axisD π (F+h i)
  squarefull : ∀ i, (sqfullPartK (axisD π (F+h i))).natDegree ≤ H
  axis_unit : ∀ i, ¬ π ∣ axisD π (F+h i)
  isolated : ∀ i, i ≠ i₀ → ¬ p i₀ ∣ axisD π (F+h i)
  simple : ¬ p i₀ ^ 2 ∣ axisD π (F+h i₀)

omit [Fintype K] [CharP K 2] in
theorem simple_of_sqfull {D P : K[X]} (hD : D ≠ 0) (hPm : P.Monic)
    (hPi : Irreducible P) (hdeg : (sqfullPartK D).natDegree < P.natDegree) :
    ¬ P^2 ∣ D := by
  intro hsq
  have hm := (pow_dvd_iff_multK_le hPm hPi.prime hD 2).mp hsq
  have hs : P ∈ irredSuppK D := (mem_irredSuppK_iff hD).mpr
    ⟨hPm,hPi,dvd_trans (dvd_pow_self _ (by decide : 2≠0)) hsq⟩
  have hd : P ∣ sqfullPartK D := dvd_trans (dvd_pow_self _ (by omega : multK D P ≠ 0))
    (Finset.dvd_prod_of_mem (f:=fun Q => Q^multK D Q) (Finset.mem_filter.mpr ⟨hs,hm⟩))
  exact (not_le_of_gt hdeg) (Polynomial.natDegree_le_of_dvd hd (sqfullPartK_monic D).ne_zero)

theorem MarkedRows.simple_all {T H : ℕ} {π F : K[X]} {h p : Fin k → K[X]} {i₀ : Fin k}
    (hw : MarkedRows T H π h p i₀ F) (hsm : H < T)
    (hn : ∀ i, axisD π (F+h i) ≠ 0) (i : Fin k) : ¬ p i ^ 2 ∣ axisD π (F+h i) := by
  obtain ⟨hm,hirr,hd⟩ := (distinctPrimeTuples_spec hw.tuple).2 i
  exact simple_of_sqfull (hn i) hm hirr ((hw.squarefull i).trans_lt (hd ▸ hsm))

omit [CharP K 2] in
private theorem monic_dvd_prob {r d : ℕ} {P : K[X]} (hm : P.Monic)
    (hd : P.natDegree=r) (hr : r≤d) :
    probMonicDegK K d (fun D => P ∣ D) = 1/(qK K:ℝ)^r := by
  unfold probMonicDegK
  rw [Part36b1a.card_monicDegK_dvd hm (by omega),hd,Nat.cast_pow]
  have hq : (0:ℝ)<qK K := by exact_mod_cast (Fintype.card_pos (α:=K))
  rw [div_eq_div_iff (pow_pos hq _).ne' (pow_pos hq _).ne',←pow_add,Nat.sub_add_cancel hr,one_mul]

private theorem share_mem {T : ℕ} {h p : Fin k → K[X]} {π F : K[X]} {i₀ j : Fin k}
    (ht : p ∈ distinctPrimeTuples K k T) (hj : j ≠ i₀)
    (h0 : p i₀ ∣ axisD π (F+h i₀)) (h1 : p i₀ ∣ axisD π (F+h j)) :
    p i₀ ∈ sharedMarks T π h i₀ := by
  apply Finset.mem_biUnion.mpr ⟨j,Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩,?_⟩
  apply Finset.mem_filter.mpr ⟨mem_monicIrredFinsetK_iff.mpr ((distinctPrimeTuples_spec ht).2 i₀),?_⟩
  have hv := dvd_add h0 h1
  rwa [← axisD_add,show F+h i₀+(F+h j)=(F+F)+(h i₀+h j) by ring,add_self_polyK,zero_add] at hv

theorem weighted_exception {G : Type*} [Fintype G] [Nonempty G]
    (f w U V : G → ℝ) (M ε : ℝ)
    (hp : ∀ x, |w x*f x| ≤ M*(ε+U x+V x)) :
    |wAvg (fun x => w x*f x)| ≤ M*(ε+wAvg U+wAvg V) := by
  have hc : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  unfold wAvg
  rw [abs_div,abs_of_pos hc]
  calc _ ≤ (∑ x,M*(ε+U x+V x))/(Fintype.card G:ℝ) :=
         div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
           (Finset.sum_le_sum (fun x _ => hp x))) hc.le
       _ = _ := by
         rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,
           Finset.card_univ,nsmul_eq_mul]
         field_simp [hc.ne']

/-- The exceptional mass for a true conductor tuple consists only of the
squarefull tail, the axes dividing a row, and the marked prime shared with another row. -/
theorem weighted_axis_le {n r d m T H : ℕ} {π τ : K[X]} (h : Fin k → K[X]) (i₀ : Fin k)
    (hp : π ∈ shiftAxes r h) (ht : τ ∈ monicIrredFinsetK K r) (hne : π ≠ τ)
    (hodd : n+r=2*d+1) (hsplit : d+m=n) (hr : r≤d) (hT : 1≤T)
    (hsep : r ≤ T) (hsm : H < T) (hsize : T ≤ m) (hh : ∀ i,(h i).natDegree < n)
    (f : degreeLT K n → ℝ) (hf : ∀ x, |f x|≤1) {ε : ℝ} (hε : 0≤ε)
    (hlocal : ∀ x : degreeLT K n, ∀ p, MarkedRows T H π h p i₀ (monicOfDegLT n x).1 →
      |fibreMean (axisSubgroupK π (mW:=m) (n:=n) (by
        have := (mem_monicIrredFinsetK_iff.mp (shiftAxes_spec hp).1).2.2; omega)) f x| ≤ ε) :
    |wAvg (fun x : degreeLT K n => witnessCount (distinctPrimeTuples K k T) π h
      (monicOfDegLT n x).1 * f x)| ≤ ((d/T:ℕ):ℝ)^k *
      (ε + k*(12*(qK K:ℝ)^(-(H:ℝ)/2)+1/(qK K:ℝ)^r) +
        (((k-1)*((r+n)/T):ℕ):ℝ)/(qK K:ℝ)^T) := by
  classical
  obtain ⟨hpm,hpi,hpd⟩ := mem_monicIrredFinsetK_iff.mp (shiftAxes_spec hp).1
  have hbox : r+2*m≤n+1 := by omega
  let S := axisSubgroupK π (mW:=m) (n:=n) (by omega)
  let X (x : degreeLT K n) := (monicOfDegLT n x).1
  let D (F : K[X]) (i : Fin k) := axisD π (F+h i)
  let Y (x : degreeLT K n) := witnessCount (distinctPrimeTuples K k T) π h (X x)
  let U (F : K[X]) := ∃ i, H < (sqfullPartK (D F i)).natDegree ∨ π ∣ D F i
  let I (x : degreeLT K n) : ℝ := if U (X x) then 1 else 0
  let V (x : degreeLT K n) := ∑ P ∈ sharedMarks T π h i₀,
    if P ∣ D (X x) i₀ then (1:ℝ) else 0
  have hI : wAvg I ≤ k*(12*(qK K:ℝ)^(-(H:ℝ)/2)+1/(qK K:ℝ)^r) := by
    have he : wAvg I = probMonicDegK K n U := by
      rw [probMonicDegK_eq_avg_degLT]; unfold wAvg I X; congr!
    rw [he]
    exact tail_union_le (n:=n) (fun i F => H < (sqfullPartK (D F i)).natDegree)
      (fun i F => π ∣ D F i) _ _ (fun i => prob_axisD_sqfull_tail hpm hpi hpd hodd hsplit (hh i))
      (fun i => (prob_axisD_le hpm hpi hpd hodd hsplit (hh i) (fun z => π ∣ z)).trans_eq
        (monic_dvd_prob hpm hpd hr))
  have hV := shared_mark_count_mean_le hp ht hne hT hsep hsize hbox (fun i => (hh i).le) i₀
  have hdeg (x : degreeLT K n) (i : Fin k) : (D (X x) i).Monic ∧ (D (X x) i).natDegree=d := by
    obtain ⟨hm,hd⟩ := monic_add_shift_of_lt (monicOfDegLT n x).2.1 (monicOfDegLT n x).2.2 (hh i)
    have hprod : (π*(X x+h i)).natDegree=2*d+1 := by
      rw [Polynomial.natDegree_mul hpm.ne_zero hm.ne_zero,hpd,hd,add_comm,hodd]
    have he := axisD_monic_and_deg_of_odd_prod hpm hm hprod
    exact ⟨he.1,he.2.1⟩
  let M : ℝ := ((d/T:ℕ):ℝ)^k
  have hM : 0≤M := by positivity
  have hpnt (x : degreeLT K n) : |Y x*fibreMean S f x| ≤ M*(ε+I x+V x) := by
    have hi₀ : 0≤I x := by unfold I;split_ifs <;> norm_num
    have hv₀ : 0≤V x := Finset.sum_nonneg (fun P _ => by split_ifs <;> norm_num)
    by_cases hy : Y x=0
    · simp only [hy,zero_mul,abs_zero]
      exact mul_nonneg hM (by linarith)
    have hw := distinctWitness_abs_le hT π (X x) h (fun i => (hdeg x i).1.ne_zero)
      (fun i => (hdeg x i).2.le)
    rw [abs_mul]
    apply (mul_le_mul_of_nonneg_right hw (abs_nonneg _)).trans (mul_le_mul_of_nonneg_left _ hM)
    have hf1 := abs_fibreMean_le_one S f hf x
    by_cases hu : U (X x)
    · rw [show I x=1 from ite_eq_left hu];linarith
    by_cases hc : ∃ P ∈ sharedMarks T π h i₀, P ∣ D (X x) i₀
    · obtain ⟨P,hP,hdvd⟩ := hc
      have hp1 : 1≤V x := by
        have he := Finset.single_le_sum (f:=fun Q => if Q ∣ D (X x) i₀ then (1:ℝ) else 0)
          (fun Q _ => by split_ifs <;> norm_num) hP
        simpa only [ite_eq_left hdvd] using he
      linarith
    obtain ⟨p,hp',hdiv⟩ : ∃ p ∈ distinctPrimeTuples K k T, ∀ i,p i ∣ D (X x) i := by
      by_contra! hno
      apply hy
      exact Finset.sum_eq_zero (fun p h₁ => ite_eq_right (fun hd => by
        obtain ⟨i,hi⟩ := hno p h₁;exact hi (hd i)))
    have hs (i : Fin k) : (sqfullPartK (D (X x) i)).natDegree ≤ H := by
      exact le_of_not_gt (fun hh => hu ⟨i,Or.inl hh⟩)
    obtain ⟨hPm,hPi,hPT⟩ := (distinctPrimeTuples_spec hp').2 i₀
    have hg : MarkedRows T H π h p i₀ (X x) := ⟨hp',hdiv,hs,
      fun i hv => hu ⟨i,Or.inr hv⟩,
      fun j hj hd => hc ⟨_,share_mem hp' hj (hdiv i₀) hd,hdiv i₀⟩,
      simple_of_sqfull (hdeg x i₀).1.ne_zero hPm hPi ((hs i₀).trans_lt (hPT ▸ hsm))⟩
    exact (hlocal x p hg).trans (by linarith)
  have hinv (x v : degreeLT K n) (hv : v ∈ S) : Y (x+v)=Y x := by
    obtain ⟨z,rfl⟩ := hv
    unfold Y X
    rw [monicOfDegLT_add]
    apply witnessCount_axis_invariant
  have he := weighted_exception (fibreMean S f) Y I V M ε hpnt
  unfold wAvg at he ⊢
  rw [← sum_weighted_fibreMean S f Y hinv]
  exact he.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hI) hV) hM)

/-- A marked fibre estimate implies a signed full-space Walsh estimate, with
all exceptional sets integrated and the distinct-witness variance normalized. -/
theorem walsh_le_of_marked_fibres {n r d m T H : ℕ} (h : Fin k → K[X]) (i₀ : Fin k)
    (hinj : Function.Injective h) (hh : ∀ i,(h i).natDegree < n) (γ : K[X] →+ ZMod 2)
    (haxes : k.choose 2+2 ≤ Iq K r) (hmarks : 2*k ≤ Iq K T)
    (hodd : n+r=2*d+1) (hsplit : d+m=n) (hr : r≤d) (hT : 1≤T)
    (hsep : r ≤ T) (hsm : H < T) (hsize : k*T ≤ m) {ε : ℝ} (hε : 0≤ε)
    (hlocal : ∀ π, ∀ hp : π ∈ shiftAxes r h, ∀ x : degreeLT K n, ∀ p,
      MarkedRows T H π h p i₀ (monicOfDegLT n x).1 →
      |fibreMean (axisSubgroupK π (mW:=m) (n:=n) (by
        have := (mem_monicIrredFinsetK_iff.mp (shiftAxes_spec hp).1).2.2; omega))
        (Part35.walshCorrIntegrandK h n γ) x| ≤ ε) :
    |Char2Chowla.Part30a.fullSpaceWalshCorrK K h n γ| ≤
      (((d/T:ℕ):ℝ)^k * (ε+k*(12*(qK K:ℝ)^(-(H:ℝ)/2)+1/(qK K:ℝ)^r)+
        (((k-1)*((r+n)/T):ℕ):ℝ)/(qK K:ℝ)^T))/distinctWitnessMean K k T +
      Real.sqrt ((((d/T:ℕ):ℝ)^k)^2 /
        (((shiftAxes r h).card:ℝ)*(distinctWitnessMean K k T)^2)) := by
  classical
  have hdeg (π) (hp : π ∈ shiftAxes r h) (F : MonicDegK K n) (i : Fin k) :
      (axisD π (F.1+h i)).Monic ∧ (axisD π (F.1+h i)).natDegree=d := by
    obtain ⟨hpm,_,hpd⟩ := mem_monicIrredFinsetK_iff.mp (shiftAxes_spec hp).1
    obtain ⟨hm,hd⟩ := monic_add_shift_of_lt F.2.1 F.2.2 (hh i)
    have hz := axisD_monic_and_deg_of_odd_prod hpm hm (show (π*(F.1+h i)).natDegree=2*d+1 by
      rw [Polynomial.natDegree_mul hpm.ne_zero hm.ne_zero,hpd,hd,add_comm,hodd])
    exact ⟨hz.1,hz.2.1⟩
  rw [Part35.fullSpaceWalshCorrK_eq_avg_degLT]
  apply distinctWitness_transfer hinj haxes hT hmarks hsep hsize (by omega)
    (fun π hp F i => (hdeg π hp F i).1.ne_zero) (fun π hp F i => (hdeg π hp F i).2.le)
    _ (Part35.abs_walshCorrIntegrandK_le_one h n γ)
  intro π hp
  have hc := shiftAxes_card (r:=r) hinj
  obtain ⟨τ,hτ,hne⟩ := (shiftAxes r h).exists_mem_ne (by omega) π
  have hk : 1≤k := by have := i₀.2;omega
  have hsmT : T ≤ m := (Nat.le_mul_of_pos_left T hk).trans hsize
  exact weighted_axis_le h i₀ hp (shiftAxes_spec hτ).1 hne.symm hodd hsplit hr hT hsep hsm hsmT hh
    _ (Part35.abs_walshCorrIntegrandK_le_one h n γ) hε (hlocal π hp)

end SuperPolyChar2.Part41h
