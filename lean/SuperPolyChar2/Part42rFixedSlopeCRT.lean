import SuperPolyChar2.Part41bDistinctWitnessMoments
import SuperPolyChar2.Part39mLinearWitnessClosure

/-! # Exact transverse moments with a common marker degree at fixed slopes -/
namespace SuperPolyChar2.Part42r
open Finset Polynomial
open Char2Chowla.Part27a1 Char2Chowla.Part27b1A Char2Chowla.Part27b2A
open SuperPolyChar2.Part32a SuperPolyChar2.Part32d SuperPolyChar2.Part34
open SuperPolyChar2.Part39a SuperPolyChar2.Part39b SuperPolyChar2.Part39f
open SuperPolyChar2.Part39j SuperPolyChar2.Part41b
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {k : ℕ}
noncomputable local instance fixedCrtLowFintype (n : ℕ) : Fintype (degreeLT K n) := fintypeDegreeLTK K n

/-- Actual common-degree distinct markers on the affine rows cᵢ²G+zᵢ. -/
noncomputable def marks (T : ℕ) (π : K[X]) (c z : Fin k → K[X]) (G : K[X]) : ℝ :=
  ∑ p ∈ distinctPrimeTuples K k T, if ∀ i, p i ∣ rows π c z G i then 1 else 0

omit [Fintype K] [CharP K 2] in
private theorem rescale {p c : K[X]} (h : IsCoprime p c) (a : K[X]) :
    ∃ a', ∀ v : K[X], p ∣ a+c*v ↔ p ∣ a'+v := by
  obtain ⟨u,w,hu⟩ := h
  refine ⟨w*a,fun v => ⟨?_,?_⟩⟩
  · rintro ⟨d,hd⟩
    exact ⟨w*d+u*v,by linear_combination w*hd-v*hu⟩
  · rintro ⟨d,hd⟩
    exact ⟨c*d+u*a,by linear_combination c*hd-a*hu⟩

theorem marks_fibre_sum {r T m : ℕ} (c z : Fin k → K[X]) {π τ : K[X]}
    (hp : π ∈ monicIrredFinsetK K r) (ht : τ ∈ monicIrredFinsetK K r) (hne : π ≠ τ)
    (hsep : r ≤ T) (hsl : ∀ i, c i ≠ 0) (hc : ∀ i,(c i).natDegree < T)
    (hm : k*T ≤ m) (G : K[X]) :
    ∑ w : degreeLT K m, marks T π c z (G+τ*w.1^2) =
      ((distinctPrimeTuples K k T).card:ℝ)*(qK K:ℝ)^(m-k*T) := by
  classical
  unfold marks
  rw [Finset.sum_comm]
  calc
    _ = ∑ _p ∈ distinctPrimeTuples K k T, (qK K:ℝ)^(m-k*T) := by
      apply Finset.sum_congr rfl
      intro p hmark
      have hi := (distinctPrimeTuples_spec hmark).2
      have hunit (i) : IsCoprime (p i) (c i) := (hi i).2.1.coprime_iff_not_dvd.mpr (fun hv =>
        (not_le_of_gt ((hc i).trans_eq (hi i).2.2.symm)) (Polynomial.natDegree_le_of_dvd hv (hsl i)))
      choose C hC using fun i => rescale (hunit i) (rows π c z G i)
      have hrow (w : degreeLT K m) (i) :
          p i ∣ rows π c z (G+τ*w.1^2) i ↔ p i ∣ C i+axisDet π τ*w.1 := by
        unfold rows
        rw [axisD_dil_other_shift,mul_assoc]
        exact hC i _
      simp_rw [hrow]
      have hs := card_affine_system (m:=m) p C (axisDet π τ) (fun i => (hi i).1)
        (distinctPrimeTuples_coprime hmark) (marker_axis_unit hsep hp ht hne hmark)
        ((distinctPrimeTuples_degree hmark).le.trans hm)
      rw [distinctPrimeTuples_degree hmark] at hs
      rw [← Nat.cast_pow,←hs]
      simp only [Finset.sum_boole]
    _ = _ := by simp

private theorem translates {U V : Type*} [Fintype U] [Nonempty U] [Fintype V] [AddCommGroup V]
    (t : U → V) (f : V → ℝ) : wAvg f=wAvg (fun x => wAvg (fun u => f (x+t u))) := by
  have hc : (Fintype.card U:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold wAvg
  rw [← Finset.sum_div,Finset.sum_comm]
  simp_rw [show ∀ u, (∑ x,f (x+t u))=∑ x,f x from fun u =>
    Equiv.sum_comp (Equiv.addRight (t u)) f]
  simp [nsmul_eq_mul,hc]

theorem marks_weighted_mean {n r T m : ℕ} (c z : Fin k → K[X]) {π τ : K[X]}
    (hp : π ∈ monicIrredFinsetK K r) (ht : τ ∈ monicIrredFinsetK K r) (hne : π ≠ τ)
    (hsep : r ≤ T) (hsl : ∀ i, c i ≠ 0) (hc : ∀ i,(c i).natDegree < T)
    (hm : k*T ≤ m) (hdeg : τ.natDegree+2*m ≤ n+1)
    (f : degreeLT K n → ℝ) (hinv : ∀ x w, f (x+axisShiftEl τ hdeg w)=f x) :
    wAvg (fun x => f x*marks T π c z (monicOfDegLT n x).1) = wAvg f*distinctWitnessMean K k T := by
  have hq := (qK_cast_pos (K:=K)).ne'
  have hnorm : ((distinctPrimeTuples K k T).card:ℝ)*(qK K:ℝ)^(m-k*T)/
      (Fintype.card (degreeLT K m):ℝ) = distinctWitnessMean K k T := by
    rw [card_degreeLTK,Nat.cast_pow,distinctPrimeTuples_card,distinctWitnessMean,
      div_eq_div_iff (pow_ne_zero _ hq) (pow_ne_zero _ hq),mul_assoc,←pow_add,Nat.sub_add_cancel hm]
  rw [translates (axisShiftEl τ hdeg)]
  have he (x : degreeLT K n) :
      wAvg (fun w => f (x+axisShiftEl τ hdeg w)*marks T π c z (monicOfDegLT n (x+axisShiftEl τ hdeg w)).1) =
        f x*distinctWitnessMean K k T := by
    simp_rw [hinv,monicOfDegLT_add]
    unfold wAvg
    change (∑ w : degreeLT K m, f x*marks T π c z ((monicOfDegLT n x).1+τ*w.1^2))/_=_
    rw [← Finset.mul_sum,marks_fibre_sum c z hp ht hne hsep hsl hc hm,mul_div_assoc,hnorm]
  simp_rw [he]
  unfold wAvg
  rw [←Finset.sum_mul]
  ring

theorem marks_mean {n r T m : ℕ} (c z : Fin k → K[X]) {π τ : K[X]}
    (hp : π ∈ monicIrredFinsetK K r) (ht : τ ∈ monicIrredFinsetK K r) (hne : π ≠ τ)
    (hsep : r ≤ T) (hsl : ∀ i, c i ≠ 0) (hc : ∀ i,(c i).natDegree < T)
    (hm : k*T ≤ m) (hbox : r+2*m ≤ n+1) :
    wAvg (fun x : degreeLT K n => marks T π c z (monicOfDegLT n x).1) = distinctWitnessMean K k T := by
  have hcard : (Fintype.card (degreeLT K n):ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simpa [wAvg,hcard] using marks_weighted_mean c z hp ht hne hsep hsl hc hm
    (show τ.natDegree+2*m ≤ n+1 by rwa [(mem_monicIrredFinsetK_iff.mp ht).2.2]) (fun _ => 1)
    (fun _ _ => rfl)

theorem marks_mixed_mean {n r T m : ℕ} (c z : Fin k → K[X]) {π τ : K[X]}
    (hp : π ∈ monicIrredFinsetK K r) (ht : τ ∈ monicIrredFinsetK K r) (hne : π ≠ τ)
    (hsep : r ≤ T) (hsl : ∀ i, c i ≠ 0) (hc : ∀ i,(c i).natDegree < T)
    (hm : k*T ≤ m) (hbox : r+2*m ≤ n+1) :
    wAvg (fun x : degreeLT K n => marks T π c z (monicOfDegLT n x).1 *
      marks T τ c z (monicOfDegLT n x).1) = (distinctWitnessMean K k T)^2 := by
  have hdeg : π.natDegree+2*m ≤ n+1 := by rwa [(mem_monicIrredFinsetK_iff.mp hp).2.2]
  have hinv (x : degreeLT K n) (w : degreeLT K m) :
      marks T π c z (monicOfDegLT n (x+axisShiftEl π hdeg w)).1 =
        marks T π c z (monicOfDegLT n x).1 := by
    unfold marks
    have he : rows π c z (monicOfDegLT n (x+axisShiftEl π hdeg w)).1 =
        rows π c z (monicOfDegLT n x).1 := by
      funext i
      simp only [rows,monicOfDegLT_add]
      exact axisD_dil_shift π (c i) _ (z i) w.1
    simp_rw [he]
  rw [marks_weighted_mean c z ht hp hne.symm hsep hsl hc hm hdeg _ hinv,
    marks_mean c z hp ht hne hsep hsl hc hm hbox,sq]

end SuperPolyChar2.Part42r
