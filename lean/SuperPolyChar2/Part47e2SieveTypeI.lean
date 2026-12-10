import SuperPolyChar2.Part47eArithmeticInputs
import SuperPolyChar2.Part46iSmallPrimeSieve
import SuperPolyChar2.Part47fSieveSchedule

/-! # Signed Type I contributions from small sieve divisors

Both sums below run over the actual monic inputs at the original shift.
The marked sum allows a different signed divisor weight for each marker.
The two absolute row sums also bound arbitrary choices of those weights.
-/

namespace SuperPolyChar2.Part47e

open Finset Polynomial Filter Char2Chowla.Part27a1 Part46f Part47a
open scoped Classical Topology

variable {K : Type*} [Field K] [Fintype K] {ι : Type*}

theorem small_typeI_weight_bound (f : K[X] → ℤ) (h : K[X]) {n D : ℕ}
    (hh : h.natDegree < n) (S : Finset ι) (m : ι → K[X])
    (hinj : Set.InjOn m S) (hm : ∀ i ∈ S, (m i).Monic ∧ (m i).natDegree ≤ D)
    (w : ι → ℝ) (hw : ∀ i ∈ S, |w i| ≤ 1) {L : ℝ} (hL : 0≤L)
    (hrow : ∀ M : K[X], M.Monic → M.natDegree ≤ D → |(progressionSum n M h f : ℝ)| ≤ L) :
    |∑ F ∈ monics K n, divisorWeight S m w F * f (F+h)| ≤ 2*(qK K:ℝ)^D*L := by
  rw [sum_divisor_weight f h hh]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans _ (typeI_rows_absolute f h S m hinj hm hL hrow)
  apply sum_le_sum
  intro i hi
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hw _ hi)

theorem marked_typeI_weight_bound (f : K[X] → ℤ) (h : K[X]) {n D y : ℕ}
    (hh : h.natDegree < n) (T : Finset K[X]) (hT : ∀ P ∈ T, P.Monic ∧ P.natDegree ≤ y)
    (S : Finset ι) (m : ι → K[X]) (hinj : Set.InjOn m S)
    (hm : ∀ i ∈ S, (m i).Monic ∧ (m i).natDegree ≤ D) (w : K[X] → ι → ℝ)
    (hw : ∀ P ∈ T, ∀ i ∈ S, |w P i| ≤ 1) {L : ℝ} (hL : 0≤L)
    (hrow : ∀ M : K[X], M.Monic → M.natDegree ≤ D+y → |(progressionSum n M h f : ℝ)| ≤ L) :
    |∑ F ∈ monics K n, (∑ P ∈ T, if P ∣ F then divisorWeight S m (w P) (F /ₘ P) else 0) *
      f (F+h)| ≤ 4*(qK K:ℝ)^(D+y)*L := by
  rw [sum_marked_divisor_weight f h hh T (fun P hp => (hT P hp).1)]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans _ (typeI_marked_rows_absolute f h T hT S m hinj hm hL hrow)
  apply sum_le_sum
  intro P hp
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro i hi
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hw _ hp _ hi)

/-- On the available side of the half-degree threshold the two signed terms
together cost at most the indicated exponential. The statement uses the
single-progression input alone and applies simultaneously to both weights. -/
theorem sieve_typeI_eventually (input : SingleProgressionTypeI K) {h : K[X]} (hh : h ≠ 0) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ D y : ℕ, 2*(D+y) ≤ n → ∀ f : K[X] → ℤ, (f=muK ∨ f=lambdaK) →
      ∀ (T : Finset K[X]), (∀ P ∈ T, P.Monic ∧ P.natDegree ≤ y) →
      ∀ (S : Finset ι) (m : ι → K[X]), Set.InjOn m S →
      (∀ i ∈ S, (m i).Monic ∧ (m i).natDegree ≤ D) →
      ∀ (w : ι → ℝ) (v : K[X] → ι → ℝ), (∀ i ∈ S, |w i| ≤ 1) →
      (∀ P ∈ T, ∀ i ∈ S, |v P i| ≤ 1) →
      |∑ F ∈ monics K n, divisorWeight S m w F * f (F+h)| +
        |∑ F ∈ monics K n, (∑ P ∈ T, if P ∣ F then divisorWeight S m (v P) (F /ₘ P) else 0) *
          f (F+h)| ≤
        6*(qK K : ℝ)^((D+y : ℕ) + (n:ℝ)/2 + C*n*Real.log (Real.log n)/Real.log n) := by
  classical
  obtain ⟨C,hC,H⟩ := input h hh
  refine ⟨C,hC,?_⟩
  filter_upwards [H,eventually_ge_atTop (h.natDegree+1)] with n hrow hn
  intro D y hbudget f hf T hT S m hinj hm w v hw hv
  have hL : 0 ≤ typeIRowCap K C n := by unfold typeIRowCap; positivity
  have hr (M : K[X]) (hm' : M.Monic) (hd : M.natDegree≤D+y) :=
    hrow M hm' (by omega) f hf
  have h₁ := small_typeI_weight_bound f h (by omega : h.natDegree<n) S m hinj hm w hw hL
    (fun M hM hd => hr M hM (by omega))
  have h₂ := marked_typeI_weight_bound f h (by omega : h.natDegree<n) T hT S m hinj hm v hv hL hr
  have hq : 1 ≤ (qK K:ℝ) := by exact_mod_cast (Fintype.card_pos : 1 ≤ Fintype.card K)
  have hpow : (qK K:ℝ)^D ≤ (qK K:ℝ)^(D+y) := pow_le_pow_right₀ hq (by omega)
  apply (add_le_add h₁ h₂).trans
  calc _ ≤ 6*((qK K:ℝ)^(D+y))*typeIRowCap K C n := by
         nlinarith only [mul_le_mul_of_nonneg_right hpow hL]
       _ = _ := by
         rw [typeIRowCap, mul_assoc, ←Real.rpow_natCast,← Real.rpow_add (by linarith)]
         congr 2
         ring

open Part46a Part46i Part47f Char2Chowla.Part27b2A

private noncomputable def primeMarkers (K : Type*) [Field K] [Fintype K] (z y : ℕ) :
    Finset K[X] := (smoothPrimesK K y).filter (fun P => z ≤ P.natDegree)

private theorem band_eq_filtered (z y : ℕ) {F : K[X]} (hF : F ≠ 0) :
    band z y F = (primeMarkers K z y).filter (fun P => P ∣ F) := by
  classical
  ext p
  change p ∈ (irredSuppK F).filter _ ↔ _
  simp only [Finset.mem_filter,mem_irredSuppK_iff hF,primeMarkers,mem_smoothPrimesK_iff]
  tauto

/-- Actual Bonferroni sums. The second sum uses the distinct eligible prime
divisors of `F` and applies the roughness weight to `F/P`. -/
noncomputable def roughTypeIMass (K : Type*) [Field K] [Fintype K]
    (f : K[X] → ℤ) (h : K[X]) (n z₀ k z y : ℕ) : ℝ :=
  |∑ F ∈ monics K n, roughWeight K z₀ k F * f (F+h)| +
    |∑ F ∈ monics K n, (∑ P ∈ band z y F, roughWeight K z₀ k (F/P)) * f (F+h)|

theorem rough_typeI_eventually (input : SingleProgressionTypeI K) {h : K[X]} (hh : h ≠ 0) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ z₀ k z y : ℕ, 2*(k*z₀+y) ≤ n → ∀ f : K[X] → ℤ, (f=muK ∨ f=lambdaK) →
        roughTypeIMass K f h n z₀ k z y ≤
          6*(qK K : ℝ)^((k*z₀+y : ℕ) + (n:ℝ)/2 + C*n*Real.log (Real.log n)/Real.log n) := by
  classical
  obtain ⟨C,hC,H⟩ := sieve_typeI_eventually (ι:=Finset K[X]) input hh
  refine ⟨C,hC,?_⟩
  filter_upwards [H] with n bound
  intro z₀ k z y budget f hf
  let m (U : Finset K[X]) := ∏ p ∈ U, p
  let w (U : Finset K[X]) := (-1:ℝ)^U.card
  let S := supports K z₀ k
  let T := primeMarkers K z y
  have tm (p) (hp : p ∈ T) := mem_smoothPrimesK_iff.mp (Finset.mem_filter.mp hp).1
  have hm (U) (hu : U ∈ S) : (m U).Monic ∧ (m U).natDegree ≤ k*z₀ := by
    obtain ⟨a,b,_⟩ := modulus_spec K hu
    exact ⟨a, b.trans (Nat.mul_le_mul (Nat.sub_le ..) (Nat.sub_le ..))⟩
  have hw (i : Finset K[X]) : |w i| ≤ 1 := by simp [w,abs_pow]
  have hb := bound (k*z₀) y budget f hf T (fun p hp => ⟨(tm p hp).1,(tm p hp).2.2⟩)
    S m (modulus_injective K) hm w (fun _ => w) (fun i _ => hw i) (fun _ _ i _ => hw i)
  have hsmall (F : K[X]) : divisorWeight S m w F = roughWeight K z₀ k F := by
    exact (rough_weight_eq_moduli K z₀ k F).symm
  have hmarked (F : K[X]) (hF : F ∈ monics K n) :
      (∑ p ∈ T, if p ∣ F then divisorWeight S m w (F /ₘ p) else 0) =
        ∑ p ∈ band z y F, roughWeight K z₀ k (F/p) := by
    obtain ⟨F',_,rfl⟩ := Finset.mem_image.mp hF
    rw [band_eq_filtered z y F'.2.1.ne_zero,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    rw [hsmall,divByMonic_eq_div _ (tm p hp).1]
  unfold roughTypeIMass
  convert hb using 2
  · simp only [hsmall]
  · congr 1
    apply Finset.sum_congr rfl
    intro F hF
    rw [hmarked F hF]

/-- The scheduled Type I contribution before normalization by the number of
primes. Its saving is explicit and the shift can be any fixed nonzero polynomial. -/
theorem scheduled_rough_typeI (input : SingleProgressionTypeI K) {h : K[X]} (hh : h ≠ 0) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop, ∀ f : K[X] → ℤ, (f=muK ∨ f=lambdaK) →
      roughTypeIMass K f h n (smallPrimeCut n) (depth n) (roughCut n) (sieveTop C n) ≤
        6*(qK K:ℝ)^((n:ℝ)-2*n*rate n) := by
  obtain ⟨C,hC,H⟩ := rough_typeI_eventually input hh
  refine ⟨C,hC,?_⟩
  have hlog : ∀ᶠ n : ℕ in atTop, 0 ≤ rate n := by
    have hu := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    filter_upwards [hu.eventually_ge_atTop 1] with n hn
    change 1 ≤ Real.log (n:ℝ) at hn
    exact div_nonneg (Real.log_nonneg hn) (by linarith)
  filter_upwards [H,cutoff_geometry hC.le,hlog] with n hrows hgeo hrate
  intro f hf
  have budget : (((modulusBudget n + sieveTop C n : ℕ):ℝ)) ≤
      (n:ℝ)/2-(C+2)*n*rate n := by
    obtain ⟨_,_,_,_,_,_,_,_,_,hc,_⟩ := hgeo
    exact hc
  have hn : 2*(depth n*smallPrimeCut n+sieveTop C n) ≤ n := by
    have hnon : 0 ≤ (C+2)*n*rate n := by positivity
    change 2*(modulusBudget n+sieveTop C n) ≤ n
    exact_mod_cast (by linarith : 2*(((modulusBudget n+sieveTop C n : ℕ):ℝ)) ≤ (n:ℝ))
  apply (hrows _ _ _ _ hn f hf).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (Fintype.card_pos : 1 ≤ Fintype.card K))
  change (((modulusBudget n + sieveTop C n : ℕ):ℝ)) + (n:ℝ)/2 +
    C*n*Real.log (Real.log n)/Real.log n ≤ _
  have he : C*n*Real.log (Real.log n)/Real.log n = C*n*rate n := by unfold rate; ring
  rw [he]
  linarith only [budget]

end SuperPolyChar2.Part47e
