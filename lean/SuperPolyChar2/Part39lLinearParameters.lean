import SuperPolyChar2.Part39dWitnessParameters
import SuperPolyChar2.Part39gWitnessClosure
import SuperPolyChar2.Part39jDilatedWitnessFibre

/-! # Numerical budgets for two slopes of positive linear degree -/

namespace SuperPolyChar2.Part39l

open Filter Finset
open Char2Chowla.Part27a1 Char2Chowla.Part29c1
open SuperPolyChar2.Part39c SuperPolyChar2.Part39d SuperPolyChar2.Part39j

/-- Two different linear degrees, both above the dilation and cofactor budgets. -/
def linearMarker (n : ℕ) (i : Fin 2) : ℕ := if i = 0 then n/40 else n/20

private theorem radius_le_square {r : ℕ} (hr : 1 ≤ r) : r ≤ r^2 := by
  simpa [pow_two] using Nat.mul_le_mul_left r hr

private theorem linear_budget {n r d m δ a e : ℕ} (geo : WitnessGeometry 2 n r d m)
    (hr : 1000 ≤ r) (hs : 30000*r^2 ≤ n) (hδ : δ ≤ n/1000)
    (he : e = vdcExpThreshold 8 a)
    (hj : (2:ℝ)^(-((4*r:ℕ):ℤ)) ≤ (m:ℝ)^(-(e:ℤ))) :
    DilatedBudget (ZMod 2) 2 n r d m δ (16*r) (4*r) (128*r^2) (5*r+δ)
      (m/3) a e := by
  have hs' := radius_le_square (r:=r) (by omega)
  have ho := geo.odd
  have hsp := geo.split
  have hleft : 4*r ≤ m-2*(r+2*((16*r+3*δ)+128*r^2)) := by omega
  have hq : (qK (ZMod 2):ℝ) = 2 := by simp [qK,ZMod.card]
  have hmono {l : ℕ} (hl : 4*r ≤ l) :
      (qK (ZMod 2):ℝ)^(-(l:ℤ)) ≤ (m:ℝ)^(-(e:ℤ)) := by
    rw [hq]
    exact (zpow_le_zpow_right₀ (by norm_num : (1:ℝ)≤2) (neg_le_neg (by exact_mod_cast hl))).trans hj
  have base : FibreBudget (ZMod 2) 2 n r d m (16*r+3*δ) (4*r) (128*r^2) (5*r+δ)
      (m/3) a e :=
    ⟨by decide, ho, hsp, geo.large, by omega, by omega, by omega, geo.slack,
      geo.quarter, by omega, geo.roughCut, geo.lowCut, by omega, geo.pack, geo.d_le,
      by rw [he], geo.gap, hmono le_rfl, hmono hleft, hmono geo.sixteenth⟩
  exact ⟨base, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem linearMarker_conditions {n r d m δ : ℕ} (geo : WitnessGeometry 2 n r d m)
    (hr : 1000 ≤ r) (hs : 30000*r^2 ≤ n) (hδ : δ ≤ n/1000) :
    Function.Injective (linearMarker n) ∧
    (∀ i : Fin 2, 2*r < linearMarker n i ∧ 5*r+δ < linearMarker n i ∧
      linearMarker n i < m/3) ∧
    (∑ i : Fin 2, linearMarker n i) ≤ m := by
  have hsq := radius_le_square (r:=r) (by omega)
  have := geo.odd
  have := geo.split
  have hsep : n/40 < n/20 := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [linearMarker]
  · intro i
    unfold linearMarker
    split <;> exact ⟨by omega, by omega, by omega⟩
  · rw [Fin.sum_univ_two]
    change n/40 + n/20 ≤ m
    omega

end SuperPolyChar2.Part39l

namespace SuperPolyChar2.Part39l

open Filter Finset
open Char2Chowla.Part27a1 Char2Chowla.Part29c1
open SuperPolyChar2.Part39c SuperPolyChar2.Part39d SuperPolyChar2.Part39g
open SuperPolyChar2.Part39j

/-- Simultaneous positive-linear bandwidth, linear witness degrees and quantitative
errors. The same choice of `a` works throughout the bandwidth interval. -/
theorem linear_certificate_eventually :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      let r := witnessRadius 2 n
      let d := (n+r)/2
      let m := n-d
      1000 ≤ r ∧ Real.sqrt n ≤ (6000:ℝ)*r ∧
      1 < Iq (ZMod 2) r ∧
      1/Real.sqrt (Iq (ZMod 2) r : ℝ) ≤ Real.exp (-c*Real.sqrt n) ∧
      ∃ a : ℕ, ∀ δ : ℕ, δ ≤ n/1000 →
        Function.Injective (linearMarker n) ∧
        (∀ i : Fin 2, 2*r < linearMarker n i ∧ 5*r+δ < linearMarker n i ∧
          linearMarker n i < m/3) ∧
        (∑ i : Fin 2, linearMarker n i) ≤ m ∧
        DilatedBudget (ZMod 2) 2 n r d m δ (16*r) (4*r) (128*r^2) (5*r+δ)
          (m/3) a (vdcExpThreshold 8 a) ∧
        dilAxisError (ZMod 2) 2 d m δ (16*r) (4*r) (128*r^2) a ≤
          C*Real.exp (-c*Real.sqrt n) := by
  obtain ⟨c₀, hc₀, C₀, hC₀, hbase⟩ := witness_certificate_eventually 2 (by decide)
  let L := Real.log 2/(8*6000)
  have hL : 0 < L := by dsimp [L]; positivity
  let c₁ := min c₀ (min (1/6000) L)
  have hc₁ : 0 < c₁ := lt_min hc₀ (lt_min (by norm_num) hL)
  refine ⟨c₁/2, by positivity, C₀+24, by positivity, ?_⟩
  filter_upwards [hbase 1000, witnessRadius_eventually 2 3000,
    absorb_polynomial (P:=1) hc₁] with n hb hradius habs
  let r := witnessRadius 2 n
  let d := (n+r)/2
  let m := n-d
  obtain ⟨hr, _, hsqrt, _, _, a, fb, herr⟩ := hb
  have hr0 : 3000 ≤ r := hradius.1
  have hs : 30000*r^2 ≤ n := hradius.2.1
  have ho := witnessRadius_parity 2 n
  have hg : WitnessGeometry 2 n r d m :=
    witness_geometry (by decide) (by simpa using hr0) hs ho
  have hS : Real.sqrt n ≤ (6000:ℝ)*r := by norm_num at hsqrt; exact hsqrt
  have hq : qK (ZMod 2) = 2 := by simp [qK, ZMod.card]
  have hqr : (qK (ZMod 2):ℝ) = 2 := by exact_mod_cast hq
  obtain ⟨hiq, hiert⟩ := iq_sqrt_error (K:=ZMod 2) (r:=r) (by omega) (by omega)
  have hsnn := Real.sqrt_nonneg (n:ℝ)
  have hsm : c₁ ≤ c₀ := min_le_left _ _
  have hsm' : c₁ ≤ 1 / 6000 := (min_le_right ..).trans (min_le_left ..)
  have hsm'' : c₁ ≤ L := (min_le_right ..).trans (min_le_right ..)
  have hs1 : c₁ * Real.sqrt n ≤ r := by
    have h := mul_le_mul hsm' hS hsnn (by norm_num : (0:ℝ) ≤ 1/6000)
    linarith
  have hs2 : c₁ * Real.sqrt n ≤ (Real.log 2 / 8)*r := by
    have h := mul_le_mul hsm'' hS hsnn hL.le
    dsimp [L] at h
    linarith
  have expMono : Real.exp (-c₁*Real.sqrt n) ≤ Real.exp (-(c₁/2)*Real.sqrt n) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hc₁.le hsnn]
  have hiqr : 1 / Real.sqrt (Iq (ZMod 2) r:ℝ) ≤
      Real.exp (-(c₁/2)*Real.sqrt n) :=
    hiert.trans ((Real.exp_le_exp.mpr (by linarith)).trans expMono)
  refine ⟨by omega, hS, hiq, hiqr, a, fun δ hδ => ?_⟩
  obtain ⟨hinj, hmarks, hsum⟩ := linearMarker_conditions hg (by omega) hs hδ
  have hlow : (2:ℝ)^(-((4*r:ℕ):ℤ)) ≤
      (m:ℝ)^(-(vdcExpThreshold 8 a:ℤ)) := by simpa only [hqr] using fb.J_err
  have budget := linear_budget hg (by omega) hs hδ rfl hlow
  refine ⟨hinj, hmarks, hsum, budget, ?_⟩
  have hsq := radius_le_square (r:=r) (by omega)
  have hleft : 16*r ≤ d-δ := by have := hg.odd; have := hg.split; omega
  have htail : (2:ℝ)^(-((d-δ:ℕ):ℝ)/2) ≤ Real.exp (-c₁*Real.sqrt n) := by
    have hmono := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
      (show -((d-δ:ℕ):ℝ)/2 ≤ -((16*r:ℕ):ℝ)/2 by
        have h : ((16*r:ℕ):ℝ) ≤ (d-δ:ℕ) := by exact_mod_cast hleft
        linarith)
    exact (hmono.trans (witness_tails r (by omega)).1).trans (Real.exp_le_exp.mpr (by linarith))
  have hδn : (δ:ℝ) ≤ n := by exact_mod_cast (by omega : δ ≤ n)
  have hextra : 24*(δ:ℝ)*(2:ℝ)^(-((d-δ:ℕ):ℝ)/2) ≤ 24*Real.exp (-(c₁/2)*Real.sqrt n) := by
    have h := mul_le_mul hδn htail (by positivity) (Nat.cast_nonneg n)
    rw [pow_one] at habs
    linarith [h.trans habs]
  have old : vdcPowConst 8 1 4 /(m:ℝ)^a + 2 * (12*(2:ℝ)^(-((16*r:ℕ):ℝ)/2) +
      (2:ℝ)^(-((128*r^2:ℕ):ℝ)/((4*r:ℕ):ℝ))*Real.exp (((4*r:ℕ):ℝ)*2)) ≤
      C₀*Real.exp (-(c₁/2)*Real.sqrt n) := by
    have hm : Real.exp (-c₀*Real.sqrt n) ≤ Real.exp (-c₁*Real.sqrt n) :=
      Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hsm hsnn])
    exact herr.trans (mul_le_mul_of_nonneg_left (hm.trans expMono) hC₀.le)
  unfold dilAxisError
  rw [hqr]
  norm_num only [Nat.cast_ofNat, Nat.reduceMul]
  linarith

end SuperPolyChar2.Part39l

namespace SuperPolyChar2.Part39l

open Filter Finset
open Char2Chowla.Part27a1 Char2Chowla.Part29c1
open SuperPolyChar2.Part39c SuperPolyChar2.Part39d SuperPolyChar2.Part39g
open SuperPolyChar2.Part39j

/-- Distinct linear-degree markers with total degree small compared to the row. -/
def tupleMarker {k : ℕ} (n : ℕ) (i : Fin k) : ℕ := n/(100*(k+1)) + i.val + 1

/-- All geometric constraints with arbitrary finite multiplicity, including
the extra margin for the determinant of two affine rows. -/
private theorem tuple_budget {n k r d m δ a e : ℕ} (hk : 1 ≤ k)
    (geo : WitnessGeometry k n r d m) (hr : 1000*(k+1) ≤ r)
    (hs : 10000*(k+1)*r^2 ≤ n) (hδ : δ ≤ n/(10000*(k+1)))
    (he : e = vdcExpThreshold (4*k) a) (hj : (2:ℝ)^(-((4*r:ℕ):ℤ)) ≤ (m:ℝ)^(-(e:ℤ))) :
    Function.Injective (tupleMarker (k:=k) n) ∧
    (∀ i : Fin k, 2*r < tupleMarker n i ∧ 5*r+δ < tupleMarker n i ∧ tupleMarker n i < m/3) ∧
    (∑ i : Fin k, tupleMarker n i) ≤ m ∧ r+4*δ ≤ d ∧ 16*r ≤ d-δ ∧
    DilatedBudget (ZMod 2) k n r d m δ (16*r) (4*r) (128*r^2) (5*r+δ) (m/3) a e := by
  let s := n/(100*(k+1))
  have hsq := radius_le_square (r:=r) (by omega)
  have hδn := (Nat.le_div_iff_mul_le (by positivity : 0 < 10000*(k+1))).mp hδ
  have hsr : 100*r ≤ s := (Nat.le_div_iff_mul_le (by positivity : 0<100*(k+1))).mpr (by
    nlinarith [Nat.mul_le_mul_left (10000*(k+1)) hsq])
  have hsδ : 100*δ ≤ s := (Nat.le_div_iff_mul_le (by positivity : 0<100*(k+1))).mpr (by nlinarith)
  have hsn := Nat.div_mul_le_self n (100*(k+1))
  change s*(100*(k+1)) ≤ n at hsn
  have hkr := Nat.mul_le_mul_left k hsq
  have hkr' := Nat.mul_le_mul_left k (show k ≤ r by omega)
  have hbudget : 32*(r + k*(16*r+3*δ+128*r^2) + s+k) ≤ n := by
    nlinarith [Nat.zero_le (k*s),Nat.zero_le (k*r^2),Nat.zero_le (r^2)]
  have hsmall : 16*r+3*δ+128*r^2 ≤ k*(16*r+3*δ+128*r^2) :=
    Nat.le_mul_of_pos_left _ hk
  have hms : 4*k*(s+k) ≤ n := by
    nlinarith [Nat.zero_le (k*s), Nat.zero_le (k*r^2)]
  have hod := geo.odd
  have hsp := geo.split
  have hsep (i : Fin k) : tupleMarker n i ≤ s+k := by dsimp [tupleMarker,s]; omega
  refine ⟨fun i j hh => Fin.ext (by dsimp [tupleMarker] at hh; omega),fun i => ?_,?_,by omega, by omega, ?_⟩
  · change 2*r < s+i.val+1 ∧ 5*r+δ < s+i.val+1 ∧ s+i.val+1 < m/3
    omega
  · calc _ ≤ ∑ _i : Fin k, (s+k) := Finset.sum_le_sum (fun i _ => hsep i)
         _ = k*(s+k) := by simp
         _ ≤ m := by rw [Nat.mul_assoc] at hms; omega
  · have hleft : 4*r ≤ m-2*(r+k*((16*r+3*δ)+128*r^2)) := by omega
    have hQ : (qK (ZMod 2):ℝ) = 2 := by simp [qK,ZMod.card]
    have hmono {j : ℕ} (h : 4*r ≤ j) :
        (qK (ZMod 2):ℝ)^(-(j:ℤ)) ≤ (m:ℝ)^(-(e:ℤ)) := by
      rw [hQ]
      exact (zpow_le_zpow_right₀ (by norm_num : (1:ℝ)≤2) (neg_le_neg (by exact_mod_cast h))).trans hj
    have base : FibreBudget (ZMod 2) k n r d m (16*r+3*δ) (4*r) (128*r^2)
        (5*r+δ) (m/3) a e :=
      ⟨hk,hod,hsp,geo.large,by omega,by omega,by omega,geo.slack,geo.quarter,
       by omega,geo.roughCut,geo.lowCut,by omega,geo.pack,geo.d_le,by rw [he],
       geo.gap,hmono le_rfl,hmono hleft,hmono geo.sixteenth⟩
    have hhalf : 2*(d+δ) ≤ 3*(m-4*r+1) := by omega
    have hkp := Nat.mul_le_mul_left k hhalf
    have hpack : 2*k*(d+δ) ≤ 3*k*(m-4*r+1) := by nlinarith only [hkp]
    exact ⟨base,by omega,by omega,hpack.trans_lt
      (Nat.mul_lt_mul_of_pos_right (by omega) (by omega)),by omega,by omega,by omega⟩

end SuperPolyChar2.Part39l

namespace SuperPolyChar2.Part39l

open Filter Finset
open Char2Chowla.Part27a1 Char2Chowla.Part29c1
open SuperPolyChar2.Part39c SuperPolyChar2.Part39d SuperPolyChar2.Part39j

/-- A positive-linear interval for any fixed number of primitive dilated rows.
The threshold `R` can absorb any shift- or multiplicity-dependent minimum
on the axis degree after the two decay constants have been fixed. -/
theorem linear_tuple_certificate (k : ℕ) (hk : 1 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, ∀ᶠ n : ℕ in atTop,
      let r := witnessRadius k n
      let d := (n+r)/2
      let m := n-d
      R ≤ r ∧ Real.sqrt n ≤ (2000*((k:ℝ)+1))*r ∧
      ∃ a : ℕ, ∀ δ : ℕ, δ ≤ n/(10000*(k+1)) →
        Function.Injective (tupleMarker (k:=k) n) ∧
        (∀ i : Fin k, 2*r < tupleMarker n i ∧ 5*r+δ < tupleMarker n i ∧
          tupleMarker n i < m/3) ∧
        (∑ i : Fin k, tupleMarker n i) ≤ m ∧ r+4*δ ≤ d ∧
        DilatedBudget (ZMod 2) k n r d m δ (16*r) (4*r) (128*r^2) (5*r+δ)
          (m/3) a (vdcExpThreshold (4*k) a) ∧
        dilAxisError (ZMod 2) k d m δ (16*r) (4*r) (128*r^2) a ≤
          C*Real.exp (-c*Real.sqrt n) := by
  obtain ⟨c₀, hc₀, C₀, hC₀, hbase⟩ := witness_certificate_eventually k hk
  let K : ℝ := 2000*((k:ℝ)+1)
  have hK : 0 < K := by dsimp [K]; positivity
  let c₁ := min c₀ (1/K)
  have hc₁ : 0 < c₁ := lt_min hc₀ (by positivity)
  refine ⟨c₁/2,by positivity,C₀+12*k,by positivity,fun R => ?_⟩
  filter_upwards [hbase R, witnessRadius_eventually k (1000*(k+1)),
    absorb_polynomial (P:=1) hc₁] with n hb hradius habs
  let r := witnessRadius k n
  let d := (n+r)/2
  let m := n-d
  obtain ⟨hr,_,hsqrt,_,_,a,fb,herr⟩ := hb
  have hrbig : 1000*(k+1) ≤ r := hradius.1
  have hr0 : 0 < r := by omega
  have hs : 10000*(k+1)*r^2 ≤ n := hradius.2.1
  have hg : WitnessGeometry k n r d m :=
    witness_geometry hk hrbig hs (witnessRadius_parity k n)
  have hqr : (qK (ZMod 2):ℝ) = 2 := by simp [qK,ZMod.card]
  have hlow : (2:ℝ)^(-((4*r:ℕ):ℤ)) ≤ (m:ℝ)^(-(vdcExpThreshold (4*k) a:ℤ)) := by
    simpa only [hqr] using fb.J_err
  refine ⟨Nat.le_of_lt hr,hsqrt,a,fun δ hδ => ?_⟩
  obtain ⟨hinj,hmarks,hsum,hmargin,hleft,budget⟩ := tuple_budget hk hg hrbig hs hδ rfl hlow
  refine ⟨hinj,hmarks,hsum,hmargin,budget,?_⟩
  have hsnn := Real.sqrt_nonneg (n:ℝ)
  have hsm : c₁ ≤ c₀ := min_le_left _ _
  have hs1 : c₁*Real.sqrt n ≤ r := by
    change Real.sqrt n ≤ K*r at hsqrt
    have h := mul_le_mul (show c₁ ≤ 1/K from min_le_right ..) hsqrt hsnn (by positivity)
    field_simp [hK.ne'] at h
    exact h
  have expMono : Real.exp (-c₁*Real.sqrt n) ≤ Real.exp (-(c₁/2)*Real.sqrt n) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hc₁.le hsnn]
  have htail : (2:ℝ)^(-((d-δ:ℕ):ℝ)/2) ≤ Real.exp (-c₁*Real.sqrt n) := by
    have hmono := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
      (show -((d-δ:ℕ):ℝ)/2 ≤ -((16*r:ℕ):ℝ)/2 by
        have h : ((16*r:ℕ):ℝ) ≤ (d-δ:ℕ) := by exact_mod_cast hleft
        linarith)
    exact (hmono.trans (witness_tails r hr0).1).trans (Real.exp_le_exp.mpr (by linarith))
  have hδn : (δ:ℝ) ≤ n := by exact_mod_cast hδ.trans (Nat.div_le_self ..)
  have hextra : (δ:ℝ)*(2:ℝ)^(-((d-δ:ℕ):ℝ)/2) ≤ Real.exp (-(c₁/2)*Real.sqrt n) := by
    rw [pow_one] at habs
    exact (mul_le_mul hδn htail (by positivity) (Nat.cast_nonneg n)).trans habs
  have old : vdcPowConst (4*k) 1 (2*k) /(m:ℝ)^a + k * (12*(2:ℝ)^(-((16*r:ℕ):ℝ)/2) +
      (2:ℝ)^(-((128*r^2:ℕ):ℝ)/((4*r:ℕ):ℝ))*Real.exp (((4*r:ℕ):ℝ)*2)) ≤
      C₀*Real.exp (-(c₁/2)*Real.sqrt n) := by
    have hm : Real.exp (-c₀*Real.sqrt n) ≤ Real.exp (-c₁*Real.sqrt n) :=
      Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hsm hsnn])
    exact herr.trans (mul_le_mul_of_nonneg_left (hm.trans expMono) hC₀.le)
  unfold dilAxisError
  rw [hqr]
  nlinarith only [old, mul_le_mul_of_nonneg_left hextra (show 0 ≤ 12*(k:ℝ) by positivity)]

end SuperPolyChar2.Part39l
