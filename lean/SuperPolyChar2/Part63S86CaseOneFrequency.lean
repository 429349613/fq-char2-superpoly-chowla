import SuperPolyChar2.Part63S86CaseOneLocal
import SuperPolyChar2.Part63S86CaseTwoHeavyFrequency
namespace SuperPolyChar2.Part63.S86.CaseOne
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open SuperPolyChar2.Part63.S86CaseTwo
open SuperPolyChar2.Part52BinMoments SuperPolyChar2.Part52JointBinBound
open SuperPolyChar2.Part52BinnedEventPolynomial SuperPolyChar2.Part52JointEventPolynomial
open SuperPolyChar2.Part52InputBins SuperPolyChar2.Part52LocalDensity
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]


open SuperPolyChar2.Part63.EulerRelative
open SuperPolyChar2.Part47e
variable [CharP K 2]

def phase (n : ℕ) (t : ℝ) (P : K[X]) := freqWeight n t P.natDegree

def principalCost (K : Type*) [Field K] [Fintype K] : ℝ :=
  ((2:ℝ)^(qK K+99)*Real.exp (YExp:ℝ)) * (2*Real.exp 4) *
    9 * Real.exp 1 * (1+rate 4 1) * 1000 * 2000^YExp

def ratio (U : K[X]) : ℝ := size U / (residueUnitCount U:ℝ)

omit [CharP K 2] in
theorem principalCost_nonneg (K : Type*) [Field K] [Fintype K] :
    0 ≤ principalCost K := by unfold principalCost rate; positivity

omit [CharP K 2] in
theorem phase_low {n : ℕ} (hn : 0 < n) (t : ℝ) (P : K[X])
    (hp : P ∈ primeBand K 2 (freqCut n t)) : phase n t P ≤ 1 :=
  (freqWeight_small (by positivity : 0 < (n:ℝ)) (t:=t) (band_spec hp).2.2.2).trans (by norm_num)

theorem phase_principal {h U : K[X]} (h0 : h ≠ 0) (hadm : qK K = 2 → X*(X+1) ∣ h)
    (hum : U.Monic) {n : ℕ} (hn : 0 < n) (t : ℝ) :
    let z := freqCut n t
    let u := phase (K:=K) n t
    (n:ℝ) * (∑ M∈moduli (h*U) n z u, upperCoeff (h*U) z u M * density U M) ≤
      principalCost K * movingSingular h * (ratio U)^2 * (1+|t|)^(YExp+1) := by
  intro z u
  let A := (8:ℝ)*|t|/n
  let L := (z:ℝ)+1
  let Q := 1+|t|
  let σ := movingSingular h
  let C := (2:ℝ)^(qK K+99) * Real.exp (YExp:ℝ)
  let E := 2 * Real.exp 4 * (9*σ) * (ratio U)^2 * Real.exp 1 * (1+rate 4 1)
  have hL : 0 < L := by unfold L; positivity
  have hQ : 0 < Q := by unfold Q; positivity
  have hσ : 0 ≤ σ := (by norm_num : (0:ℝ) ≤ 1/9).trans (movingSingular_ge_ninth hadm)
  have hc : 0 ≤ C := by unfold C; positivity
  have he : 0 ≤ E := by unfold E rate; positivity
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hf := (le_div_iff₀ (by positivity : 0<(1000:ℝ)*(1+|t|))).mp
    (freqCut_fit (x:=n) (t:=t) (by positivity))
  have hz : 1000*z ≤ n := by
    have H := freqCut_degrees (δ:=1) (by norm_num) le_rfl n t t
    unfold z
    omega
  have hb : 2*A*z ≤ 1 := by
    unfold A z
    field_simp
    nlinarith only [hf, abs_nonneg t, show (0:ℝ)≤freqCut n t by positivity,
      mul_nonneg (abs_nonneg t) (show (0:ℝ)≤freqCut n t by positivity)]
  have hlin (P : K[X]) (_ : P ∈ primeBand K 2 z) : u P ≤ A*P.natDegree :=
    (freqWeight_le_linear (by positivity : 0 < (n:ℝ)) t P.natDegree).trans_eq
      (by unfold A; ring)
  have hlow : binModel (h*U) z u ≤ E/L := by
    apply (low_main h0 hadm hum (fun _ => freqWeight_nonneg _ _ _)
      (phase_low hn t) (by unfold A; positivity) hlin hb).trans_eq
    unfold E L ratio σ
    ring
  have hhigh : (∑ T ∈ highSets (h*U) n z, tagWeight T * ∏ P∈T,ν P) ≤
      C * (((n:ℝ)+1)/L)^YExp := by
    have ay : (YExp:ℝ) = tagCost := by
      simp only [YExp,tagCost,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    unfold C L
    rw [mul_assoc,←Real.rpow_natCast (((n:ℝ)+1)/((z:ℝ)+1)) YExp, ay]
    exact high_upper _ (by omega)
  have hY : (n:ℝ)/L ≤ 1000*Q := by
    rw [div_le_iff₀ hL]
    have H := (div_lt_iff₀ (by positivity : (0:ℝ)<1000*(1+|t|))).mp (freqCut_next n t)
    unfold Q L z
    linarith only [H]
  have cutY : ((n:ℝ)+1)/L ≤ 2000*Q := by
    have H := mul_le_mul_of_nonneg_left hY (show (0:ℝ)≤2 by norm_num)
    rw [←mul_div_assoc] at H
    exact (div_le_div_of_nonneg_right (by linarith only [hn']) hL.le).trans
      (H.trans_eq (by ring))
  have h' := mul_le_mul hY (pow_le_pow_left₀ (by positivity) cutY YExp)
    (by positivity) (by positivity)
  rw [principal_exact]
  apply (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hlow (high_nonneg (h*U) n z)).trans
      (mul_le_mul_of_nonneg_right hhigh (div_nonneg he hL.le))) (Nat.cast_nonneg n)).trans
  calc
    _ = C*E * ((n:ℝ)/L * (((n:ℝ)+1)/L)^YExp) := by ring
    _ ≤ C*E * (1000*Q * (2000*Q)^YExp) :=
      mul_le_mul_of_nonneg_left h' (mul_nonneg hc he)
    _ = _ := by
      rw [mul_pow,pow_succ (1+|t|)]
      unfold C E σ Q principalCost
      ring

end
end SuperPolyChar2.Part63.S86.CaseOne

#print axioms SuperPolyChar2.Part63.S86.CaseOne.principalCost_nonneg
#print axioms SuperPolyChar2.Part63.S86.CaseOne.phase_low
#print axioms SuperPolyChar2.Part63.S86.CaseOne.phase_principal