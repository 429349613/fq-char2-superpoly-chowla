import SuperPolyChar2.Part53U3BinMain
import SuperPolyChar2.Part53MovingBoxes
import SuperPolyChar2.Part53PrimePowerBox

/-! # Uniform principal box asymptotics at a moving strict one-third cutoff -/
namespace SuperPolyChar2.Part53U3MovingMain
open Finset Filter Polynomial
open Part53U3BinMain Part53FixedRoughBinPrime Part53RoughU3Constants
open Part53RaySeries Part53RayPolynomial Part53HayesBinary
open scoped Classical Topology
noncomputable section

abbrev B := ZMod 2

section Fixed
variable {M : B[X]} {k : ℕ}
variable [Fintype (AdjoinRoot M)] [Fintype (Ray M k)]
variable [Fintype (MulChar (Ray M k) ℂ)]

/-- Local arithmetic unit-pair factor, including the number of top-digit lifts.
For a prime-power product its numerator is evaluated by
`Part53PrimePowerBox.primePower_absolute_pair_count`. -/
def localFactor (c : AdjoinRoot M × Digits k) : ℝ :=
  (((univ : Finset (AdjoinRoot M × Digits k)).filter
      (fun a => IsUnit a.1 ∧ IsUnit (a.1+c.1))).card : ℝ) /
    (Fintype.card (Ray M k) : ℝ)^2

def error (c : AdjoinRoot M × Digits k) (s : Population) (n : ℕ) : ℝ :=
  ((n : ℝ)/(2 : ℝ)^n)^2 * actualPairBin c s n -
    localFactor c * (psgn s + Real.log 2)

theorem error_zero (hm : M.Monic) (c : AdjoinRoot M × Digits k) (s : Population) :
    Tendsto (error c s) atTop (𝓝 0) := by
  have H := actual_pair_bin_limit hm c s
  have E : localFactor c * (psgn s + Real.log 2) =
      (((univ : Finset (AdjoinRoot M × Digits k)).filter
        (fun a => IsUnit a.1 ∧ IsUnit (a.1+c.1))).card : ℝ) *
        ((1/(Fintype.card (Ray M k) : ℝ)) *
          ((psgn s + Real.log 2)/(Fintype.card (Ray M k) : ℝ))) := by
    unfold localFactor
    ring
  rw [← E] at H
  unfold error
  simpa only [sub_self] using H.sub (tendsto_const_nhds (x := localFactor c * (psgn s + Real.log 2)))

end Fixed

section PrimePowers
open Char2Chowla.Part27a1

/-- The principal factor uses the actual prime-power CRT pair count, not a
squarefree approximation, even when a low conductor needs repeated primes. -/
theorem localFactor_primePower {I : Type*} [Fintype I]
    (P : I → B[X]) (m : I → ℕ) (pm : ∀ i, (P i).Monic)
    (cop : Pairwise (Function.onFun IsCoprime P))
    [∀ i, Fact (Irreducible (P i))]
    [∀ i, Fintype (AdjoinRoot (P i))]
    [∀ i, Fintype (AdjoinRoot ((P i)^(m i+1)))]
    [Fintype (AdjoinRoot (∏ i, (P i)^(m i+1)))]
    (k : ℕ) [Fintype (Ray (∏ i, (P i)^(m i+1)) k)]
    (c : AdjoinRoot (∏ i, (P i)^(m i+1)) × Digits k) :
    let cp : Pairwise (Function.onFun IsCoprime (fun i : I => (P i)^(m i+1))) :=
      fun _ _ ne => (cop ne).pow
    let hbar (i : I) :=
      Part53PrimePowerBox.primePowerReduce (P i) (m i)
        (Part53AbsoluteRayBins.crtProduct (fun j => (P j)^(m j+1)) cp c.1 i)
    localFactor c =
      ((qK B^k * ∏ i, (qK B^(P i).natDegree - if hbar i=0 then 1 else 2) *
        qK B^(m i*(P i).natDegree) : ℕ) : ℝ) /
        (Fintype.card (Ray (∏ i, (P i)^(m i+1)) k) : ℝ)^2 := by
  dsimp only
  unfold localFactor
  rw [Part53PrimePowerBox.primePower_absolute_pair_count P m pm cop k c.1]

end PrimePowers

section Moving
variable (W : ℕ → B[X])
variable [∀ k, Fintype (AdjoinRoot (W k))] [∀ k, Fintype (Ray (W k) k)]
variable [∀ k, Fintype (MulChar (Ray (W k) k) ℂ)]

/-- Sum of absolute errors over every actual arithmetic box and all three
populations. Optional nonnegative fixed-window weights allow normalizing
the boxes or budgeting their total errors before the diagonal is chosen. -/
def totalError (weight : ℕ → ℝ) (k n : ℕ) : ℝ :=
  weight k * ∑ c : AdjoinRoot (W k) × Digits k,
    (|error c .rough n| + |error c .moebius n| + |error c .liouville n|)

theorem totalError_zero (hm : ∀ k, (W k).Monic) (weight : ℕ → ℝ) (k : ℕ) :
    Tendsto (totalError W weight k) atTop (𝓝 0) := by
  have H (c : AdjoinRoot (W k) × Digits k) (s : Population) :
      Tendsto (fun n => |error c s n|) atTop (𝓝 0) := by
    simpa only [abs_zero] using (error_zero (hm k) c s).abs
  have G := tendsto_finsetSum univ (fun c (_ : c ∈ univ) =>
    ((H c .rough).add (H c .moebius)).add (H c .liouville))
  unfold totalError
  simpa only [add_zero, sum_const_zero, mul_zero] using G.const_mul (weight k)

/-- The actual normalized pair masses admit a weighted, simultaneous
all-box principal approximation along a monotone slow cutoff. No estimate
of the variation of individual shifts within an arithmetic box is used. -/
theorem actual_moving_box_main (hm : ∀ k, (W k).Monic)
    (cap : ℕ → ℕ) (caplim : Tendsto cap atTop atTop) (weight : ℕ → ℝ)
    (extra : ℕ → ℕ → Prop) (hextra : ∀ k, ∀ᶠ n in atTop, extra k n) :
    ∃ w : ℕ → ℕ, Monotone w ∧ Tendsto w atTop atTop ∧
      (∀ᶠ n in atTop, (W (w n)).natDegree + w n ≤ n ∧
        w n ≤ cap n ∧ extra (w n) n) ∧
      Tendsto (fun n => totalError W weight (w n) n) atTop (𝓝 0) := by
  exact Part53MovingBoxes.moving_box_diagonal (fun k => (W k).natDegree)
    cap caplim (totalError W weight) (totalError_zero W hm weight) extra hextra

omit [∀ k, Fintype (MulChar (Ray (W k) k) ℂ)] in
theorem uniform_box_error_le (weight : ℕ → ℝ) (k n : ℕ) (hw : 0 ≤ weight k)
    (c : AdjoinRoot (W k) × Digits k) (s : Population) :
    weight k * |error c s n| ≤ totalError W weight k n := by
  apply mul_le_mul_of_nonneg_left _ hw
  calc
    |error c s n| ≤ |error c .rough n| + |error c .moebius n| +
        |error c .liouville n| := by
      cases s <;> linarith [abs_nonneg (error c .rough n),
        abs_nonneg (error c .moebius n), abs_nonneg (error c .liouville n)]
    _ ≤ _ := Finset.single_le_sum
      (f := fun d => |error d .rough n| + |error d .moebius n| + |error d .liouville n|)
      (fun d _ => add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _))
      (Finset.mem_univ c)

/-- For example, a box normalization of at most `weight k` may be
chosen after the diagonal, and may vary from one box to another. -/
theorem actual_moving_box_uniform (hm : ∀ k, (W k).Monic)
    (cap : ℕ → ℕ) (caplim : Tendsto cap atTop atTop) (weight : ℕ → ℝ)
    (hw : ∀ k, 0 ≤ weight k)
    (extra : ℕ → ℕ → Prop) (hextra : ∀ k, ∀ᶠ n in atTop, extra k n) :
    ∃ w : ℕ → ℕ, Monotone w ∧ Tendsto w atTop atTop ∧
      (∀ᶠ n in atTop, (W (w n)).natDegree + w n ≤ n ∧
        w n ≤ cap n ∧ extra (w n) n) ∧
      (∀ e > (0 : ℝ), ∀ᶠ n in atTop, ∀
        (c : AdjoinRoot (W (w n)) × Digits (w n)) (s : Population),
          weight (w n) * |error c s n| < e) := by
  obtain ⟨w, hm', hd, hf, ht⟩ := actual_moving_box_main W hm cap caplim weight extra hextra
  refine ⟨w, hm', hd, hf, fun e he => ?_⟩
  filter_upwards [(Metric.tendsto_nhds.mp ht) e he] with n hn c s
  rw [Real.dist_eq, sub_zero] at hn
  exact ((uniform_box_error_le W weight (w n) n (hw (w n)) c s).trans
    (le_abs_self _)).trans_lt hn

end Moving
end
end SuperPolyChar2.Part53U3MovingMain

#print axioms SuperPolyChar2.Part53U3MovingMain.actual_moving_box_main

#print axioms SuperPolyChar2.Part53U3MovingMain.localFactor_primePower

#print axioms SuperPolyChar2.Part53U3MovingMain.actual_moving_box_uniform

