import SuperPolyChar2.Part53ActualExceptionBudget
import SuperPolyChar2.Part53MinorVarianceAsymptotic
import SuperPolyChar2.Part53LogScheduleAsymptotic
import SuperPolyChar2.Part53UniversalScreen

/-! # Full binary off-box variance at the actual strict u=3 cutoff -/
namespace SuperPolyChar2.Part53U3FullVariance
open Polynomial Finset Filter
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part53HayesBinary Part53MixedActualAssembly Part53ArithmeticBoxes
open Part53FixedRoughBinPrime Part53MinorVarianceAsymptotic Part53LogSchedule
open Part53BoxParseval Part53AdditiveMinorArc Part53U3BandVariance
open scoped Classical Topology
noncomputable section

abbrev F := ZMod 2

theorem roughProfile_abs_le_one (s : Population) (n : ℕ) (x : Digits n) :
    |roughProfile s n x|≤1 := by
  unfold roughProfile
  split
  · cases s
    · norm_num [profileSign]
    · change |(muK (monicOf x).val:ℝ)|≤1
      exact_mod_cast abs_muK_le_one (monicOf x).val
    · have P := (monicOf x).property.1.ne_zero
      have L : |lambdaK (monicOf x).val|≤1 := by
        simp [lambdaK,P,abs_pow]
      change |(lambdaK (monicOf x).val:ℝ)|≤1
      exact_mod_cast L
  · norm_num

theorem actual_binary_offbox_variance (w : ℕ → ℕ) (wn : ∀ n, w n≤n)
    (wl : Tendsto w atTop atTop) (s : Population) :
    let H (n : ℕ) := (boxMap (Part53UniversalScreen.W F (w n)) (wn n)).ker
    Tendsto (fun n : ℕ => (n:ℝ)^4*((∑ h,
      (correlation (primeProfile n) (roughProfile s n) h -
        average (H n) (correlation (primeProfile n) (roughProfile s n)) h)^2) /
        (Fintype.card (Digits n):ℝ))) atTop (𝓝 0) := by
  dsimp only
  let W (n : ℕ) := Part53UniversalScreen.W F (w n)
  let H (n : ℕ) := (boxMap (W n) (wn n)).ker
  let S (n : ℕ) := rayPart (rankCut n) ((univ : Finset (Digits n)) \ retained (H n))
  have dc : ∀ᶠ (n : ℕ) in atTop, window n<cut n := window_rough_cut
  have cut : ∀ᶠ (n : ℕ) in atTop, ∀ M : F[X], M.Monic → M.natDegree≤w n → M∣W n :=
    Eventually.of_forall (fun _ _ hm d => Part53UniversalScreen.dvd_W F hm d)
  have off : ∀ᶠ (n : ℕ) in atTop, ∀ i∈S n,i∉retained (H n) :=
    Eventually.of_forall (fun n i hi => (mem_sdiff.mp (mem_rayPart.mp hi).1).2)
  have bounded : ∀ᶠ (n : ℕ) in atTop, ∀ i∈S n,
      ∃ m : Mode n i, m.k≤n ∧ m.M.natDegree+m.k≤window n := by
    apply Eventually.of_forall
    intro n i hi
    obtain ⟨N,a,k,kn,Nm,ua,bound,b,expansion⟩ := (mem_rayPart.mp hi).2
    exact ⟨⟨k,N,Nm,a,b,expansion⟩,kn,bound⟩
  have q := Part53ActualExceptionBudget.actual_mixed_offbox_variance window w 48 S s W wn
    wl (Eventually.of_forall window_pos) window_sqrt window_poly dc cut off bounded
  have ray := q.congr (fun n => by rw [mixedVariance_eq])
  exact scaled_variance_of_ray H (roughProfile s) (roughProfile_abs_le_one s) ray

end
end SuperPolyChar2.Part53U3FullVariance
#print axioms SuperPolyChar2.Part53U3FullVariance.actual_binary_offbox_variance
