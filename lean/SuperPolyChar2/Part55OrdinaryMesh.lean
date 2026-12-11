import SuperPolyChar2.Part55ChenRemainingIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Uniform marked Riemann mesh with moving integer cutoffs -/
namespace SuperPolyChar2.Part55OrdinaryMesh
open Finset Filter MeasureTheory Set
open scoped Classical Topology Interval
noncomputable section

def mesh (n j : ℕ) : ℝ := (j:ℝ)/(n:ℝ)

def meshSum (f : ℝ → ℝ) (n l u : ℕ) : ℝ :=
  ∑ j∈Finset.Ico l u, f (mesh n j)/(n:ℝ)

private theorem integral_on_subinterval {f : ℝ → ℝ} {A B a b : ℝ}
    (cf : ContinuousOn f (Icc A B)) (ha : A≤a) (hab : a≤b) (hb : b≤B) :
    IntervalIntegrable f volume a b :=
  (cf.mono (by rw [uIcc_of_le hab]; exact Icc_subset_Icc ha hb)).intervalIntegrable

/-- Any continuous integrand on a fixed compact real interval has the
correct left Riemann mesh limit with actual moving integer endpoints. -/
theorem meshSum_tendsto (f : ℝ → ℝ) (l u : ℕ → ℕ) {A B a b : ℝ}
    (AB : A≤B) (cf : ContinuousOn f (Icc A B))
    (ha : a∈Icc A B) (hb : b∈Icc A B)
    (lt : Tendsto (fun n=>mesh n (l n)) atTop (𝓝 a))
    (ut : Tendsto (fun n=>mesh n (u n)) atTop (𝓝 b))
    (fit : ∀ᶠ n in atTop, l n≤u n ∧ A≤mesh n (l n) ∧ mesh n (u n)≤B) :
    Tendsto (fun n=>meshSum f n (l n) (u n)) atTop (𝓝 (∫ x in a..b, f x)) := by
  let I (n : ℕ) := ∫ x in mesh n (l n)..mesh n (u n), f x
  let prim (t : ℝ) := ∫ x in A..t, f x
  have pc : ContinuousOn prim (Icc A B) := by
    have H := intervalIntegral.continuousOn_primitive_interval'
      (integral_on_subinterval cf le_rfl AB le_rfl) (left_mem_uIcc : A∈uIcc A B)
    simpa [prim,uIcc_of_le AB] using H
  have ends : ∀ᶠ n in atTop, mesh n (l n)∈Icc A B ∧ mesh n (u n)∈Icc A B := by
    filter_upwards [fit] with n hf
    have z : mesh n (l n)≤mesh n (u n) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hf.1) (by positivity)
    exact ⟨⟨hf.2.1,z.trans hf.2.2⟩,⟨hf.2.1.trans z,hf.2.2⟩⟩
  have Il : Tendsto I atTop (𝓝 (∫ x in a..b, f x)) := by
    have pL : Tendsto prim (𝓝[Icc A B] a) (𝓝 (prim a)) := pc a ha
    have pU : Tendsto prim (𝓝[Icc A B] b) (𝓝 (prim b)) := pc b hb
    have tL := pL.comp (tendsto_nhdsWithin_iff.mpr ⟨lt,ends.mono (fun _ h=>h.1)⟩)
    have tU := pU.comp (tendsto_nhdsWithin_iff.mpr ⟨ut,ends.mono (fun _ h=>h.2)⟩)
    have T := tU.sub tL
    have E : prim b-prim a=∫ x in a..b, f x :=
      intervalIntegral.integral_interval_sub_left
        (integral_on_subinterval cf le_rfl hb.1 hb.2)
        (integral_on_subinterval cf le_rfl ha.1 ha.2)
    change Tendsto (fun n=>prim (mesh n (u n))-prim (mesh n (l n))) atTop (𝓝 (prim b-prim a)) at T
    rw [E] at T
    apply T.congr'
    filter_upwards [ends] with n he
    exact intervalIntegral.integral_interval_sub_left
      (integral_on_subinterval cf le_rfl he.2.1 he.2.2)
      (integral_on_subinterval cf le_rfl he.1.1 he.1.2)
  have err : Tendsto (fun n=>meshSum f n (l n) (u n)-I n) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    let ε' := ε/(1+(B-A))
    have pp : 0<ε' := div_pos ep (by linarith)
    have H := (Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous cf)) ε' pp
    obtain ⟨δ,δp,hδ⟩ := H
    have inv0 : Tendsto (fun n : ℕ => (1:ℝ)/(n:ℝ)) atTop (𝓝 0) := by
      have inv0' : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 (0:ℝ)) := tendsto_inv_atTop_zero
      exact (inv0'.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).congr
        (fun _ => (one_div _).symm)
    filter_upwards [fit,inv0.eventually_lt_const δp,eventually_gt_atTop (0:ℕ)] with n fs dn np
    have nr : 0<(n:ℝ) := by exact_mod_cast np
    let t := mesh n
    have tm : Monotone t := fun v w h=>div_le_div_of_nonneg_right (by exact_mod_cast h) nr.le
    have len (j : ℕ) : t (j+1)-t j=1/(n:ℝ) := by
      dsimp [t,mesh]; rw [Nat.cast_add,Nat.cast_one,←sub_div]; ring
    have fcells (j : ℕ) (hj : j∈Finset.Ico (l n) (u n)) :
        IntervalIntegrable f volume (t j) (t (j+1)) := by
      obtain ⟨jl,ju⟩ := Finset.mem_Ico.mp hj
      exact integral_on_subinterval cf (fs.2.1.trans (tm jl)) (tm (Nat.le_succ _))
        ((tm (by omega)).trans fs.2.2)
    have csum : (∑ j∈Finset.Ico (l n) (u n), ∫ x in t j..t (j+1), f x)=I n :=
      intervalIntegral.sum_integral_adjacent_intervals_Ico fs.1 (fun j hj=>fcells j (Finset.mem_Ico.mpr hj))
    rw [Real.dist_eq,sub_zero]
    unfold meshSum
    rw [←csum,←sum_sub_distrib,←Real.norm_eq_abs]
    have errCell (j : ℕ) (hj : j∈Finset.Ico (l n) (u n)) :
        ‖f (t j)/(n:ℝ) - ∫ x in t j..t (j+1), f x‖ ≤ ε'/(n:ℝ) := by
      obtain ⟨jl,ju⟩ := Finset.mem_Ico.mp hj
      have lo : A≤t j := fs.2.1.trans (tm jl)
      have hi : t (j+1)≤B := (tm (by omega)).trans fs.2.2
      have mono := tm (Nat.le_succ j)
      have calc0 : f (t j)/(n:ℝ) - ∫ x in t j..t (j+1), f x =
          ∫ x in t j..t (j+1), f (t j)-f x := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const (fcells j hj),
          intervalIntegral.integral_const,len,smul_eq_mul]
        ring
      rw [calc0]
      have M := intervalIntegral.norm_integral_le_of_norm_le_const
        (f:=fun x => f (t j)-f x) (a:=t j) (b:=t (j+1)) (C:=ε') (fun x hx => by
          rw [uIoc_of_le mono] at hx
          have f0 : t j∈Icc A B := ⟨lo,mono.trans hi⟩
          have f1 : x∈Icc A B := ⟨lo.trans hx.1.le,hx.2.trans hi⟩
          have dd : dist (t j) x < δ := by
            rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hx.1.le)]
            calc _ ≤ t (j+1)-t j := by linarith [hx.2]
                 _ = _ := len j
                 _ < δ := dn
          have Y := (hδ (t j) f0 x f1 dd).le
          simpa only [Real.dist_eq,Real.norm_eq_abs] using Y)
      rw [abs_of_nonneg (sub_nonneg.mpr mono),len,mul_one_div] at M
      exact M
    calc
      _ ≤ ∑ j∈Finset.Ico (l n) (u n), ‖f (t j)/(n:ℝ)-∫ x in t j..t (j+1),f x‖ := norm_sum_le _ _
      _ ≤ ∑ _j∈Finset.Ico (l n) (u n), ε'/(n:ℝ) := sum_le_sum errCell
      _ = ε'*(t (u n)-t (l n)) := by
        rw [sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.cast_sub fs.1]
        dsimp [t,mesh]
        ring
      _ ≤ ε'*(B-A) := mul_le_mul_of_nonneg_left (by linarith [fs.2.1,fs.2.2]) pp.le
      _ < ε := by
        unfold ε'
        have d : 0<1+(B-A) := by linarith
        rw [div_mul_eq_mul_div]
        exact (div_lt_iff₀ d).mpr (by nlinarith only [ep])
  have H := err.add Il
  simpa only [sub_add_cancel,zero_add] using H

end
end SuperPolyChar2.Part55OrdinaryMesh
#print axioms SuperPolyChar2.Part55OrdinaryMesh.meshSum_tendsto
