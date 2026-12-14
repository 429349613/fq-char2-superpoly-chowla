import SuperPolyChar2.Part64AxisTwoEndpointArithmetic
import SuperPolyChar2.Part64AxisTwoDiagMoment
import SuperPolyChar2.Part64BrunAxisTwoPreprocessed

/-! End-to-end actual signed Orientation 2, with no extra analytic input. -/
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part32a Part34 Part46f SuperPolyChar2.Part63
open scoped Classical Topology
noncomputable section
attribute [local instance] fintypeMonicDegK fintypeDegreeLTK
set_option maxHeartbeats 1700000

/-- Actual second long axis for monic summands of degrees N and N+1.
The fixed-M variance is evaluated before the auxiliary prime is dropped;
the signed pairs and α-rows subsequently use only the given target H. -/
theorem goldbach_axis_two_inner_actual (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    GoldbachAxisTwoInner K := by
  intro δ hδ J hJ B
  let B' := B+2
  let p := axisTwoClipPower B' 2
  let E := (2^24-1 : ℕ)
  let L₀ := 2*(B+p)+2
  let A := 2*axisTwoPreprocessExp 2+2*B'+1
  obtain ⟨η,C₀,hη,hC₀,Sc⟩ := axisTwo_joint_schedule (K:=K) δ hδ hJ 2 A L₀
  have diagPay := axisTwo_diag_power_absorb K (qK K:ℝ) (6*J+2*E) L₀
  obtain ⟨Q₀,hQ₀⟩ := exists_nat_ge ((qK K:ℝ)*C₀)
  refine ⟨η,1,hη,?_⟩
  filter_upwards [Sc,diagPay,eventually_ge_atTop Q₀,eventually_ge_atTop (qK K),
    eventually_ge_atTop 4,
    eventually_ge_atTop (2^(2*(2*axisTwoPreprocessExp 2+2*B'+2)+1))] with
      N ready pay nQ nq n4 nlarge
  intro H hh d e z hg hw he hde hz α β L ξ hW
  obtain ⟨ρ,r,k,m,hr,ha,hm,hk,hρ,wcap,cross⟩ := ready e d z hg hw he hz
  let S := axisTwoRetainedDegrees N d e
  let a := N-e-d
  have hfit : ∀ b∈S,2*b+d+1 ≤ e := fun _ hb => (axisTwo_retained_fit hb).1
  have hcap := axisTwo_density_on_kept ρ S n4 (by omega : e ≤ N) hρ
  have off : axisTwoOffDiagonal ρ S e d a r β (compactAxisShortTag L ξ) H ≤ 1/(N:ℝ)^L₀ :=
    cross H β L ξ hh hW.2.1 hW.2.2.1 hW.2.2.2
  have diag : axisTwoDiagonal ρ S e d a r β (compactAxisShortTag L ξ) H ≤ 1/(N:ℝ)^L₀ := by
    refine axisTwo_diag_of_actual_moment ρ β (compactAxisShortTag L ξ) H (by omega) hr hg L₀ E pay ?_
    intro π hπ
    exact axisTwo_diag_moment ρ S α β L ξ ha (fun _ hb => by have := hfit _ hb; omega)
      (by omega) hk (fun i => (hρ i).1) hh hπ hW hcap
  have Werr : ‖axisTwoSourceSum (N+1) H d e α β (compactAxisShortTag L ξ)/(qK K:ℂ)^N-
      axisTwoSignedW ρ S d e a r (compactAxisAlphaClip N p α) β (compactAxisShortTag L ξ) H‖*
        (N:ℝ)^B' ≤ 3 := by
    -- The true-row insertion proves this exact inequality before Cauchy on the classes.
    refine axisTwo_source_preprocessed hh.monic hh.natDegree_eq hde (by omega) nq hg
      ρ r 2 B' hC₀.le (hQ₀.trans (by exact_mod_cast nQ)) nlarge α β L ξ
      hW.1 hW.2.1 (fun D T hT => (hW.2.2.1 D T hT).1) hW.2.2.2 ?_
    intro M hM hMH
    obtain ⟨sm,qm,sqf,eqM⟩ := sqPartK_props M.property.1
    have hb : (sqPartK M.val).natDegree ≤ (Nat.clog 2 N)^2 :=
      (axisTwo_retained_fit (mem_filter.mp hM).2).2
    have hn := congrArg natDegree eqM
    rw [(sm.pow 2).natDegree_mul qm,natDegree_pow,M.property.2] at hn
    have hc : IsCoprime ((sqPartK M.val)^2*sqfCoreK M.val) H := eqM ▸ hMH
    have qn : (sqfCoreK M.val).natDegree+2*(sqPartK M.val).natDegree=e := by omega
    have z := (wcap _ _ _ sm qm sqf hc hh.monic hh.natDegree_eq qn hb).2
    rw [←pow_add,show a+d=N-e by omega] at z
    exact z
  exact axisTwo_real_complete_of_bounds ρ S r d e a N p B α β (compactAxisShortTag L ξ) H n4 hfit hr
    (axisTwo_error_scale (by omega) _ Werr) diag off

theorem goldbach_brun_two_actual (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    GoldbachBrunTwoPower K :=
  goldbach_twoPower_from_inner (goldbach_axis_two_inner_actual K)

end
end SuperPolyChar2.Part64
#print axioms SuperPolyChar2.Part64.goldbach_axis_two_inner_actual
#print axioms SuperPolyChar2.Part64.goldbach_brun_two_actual
