import SuperPolyChar2.Part46l4KornblumCharacter
import SuperPolyChar2.Part52RootGapArithmetic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The purely fixed characters beat any inverse polynomial scale -/
namespace SuperPolyChar2.Part52PureFixedTwist
open Polynomial Filter Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part47c Part46l Part52RootGapArithmetic
open scoped Classical Topology
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 1200000 in
theorem fixed_twist_rapid (A : ℕ) {g : K[X]} (gm : g.Monic)
    (ψ : PolynomialCharacter g) (hnp : ¬ψ.IsPrincipal) :
    Tendsto (fun n =>
      ‖∑ P∈monicIrredFinsetK K n,ψ.value P‖/(qK K:ℝ)^n*(n:ℝ)^A)
      atTop (𝓝 0) := by
  obtain ⟨d,α,fac,tr⟩ := Part47i.exists_reciprocal_traces gm ψ hnp
  have strict := strict_reciprocal_roots gm ψ hnp α fac
  let q : ℝ := qK K
  have qp : 0<q := qK_cast_pos (K:=K)
  have q1 : 1<q := by dsimp [q]; linarith [qK_cast_ge_two (K:=K)]
  let r := Real.sqrt q/q
  have r0 : 0≤r := div_nonneg (Real.sqrt_nonneg _) qp.le
  have r1 : r<1 := (div_lt_one qp).mpr ((Real.sqrt_lt' qp).mpr (by nlinarith))
  let V (n : ℕ) := (∑ i, (n:ℝ)^A*(‖α i‖/q)^n)+(n:ℝ)^(A+1)*r^n
  have VV (i : Fin d) : Tendsto (fun n : ℕ => (n:ℝ)^A*(‖α i‖/q)^n) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one A (div_nonneg (norm_nonneg _) qp.le)
      ((div_lt_one qp).mpr (strict i))
  have hV : Tendsto V atTop (𝓝 0) := by
    simpa only [sum_const_zero,zero_add] using
      (tendsto_finsetSum univ (fun i _ => VV i)).add
        (tendsto_pow_const_mul_const_pow_of_lt_one (A+1) r0 r1)
  apply squeeze_zero' (Eventually.of_forall fun n => by positivity) _ hV
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n nn
  let S := ∑ P∈monicIrredFinsetK K n, ψ.value P
  have E := prime_power_error ψ (show 0<n by omega)
  have H : (n:ℝ)*‖S‖ ≤ (∑ i, ‖α i‖^n)+(n:ℝ)*(Real.sqrt q)^n := by
    have er : ‖ψ.eulerTrace n‖ ≤ ∑ i, ‖α i‖^n := by
      rw [tr n (show 0<n by omega),norm_neg]
      simpa only [norm_pow] using (norm_sum_le (univ : Finset (Fin d)) (fun i => (α i)^n))
    have HH := norm_sub_le (ψ.eulerTrace n) (ψ.eulerTrace n-(n:ℂ)*S)
    rw [sub_sub_cancel,norm_mul,Complex.norm_natCast] at HH
    exact HH.trans (add_le_add er E)
  have hS : ‖S‖≤(n:ℝ)*‖S‖ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (show (1:ℝ)≤n by exact_mod_cast nn) (norm_nonneg _)
  change ‖S‖/q^n*(n:ℝ)^A≤V n
  apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hS.trans H)
    (pow_nonneg qp.le _)) (by positivity)).trans_eq
  unfold V r
  simp only [pow_succ,div_pow,add_div,sum_div,add_mul,mul_div_assoc,sum_mul]
  ring_nf
  congr 1
  exact sum_congr rfl (fun _ _ => by ring)

end SuperPolyChar2.Part52PureFixedTwist
#print axioms SuperPolyChar2.Part52PureFixedTwist.fixed_twist_rapid
