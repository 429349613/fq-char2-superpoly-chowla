import SuperPolyChar2.Part55OrdinaryActualTables
import SuperPolyChar2.Part46m2PrimeNormalization

/-! # Actual polynomial prime-degree measure in ordinary sieve kernels -/
namespace SuperPolyChar2.Part55OrdinaryDegreeMeasure

open Filter Finset Polynomial Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part47e Part48e Part55SwitchSieveAssembly
open scoped Topology Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
set_option linter.unusedSectionVars false

noncomputable def densityMass (K : Type*) [Field K] [Fintype K] (d : ℕ) : ℝ :=
  ∑ p ∈ monicIrredFinsetK K d, localDensity p

theorem prime_local_density {d : ℕ} {p : K[X]} (hp : p ∈ monicIrredFinsetK K d) :
    localDensity p = ((qK K:ℝ)^d - 1)⁻¹ := by
  obtain ⟨pm,pi,pd⟩ := mem_monicIrredFinsetK_iff.mp hp
  have d0 : 0<d := pd ▸ pi.natDegree_pos
  have q1 : 1<qK K := Fintype.one_lt_card
  have qd : 1≤qK K^d := Nat.one_le_pow _ _ (by omega)
  have E := totient_prime_power pm pi (show (0:ℕ)<1 by decide)
  simp only [pow_one,one_mul,Nat.sub_self,pow_zero,pd] at E
  unfold localDensity
  rw [E,Nat.cast_sub qd,Nat.cast_pow,Nat.cast_one]

theorem density_mass_eq (d : ℕ) :
    densityMass K d = (Iq K d:ℝ)/((qK K:ℝ)^d - 1) := by
  unfold densityMass
  rw [sum_congr rfl (fun _ p => prime_local_density p),sum_const,nsmul_eq_mul,div_eq_mul_inv]
  rfl

/-- The d-th coefficient in the local reduced-class prime measure is
asymptotic to 1/d, with no integer PNT or RH input. -/
theorem scaled_mass_tends :
    Tendsto (fun d : ℕ => (d:ℝ)*densityMass K d) atTop (𝓝 1) := by
  let q : ℝ := qK K
  have q1 : 1<q := by dsimp [q,qK]; exact_mod_cast (Fintype.one_lt_card : 1<Fintype.card K)
  have qp := zero_lt_one.trans q1
  have E := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr qp.le) (inv_lt_one_of_one_lt₀ q1)
  have den : Tendsto (fun d : ℕ => 1-(q⁻¹)^d) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x:=(1:ℝ))).sub E
  have L := (Part46m2.prime_ratio_one K).div den one_ne_zero
  rw [div_one] at L
  apply L.congr'
  filter_upwards [eventually_ge_atTop 1] with d d1
  simp only [density_mass_eq,inv_pow]
  rw [←mul_div_assoc]
  have A : q^d≠0 := pow_ne_zero _ qp.ne'
  have B : q^d-1≠0 := (sub_pos.mpr (one_lt_pow₀ q1 (by omega : d≠0))).ne'
  change ((d:ℝ)*Iq K d / q^d)/(1-(q^d)⁻¹)=((d:ℝ)*Iq K d)/(q^d-1)
  have C : 1-(q^d)⁻¹≠0 := by
    exact sub_ne_zero.mpr (inv_lt_one_of_one_lt₀ (one_lt_pow₀ q1 (by omega : d≠0))).ne'
  field_simp

/-- Uniform error envelope for an arbitrary finite degree-window sum;
the row function may vary with n. -/
theorem replace_density (ε : ℝ) (ep : 0<ε) :
    ∃ N : ℕ, ∀ S : Finset ℕ, (∀ d ∈ S, N≤d) → ∀ w : ℕ→ℝ,
      |(∑ d ∈ S, w d*densityMass K d) - (∑ d ∈ S, w d/d)| ≤
        ε * ∑ d ∈ S, |w d|/d := by
  have h := (Metric.tendsto_atTop.mp (scaled_mass_tends (K:=K))) ε ep
  obtain ⟨N,Nv⟩ := h
  refine ⟨max 1 N,?_⟩
  intro S sh w
  rw [←sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)
  have M := sh d hd
  have d1 : 1≤d := (le_max_left 1 N).trans M
  have hp : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
  have V := Nv d ((le_max_right 1 N).trans M)
  rw [Real.dist_eq] at V
  have E : w d*densityMass K d-w d/d = (w d/d)*((d:ℝ)*densityMass K d-1) := by
    field_simp [hp.ne']
  rw [E,abs_mul,abs_div,abs_of_pos hp,mul_comm ε]
  exact mul_le_mul_of_nonneg_left V.le (by positivity)

end SuperPolyChar2.Part55OrdinaryDegreeMeasure

#print axioms SuperPolyChar2.Part55OrdinaryDegreeMeasure.scaled_mass_tends
#print axioms SuperPolyChar2.Part55OrdinaryDegreeMeasure.replace_density
