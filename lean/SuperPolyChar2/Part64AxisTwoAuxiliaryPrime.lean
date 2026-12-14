
import SuperPolyChar2.Part64AxisTwoAlgebra
import SuperPolyChar2.Part63S94Ch2Smooth
import SuperPolyChar2.Part63MovingPrimePower
import SuperPolyChar2.Part63CompactAxisCovariance
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# A fixed lower-degree lift for the pre-grouping Bessel average

The prime lift is chosen once per long modulus M. It stays fixed over
every short modulus D in the joint Bessel sum. It is used only for that
nonnegative sum, never for the subsequent signed inter-M argument.
-/
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part46f Part46h1 Part53AdditiveVaughanArithmetic SuperPolyChar2.Part63
open scoped Classical Topology
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK
set_option maxHeartbeats 650000

omit [CharP K 2] in
theorem axisTwo_unit_card_le {M : K[X]} (mm : M.Monic) :
    Nat.card (AdjoinRoot M)ˣ ≤ qK K^M.natDegree := by
  let _ : Fintype (AdjoinRoot M) := Part46l4.residueFintype mm
  have coe : Function.Injective (fun u : (AdjoinRoot M)ˣ => (u : AdjoinRoot M)) := Units.val_injective
  have n := Nat.card_le_card_of_injective _ coe
  have E := Nat.card_congr (AdjoinRoot.powerBasisAux' mm).equivFun.toEquiv
  calc
    _ ≤ Nat.card (AdjoinRoot M) := n
    _ = Nat.card (Fin M.natDegree → K) := E
    _ = _ := by rw [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin];rfl

theorem axisTwo_Iq_pos {p : ℕ} (hp : 0<p) : 0<(Iq K p:ℝ) := by
  have hi := Iq_lower_bound (K:=K) hp
  have hq : 0<qK K^p := pow_pos Fintype.card_pos _
  exact_mod_cast Nat.pos_of_ne_zero (fun he : Iq K p=0 => by
    rw [he,Nat.mul_zero,Nat.mul_zero] at hi
    omega)

theorem axisTwo_auxiliary_prime_finite {M H : K[X]} (mm : M.Monic) (hc : IsCoprime H M)
    {p : ℕ} (hp : 0 < p) (wide : 2*M.natDegree ≤ p)
    (gain : (3*(M.natDegree:ℝ)+p+2) < (Real.sqrt (qK K))^(p-2*M.natDegree)) :
    ∃ h : K[X], h.Monic ∧ Irreducible h ∧ h.natDegree=p ∧ M ∣ h-H := by
  by_cases m0 : M.natDegree=0
  · have eM : M=1 := eq_one_of_monic_natDegree_zero mm m0
    have ip := axisTwo_Iq_pos (K:=K) hp
    have hc : 0<(monicIrredFinsetK K p).card := by
      change 0<((monicIrredFinsetK K p).card:ℝ) at ip
      exact_mod_cast ip
    obtain ⟨h,hh⟩ := card_pos.mp hc
    obtain ⟨hm,hi,hd⟩ := mem_monicIrredFinsetK_iff.mp hh
    exact ⟨h,hm,hi,hd,by rw [eM];exact one_dvd _⟩
  let q : ℝ := qK K
  let t := Real.sqrt q
  let e := M.natDegree
  let S : ℝ := ∑ F∈monics K p,if M∣F-H then movingLambda F else 0
  let phase (F : K[X]) : ℝ := if M∣F-H then 1 else 0
  let φ : ℝ := Nat.card (AdjoinRoot M)ˣ
  have q0 : 0<q := qK_cast_pos
  have t0 : 0<t := Real.sqrt_pos.mpr q0
  have hsq : q=t^2 := (Real.sq_sqrt q0.le).symm
  have φ0 : 0<φ := by
    let _ : Fintype (AdjoinRoot M) := Part46l4.residueFintype mm
    let _ : Fintype (AdjoinRoot M)ˣ := Fintype.ofFinite _
    have p0 : 0<Nat.card (AdjoinRoot M)ˣ := Nat.card_pos
    dsimp only [φ]
    exact_mod_cast p0
  have φB : φ≤q^e := by
    dsimp only [φ,q,e]
    exact_mod_cast axisTwo_unit_card_le mm
  have A := s94_native_mangoldt_AP_half mm (Nat.pos_of_ne_zero m0) hc hp wide
  change |S-q^p/φ|≤(3*(e:ℝ)+2)*t^p at A
  have B := GenericPowerTail.additive_proper_prime_power_error phase
      (fun G => by unfold phase; split <;> norm_num) hp
  have eS : (∑ F∈monics K p,(mangoldt F:ℝ)*phase F)=S := by
    apply sum_congr rfl
    intro F _
    by_cases hd : M∣F-H <;> simp [phase,hd,movingLambda]
  rw [eS] at B
  by_contra! no
  have hs : (∑ F∈monicIrredFinsetK K p,phase F)=0 := by
    apply sum_eq_zero
    intro F hF
    obtain ⟨fm,fi,fd⟩ := mem_monicIrredFinsetK_iff.mp hF
    exact ite_eq_right (fun d => no F fm fi fd d)
  rw [hs,mul_zero,sub_zero] at B
  have upper : q^p/φ ≤ (3*(e:ℝ)+p+2)*t^p := by
    have AA := neg_le_of_abs_le A
    have BB := le_of_abs_le B
    linarith only [AA,BB]
  have eq : q^p=q^e*(t^p*t^(p-2*e)) := by
    rw [hsq,←pow_mul,←pow_mul,←pow_add,←pow_add]
    congr 1
    omega
  have lo : t^p*t^(p-2*e) ≤ q^p/φ := by
    refine le_trans ?_ (div_le_div_of_nonneg_left (pow_nonneg q0.le _) φ0 φB)
    rw [eq,mul_div_cancel_left₀ _ (pow_ne_zero _ q0.ne')]
  rw [mul_comm (3*(e:ℝ)+p+2)] at upper
  exact (not_le_of_gt (mul_lt_mul_of_pos_left gain (pow_pos t0 p))) (lo.trans upper)

/-- Strict half-range margin gives the choice uniformly, with no
principal divisor or GRH premise. Degree n−2 is just below the
lower-side ambient degree n−1. -/
theorem axisTwo_auxiliary_prime_uniform (δ : ℝ) (hδ : 0<δ) :
    ∀ᶠ n : ℕ in atTop, ∀ (M H : K[X]), M.Monic → IsCoprime H M →
      (M.natDegree:ℝ)≤(1/2-δ)*n →
      ∃ h : K[X], h.Monic ∧ Irreducible h ∧ h.natDegree=n-2 ∧ M∣h-H := by
  let q : ℝ := qK K
  let t := Real.sqrt q
  have q1 : 1<q := by linarith [qK_cast_ge_two (K:=K)]
  have t0 : 0<t := Real.sqrt_pos.mpr (zero_lt_one.trans q1)
  have t1 : 1<t := by
    by_contra! C
    have h := pow_le_pow_left₀ t0.le C 2
    rw [show t^2=q from Real.sq_sqrt (zero_lt_one.trans q1).le] at h
    norm_num at h
    linarith
  have c0 : 0<δ*Real.log t := mul_pos hδ (Real.log_pos t1)
  have aux := (isLittleO_pow_exp_pos_mul_atTop 1 c0).bound (show (0:ℝ)<1/8 by norm_num)
  obtain ⟨N,hiN⟩ := exists_nat_ge ((2:ℝ)/δ)
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually aux,
    eventually_ge_atTop N,eventually_ge_atTop 3] with n H hN hn
  intro M Ht mm hc room
  have En : (2:ℝ)≤δ*n := by
    rw [mul_comm]
    exact (div_le_iff₀ hδ).mp (hiN.trans (Nat.cast_le.mpr hN))
  have n0 : 0<(n:ℝ) := by positivity
  have e0 : (0:ℝ)≤M.natDegree := by positivity
  have δn0 : 0≤δ*n := by positivity
  have wide : 2*M.natDegree≤n-2 := by
    apply (Nat.cast_le (α:=ℝ)).mp
    rw [Nat.cast_mul,Nat.cast_sub (by omega)]
    norm_num
    nlinarith only [En,room,δn0]
  have diff : δ*(n:ℝ) ≤ ((n-2-2*M.natDegree:ℕ):ℝ) := by
    rw [Nat.cast_sub wide,Nat.cast_sub (by omega),Nat.cast_mul]
    norm_num
    nlinarith only [En,room]
  have H0 : (n:ℝ) ≤ 1/8 * Real.exp ((δ*Real.log t)*(n:ℝ)) := by
    change ‖(n:ℝ)^1‖ ≤ (1/8:ℝ)*‖Real.exp ((δ*Real.log t)*(n:ℝ))‖ at H
    simpa only [pow_one,Real.norm_of_nonneg n0.le,Real.norm_of_nonneg (Real.exp_pos _).le] using H
  have e1 : Real.exp ((δ * Real.log t)*(n:ℝ)) ≤ t^(n-2-2*M.natDegree) := by
    rw [←Real.rpow_natCast,Real.rpow_def_of_pos t0]
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left diff (Real.log_pos t1).le
    linarith only [this,show δ*Real.log t*(n:ℝ)=Real.log t*(δ*n) by ring]
  apply axisTwo_auxiliary_prime_finite mm hc (by omega) wide
  refine lt_of_lt_of_le ?_ e1
  rw [Nat.cast_sub (by omega)]
  norm_num
  nlinarith only [H0,room,n0,e0,δn0]

end
end SuperPolyChar2.Part64

#print axioms SuperPolyChar2.Part64.axisTwo_unit_card_le
#print axioms SuperPolyChar2.Part64.axisTwo_auxiliary_prime_finite
#print axioms SuperPolyChar2.Part64.axisTwo_auxiliary_prime_uniform
