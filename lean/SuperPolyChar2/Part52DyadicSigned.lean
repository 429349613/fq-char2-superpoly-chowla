import SuperPolyChar2.Part52DyadicPrimeGap
import SuperPolyChar2.Part52DyadicLimit
import SuperPolyChar2.Part52RoughSieveTransfer

/-! # Reduction from exact roughness to a single upper-weighted sum -/
namespace SuperPolyChar2.Part52DyadicSigned
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A Filter Real
open Part52LocalDensity Part52DyadicCoefficients Part52DyadicBrackets
open Part52DyadicDenominator Part52DyadicPrimeGap Part52DyadicLimit
open Part52PrimeSieveError Part52PrimeBudget
open scoped Classical Topology
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable def roughSigned (f : K[X]→ℝ) (h : K[X]) (n z : ℕ) : ℝ :=
  ∑ P∈(monicIrredFinsetK K n).filter (fun P => ∀ Q∈densityPrimes h z, ¬Q∣P+h), f (P+h)

noncomputable def upperSigned (f : K[X]→ℝ) (h : K[X]) (n z k : ℕ) : ℝ :=
  ∑ P∈monicIrredFinsetK K n, f (P+h)*actual h z (deep k) (P+h)

noncomputable def actualGap (h : K[X]) (n z k : ℕ) : ℝ :=
  ∑ P∈monicIrredFinsetK K n, (actual h z (deep k) (P+h)-lowerActual h z k (P+h))

omit [CharP K 2] in
theorem actualGap_nonneg (h : K[X]) (n z k : ℕ) : 0≤actualGap h n z k :=
  sum_nonneg fun P _ => sub_nonneg.mpr
    ((actual_bracket h z k (P+h)).1.trans (actual_bracket h z k (P+h)).2)

omit [CharP K 2] in
theorem roughSigned_le (f : K[X]→ℝ) (hf : ∀ F, |f F|≤1)
    (h : K[X]) (n z k : ℕ) :
    |roughSigned f h n z| ≤ |upperSigned f h n z k| + actualGap h n z k := by
  unfold roughSigned upperSigned actualGap
  rw [sum_filter]
  have e (P : K[X]) :
      (if ∀ Q∈densityPrimes h z, ¬Q∣P+h then f (P+h) else 0) =
      f (P+h)*(if ∀ Q∈densityPrimes h z, ¬Q∣P+h then 1 else 0) := by
    split <;> simp
  simp_rw [e]
  exact Part52RoughSieveTransfer.abs_signed_sum_le_upper_add_gap
    (monicIrredFinsetK K n) (fun P => f (P+h))
    (fun P => if ∀ Q∈densityPrimes h z, ¬Q∣P+h then 1 else 0)
    (fun P => lowerActual h z k (P+h)) (fun P => actual h z (deep k) (P+h))
    (fun P _ => hf (P+h))
    (fun P _ => (actual_bracket h z k (P+h)).1)
    (fun P _ => (actual_bracket h z k (P+h)).2)

theorem gapRate_tendsto : Tendsto gapRate atTop (𝓝 0) := by
  have hl : Tendsto (fun k : ℕ => (1/2:ℝ)^k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have E : Tendsto (fun k : ℕ => (4/3:ℝ)*Real.exp 12*(1/2:ℝ)^(2*k+2)) atTop (𝓝 0) := by
    have H := ((hl.mul hl).const_mul ((4/3:ℝ)*Real.exp 12*(1/2:ℝ)^2))
    simp only [mul_zero] at H
    convert H using 1
    ext k
    rw [show 2*k+2 = (k+k)+2 by omega, pow_add, pow_add]
    ring
  unfold gapRate
  simpa only [Function.comp_apply, mul_zero] using (continuous_exp.continuousAt.tendsto.comp E).mul E

/-- The signed transfer error from using the upper weight instead of
the exact roughness indicator vanishes on the prime-over-cutoff scale. -/
theorem actualGap_tendsto {h : K[X]} (h0 : h≠0) (R z k : ℕ→ℕ)
    (rpos : ∀ᶠ n in atTop, 0<R n) (room : ∀ᶠ n in atTop, 6*R n≤n)
    (support : ∀ᶠ n in atTop, 4*(k n+2)*z n≤R n)
    (hl : ∀ᶠ n in atTop, max 2 (h.natDegree+1)≤z n)
    (hu : ∀ᶠ n in atTop, z n≤n) (kg : Tendsto k atTop atTop) :
    Tendsto (fun n => actualGap h n (z n) (k n)*(z n:ℝ)/(Iq K n:ℝ)) atTop (𝓝 0) := by
  let C := Real.exp (Real.log ((max 2 (h.natDegree+1):ℕ):ℝ)+8)
  let budget (n : ℕ) := scaledBudget K (R n) (cubeCut n) n
  let U (n : ℕ) := C * gapRate (k n) + 12*(budget n/(qK K:ℝ)^n*(n:ℝ)^2)
  have tend : Tendsto U atTop (𝓝 0) := by
    simpa only [U,budget,Function.comp_apply,mul_zero,add_zero] using
      (((gapRate_tendsto.comp kg).const_mul C).add ((budget_vanishes (K:=K) 2 R room).const_mul 12))
  apply squeeze_zero' (Eventually.of_forall fun n => by
    exact div_nonneg (mul_nonneg (actualGap_nonneg h n (z n) (k n)) (by positivity)) (by positivity)) _ tend
  have cut : Tendsto cubeCut atTop atTop := by
    unfold cubeCut
    exact (tendsto_nat_floor_atTop (α:=ℝ)).comp
      ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp tendsto_natCast_atTop_atTop)
  filter_upwards [rpos,room,support,hl,hu,cut.eventually_ge_atTop 1,eventually_ge_atTop 1] with n rn ro su zl zu tn nn
  let Q : ℝ := (qK K:ℝ)^n
  let N : ℝ := n
  let I : ℝ := Iq K n
  let Z : ℝ := z n
  let B := budget n
  let G := gapRate (k n)
  let S := actualGap h n (z n) (k n)
  have Qp : 0<Q := pow_pos (qK_cast_pos (K:=K)) _
  have N1 : 1≤N := by dsimp [N]; exact_mod_cast nn
  have Zp : 0<Z := by dsimp [Z]; exact_mod_cast (show 0<z n by omega)
  have ZN : Z≤N := by dsimp [Z,N]; exact_mod_cast zu
  have Np : 0<N := by linarith only [N1]
  have low : Q≤2*(N*I) := by dsimp [Q,N,I]; exact_mod_cast Iq_lower_bound (K:=K) nn
  have Ip : 0<I := by
    by_contra! e
    have H := mul_nonpos_of_nonneg_of_nonpos Np.le e
    linarith only [low,Qp,H]
  have B0 : 0≤B := by
    have T1 : (1:ℝ)≤cubeCut n := by exact_mod_cast tn
    have rate0 : 0≤Part52PrimeAverage.rate K (cubeCut n) := by
      unfold Part52PrimeAverage.rate
      exact mul_nonneg (by positivity) (sub_nonneg.mpr
        ((div_le_iff₀ (by positivity : 0<112*(cubeCut n:ℝ))).mpr (by linarith)))
    unfold B budget scaledBudget Part52PrimeAverage.sqrtCost
    positivity
  have G0 : 0≤G := by dsimp [G,gapRate]; positivity
  have den : densityProduct h (z n) ≤ C/Z := (density_bounds h0 zl).2
  have H := actual_gap rn tn ro su h
  change N*S ≤ N*I*(densityProduct h (z n)*G)+(2*Z+4)*B at H
  have H' := H.trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right den G0) (mul_nonneg Np.le Ip.le)) _)
  have hzH := mul_le_mul_of_nonneg_right H' Zp.le
  have heq : (N*I*(C/Z*G)+(2*Z+4)*B)*Z =
      N*I*(C*G)+((2*Z+4)*Z)*B := by field_simp [Zp.ne']
  rw [heq] at hzH
  have hsize : (2*Z+4)*Z≤6*N^2 := by
    calc
      _ ≤ (6*N)*N := mul_le_mul (by linarith only [N1,ZN]) ZN Zp.le (by positivity)
      _ = _ := by ring
  have Hcost : ((2*Z+4)*Z)*B ≤ (N*I)*(12*(B/Q*N^2)) := by
    apply (mul_le_mul_of_nonneg_right hsize B0).trans
    have H2 := mul_le_mul_of_nonneg_right low (show 0≤6*N^2*B from by positivity)
    apply (le_of_mul_le_mul_right _ Qp)
    calc
      _ ≤ (2*(N*I))*(6*N^2*B) := by nlinarith only [H2]
      _ = _ := by field_simp [Qp.ne']; ring
  change S*Z/I ≤ C*G + 12*(B/Q*N^2)
  apply (div_le_iff₀ Ip).mpr
  apply le_of_mul_le_mul_left _ Np
  nlinarith only [hzH,Hcost]

/-- Reduction of normalized exact rough cancellation to cancellation
for the upper-weighted prime sum. The upper-weighted estimate is an
explicit hypothesis here, not an asserted arithmetic result. -/
theorem normalized_of_upper {h : K[X]} (h0 : h≠0) (f : K[X]→ℝ)
    (hf : ∀ F, |f F|≤1) (R z k : ℕ→ℕ)
    (rpos : ∀ᶠ n in atTop, 0<R n) (room : ∀ᶠ n in atTop, 6*R n≤n)
    (support : ∀ᶠ n in atTop, 4*(k n+2)*z n≤R n)
    (hl : ∀ᶠ n in atTop, max 2 (h.natDegree+1)≤z n)
    (hu : ∀ᶠ n in atTop, z n≤n) (kg : Tendsto k atTop atTop)
    (hw : Tendsto (fun n => |upperSigned f h n (z n) (k n)| *(z n:ℝ)/(Iq K n:ℝ))
      atTop (𝓝 0)) :
    Tendsto (fun n => roughSigned f h n (z n)/(roughPrimeCount h n (z n):ℝ))
      atTop (𝓝 0) := by
  have small : ∀ᶠ n in atTop, gapRate (k n)≤1/2 :=
    ((tendsto_order.mp (gapRate_tendsto.comp kg)).2 (1/2) (by norm_num)).mono
      (fun _ hn => hn.le)
  obtain ⟨c,cp,hc⟩ := actual_denominator_eventually h0 R z k rpos room support hl hu small
  have hg := actualGap_tendsto h0 R z k rpos room support hl hu kg
  let U (n : ℕ) := (|upperSigned f h n (z n) (k n)| *(z n:ℝ)/(Iq K n:ℝ) +
      actualGap h n (z n) (k n)*(z n:ℝ)/(Iq K n:ℝ))/c
  have hU : Tendsto U atTop (𝓝 0) := by simpa only [zero_add,zero_div] using (hw.add hg).div_const c
  have bound : ∀ᶠ n in atTop,
      |roughSigned f h n (z n)/(roughPrimeCount h n (z n):ℝ)| ≤ U n := by
    filter_upwards [hc,hl,eventually_ge_atTop (1:ℕ)] with n dn zhn nn
    let I : ℝ := Iq K n
    let Z : ℝ := z n
    let A : ℝ := roughPrimeCount h n (z n)
    let S := roughSigned f h n (z n)
    let V := |upperSigned f h n (z n) (k n)|
    let G := actualGap h n (z n) (k n)
    change c*I/Z≤A at dn
    have Zp : 0<Z := by dsimp [Z]; exact_mod_cast (show 0<z n by omega)
    have Ip : 0<I := by
      have low : (qK K:ℝ)^n≤2*((n:ℝ)*I) := by
        dsimp [I]; exact_mod_cast Iq_lower_bound (K:=K) nn
      have qp : 0<(qK K:ℝ)^n := pow_pos (qK_cast_pos (K:=K)) _
      by_contra! i0
      have H := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) n) i0
      linarith only [low,qp,H]
    have Ap : 0<A := lt_of_lt_of_le (div_pos (mul_pos cp Ip) Zp) dn
    have floor := (div_le_iff₀ Zp).mp dn
    have H : |S| ≤ V+G := roughSigned_le f hf h n (z n) (k n)
    have VG : 0≤V+G := (abs_nonneg S).trans H
    change |S/A|≤(V*Z/I+G*Z/I)/c
    rw [abs_div,abs_of_pos Ap]
    have eq : (V*Z/I+G*Z/I)/c = ((V+G)*Z)/(c*I) := by
      field_simp [cp.ne', Ip.ne']
    rw [eq]
    apply (div_le_div_iff₀ Ap (mul_pos cp Ip)).mpr
    calc
      _ ≤ (V+G)*(c*I) := mul_le_mul_of_nonneg_right H (by positivity)
      _ ≤ (V+G)*(A*Z) := mul_le_mul_of_nonneg_left floor VG
      _ = _ := by ring
  have negU : Tendsto (fun n => -U n) atTop (𝓝 0) := by
    simpa only [neg_zero] using hU.neg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' negU hU
    (bound.mono fun _ hb => (abs_le.mp hb).1)
    (bound.mono fun _ hb => (abs_le.mp hb).2)

end SuperPolyChar2.Part52DyadicSigned
#print axioms SuperPolyChar2.Part52DyadicSigned.roughSigned_le
#print axioms SuperPolyChar2.Part52DyadicSigned.gapRate_tendsto

#print axioms SuperPolyChar2.Part52DyadicSigned.actualGap_tendsto

#print axioms SuperPolyChar2.Part52DyadicSigned.normalized_of_upper

