import SuperPolyChar2.Part52DyadicSigned

/-! # Conditional density transfer using the common actual sieve gap -/
namespace SuperPolyChar2.Part52ConditionedDensity
open Polynomial Filter Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part52DyadicSigned Part52DyadicDenominator Part52DyadicBrackets
open Part52DyadicCoefficients Part52LocalDensity
open scoped Classical Topology
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable def conditionedCount (h : K[X]) (c : K[X]→Prop) (n z : ℕ) : ℕ :=
  ((monicIrredFinsetK K n).filter (fun P => c P ∧ ∀ Q∈densityPrimes h z, ¬Q∣P+h)).card

noncomputable def conditionedUpper (h : K[X]) (c : K[X]→Prop) (n z k : ℕ) : ℝ :=
  ∑ P∈(monicIrredFinsetK K n).filter c, actual h z (deep k) (P+h)

omit [CharP K 2] in
theorem conditioned_upper_gap (h : K[X]) (c : K[X]→Prop) (n z k : ℕ) :
    0≤conditionedUpper h c n z k-(conditionedCount h c n z:ℝ) ∧
    conditionedUpper h c n z k-(conditionedCount h c n z:ℝ)≤actualGap h n z k := by
  let F := (monicIrredFinsetK K n).filter c
  let R (P : K[X]) := if ∀ Q∈densityPrimes h z, ¬Q∣P+h then (1:ℝ) else 0
  have C : (conditionedCount h c n z:ℝ)=∑ P∈F,R P := by
    unfold conditionedCount
    rw [sum_boole,filter_filter]
  rw [C]
  unfold conditionedUpper
  change 0≤(∑ P∈F, actual h z (deep k) (P+h))-(∑ P∈F,R P) ∧ _≤_
  rw [←sum_sub_distrib]
  refine ⟨sum_nonneg (fun P _ => sub_nonneg.mpr (actual_bracket h z k (P+h)).2),?_⟩
  apply (sum_le_sum (fun P _ => sub_le_sub_left (actual_bracket h z k (P+h)).1 _)).trans
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun P _ _ => sub_nonneg.mpr
      ((actual_bracket h z k (P+h)).1.trans (actual_bracket h z k (P+h)).2))

omit [CharP K 2] in
/-- Only the upper-weighted conditional count requires the mixed
modulus estimate; the unconditioned envelope gap pays for both
exact indicators. -/
theorem conditioned_compare (h : K[X]) (c : K[X]→Prop) (n z k : ℕ) {a : ℝ} (a0 : 0≤a) :
    |(conditionedCount h c n z:ℝ)-a*(roughPrimeCount h n z:ℝ)| ≤
      |conditionedUpper h c n z k-a*conditionedUpper h (fun _ => True) n z k| +
        (1+a)*actualGap h n z k := by
  let C : ℝ := conditionedCount h c n z
  let U := conditionedUpper h c n z k
  let D : ℝ := roughPrimeCount h n z
  let V := conditionedUpper h (fun _ => True) n z k
  let G := actualGap h n z k
  have u : 0≤U-C ∧ U-C≤G := conditioned_upper_gap h c n z k
  have v : 0≤V-D ∧ V-D≤G := by
    simpa only [V,D,conditionedCount,roughPrimeCount,true_and] using
      conditioned_upper_gap h (fun _ => True) n z k
  change |C-a*D|≤|U-a*V|+(1+a)*G
  have e : C-a*D = (U-a*V)-((U-C)-a*(V-D)) := by ring
  rw [e]
  calc
    _ ≤ |U-a*V|+|(U-C)-a*(V-D)| := abs_sub ..
    _ ≤ |U-a*V|+((U-C)+a*(V-D)) := by
      apply add_le_add_right
      exact (abs_sub ..).trans_eq (by rw [abs_of_nonneg u.1,abs_of_nonneg (mul_nonneg a0 v.1)])
    _ ≤ _ := by linarith only [u.2,mul_le_mul_of_nonneg_left v.2 a0]

/-- The fixed-class upper estimate implies the same conditional density
on exact rough outputs, once the common sieve gap is negligible. -/
theorem conditioned_ratio_of_upper {h : K[X]} (c : K[X]→Prop)
    (z k : ℕ→ℕ) {a : ℝ} (a0 : 0≤a) {b : ℝ} (bp : 0<b)
    (zp : ∀ᶠ n in atTop, 0<z n)
    (den : ∀ᶠ n in atTop, b*(Iq K n:ℝ)/(z n:ℝ)≤roughPrimeCount h n (z n))
    (gap : Tendsto (fun n => actualGap h n (z n) (k n)*(z n:ℝ)/(Iq K n:ℝ)) atTop (𝓝 0))
    (upper : Tendsto (fun n =>
      |conditionedUpper h c n (z n) (k n)-a*conditionedUpper h (fun _ => True) n (z n) (k n)| *
        (z n:ℝ)/(Iq K n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => (conditionedCount h c n (z n):ℝ)/(roughPrimeCount h n (z n):ℝ))
      atTop (𝓝 a) := by
  let A (n : ℕ) := |conditionedUpper h c n (z n) (k n)-a*conditionedUpper h (fun _ => True) n (z n) (k n)|
  let M (n : ℕ) := actualGap h n (z n) (k n)
  let E (n : ℕ) := (A n*(z n:ℝ)/(Iq K n:ℝ)+(1+a)*(M n*(z n:ℝ)/(Iq K n:ℝ)))/b
  have EL : Tendsto E atTop (𝓝 0) := by
    simpa only [zero_add,mul_zero,zero_div] using (upper.add (gap.const_mul (1+a))).div_const b
  have bound : ∀ᶠ n in atTop,
      |(conditionedCount h c n (z n):ℝ)/(roughPrimeCount h n (z n):ℝ)-a| ≤ E n := by
    filter_upwards [zp,den,eventually_ge_atTop (1:ℕ)] with n zn dn nn
    let I : ℝ := Iq K n
    let Z : ℝ := z n
    let D : ℝ := roughPrimeCount h n (z n)
    let C : ℝ := conditionedCount h c n (z n)
    have Zp : 0<Z := by dsimp [Z]; exact_mod_cast zn
    have Ip : 0<I := by
      have H : (qK K:ℝ)^n≤2*((n:ℝ)*I) := by dsimp [I]; exact_mod_cast Iq_lower_bound (K:=K) nn
      have q := pow_pos (qK_cast_pos (K:=K)) n
      by_contra! bad
      have hh := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) n) bad
      linarith only [H,q,hh]
    change b*I/Z≤D at dn
    have Dp : 0<D := (div_pos (mul_pos bp Ip) Zp).trans_le dn
    change |C/D-a|≤(A n*Z/I+(1+a)*(M n*Z/I))/b
    have rep : C/D-a=(C-a*D)/D := by field_simp [Dp.ne']
    rw [rep,abs_div,abs_of_pos Dp]
    have eq : (A n*Z/I+(1+a)*(M n*Z/I))/b =
        ((A n+(1+a)*M n)*Z)/(b*I) := by field_simp [bp.ne',Ip.ne']
    rw [eq]
    have H : |C-a*D|≤A n+(1+a)*M n := conditioned_compare h c n (z n) (k n) a0
    apply (div_le_div_iff₀ Dp (mul_pos bp Ip)).mpr
    calc
      _ ≤ (A n+(1+a)*M n)*(b*I) := mul_le_mul_of_nonneg_right H (by positivity)
      _ ≤ (A n+(1+a)*M n)*(D*Z) :=
        mul_le_mul_of_nonneg_left ((div_le_iff₀ Zp).mp dn) ((abs_nonneg _).trans H)
      _ = _ := by ring
  have negE : Tendsto (fun n => a-E n) atTop (𝓝 a) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub EL
  have posE : Tendsto (fun n => a+E n) atTop (𝓝 a) := by
    simpa only [add_zero] using tendsto_const_nhds.add EL
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' negE posE
  · exact bound.mono (fun n h => by have H := (abs_le.mp h).1; linarith only [H])
  · exact bound.mono (fun n h => by have H := (abs_le.mp h).2; linarith only [H])

end SuperPolyChar2.Part52ConditionedDensity
#print axioms SuperPolyChar2.Part52ConditionedDensity.conditioned_compare

#print axioms SuperPolyChar2.Part52ConditionedDensity.conditioned_ratio_of_upper
