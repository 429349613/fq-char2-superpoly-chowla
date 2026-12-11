import SuperPolyChar2.Part52Diagonal
import SuperPolyChar2.Part52JointLoss
import SuperPolyChar2.Part48hDegreeAggregation

/-! # A joint slow diagonal compatible with both moving sieves -/
namespace SuperPolyChar2.Part52SlowGeometry
open Filter Real Part49c
open scoped Topology
variable {q : ℕ}

private theorem eventually_small_multiple (a : ℕ→ℕ)
    (aa : Tendsto (fun n : ℕ => (a n:ℝ)/(n:ℝ)) atTop (𝓝 0)) (c : ℕ) :
    ∀ᶠ n in atTop,c*a n≤n := by
  by_cases cg : c=0
  · simp [cg]
  have cp : (0:ℝ)<c := by exact_mod_cast Nat.pos_of_ne_zero cg
  filter_upwards [eventually_ge_atTop (1:ℕ),
    (tendsto_order.mp aa).2 (1/(c:ℝ)) (by positivity)] with n nn hb
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have C := (div_lt_div_iff₀ np cp).mp hb
  exact_mod_cast (show (c:ℝ)*(a n:ℝ)≤n by linarith only [C])

theorem sqrt_ratio :
    Tendsto (fun n : ℕ => (n.sqrt:ℝ)/(n:ℝ)) atTop (𝓝 0) := by
  have ht : Tendsto Nat.sqrt atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    exact (eventually_ge_atTop (b^2)).mono (fun n h => Nat.le_sqrt'.mpr h)
  have ht' : Tendsto (fun n : ℕ => (n.sqrt:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ht
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ (tendsto_inv_atTop_zero.comp ht')
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n nn
  have Np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have Sp : (0:ℝ)<n.sqrt := by exact_mod_cast (Nat.le_sqrt'.mpr (by simpa using nn) : 1≤n.sqrt)
  change (n.sqrt:ℝ)/(n:ℝ)≤(n.sqrt:ℝ)⁻¹
  rw [←one_div]
  apply (div_le_div_iff₀ Np Sp).mpr
  simpa only [mul_comm,one_mul,mul_one,pow_two] using
    (by exact_mod_cast Nat.sqrt_le n : (n.sqrt:ℝ)*(n.sqrt:ℝ)≤n)

theorem margin_ratio (hq : 2≤q) :
    Tendsto (fun n : ℕ => (bvMargin q n:ℝ)/(n:ℝ)) atTop (𝓝 0) := by
  have Q1 : (1:ℝ)<q := by exact_mod_cast (show 1<q by omega)
  have lp : 0<Real.log (q:ℝ) := Real.log_pos Q1
  have L : Tendsto (fun n : ℕ => Real.log (n:ℝ)/(n:ℝ)) atTop (𝓝 0) := by
    change Tendsto ((fun x : ℝ => Real.log x / x) ∘ Nat.cast) atTop (𝓝 0)
    simpa only [pow_one,one_mul,add_zero] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_natCast_atTop_atTop
  have I : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have T := (L.const_mul (12/Real.log (q:ℝ))).add I
  simp only [mul_zero,zero_add] at T
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ T
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n nn
  have N1 : (1:ℝ)≤n := by exact_mod_cast nn
  have Np : (0:ℝ)<n := by linarith
  have H0 : 0≤12*Real.log (n:ℝ)/Real.log (q:ℝ) := by
    exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg N1)) lp.le
  have H := Nat.ceil_lt_add_one H0
  apply (div_le_iff₀ Np).mpr
  unfold bvMargin
  calc
    _ ≤ 12*Real.log (n:ℝ)/Real.log (q:ℝ)+1 := H.le
    _ = _ := by field_simp [Np.ne',lp.ne']

theorem choices (hq : 2≤q) (z : ℕ→ℕ)
    (sub : Tendsto (fun n : ℕ => (z n:ℝ)/(n:ℝ)) atTop (𝓝 0)) :
    ∃ k : ℕ→ℕ, Tendsto k atTop atTop ∧
      ∀ᶠ n in atTop, (k n+2)^4 * (z n+1)≤n ∧
        (k n+2)^3 * (n.sqrt+1)≤n ∧ (k n+2)^3 * (bvMargin q n+1)≤n := by
  have I : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have plus (a : ℕ→ℕ) (A : Tendsto (fun n : ℕ => (a n:ℝ)/(n:ℝ)) atTop (𝓝 0)) :
      Tendsto (fun n : ℕ => ((a n+1:ℕ):ℝ)/(n:ℝ)) atTop (𝓝 0) := by
    simpa only [Nat.cast_add,Nat.cast_one,add_div,one_div,add_zero] using A.add I
  obtain ⟨k,_,kg,T⟩ := Part52Diagonal.exists_monotone_slow_cutoff
    (fun k n => (k+2)^4*(z n+1)≤n ∧ (k+2)^3*(n.sqrt+1)≤n ∧
      (k+2)^3*(bvMargin q n+1)≤n) (by
        intro k
        filter_upwards [eventually_small_multiple _ (plus z sub) ((k+2)^4),
          eventually_small_multiple _ (plus _ sqrt_ratio) ((k+2)^3),
          eventually_small_multiple _ (plus _ (margin_ratio hq)) ((k+2)^3)] with n A B C
        exact ⟨A,B,C⟩)
  exact ⟨k,kg,T⟩

end SuperPolyChar2.Part52SlowGeometry
#print axioms SuperPolyChar2.Part52SlowGeometry.choices

