import SuperPolyChar2.Part52PrimeBudget

/-! # Thin strip bounds vanish at the rough-prime scale -/
namespace SuperPolyChar2.Part52StripLimit

open Filter Real Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Topology
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- Covers the two-prime strip with r=1 and the three-prime strip
with r=2. Only the width-to-degree ratio is required to vanish. -/
theorem normalized_strip_tendsto (r : ℕ) (hr : 0<r)
    (z : ℕ→ℕ) (w S : ℕ→ℝ) (C : ℝ) (C0 : 0≤C)
    (zpos : ∀ᶠ n in atTop, 0<z n) (w0 : ∀ᶠ n in atTop, 0≤w n)
    (sub : Tendsto (fun n : ℕ => w n/(n:ℝ)) atTop (𝓝 0))
    (S0 : ∀ᶠ n in atTop, 0≤S n)
    (B : ∀ᶠ n in atTop, S n≤(w n)^r*C*(qK K:ℝ)^n/((n:ℝ)^(r+1)*(z n:ℝ))) :
    Tendsto (fun n => S n*(z n:ℝ)/(Iq K n:ℝ)) atTop (𝓝 0) := by
  have H : Tendsto (fun n : ℕ => (2*C)*(w n/(n:ℝ))^r) atTop (𝓝 0) := by
    simpa only [zero_pow hr.ne',mul_zero] using (sub.pow r).const_mul (2*C)
  apply squeeze_zero' ?_ ?_ H
  · filter_upwards [S0] with n hn
    exact div_nonneg (mul_nonneg hn (by positivity)) (by positivity)
  · filter_upwards [B,zpos,w0,eventually_ge_atTop (1:ℕ)] with n hn zp wt nn
    let N : ℝ := n
    let Z : ℝ := z n
    let Q : ℝ := (qK K:ℝ)^n
    let I : ℝ := Iq K n
    have Zp : 0<Z := by dsimp [Z]; exact_mod_cast zp
    have Np : 0<N := by dsimp [N]; exact_mod_cast (show 0<n by omega)
    have Qp : 0<Q := pow_pos (qK_cast_pos (K:=K)) _
    have LC : Q≤2*(N*I) := by
      dsimp [N,Q,I]
      exact_mod_cast Iq_lower_bound (K:=K) nn
    have Ip : 0<I := by
      by_contra! ii
      have T := mul_nonpos_of_nonneg_of_nonpos Np.le ii
      linarith only [LC,Qp,T]
    change S n≤(w n)^r*C*Q/(N^(r+1)*Z) at hn
    change S n*Z/I≤(2*C)*(w n/N)^r
    have H := mul_le_mul_of_nonneg_right hn Zp.le
    have E : ((w n)^r*C*Q/(N^(r+1)*Z))*Z = (w n)^r*C*Q/N^(r+1) := by
      field_simp [Zp.ne']
    rw [E] at H
    have hq := mul_le_mul_of_nonneg_left LC
      (show 0≤(w n)^r*C by exact mul_nonneg (pow_nonneg wt _) C0)
    apply (div_le_iff₀ Ip).mpr
    apply H.trans
    apply (div_le_iff₀ (pow_pos Np _)).mpr
    apply hq.trans_eq
    rw [div_pow,pow_succ]
    field_simp [Np.ne']

end SuperPolyChar2.Part52StripLimit
#print axioms SuperPolyChar2.Part52StripLimit.normalized_strip_tendsto
