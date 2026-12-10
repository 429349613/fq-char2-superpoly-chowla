import SuperPolyChar2.Part42q5WideAbsorption
import SuperPolyChar2.Part42m2WitnessErrors

/-! # Linear exponential compression of the fixed-slope error terms -/

namespace SuperPolyChar2.Part42u

open Filter Char2Chowla.Part27a1
open scoped Topology

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- Removing all divisor axes and the unique degenerate axis still leaves
an exponentially large family. -/
theorem field_axis_reciprocal {n r B S : ℕ} (hr : 4≤r) (hB : B≤n)
    (hn : n≤2*S*r) (hS : 16*S+4≤r) :
    1/Real.sqrt ((Iq K r-(2*B/r+1):ℕ):ℝ) ≤ 2*(r:ℝ)*(qK K:ℝ)^(-(r:ℝ)/2) := by
  have hq : 0<(qK K:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K))
  let b := 2*B/r+1
  let N := Iq K r-b
  have hdiv : 2*B/r ≤ 4*S := by
    have hle : 2*B≤4*S*r := by nlinarith only [hB,hn]
    exact Nat.div_le_of_le_mul (by simpa only [Nat.mul_comm r (4*S)] using hle)
  have hh : 2*b ≤ Iq K r := Part41k.Iq_le_from_degree _ _ hr (by dsimp only [b];omega)
  have hir : Iq K r ≤ 2*N := by dsimp only [N];omega
  have hI := Iq_lower_bound (K:=K) (by omega : 1≤r)
  have hnum : (qK K:ℝ)^r ≤ 4*(r:ℝ)*N := by
    exact_mod_cast (hI.trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left r hir))).trans_eq (by ring)
  have hN : 0<(N:ℝ) := by
    by_contra! hbad
    have hle := mul_nonpos_of_nonneg_of_nonpos (show 0≤4*(r:ℝ) by positivity) hbad
    linarith only [hnum,hle,pow_pos hq r]
  have hr' : 1≤(r:ℝ) := by exact_mod_cast (by omega : 1≤r)
  have hs : Real.sqrt ((qK K:ℝ)^r) ≤ 2*(r:ℝ)*Real.sqrt (N:ℝ) := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt hN.le]
    nlinarith only [hnum,mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hr' (Nat.cast_nonneg (α:=ℝ) r)) hN.le]
  rw [←Part41k.inv_sqrt_nat_pow (qK K:ℝ) hq,mul_one_div]
  exact (div_le_div_iff₀ (Real.sqrt_pos.mpr hN) (by positivity)).mpr (by simpa only [one_mul] using hs)

theorem field_error_eventually (S : ℕ) (hS : 40000≤S) :
    ∃ a : ℝ, 0<a ∧ ∀ᶠ n : ℕ in atTop, ∀ A B r t d : ℕ,
      A+B≤n → n≤A+B+1 → 20*B≤n → r≤n → r≤t → d≤n → A+r≤2*d+1 → n≤2*S*r →
      ∀ p : ℝ, p ≤ 2*(Part42m.squarefullError K d B r+1/(qK K:ℝ)^r)+
           ((r:ℝ)+3*B+n)/(qK K:ℝ)^t →
      (5122*(qK K:ℝ)^(-(4:ℝ)*r))^(1/(2048:ℝ))+
        (2*(A:ℝ))^2*(((d+B:ℕ):ℝ))^2*
          (p+1/Real.sqrt ((Iq K r-(2*B/r+1):ℕ):ℝ)) ≤
        5300*(n:ℝ)^5*(qK K:ℝ)^(-a*n) := by
  have qpos : 0<(qK K:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K))
  have qone : 1≤(qK K:ℝ) := by exact_mod_cast (show 1≤Fintype.card K from Fintype.card_pos)
  let a := 1/(2048*(S:ℝ))
  have hS' : 0<(S:ℝ) := by exact_mod_cast (by omega : 0<S)
  have ha : 0<a := by dsimp only [a];positivity
  have h₀ := Part42m.squarefull_quarter_rate (K:=K) (2*S) (by omega)
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp h₀
  refine ⟨a,ha,?_⟩
  filter_upwards [eventually_ge_atTop (n₀+2),eventually_ge_atTop ((2*S)*(16*S+4))]
    with n hn hbig A B r t d hsum hsum' hband hrn hrt hdn hpar hrlin p hcap
  have hr : 16*S+4≤r := Nat.le_of_mul_le_mul_left (hbig.trans hrlin) (by omega)
  have hn1 : 1≤(n:ℝ) := by exact_mod_cast (by omega : 1≤n)
  let W := (qK K:ℝ)^(-a*n)
  have hW : 0≤W := Real.rpow_nonneg qpos.le _
  have hs := hn₀ (A+B) (by omega) A B d r r rfl (by omega) hpar (hsum.trans hrlin)
  rw [max_eq_left (by omega : 16≤2*S)] at hs
  have hn' : (n:ℝ)≤2*(S:ℝ)*r := by exact_mod_cast hrlin
  have harr : a*(n:ℝ)≤(r:ℝ)/512 := by
    dsimp only [a]
    field_simp
    linarith only [hn',mul_nonneg hS'.le (Nat.cast_nonneg (α:=ℝ) r)]
  have hao : a*(n:ℝ) ≤ (1/(4*((2*S:ℕ):ℝ)))*(A+B:ℕ) := by
    dsimp only [a]
    push_cast
    field_simp
    have hy : (n:ℝ)≤2*((A:ℝ)+B) := by exact_mod_cast (by omega : n≤2*(A+B))
    nlinarith only [hy,Nat.cast_nonneg (α:=ℝ) n]
  have hs' : Part42m.squarefullError K d B r ≤ W := hs.trans
    (Real.rpow_le_rpow_of_exponent_le qone (by linarith only [hao]))
  have hrr : 1/(qK K:ℝ)^r ≤ W := by
    rw [Part41k.inv_nat_pow (qK K:ℝ) qpos]
    exact Real.rpow_le_rpow_of_exponent_le qone (by linarith only [harr,Nat.cast_nonneg (α:=ℝ) r])
  have ht : 1/(qK K:ℝ)^t ≤ W := (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ qone hrt)).trans hrr
  have hr2 : (qK K:ℝ)^(-(r:ℝ)/2) ≤ W := Real.rpow_le_rpow_of_exponent_le qone
    (by linarith only [harr,Nat.cast_nonneg (α:=ℝ) r])
  have hX := field_axis_reciprocal (K:=K) (by omega : 4≤r) (show B≤n by omega) hrlin hr
  have hX' : 1/Real.sqrt ((Iq K r-(2*B/r+1):ℕ):ℝ) ≤ 2*(n:ℝ)*W := hX.trans
    (mul_le_mul (by exact_mod_cast Nat.mul_le_mul_left 2 hrn) hr2 (by positivity) (by positivity))
  have hcap' : p≤(4+5*(n:ℝ))*W := by
    rw [div_eq_mul_one_div ((r:ℝ)+3*B+n)] at hcap
    have hc : (r:ℝ)+3*B+n≤5*n := by exact_mod_cast (by omega : r+3*B+n≤5*n)
    linarith only [hcap,hs',hrr,mul_le_mul hc ht (by positivity) (by positivity)]
  have hroot : (5122*(qK K:ℝ)^(-(4:ℝ)*r))^(1/(2048:ℝ)) ≤ 5122*W := by
    rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_mul qpos.le]
    have hc : (5122:ℝ)^(1/(2048:ℝ))≤5122 := calc
      _ ≤ (5122:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = _ := Real.rpow_one _
    exact mul_le_mul hc (Real.rpow_le_rpow_of_exponent_le qone (by linarith only [harr]))
      (by positivity) (by norm_num)
  have hd : ((d+B:ℕ):ℝ) ≤ 2*n := by exact_mod_cast (by omega : d+B≤2*n)
  have hA : 2*(A:ℝ) ≤ 2*n := by exact_mod_cast (by omega : 2*A≤2*n)
  have hc := mul_le_mul (pow_le_pow_left₀ (by positivity) hA 2)
    (pow_le_pow_left₀ (by positivity) hd 2) (by positivity) (by positivity)
  have he : p+1/Real.sqrt ((Iq K r-(2*B/r+1):ℕ):ℝ) ≤ 11*(n:ℝ)*W := by
    nlinarith only [hcap',hX',mul_le_mul_of_nonneg_right hn1 hW]
  have hh := mul_le_mul_of_nonneg_left he (show 0≤(2*(A:ℝ))^2*(((d+B:ℕ):ℝ))^2 by positivity)
  have hhh := hh.trans (mul_le_mul_of_nonneg_right hc (show 0≤11*(n:ℝ)*W by positivity))
  have hnp := mul_le_mul_of_nonneg_right (one_le_pow₀ hn1 (n:=5)) hW
  change _ ≤ 5300*(n:ℝ)^5*W
  nlinarith only [hroot,hhh,hnp,mul_nonneg (pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 5) hW]

end SuperPolyChar2.Part42u
