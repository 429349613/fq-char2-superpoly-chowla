import SuperPolyChar2.Part53GeneralPooledLimit

/-! # Identification of the actual pooled constants by the classical delay integrals -/
namespace SuperPolyChar2.Part53DickmanBuchstab
open Finset Filter
open scoped Classical Topology
open Part53HarmonicLimit Part53GeneralPooledLimit Part53GeneralRoughPopulation
open Part53FixedRoughBinPrime Char2Chowla.Part27a1 intervalIntegral
noncomputable section

def volterraPartial (c : ℝ) (R : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ range R, c^k * kernel k x

def volterra (c x : ℝ) : ℝ := volterraPartial c ⌈max 1 x⌉₊ x

private theorem partial_eq_of_covers (c x : ℝ) {a b : ℕ}
    (ha : 0 < a) (hx : x ≤ (a:ℝ)+1) (hab : a ≤ b) :
    volterraPartial c a x = volterraPartial c b x := by
  unfold volterraPartial
  apply sum_subset (range_mono hab)
  intro i _ hi
  have h : a ≤ i := by simpa only [mem_range,not_lt] using hi
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (ha.trans_le h))
  have h' : x ≤ (k:ℝ)+2 := by
    have E : (a:ℝ) ≤ (k:ℝ)+1 := by exact_mod_cast h
    linarith
  simp [kernel_support k h']

theorem volterra_eq_partial (c x : ℝ) {R : ℕ} (hR : 0 < R) (hx : x ≤ (R:ℝ)+1) :
    volterra c x = volterraPartial c R x := by
  let m := ⌈max 1 x⌉₊
  have M : max 1 x ≤ (m:ℝ) := Nat.le_ceil _
  have hm : 0 < m := by
    have : (0:ℝ)<(m:ℝ) := lt_of_lt_of_le zero_lt_one ((le_max_left 1 x).trans M)
    exact_mod_cast this
  have hmx : x ≤ (m:ℝ)+1 := by linarith [le_max_right 1 x]
  change volterraPartial c m x = _
  rcases le_total m R with h|h
  · exact partial_eq_of_covers c x hm hmx h
  · exact (partial_eq_of_covers c x hR hx h).symm

private theorem integrable_kernel_div (k : ℕ) {b : ℝ} (hb : 1 ≤ b) :
    IntervalIntegrable (fun t => kernel k t / t) MeasureTheory.volume 1 b := by
  obtain ⟨L,B,hL,hB,hmag,hlip⟩ := kernel_control k hb
  have H : LipschitzOnWith L.toNNReal (kernel k) (Set.Icc 1 b) :=
    lipschitzOnWith_iff_dist_le_mul.mpr (by simpa only [Real.dist_eq,Real.coe_toNNReal _ hL] using hlip)
  exact ContinuousOn.intervalIntegrable_of_Icc hb
    (H.continuousOn.div continuous_id.continuousOn (fun x hx => by have h := hx.1; linarith))

private theorem partial_recurrence (c : ℝ) (R : ℕ) (x : ℝ) :
    volterraPartial c (R+1) x =
      1+c*(∫ t in 1..max 1 (x-1), volterraPartial c R t/t) := by
  unfold volterraPartial
  rw [sum_range_succ']
  simp only [pow_zero,one_mul,kernel]
  have I : (∫ t in 1..max 1 (x-1), (∑ k ∈ range R, c^k * kernel k t)/t) =
      ∑ k ∈ range R, c^k * (∫ t in 1..max 1 (x-1), kernel k t/t) := by
    simp_rw [sum_div,mul_div_assoc]
    rw [integral_finsetSum]
    · simp only [integral_const_mul]
    · intro k _
      exact (integrable_kernel_div k (le_max_left _ _)).const_mul _
  rw [I,mul_sum,add_comm 1]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [pow_succ]
  ring

/-- The stabilized factor-layer sums obey the classical delay integral
without taking any additional analytic limit. -/
theorem volterra_recurrence (c x : ℝ) :
    volterra c x = 1+c*(∫ t in 1..max 1 (x-1), volterra c t/t) := by
  let R := ⌈max 1 x⌉₊
  have M : max 1 x ≤ (R:ℝ) := Nat.le_ceil _
  have hR : 0 < R := by
    have h := lt_of_lt_of_le zero_lt_one ((le_max_left 1 x).trans M)
    exact_mod_cast h
  have RX : x ≤ ((R+1:ℕ):ℝ)+1 := by
    push_cast
    linarith [le_max_right 1 x]
  rw [volterra_eq_partial c x (Nat.succ_pos R) RX,partial_recurrence]
  congr 2
  apply integral_congr
  intro t ht
  rw [Set.uIcc_of_le (le_max_left _ _)] at ht
  have h : t ≤ (R:ℝ)+1 := ht.2.trans (max_le (by linarith [le_max_left 1 x])
    (by linarith [le_max_right 1 x]))
  change volterraPartial c R t/t = volterra c t/t
  rw [volterra_eq_partial c t hR h]

def buchstab (u : ℝ) : ℝ := volterra 1 u/u

def dickman (v : ℝ) : ℝ := volterra (-1) (v+1)

theorem buchstab_delay {u : ℝ} (hu : 1 ≤ u) :
    u * buchstab u = 1 + ∫ t in 1..max 1 (u-1), buchstab t := by
  unfold buchstab
  rw [show u*(volterra 1 u/u)=volterra 1 u by field_simp [show u≠0 by linarith]]
  simpa only [one_mul] using volterra_recurrence 1 u

theorem dickman_delay (v : ℝ) :
    dickman v = 1 - ∫ t in 1..max 1 v, dickman (t-1)/t := by
  unfold dickman
  rw [volterra_recurrence (-1) (v+1)]
  simp only [neg_one_mul,sub_eq_add_neg]
  have I : v+1 + -(1:ℝ) = v := by ring
  have J (t : ℝ) : t + -(1:ℝ) + 1 = t := by ring
  simp only [I,J]

theorem buchstab_positive {u : ℝ} (hu : 0 < u) : 0 < buchstab u := by
  unfold buchstab
  have H : volterra 1 u = 1 + (∑ k ∈ range (⌈max 1 u⌉₊-1), kernel (k+1) u) := by
    have M : max 1 u ≤ (⌈max 1 u⌉₊:ℝ) := Nat.le_ceil _
    have hR : 0 < ⌈max 1 u⌉₊ := by
      have h := lt_of_lt_of_le zero_lt_one ((le_max_left 1 u).trans M)
      exact_mod_cast h
    unfold volterra volterraPartial
    conv_lhs => rw [show ⌈max 1 u⌉₊=⌈max 1 u⌉₊-1+1 by omega,sum_range_succ']
    simp [kernel,add_comm]
  rw [H]
  refine div_pos ?_ hu
  have hn : 0 ≤ ∑ k ∈ range (⌈max 1 u⌉₊-1), kernel (k+1) u :=
    sum_nonneg (fun k _ => kernel_nonneg _ _)
  linarith

/-- Delay integrals uniquely fix the kernels on [1,∞); no external
identification theorem or analytic input is needed. -/
theorem volterra_unique (c : ℝ) (f : ℝ → ℝ)
    (h : ∀ x ≥ 1, f x = 1+c*(∫ t in 1..max 1 (x-1), f t/t)) :
    ∀ x ≥ 1, f x = volterra c x := by
  have B (N : ℕ) : ∀ x ≥ 1, x ≤ (N:ℝ)+1 → f x = volterra c x := by
    induction N with
    | zero =>
      intro x hx hN
      have E : x=1 := by push_cast at hN; linarith
      subst x
      rw [h 1 le_rfl,volterra_recurrence c 1]
      norm_num
    | succ N ih =>
      intro x hx hN
      have X : (x-1) ≤ (N:ℝ)+1 := by push_cast at hN; linarith
      rw [h x hx,volterra_recurrence c x]
      congr 2
      apply integral_congr
      intro t ht
      rw [Set.uIcc_of_le (le_max_left _ _)] at ht
      have N0 : (0:ℝ) ≤ N := by positivity
      have h' : max 1 (x-1) ≤ (N:ℝ)+1 := max_le (by linarith) X
      change f t / t = volterra c t / t
      rw [ih t ht.1 (ht.2.trans h')]
  intro x hx
  exact B ⌈x⌉₊ x hx (by linarith [Nat.le_ceil x])

theorem buchstab_base {u : ℝ} (hu : 1 ≤ u) (hu' : u ≤ 2) :
    buchstab u = 1/u := by
  have E := buchstab_delay hu
  rw [max_eq_left (by linarith : u-1≤1),integral_same,add_zero] at E
  apply (eq_div_iff (show u ≠ 0 by linarith)).2
  simpa [mul_comm] using E

theorem dickman_base {v : ℝ} (hv : v ≤ 1) : dickman v = 1 := by
  rw [dickman_delay, max_eq_left hv, integral_same, sub_zero]


section Actual
variable (K : Type*) [Field K] [Fintype K] [CharP K 2]

def classicalConstant (s : Population) (u : ℝ) : ℝ :=
  match s with
  | .rough => u * buchstab u
  | _ => -dickman (u-1)

theorem strict_pooled_classical (s : Population) {u : ℝ} (hu : 1 < u) :
    Tendsto (fun n : ℕ => (n:ℝ)*total K s n (strictCut u n)/(qK K:ℝ)^n) atTop
      (𝓝 (classicalConstant s u)) := by
  have H := strict_pooled_limit K s hu
  have eq1 (R : ℕ) : (∑ k ∈ range R, (rowSign .rough (k+1)).re * kernel k u) =
      volterraPartial 1 R u := by simp [volterraPartial,rowSign]
  have cast (r : ℕ) : ((-1:ℂ)^r).re = (-1:ℝ)^r := by
    rw [←Complex.ofReal_one,←Complex.ofReal_neg,←Complex.ofReal_pow,Complex.ofReal_re]
  have eq2 (R : ℕ) : (∑ k ∈ range R, (rowSign .moebius (k+1)).re * kernel k u) =
      -volterraPartial (-1) R u := by
    unfold volterraPartial
    rw [←sum_neg_distrib]
    apply sum_congr rfl
    intro k _
    change ((-1:ℂ)^(k+1)).re * kernel k u = -((-1:ℝ)^k * kernel k u)
    rw [cast,pow_succ]
    ring
  have eq3 (R : ℕ) : (∑ k ∈ range R, (rowSign .liouville (k+1)).re * kernel k u) =
      -volterraPartial (-1) R u := by exact eq2 R
  have eq (c : ℝ) : volterraPartial c ⌈u⌉₊ u = volterra c u := by
    symm
    have M := Nat.le_ceil u
    have p : (0:ℝ)<(⌈u⌉₊:ℝ) := by linarith
    exact volterra_eq_partial c u (by exact_mod_cast p) (by linarith)
  cases s
  · rw [eq1,eq] at H
    have E : classicalConstant .rough u = volterra 1 u := by
      unfold classicalConstant buchstab
      field_simp [show u ≠ 0 by linarith]
    rwa [E]
  · rw [eq2,eq] at H
    simpa [classicalConstant,dickman] using H
  · rw [eq3,eq] at H
    simpa [classicalConstant,dickman] using H

theorem strict_pooled_signed_ratio (s : Population) (hs : s ≠ .rough) {u : ℝ} (hu : 1 < u) :
    Tendsto (fun n : ℕ => total K s n (strictCut u n)/total K .rough n (strictCut u n))
      atTop (𝓝 (-dickman (u-1)/(u*buchstab u))) := by
  have up : 0 < u := by linarith
  have nzero : u * buchstab u ≠ 0 := (mul_pos up (buchstab_positive up)).ne'
  have D := (strict_pooled_classical K s hu).div (strict_pooled_classical K .rough hu) nzero
  have C : classicalConstant s u = -dickman (u-1) := by cases s <;> simp_all [classicalConstant]
  rw [C] at D
  apply D.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have zp : (0:ℝ)<n := by exact_mod_cast hn
  have q0 : (qK K:ℝ) ≠ 0 := by exact_mod_cast (show qK K ≠ 0 from Nat.ne_of_gt Fintype.card_pos)
  have scale : (n:ℝ)/(qK K:ℝ)^n ≠ 0 := div_ne_zero zp.ne' (pow_ne_zero _ q0)
  change ((n:ℝ)*total K s n (strictCut u n)/(qK K:ℝ)^n) /
    ((n:ℝ)*total K .rough n (strictCut u n)/(qK K:ℝ)^n) = _
  have E (a : ℝ) : (n:ℝ)*a/(qK K:ℝ)^n = a*((n:ℝ)/(qK K:ℝ)^n) := by ring
  rw [E,E,mul_div_mul_right _ _ scale]

end Actual


end
end SuperPolyChar2.Part53DickmanBuchstab

#print axioms SuperPolyChar2.Part53DickmanBuchstab.buchstab_delay
#print axioms SuperPolyChar2.Part53DickmanBuchstab.dickman_delay
#print axioms SuperPolyChar2.Part53DickmanBuchstab.strict_pooled_signed_ratio

#print axioms SuperPolyChar2.Part53DickmanBuchstab.volterra_unique

