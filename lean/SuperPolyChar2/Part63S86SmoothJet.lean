import SuperPolyChar2.Part63S86ThreeSmallest
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # Three finite differences of the actual S86 collar

We use a single globally smooth real function, including the flat joints and
zero extension. Only three derivatives are used. The translated signals are
not truncated at the ends of the original summation interval. -/

namespace SuperPolyChar2.Part63.S86.ThreeSmallest

open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Char2Chowla.Part27b1A SuperPolyChar2.Part36b1b
open scoped Classical ContDiff
noncomputable section

/-- A single odd function, not a derivative obtained only on the open shoulder. -/
def psi (t : ℝ) : ℝ :=
  -t * (1 - Real.smoothTransition (t - 1) - Real.smoothTransition (-t - 1))

theorem psi_zero {t : ℝ} (ht : t ≤ -2 ∨ 2 ≤ t) : psi t = 0 := by
  unfold psi
  rcases ht with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : t - 1 ≤ 0),
      Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ -t - 1)]
    ring
  · rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t - 1),
      Real.smoothTransition.zero_of_nonpos (by linarith : -t - 1 ≤ 0)]
    ring

theorem psi_smooth : ContDiff ℝ ∞ psi := by
  have ht : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  unfold psi
  exact (contDiff_id.neg).mul ((contDiff_const.sub
    (ht.comp (contDiff_id.sub contDiff_const))).sub
      (ht.comp (contDiff_id.neg.sub contDiff_const)))

theorem psi_compact : HasCompactSupport psi := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := (-2:ℝ)) (b := 2))
  intro t ht
  have h := Function.mem_support.mp ht
  exact ⟨le_of_not_gt (fun e => h (psi_zero (.inl e.le))),
    le_of_not_gt (fun e => h (psi_zero (.inr e.le)))⟩

/-- Uniform control on the function and its derivatives through order k. -/
def Jet (B : ℝ) : ℕ → (ℝ → ℝ) → Prop
  | 0, f => ∀ t, |f t| ≤ B
  | k+1, f => (∀ t, |f t| ≤ B) ∧ Differentiable ℝ f ∧ Jet B k (deriv f)

theorem Jet.le {B : ℝ} {k : ℕ} {f : ℝ → ℝ} (h : Jet B k f) : ∀ t, |f t| ≤ B := by
  cases k with
  | zero => rw [Jet] at h; exact h
  | succ k => rw [Jet] at h; exact h.1

theorem Jet.mono {B C : ℝ} {k : ℕ} {f : ℝ → ℝ} (h : Jet B k f) (hb : B ≤ C) :
    Jet C k f := by
  induction k generalizing f with
  | zero =>
    rw [Jet]
    exact fun t => (h.le t).trans hb
  | succ k ih =>
    rw [Jet] at h ⊢
    exact ⟨fun t => (h.1 t).trans hb, h.2.1, ih h.2.2⟩

private theorem compact_zero {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : ∃ B : ℝ, 0 ≤ B ∧ Jet B 0 f := by
  obtain ⟨C,hC⟩ := IsCompact.exists_bound_of_continuousOn hc hf.continuous.continuousOn
  refine ⟨max C 0, le_max_right .., ?_⟩
  rw [Jet]
  intro t
  by_cases ht : f t = 0
  · rw [ht, abs_zero]; exact le_max_right ..
  · have h := hC t (subset_tsupport f (Function.mem_support.mpr ht))
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left ..)

private theorem compact_jet (k : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : ∃ B : ℝ, 0 ≤ B ∧ Jet B k f := by
  induction k generalizing f with
  | zero =>
    exact compact_zero hf hc
  | succ k ih =>
    obtain ⟨hd,he⟩ := contDiff_infty_iff_deriv.mp hf
    obtain ⟨C,_,hC⟩ := ih he hc.deriv
    obtain ⟨B,hB,hb⟩ := compact_zero hf hc
    refine ⟨max B C, hB.trans (le_max_left ..), ?_⟩
    rw [Jet]
    exact ⟨fun t => (hb.le t).trans (le_max_left ..), hd, hC.mono (le_max_right ..)⟩

/-- One absolute constant, including the two flat exterior splice endpoints. -/
theorem psi_jet : ∃ B : ℝ, 0 ≤ B ∧ Jet B 3 psi :=
  compact_jet 3 psi_smooth psi_compact

def diff (h : ℝ) (f : ℝ → ℝ) (t : ℝ) := f t - f (t + h)

private theorem diff_le {B h : ℝ} (hh : 0 ≤ h) {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hb : ∀ t, |deriv f t| ≤ B) (t : ℝ) :
    |diff h f t| ≤ B * h := by
  have hg := Convex.norm_image_sub_le_of_norm_deriv_le (f:=f) (x:=t) (y:=t+h)
    (C:=B) (fun u _ => hf u) (fun u _ => by rw [Real.norm_eq_abs]; exact hb u)
    (convex_univ (𝕜:=ℝ)) (Set.mem_univ _) (Set.mem_univ _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left, abs_of_nonneg hh] at hg
  rw [diff, abs_sub_comm]
  exact hg

theorem Jet.diff_step {B h : ℝ} {k : ℕ} {f : ℝ → ℝ}
    (hf : Jet B (k+1) f) (hh : 0 ≤ h) : Jet (B*h) k (diff h f) := by
  induction k generalizing f with
  | zero =>
    change (∀ t, |f t| ≤ B) ∧ Differentiable ℝ f ∧ Jet B 0 (deriv f) at hf
    change ∀ t, |diff h f t| ≤ B*h
    exact diff_le hh hf.2.1 hf.2.2.le
  | succ k ih =>
    rw [Jet] at hf ⊢
    have hd (t) : HasDerivAt (diff h f) (diff h (deriv f) t) t :=
      (hf.2.1 t).hasDerivAt.sub (HasDerivAt.comp_add_const t h (hf.2.1 (t+h)).hasDerivAt)
    have e : deriv (diff h f) = diff h (deriv f) := funext (fun t => (hd t).deriv)
    rw [e]
    exact ⟨diff_le hh hf.2.1 hf.2.2.le, fun t => (hd t).differentiableAt, ih hf.2.2⟩

/-- The integer lattice for a collar of width Y. -/
def point (n : ℕ) (Y : ℝ) (i : ℕ) : ℝ := ((i:ℝ) - n/2) / Y

theorem point_add (n : ℕ) (Y : ℝ) (i d : ℕ) :
    point n Y (i+d) = point n Y i + d / Y := by
  unfold point
  push_cast
  ring

/-- Exact real-line representation even when d exceeds n and n-d truncates. -/
theorem kernel_eq {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 20000 < x) (d : ℕ) :
    kernel x n d = psi (point n (n / x) d) / x := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hx' : 0 < x := by linarith
  let t := point n (n / x) d
  have he : t = ((d:ℝ) - (n:ℝ)/2) * x / n := by
    unfold t point
    rw [div_div_eq_mul_div]
  change _ = psi t / x
  by_cases hd : d ≤ n
  · have hd' : ((n-d:ℕ):ℝ) = n - (d:ℝ) := Nat.cast_sub hd
    have e1 : (1/2 - (d:ℝ)/n)*x = -t := by rw [he]; field_simp; ring
    have e2 : (1/2 - ((n:ℝ)-d)/n)*x = t := by rw [he]; field_simp; ring
    simp only [kernel, shoulder, s86SmoothDegreeWeight, halfWeight, hd', e1, e2, psi]
    rcases le_total (d:ℝ) ((n:ℝ)/2) with h | h
    · have ht : t ≤ 0 := by
        rw [he]
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hx'.le) hn'.le
      rw [max_eq_right (sub_nonneg.mpr h),
        max_eq_left (by linarith : (n:ℝ)/2 - ((n:ℝ)-d) ≤ 0),
        Real.smoothTransition.zero_of_nonpos (by linarith : t - 1 ≤ 0), he]
      field_simp
      ring
    · have ht : 0 ≤ t := by
        rw [he]
        exact div_nonneg (mul_nonneg (sub_nonneg.mpr h) hx'.le) hn'.le
      rw [max_eq_left (sub_nonpos.mpr h),
        max_eq_right (by linarith : 0 ≤ (n:ℝ)/2 - ((n:ℝ)-d)),
        Real.smoothTransition.zero_of_nonpos (by linarith : -t - 1 ≤ 0), he]
      field_simp
      ring
  · have hd' : (n:ℝ) < d := by exact_mod_cast Nat.lt_of_not_ge hd
    have ht : 2 ≤ t := by
      rw [he, le_div_iff₀ hn']
      nlinarith [mul_pos (sub_pos.mpr hd') hx']
    rw [kernel_zero hx hn (Or.inr (by omega : 51*n ≤ 100*d)), psi_zero (.inr ht), zero_div]

variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK

/-- The radical, unlike a squarefree part selecting only exponent one,
retains all distinct prime divisors. -/
theorem profile_radical (x : ℝ) (n m : ℕ) {U : K[X]} (hu : U.Monic) :
    profile x n U m = profile x n (∏ P ∈ irredSuppK U, P) m := by
  let R := ∏ P ∈ irredSuppK U, P
  have hr : R.Monic := monic_prod_of_monic _ _ (fun _ hp => monic_of_mem_irredSuppK hp)
  have hd : R ∣ U := by
    calc
      R ∣ ∏ P ∈ irredSuppK U, P ^ multK U P :=
        prod_dvd_prod_of_dvd _ _ fun P hP => dvd_pow_self P (multK_pos_of_mem_irredSuppK hP).ne'
      _ = U := (monic_eq_prod_irredSuppK hu).symm
  have sub : monicDivisorsK R ⊆ monicDivisorsK U := by
    intro a ha
    obtain ⟨am,ad⟩ := (mem_monicDivisorsK hr.ne_zero).mp ha
    exact (mem_monicDivisorsK hu.ne_zero).mpr ⟨am,ad.trans hd⟩
  symm
  apply sum_subset sub
  intro a ha h
  obtain ⟨am,ad⟩ := (mem_monicDivisorsK hu.ne_zero).mp ha
  have ns : ¬Squarefree a := by
    intro hs
    have inc : irredSuppK a ⊆ irredSuppK U := by
      intro P hP
      obtain ⟨pm,pi,pd⟩ := (mem_irredSuppK_iff am.ne_zero).mp hP
      exact (mem_irredSuppK_iff hu.ne_zero).mpr ⟨pm,pi,pd.trans ad⟩
    apply h
    refine (mem_monicDivisorsK hr.ne_zero).mpr ⟨am, ?_⟩
    exact (eq_prod_irredSuppK_of_monic_sqf am hs).symm ▸
      prod_dvd_prod_of_subset _ _ (fun P => P) inc
  rw [muK_of_not_squarefree ns, Int.cast_zero, zero_mul]

theorem profile_unit (x : ℝ) (n : ℕ) : profile x n (1:K[X]) = kernel x n := by
  have h : monicDivisorsK (1:K[X]) = {1} := by
    ext a
    rw [mem_monicDivisorsK one_ne_zero, mem_singleton]
    exact ⟨fun e => e.1.eq_one_of_isUnit (isUnit_of_dvd_one e.2), fun e =>
      e.symm ▸ ⟨monic_one, dvd_refl _⟩⟩
  funext m
  simp [profile, h, muK_one]

theorem profile_cube (x : ℝ) (n m : ℕ) {U : K[X]} (hu : U.Monic) :
    profile x n U m = cube (irredSuppK U) natDegree (kernel x n) m := by
  have h (P) (hp : P ∈ irredSuppK U) :
      P.Monic ∧ Irreducible P ∧ IsCoprime P 1 :=
    ⟨monic_of_mem_irredSuppK hp, irreducible_of_mem_irredSuppK hp, isCoprime_one_right⟩
  have cop (P) (hp : P ∈ irredSuppK U) (Q) (hq : Q ∈ irredSuppK U) (hne : P ≠ Q) :
      IsCoprime P Q := by
    obtain ⟨pm,pi,_⟩ := h P hp
    obtain ⟨qm,qi,_⟩ := h Q hq
    exact pi.coprime_iff_not_dvd.mpr (fun dv =>
      hne (monic_prime_dvd_prime_eq pm qm pi.prime qi.prime dv))
  have H := profile_factor x n (monic_one (R:=K)) (irredSuppK U) (fun P => P) h cop m
  rw [one_mul, profile_unit] at H
  exact (profile_radical x n m hu).trans H

/-- k available differences leave at most 3-k one-unit extensions of the
left endpoint. The weakest range is [-5,2]. -/
def Supported (k : ℕ) (f : ℝ → ℝ) : Prop :=
  ∀ t, f t ≠ 0 → (k:ℝ) - 5 ≤ t ∧ t ≤ 2

theorem psi_supported : Supported 3 psi := by
  intro t ht
  have h₁ : -2 ≤ t := le_of_not_gt (fun h => ht (psi_zero (.inl h.le)))
  have h₂ : t ≤ 2 := le_of_not_gt (fun h => ht (psi_zero (.inr h.le)))
  exact ⟨by norm_num; exact h₁, h₂⟩

theorem Supported.diff_step {k : ℕ} {f : ℝ → ℝ} (hf : Supported (k+1) f)
    {h : ℝ} (h₀ : 0 ≤ h) (h₁ : h ≤ 1) : Supported k (diff h f) := by
  intro t ht
  by_cases he : f t = 0
  · have he' : f (t+h) ≠ 0 := fun e => ht (by rw [diff, he, e, sub_zero])
    obtain ⟨a,b⟩ := hf _ he'
    push_cast at a
    constructor <;> linarith
  · obtain ⟨a,b⟩ := hf _ he
    push_cast at a
    exact ⟨by linarith, b⟩

theorem support_count {Y : ℝ} (hy : 1 ≤ Y) {k : ℕ} {f : ℝ → ℝ}
    (hf : Supported k f) (n u : ℕ) (S : Finset ℕ)
    (hs : ∀ i ∈ S, f (point n Y (i+u)) ≠ 0) : (S.card:ℝ) ≤ 8 * Y := by
  have hy' : 0 < Y := by linarith
  by_cases he : S.Nonempty
  · let a := S.min' he
    let b := S.max' he
    have ha : a ∈ S := S.min'_mem he
    have hb : b ∈ S := S.max'_mem he
    have hab : a ≤ b := S.min'_le _ hb
    have hI : S ⊆ Icc a b :=
      fun i hi => mem_Icc.mpr ⟨S.min'_le _ hi, S.le_max' _ hi⟩
    have hc := card_le_card hI
    rw [Nat.card_Icc] at hc
    have hc' : (S.card:ℝ) + a ≤ (b:ℝ)+1 := by exact_mod_cast (show S.card+a ≤ b+1 by omega)
    have hL := (hf _ (hs a ha)).1
    have hR := (hf _ (hs b hb)).2
    unfold point at hL hR
    rw [le_div_iff₀ hy'] at hL
    rw [div_le_iff₀ hy'] at hR
    push_cast at hL hR
    nlinarith [show 0 ≤ (k:ℝ) * Y by positivity]
  · rw [not_nonempty_iff_eq_empty.mp he, card_empty, Nat.cast_zero]
    linarith

def sample (n : ℕ) (Y x : ℝ) (f : ℝ → ℝ) (i : ℕ) : ℝ := f (point n Y i) / x

theorem sample_energy {Y x B : ℝ} (hy : 1 ≤ Y) (hx : 0 < x)
    {k : ℕ} {f : ℝ → ℝ} (hf : Supported k f) (hB : ∀ t, |f t| ≤ B)
    (n u : ℕ) (T : Finset ℕ) :
    (∑ i ∈ T, (sample n Y x f (i+u))^2) ≤ 8 * Y * (B/x)^2 := by
  let S := T.filter (fun i => f (point n Y (i+u)) ≠ 0)
  have hc := support_count hy hf n u S (fun _ hi => (mem_filter.mp hi).2)
  calc
    _ = ∑ i ∈ S, (sample n Y x f (i+u))^2 := by
      symm
      apply sum_subset (filter_subset _ _)
      intro i hi h
      have e : f (point n Y (i+u)) = 0 :=
        Classical.byContradiction (fun e => h (mem_filter.mpr ⟨hi,e⟩))
      rw [sample, e, zero_div, zero_pow (by decide : 2 ≠ 0)]
    _ ≤ ∑ _i ∈ S, (B/x)^2 := by
      apply sum_le_sum
      intro i _
      rw [← sq_abs, sample, abs_div, abs_of_pos hx]
      exact pow_le_pow_left₀ (div_nonneg (abs_nonneg _) hx.le)
        (div_le_div_of_nonneg_right (hB _) hx.le) _
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)

omit [Fintype K] in
private theorem cube_rough_energy {Y x B : ℝ} (hy : 1 ≤ Y) (hx : 0 < x)
    {k : ℕ} {f : ℝ → ℝ} (hf : Supported k f) (hB : ∀ t, |f t| ≤ B)
    (n u : ℕ) (T : Finset ℕ) (S : Finset K[X]) :
    (∑ i ∈ T, (cube S natDegree (sample n Y x f) (i+u))^2)
      ≤ 8 * Y * (B/x * 2^S.card)^2 := by
  induction S using Finset.induction_on generalizing u with
  | empty => simpa [cube] using sample_energy hy hx hf hB n u T
  | @insert P S hP ih =>
    let G := cube S natDegree (sample n Y x f)
    calc
      _ ≤ ∑ i ∈ T, (2 * G (i+u)^2 + 2 * G (i+(u+P.natDegree))^2) := by
        apply sum_le_sum
        intro i _
        rw [cube_insert hP, add_assoc]
        change (G _ - G _)^2 ≤ _
        nlinarith only [sq_nonneg (G (i+u) + G (i+(u+P.natDegree)))]
      _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, card_insert_of_notMem hP, pow_succ]
        apply (add_le_add (mul_le_mul_of_nonneg_left (ih u) (by norm_num : (0:ℝ) ≤ 2))
          (mul_le_mul_of_nonneg_left (ih (u+P.natDegree)) (by norm_num : (0:ℝ) ≤ 2))).trans
        exact le_of_eq (by ring)

omit [Fintype K] in
private theorem cube_insert_diff (n : ℕ) (Y x : ℝ) (f : ℝ → ℝ)
    {S : Finset K[X]} {P : K[X]} (hp : P ∈ S) (i : ℕ) :
    cube S natDegree (sample n Y x f) i =
      cube (S.erase P) natDegree (sample n Y x (diff (P.natDegree / Y) f)) i := by
  conv_lhs => rw [← insert_erase hp, cube_insert (notMem_erase _ _)]
  unfold cube
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  rw [← mul_sub, show i + P.natDegree + ∑ Q ∈ a, Q.natDegree =
    (i + ∑ Q ∈ a, Q.natDegree) + P.natDegree by omega]
  simp only [sample, diff, point_add, sub_div]

omit [Fintype K] in
/-- Apply exactly the k least finite differences before any triangle
inequality. The other differences use the finite Euclidean triangle bound. -/
theorem cube_energy {Y x B : ℝ} (hy : 1 ≤ Y) (hx : 0 < x)
    {k : ℕ} {f : ℝ → ℝ} (hf : Supported k f) (hb : Jet B k f)
    (n : ℕ) (T : Finset ℕ) (S : Finset K[X]) (hs : ∀ P ∈ S, (P.natDegree:ℝ) ≤ Y) :
    (∑ i ∈ T, (cube S natDegree (sample n Y x f) i)^2)
      ≤ 8 * Y * (B/x * budget Y k S)^2 := by
  have hy' : 0 < Y := by linarith
  induction k generalizing B f S with
  | zero =>
    simpa only [budget, add_zero] using cube_rough_energy hy hx hf hb.le n 0 T S
  | succ k ih =>
    by_cases he : S = ∅
    · subst S
      simpa [cube, budget] using sample_energy hy hx hf hb.le n 0 T
    · have hp := (first_spec (nonempty_iff_ne_empty.mpr he)).1
      have hh₀ : 0 ≤ ((first S).natDegree:ℝ) / Y := by positivity
      have hh₁ : ((first S).natDegree:ℝ) / Y ≤ 1 := (div_le_one hy').mpr (hs _ hp)
      have h := ih (hf.diff_step hh₀ hh₁) (hb.diff_step hh₀) (S.erase (first S))
        (fun P hP => hs P (mem_of_mem_erase hP))
      simp_rw [cube_insert_diff n Y x f hp]
      rw [budget, ite_eq_right he]
      exact h.trans (le_of_eq (by ring))

/-- Local smooth energy with the actual width Y=n/x, and with the radical
of U handling all multiplicities. The analytic constant comes solely from ψ. -/
theorem profile_energy {x : ℝ} (hx : 20000 < x) {n : ℕ} (hy : 1 ≤ (n:ℝ)/x)
    {B : ℝ} (hb : Jet B 3 psi) {U : K[X]} (hu : U.Monic)
    (hs : ∀ P ∈ irredSuppK U, (P.natDegree:ℝ) ≤ (n:ℝ)/x) :
    (∑ i ∈ range (n - U.natDegree + 1), (profile x n U i)^2) ≤
      (n:ℝ) * (Real.sqrt 8 * B * budget (n/x) 3 (irredSuppK U))^2 / x^3 := by
  have hx' : 0 < x := by linarith
  have hn : 0 < n := by
    by_contra! hz
    rw [show n = 0 by omega, Nat.cast_zero, zero_div] at hy
    linarith
  have eq : kernel x n = sample n (n/x) x psi := funext (kernel_eq hn hx)
  simp_rw [profile_cube x n _ hu, eq]
  apply (cube_energy hy hx' psi_supported hb n _ (irredSuppK U) hs).trans
  apply le_of_eq
  simp only [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 8)]
  ring

universe u

/-- Case 1 of the smooth profile estimate: a single constant works for
all characteristic-two finite fields, cutoffs, cofactors and truncations.
The arithmetic reduction to this sum and the separate heavy-U case are not
asserted here. -/
theorem smooth_profiles :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : Type u} [Field F] [Fintype F] [CharP F 2] (x : ℝ),
      20000 < x → ∀ n : ℕ, 1 ≤ (n:ℝ)/x → ∀ (A : Finset F[X]) (Kmax : ℕ),
      (∀ U ∈ A, U.Monic) → (∀ U ∈ A, 5 * U.natDegree ≤ 2*n) →
      (∀ U ∈ A, ∀ P ∈ irredSuppK U, (P.natDegree:ℝ) < (n:ℝ)/x) →
      (n:ℝ) * (∑ U ∈ A, sieve U * (∑ k ∈ range Kmax,
        exactLayer (Ico ⌈(n:ℝ)/x⌉₊ (n+1)) (k+2) (n-U.natDegree)
          (fun d => |cube univ d (profile x n U) 0|))) ≤
      C * Real.sqrt (1 + Real.log x) / x ^ smoothCollarExponent := by
  obtain ⟨B,hB,hb⟩ := psi_jet
  refine ⟨(1000/27 * Real.exp (3 * Real.sqrt 2)) * (Real.sqrt 8 * B) *
    (73 + 512 * Real.exp 30), by positivity, ?_⟩
  intro F _ _ _ x hx n hy A Kmax hm hu hs
  have hx' : 0 < x := by linarith
  have hy' : 0 < (n:ℝ) / x := by linarith
  let a := ⌈(n:ℝ)/x⌉₊
  have ha : 0 < a := Nat.ceil_pos.mpr hy'
  have han : a ≤ n := Nat.ceil_le.mpr (div_le_self (by positivity) (by linarith))
  have hax : (n:ℝ) ≤ a * x := (div_le_iff₀ hx').mp (Nat.le_ceil _)
  have hl : ((a-1:ℕ):ℝ) ≤ (n:ℝ)/x := by
    rw [Nat.cast_sub ha, Nat.cast_one]
    have h : (a:ℝ) < (n:ℝ)/x + 1 := Nat.ceil_lt_add_one hy'.le
    linarith
  have hp (U) (hU : U ∈ A) (P) (hP : P ∈ irredSuppK U) : P.natDegree ≤ a-1 := by
    have h : P.natDegree < a := Nat.lt_ceil.mpr (hs U hU P hP)
    omega
  have h := sieve_profiles Kmax ha han hx hax hy' A hl hm hu hp
    (show 0 ≤ Real.sqrt 8 * B by positivity)
    (fun U hU => profile_energy hx hy hb (hm U hU) (fun P hP => (hs U hU P hP).le))
  exact h.trans (le_of_eq (by ring))

/-- The full Case 1 profile sum, with the factorial and repeated *degrees*
retained. The first two summands vanish exactly. -/
def profileSum (x : ℝ) (n : ℕ) (A : Finset K[X]) (R : ℕ) : ℝ :=
  (n:ℝ) * ∑ U ∈ A, sieve U * ∑ r ∈ range R,
    exactLayer (Ico ⌈(n:ℝ)/x⌉₊ (n+1)) r (n-U.natDegree)
      (fun d => |cube univ d (profile x n U) 0|)

private theorem layer_vanish {N : ℕ} {F : ℕ → ℝ}
    (h₀ : F 0 = 0) (hN : F N = 0) (D : Finset ℕ) :
    exactLayer D 0 N (fun d => |cube univ d F 0|) = 0 ∧
    exactLayer D 1 N (fun d => |cube univ d F 0|) = 0 := by
  constructor
  · simp [exactLayer, cube, h₀]
  · unfold exactLayer
    apply div_eq_zero_iff.mpr
    left
    apply sum_eq_zero
    intro d _
    split
    next e =>
      have hz : (d 0).val = N := by simpa only [Fin.sum_univ_one] using e
      simp only [show (univ : Finset (Fin 1)) = insert 0 ∅ by decide, cube_insert (notMem_empty _)]
      simp [cube, h₀, hz, hN]
    next => rfl

private theorem root_log {x : ℝ} (hx : 20000 < x) :
    Real.sqrt (1 + Real.log x) ≤ Real.log x := by
  have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have h : 2 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1]
  exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩

/-- The finite stratified input in the normalization of smoothCollarRate.
The only constraints are the small-U layer and the defining strict cut
on its prime factors; no asymptotic energy estimate is an assumption. -/
theorem profileSum_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : Type u} [Field F] [Fintype F] [CharP F 2] (x : ℝ),
      20000 < x → ∀ n : ℕ, 1 ≤ (n:ℝ)/x → ∀ (A : Finset F[X]) (R : ℕ),
      (∀ U ∈ A, U.Monic) → (∀ U ∈ A, 5 * U.natDegree ≤ 2*n) →
      (∀ U ∈ A, ∀ P ∈ irredSuppK U, (P.natDegree:ℝ) < (n:ℝ)/x) →
      profileSum x n A (R+2) ≤ C * smoothCollarRate x := by
  obtain ⟨C,hC,h⟩ := smooth_profiles.{u}
  refine ⟨C,hC,?_⟩
  intro F _ _ _ x hx n hy A R hm hu hs
  have hx' : 0 < x := by linarith
  have hn : 0 < n := by
    by_contra! hz
    rw [show n = 0 by omega, Nat.cast_zero, zero_div] at hy
    linarith
  let D := Ico ⌈(n:ℝ)/x⌉₊ (n+1)
  let L (U : F[X]) (r : ℕ) :=
    exactLayer D r (n-U.natDegree) (fun d => |cube univ d (profile x n U) 0|)
  have eq (U : F[X]) (hU : U ∈ A) :
      (∑ r ∈ range (R+2), L U r) = ∑ k ∈ range R, L U (k+2) := by
    obtain ⟨a,b⟩ := profile_gaps hx hn (hm U hU) (hu U hU)
    have b' : profile x n U (n - U.natDegree) = 0 := b 0 (by simp)
    obtain ⟨e₀,e₁⟩ := layer_vanish (a 0 (by simp)) b' D
    have he : (∑ r ∈ range 2, L U r) = 0 := by
      rw [sum_range_succ, sum_range_one]
      exact (congrArg₂ (·+·) e₀ e₁).trans (zero_add 0)
    rw [Nat.add_comm R, sum_range_add, he, zero_add]
    exact sum_congr rfl (fun k _ => by rw [Nat.add_comm 2 k])
  have e (U : F[X]) (hU : U ∈ A) :
      sieve U * ∑ r ∈ range (R+2), L U r = sieve U * ∑ k ∈ range R, L U (k+2) :=
    congrArg (sieve U * ·) (eq U hU)
  unfold profileSum
  rw [sum_congr rfl e]
  apply (h x hx n hy A R hm hu hs).trans
  rw [smoothCollarRate, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (root_log hx) hC) (by positivity)

end

end SuperPolyChar2.Part63.S86.ThreeSmallest
