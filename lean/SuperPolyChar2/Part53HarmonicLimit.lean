import SuperPolyChar2.Part53HarmonicSimplex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # One-dimensional continuous Volterra kernels for the rough layers -/
namespace SuperPolyChar2.Part53HarmonicLimit
open Finset
open scoped Classical Topology
open Part53HarmonicSimplex
open intervalIntegral
noncomputable section

/-- Index k represents k+1 actual factors. Extending the kernel below its
support with clipped integration avoids endpoint discontinuities for k>0. -/
def kernel : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | k+1 => fun x => ∫ t in 1..max 1 (x-1), kernel k t / t

private theorem max_clip {U x : ℝ} (hU : 1 ≤ U) (hx : x ≤ U) :
    max 1 (x-1) ∈ Set.Icc 1 U :=
  ⟨le_max_left _ _,max_le hU (by linarith)⟩

private theorem bound_int {f : ℝ → ℝ} {U C a b : ℝ}
    (ha : a ∈ Set.Icc 1 U) (hb : b ∈ Set.Icc 1 U)
    (hf : ∀ x ∈ Set.Icc 1 U, |f x| ≤ C) :
    |∫ x in a..b, f x| ≤ C * |b-a| := by
  rw [←Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le_const
  intro x hx
  rw [Real.norm_eq_abs]
  apply hf
  rcases le_total a b with h|h
  · rw [Set.uIoc_of_le h] at hx
    exact ⟨ha.1.trans hx.1.le,hx.2.trans hb.2⟩
  · rw [Set.uIoc_comm, Set.uIoc_of_le h] at hx
    exact ⟨hb.1.trans hx.1.le,hx.2.trans ha.2⟩

private theorem int_of_cont {f : ℝ → ℝ} {U a b : ℝ}
    (hf : ContinuousOn f (Set.Icc 1 U)) (ha : a ∈ Set.Icc 1 U) (hb : b ∈ Set.Icc 1 U) :
    IntervalIntegrable f MeasureTheory.volume a b := by
  rcases le_total a b with h|h
  · exact ContinuousOn.intervalIntegrable_of_Icc h (hf.mono (Set.Icc_subset_Icc ha.1 hb.2))
  · exact (ContinuousOn.intervalIntegrable_of_Icc h
      (hf.mono (Set.Icc_subset_Icc hb.1 ha.2))).symm

private theorem div_const_bound {x y B : ℝ} (hy : 1 ≤ y) (hx : |x| ≤ B) :
    |x/y| ≤ B := by
  rw [abs_div, abs_of_pos (by linarith : 0 < y)]
  exact (div_le_self (abs_nonneg _) hy).trans hx

/-- Each kernel and its Volterra integrand are Lipschitz on any compact
interval in [1,∞). This is the only regularity needed for the mesh error. -/
theorem kernel_control (k : ℕ) {U : ℝ} (hU : 1 ≤ U) :
    ∃ L B : ℝ, 0 ≤ L ∧ 0 ≤ B ∧
      (∀ x ∈ Set.Icc 1 U, |kernel k x| ≤ B) ∧
      (∀ x ∈ Set.Icc 1 U, ∀ y ∈ Set.Icc 1 U,
        |kernel k x - kernel k y| ≤ L * |x-y|) := by
  induction k with
  | zero =>
    exact ⟨0,1,by norm_num,by norm_num,fun x _=> by simp [kernel],
      fun x _ y _=>by simp [kernel]⟩
  | succ k ih =>
    obtain ⟨L,B,hL,hB,hmag,hlip⟩ := ih
    have hc : ContinuousOn (kernel k) (Set.Icc 1 U) := by
      have H : LipschitzOnWith L.toNNReal (kernel k) (Set.Icc 1 U) :=
        lipschitzOnWith_iff_dist_le_mul.mpr (by simpa only [Real.dist_eq,Real.coe_toNNReal _ hL] using hlip)
      exact H.continuousOn
    let f (x : ℝ) := kernel k x / x
    have cf : ContinuousOn f (Set.Icc 1 U) :=
      hc.div continuous_id.continuousOn (fun x hx => by have h := hx.1; linarith)
    have F (x) (hx : x ∈ Set.Icc 1 U) : |f x| ≤ B := div_const_bound hx.1 (hmag x hx)
    have h1 : (1:ℝ) ∈ Set.Icc 1 U := ⟨le_rfl,hU⟩
    refine ⟨B,B*(U-1),hB,by positivity,?_,?_⟩
    · intro x hx
      have ha := max_clip hU hx.2
      have H := bound_int h1 ha F
      rw [abs_of_nonneg (sub_nonneg.mpr ha.1)] at H
      exact H.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right ha.2 _) hB)
    · intro x hx y hy
      have ha := max_clip hU hx.2
      have hb := max_clip hU hy.2
      change |(∫ t in 1..max 1 (x-1), f t)-(∫ t in 1..max 1 (y-1), f t)| ≤ _
      rw [integral_interval_sub_left (int_of_cont cf h1 ha) (int_of_cont cf h1 hb)]
      apply (bound_int hb ha F).trans
      apply mul_le_mul_of_nonneg_left _ hB
      rw [max_comm 1 (x-1),max_comm 1 (y-1)]
      simpa only [sub_sub_sub_cancel_right] using abs_max_sub_max_le_abs (x-1) (y-1) 1

private theorem quotient_lip {f : ℝ → ℝ} {L B U : ℝ}
    (hB : 0 ≤ B)
    (hmag : ∀ x ∈ Set.Icc 1 U, |f x| ≤ B)
    (hlip : ∀ x ∈ Set.Icc 1 U, ∀ y ∈ Set.Icc 1 U, |f x-f y| ≤ L * |x-y|)
    {x y : ℝ} (hx : x ∈ Set.Icc 1 U) (hy : y ∈ Set.Icc 1 U) :
    |f x/x - f y/y| ≤ (L+B)*|x-y| := by
  have xp : 0 < x := by have := hx.1; linarith
  have yp : 0 < y := by have := hy.1; linarith
  have invB : |1/x - 1/y| ≤ |x-y| := by
    rw [show 1/x-1/y=(y-x)/(x*y) by field_simp, abs_div,
      abs_of_pos (mul_pos xp yp), abs_sub_comm y x]
    exact div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le hx.1 hy.1)
  have eq : f x/x - f y/y = (f x-f y)/x + f y * (1/x-1/y) := by ring
  rw [eq]
  calc
    _ ≤ |(f x-f y)/x| + |f y*(1/x-1/y)| := abs_add_le _ _
    _ ≤ L*|x-y|+B*|x-y| := add_le_add
      (div_const_bound hx.1 (hlip x hx y hy))
      (by rw [abs_mul]; exact mul_le_mul (hmag y hy) invB (abs_nonneg _) hB)
    _ = _ := by ring

/-- Right-rectangle quadrature on a natural mesh, uniform in the endpoint.
The total error is bounded by the number of cells times the one-cell
Lipschitz error. -/
theorem right_mesh_error {f : ℝ → ℝ} {L U : ℝ} {z a b : ℕ}
    (hz : 0 < z) (za : z ≤ a) (ab : a ≤ b) (hb : (b:ℝ)/(z:ℝ) ≤ U)
    (hL : 0 ≤ L)
    (hlip : ∀ x ∈ Set.Icc 1 U, ∀ y ∈ Set.Icc 1 U, |f x - f y| ≤ L * |x-y|) :
    |(∑ m ∈ Ico a b, f ((m+1:ℕ)/(z:ℝ))/(z:ℝ)) -
      ∫ x in (a:ℝ)/(z:ℝ)..(b:ℝ)/(z:ℝ), f x|
        ≤ ((b-a:ℕ):ℝ) * (L/(z:ℝ)^2) := by
  let g (m : ℕ) : ℝ := (m:ℝ)/(z:ℝ)
  have zp : (0:ℝ)<z := by exact_mod_cast hz
  have gz (m : ℕ) (hz' : z ≤ m) (hb' : m ≤ b) : g m ∈ Set.Icc 1 U := by
    constructor
    · exact (le_div_iff₀ zp).mpr (by simp; exact_mod_cast hz')
    · exact (div_le_div_of_nonneg_right (by exact_mod_cast hb') zp.le).trans hb
  have mono : Monotone g := fun i j h => div_le_div_of_nonneg_right (by exact_mod_cast h) zp.le
  have cf : ContinuousOn f (Set.Icc 1 U) := by
    have H : LipschitzOnWith L.toNNReal f (Set.Icc 1 U) :=
      lipschitzOnWith_iff_dist_le_mul.mpr (by simpa only [Real.dist_eq,Real.coe_toNNReal _ hL] using hlip)
    exact H.continuousOn
  have ig (m) (hm : m ∈ Set.Ico a b) :
      IntervalIntegrable f MeasureTheory.volume (g m) (g (m+1)) :=
    int_of_cont cf (gz _ (za.trans hm.1) (Nat.le_of_lt hm.2))
      (gz _ (by have := hm.1; omega) (by have := hm.2; omega))
  change |(∑ m ∈ Ico a b, f (g (m+1))/(z:ℝ)) - ∫ x in g a..g b, f x| ≤ _
  rw [←sum_integral_adjacent_intervals_Ico (a := g) ab ig,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ Ico a b, L/(z:ℝ)^2 := sum_le_sum ?_
    _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.card_Ico]
  · intro m hm
    have hm' := mem_Ico.mp hm
    have a' := gz m (za.trans hm'.1) (by omega)
    have b' := gz (m+1) (by omega) (by omega)
    have leab := mono (Nat.le_succ m)
    have mesh : g (m+1)-g m = 1/(z:ℝ) := by simp [g,Nat.cast_add]; ring
    have E : (f (g (m+1))/(z:ℝ) - ∫ x in g m..g (m+1), f x) =
        ∫ x in g m..g (m+1), f (g (m+1))-f x := by
      rw [integral_sub (intervalIntegrable_const) (ig m hm'),integral_const,mesh,smul_eq_mul]
      ring
    rw [E,←Real.norm_eq_abs]
    have H := norm_integral_le_of_norm_le_const
      (a := g m) (b := g (m+1)) (C := L/(z:ℝ)) (f := fun x => f (g (m+1)) - f x)
      (fun x hx => by
        rw [Set.uIoc_of_le leab] at hx
        have hX : x ∈ Set.Icc 1 U := ⟨a'.1.trans hx.1.le,hx.2.trans b'.2⟩
        rw [Real.norm_eq_abs]
        refine (hlip _ b' _ hX).trans ?_
        rw [abs_of_nonneg (sub_nonneg.mpr hx.2),←mul_one_div]
        exact mul_le_mul_of_nonneg_left (by rw [←mesh]; linarith [hx.1]) hL)
    rw [mesh,abs_of_pos (by positivity : 0 < 1/(z:ℝ))] at H
    simpa only [div_mul_eq_mul_div, mul_one_div, pow_two, div_div] using H

private theorem sum_split_first {z b : ℕ} (h : z ≤ b) (f : ℕ → ℝ) :
    (∑ m ∈ Icc z b, f m) = (∑ m ∈ Ico z b, f (m+1)) + f z := by
  rw [sum_Ico_add']
  symm
  have e : (Icc z b).erase z = Ico (z+1) (b+1) := by
    ext m
    simp only [mem_erase, mem_Icc, mem_Ico]
    omega
  rw [←e]
  exact sum_erase_add _ _ (mem_Icc.mpr ⟨le_rfl,h⟩)

private theorem mesh_quotient {z m : ℕ} (hz : 0 < z) (zm : z ≤ m) (a : ℝ) :
    (a/((m:ℝ)/(z:ℝ)))/(z:ℝ) = a/(m:ℝ) := by
  have z0 : (z:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hz
  have m0 : (m:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (hz.trans_le zm)
  field_simp [z0,m0]

/-- Uniform O(1/z) convergence for each fixed factor count on n/z in [1,U].
Unlike a pointwise quadrature statement, it can be fed back into the
discrete recurrence at every intermediate degree m in the same mesh. -/
theorem harmonic_uniform (k : ℕ) {U : ℝ} (hU : 1 ≤ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n z : ℕ, 0 < z → z ≤ n → (n:ℝ)/(z:ℝ) ≤ U →
      |harmonicLayer n z (k+1) - kernel k ((n:ℝ)/(z:ℝ))| ≤ C/(z:ℝ) := by
  induction k with
  | zero =>
    exact ⟨0,by norm_num,fun _ _ hz hn _ => by simp [harmonic_one hz hn,kernel]⟩
  | succ k ih =>
    obtain ⟨C,hC,IH⟩ := ih
    obtain ⟨L,B,hL,hB,hmag,hlip⟩ := kernel_control k hU
    refine ⟨U*C+U*(L+B)+B,by positivity,fun n z hz hn hN => ?_⟩
    have zp : (0:ℝ)<z := by exact_mod_cast hz
    rw [harmonic_recurrence n z (k+1) hz (by omega)]
    change |(∑ m ∈ Icc z (n-z), harmonicLayer m z (k+1)/(m:ℝ)) -
      ∫ t in 1..max 1 ((n:ℝ)/(z:ℝ)-1), kernel k t/t| ≤ _
    by_cases h : z ≤ n-z
    · let b := n-z
      let f (x : ℝ) := kernel k x / x
      let g (m : ℕ) := (m:ℝ)/(z:ℝ)
      have b0 : (b:ℝ) = (n:ℝ)-(z:ℝ) := Nat.cast_sub hn
      have gb : g b ≤ U := (div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le _ _) zp.le).trans hN
      have gb1 : 1 ≤ g b := (le_div_iff₀ zp).mpr (by simp; exact_mod_cast h)
      have cB : max 1 ((n:ℝ)/(z:ℝ)-1) = g b := by
        have eq : g b = (n:ℝ)/(z:ℝ)-1 := by dsimp [g];rw [b0];field_simp
        rw [←eq,max_eq_right gb1]
      rw [cB]
      have cardBound : (((Icc z b).card:ℕ):ℝ) ≤ U*(z:ℝ) := by
        rw [Nat.card_Icc]
        calc
          _ ≤ (n:ℝ) := by exact_mod_cast (show b+1-z ≤ n by dsimp [b];omega)
          _ ≤ _ := (div_le_iff₀ zp).mp hN
      have cardRect : ((b-z:ℕ):ℝ) ≤ U*(z:ℝ) := by
        calc
          _ ≤ (n:ℝ) := by exact_mod_cast (show b-z ≤ n by dsimp [b];omega)
          _ ≤ _ := (div_le_iff₀ zp).mp hN
      have gz : g z = 1 := by simp [g,zp.ne']
      have rect := right_mesh_error (f:=f) (L:=L+B) hz (le_refl z) h gb
        (add_nonneg hL hB) (fun x hx y hy => quotient_lip hB hmag hlip hx hy)
      change |(∑ m ∈ Ico z b, f (g (m+1))/(z:ℝ)) - ∫ x in g z..g b, f x| ≤ _ at rect
      rw [gz] at rect
      have rect' := rect.trans (mul_le_mul_of_nonneg_right cardRect
        (show 0 ≤ (L+B)/(z:ℝ)^2 by positivity))
      have rectB : |(∑ m ∈ Ico z b, f (g (m+1))/(z:ℝ)) -
        (∫ x in 1..g b, f x)| ≤ U*(L+B)/(z:ℝ) := by
        convert rect' using 1
        field_simp
      have step : |(∑ m ∈ Icc z b, harmonicLayer m z (k+1)/(m:ℝ)) -
        ∑ m ∈ Icc z b, f (g m)/(z:ℝ)| ≤ U*C/(z:ℝ) := by
        rw [←sum_sub_distrib]
        apply (abs_sum_le_sum_abs _ _).trans
        calc
          _ ≤ ∑ m ∈ Icc z b, C/(z:ℝ)^2 := by
            apply sum_le_sum
            intro m hm
            have H := mem_Icc.mp hm
            have gm : g m ≤ U := (div_le_div_of_nonneg_right (by exact_mod_cast H.2) zp.le).trans gb
            have mp : (0:ℝ) < m := by exact_mod_cast hz.trans_le H.1
            have zm : (z:ℝ) ≤ m := by exact_mod_cast H.1
            dsimp [f,g]
            rw [mesh_quotient hz H.1,←sub_div,abs_div,abs_of_pos mp]
            calc
              _ ≤ (C/(z:ℝ))/(m:ℝ) := div_le_div_of_nonneg_right (IH m z hz H.1 gm) mp.le
              _ ≤ (C/(z:ℝ))/(z:ℝ) := div_le_div_of_nonneg_left (by positivity) zp zm
              _ = _ := by rw [div_div,pow_two]
          _ ≤ _ := by
            rw [sum_const,nsmul_eq_mul]
            have M := mul_le_mul_of_nonneg_right cardBound (show 0 ≤ C/(z:ℝ)^2 by positivity)
            convert M using 1
            field_simp
      have endpoint : |f (g z)/(z:ℝ)| ≤ B/(z:ℝ) := by
        rw [gz,abs_div,abs_of_pos zp]
        exact div_le_div_of_nonneg_right (div_const_bound le_rfl (hmag 1 ⟨le_rfl,hU⟩)) zp.le
      change |(∑ m ∈ Icc z b, harmonicLayer m z (k+1)/(m:ℝ)) -
        ∫ x in 1..g b, f x| ≤ _
      let P := ∑ m ∈ Icc z b, harmonicLayer m z (k+1)/(m:ℝ)
      let R := ∑ m ∈ Icc z b, f (g m)/(z:ℝ)
      let S := ∑ m ∈ Ico z b, f (g (m+1))/(z:ℝ)
      let I := ∫ x in 1..g b, f x
      have e : R = S+f (g z)/(z:ℝ) := sum_split_first h _
      change |P-I| ≤ _
      rw [show P-I = (P-R)+(S-I)+f (g z)/(z:ℝ) by rw [e]; ring]
      exact (abs_add_le _ _).trans (((add_le_add (abs_add_le _ _) le_rfl).trans
        (add_le_add (add_le_add step rectB) endpoint)).trans_eq (by ring))
    · have empty : Icc z (n-z) = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
      have cast : (n:ℝ) < 2*(z:ℝ) := by exact_mod_cast (show n<2*z by omega)
      have X : (n:ℝ)/(z:ℝ)-1 ≤ 1 := by
        have : (n:ℝ)/(z:ℝ) ≤ 2 := (div_le_iff₀ zp).mpr cast.le
        linarith
      rw [empty,sum_empty,max_eq_left X,integral_same,sub_zero,abs_zero]
      positivity


/-- The one-dimensional Volterra limit for every fixed factor count and
every strict-cutoff-compatible moving degree/roughness sequence. -/
theorem harmonic_layer_tendsto (k : ℕ) (n z : ℕ → ℕ) {u : ℝ}
    (hu : 1 < u) (hz : Filter.Tendsto z Filter.atTop Filter.atTop)
    (hr : Filter.Tendsto (fun j => (n j : ℝ)/(z j : ℝ)) Filter.atTop (𝓝 u)) :
    Filter.Tendsto (fun j => harmonicLayer (n j) (z j) (k+1))
      Filter.atTop (𝓝 (kernel k u)) := by
  let g (j : ℕ) : ℝ := (n j : ℝ)/(z j : ℝ)
  have H : ∀ᶠ j in Filter.atTop, g j ∈ Set.Icc 1 (u+1) := by
    filter_upwards [hr.eventually (eventually_ge_nhds hu),hr.eventually (eventually_le_nhds (show u<u+1 by linarith))] with j h₁ h₂
    exact ⟨h₁,h₂⟩
  obtain ⟨C,hC,e⟩ := harmonic_uniform k (show 1 ≤ u+1 by linarith)
  obtain ⟨L,_,hL,_,_,lip⟩ := kernel_control k (show 1 ≤ u+1 by linarith)
  have ez : ∀ᶠ j in Filter.atTop, 0 < z j := (Filter.tendsto_atTop.mp hz 1).mono (fun _ h => h)
  have inv : Filter.Tendsto (fun j => C/(z j : ℝ)) Filter.atTop (𝓝 0) := by
    have Z := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp hz
    simpa only [div_eq_mul_inv,Function.comp_def,mul_zero] using
      (tendsto_inv_atTop_zero.comp Z).const_mul C
  have lim : Filter.Tendsto (fun j => L * |g j-u|) Filter.atTop (𝓝 0) := by
    simpa only [g,sub_self,abs_zero,mul_zero] using
      ((hr.sub (tendsto_const_nhds (x:=u))).abs).const_mul L
  have dominate : ∀ᶠ j in Filter.atTop,
      |harmonicLayer (n j) (z j) (k+1)-kernel k u| ≤ C/(z j:ℝ)+L*|g j-u| := by
    filter_upwards [H,ez] with j hj hjz
    have p : (0:ℝ) < z j := by exact_mod_cast hjz
    have ge : z j ≤ n j := by
      have := (le_div_iff₀ p).mp hj.1
      simp at this
      exact_mod_cast this
    have J := e (n j) (z j) hjz ge hj.2
    have I := lip (g j) hj u ⟨hu.le,by linarith⟩
    rw [show harmonicLayer (n j) (z j) (k+1)-kernel k u =
      (harmonicLayer (n j) (z j) (k+1)-kernel k (g j))+(kernel k (g j)-kernel k u) by ring]
    exact (abs_add_le _ _).trans (add_le_add J I)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have Q : Filter.Tendsto (fun j => C/(z j:ℝ)+L*|g j-u|) Filter.atTop (𝓝 0) := by
    simpa only [add_zero] using inv.add lim
  have T := Metric.tendsto_nhds.mp Q ε he
  filter_upwards [dominate,T] with j h t
  rw [Real.dist_eq,sub_zero] at t
  rw [Real.dist_eq]
  exact h.trans_lt ((le_abs_self _).trans_lt t)


/-- Factor counts ≥2 have no boundary mass: the k+1 factor kernel
vanishes on and below its threshold k+1. -/
theorem kernel_support (k : ℕ) {x : ℝ} (hx : x ≤ (k:ℝ)+2) :
    kernel (k+1) x = 0 := by
  induction k generalizing x with
  | zero =>
    have H : max 1 (x-1) = 1 := max_eq_left (by push_cast at hx; linarith)
    change (∫ t in 1..max 1 (x-1), kernel 0 t/t) = 0
    rw [H,integral_same]
  | succ k ih =>
    change (∫ t in 1..max 1 (x-1), kernel (k+1) t/t) = 0
    calc
      _ = ∫ _ in 1..max 1 (x-1), (0:ℝ) := by
        apply integral_congr
        intro t ht
        rw [Set.uIcc_of_le (le_max_left _ _)] at ht
        have K0 : (0:ℝ) ≤ k := by positivity
        have K1 : (1:ℝ) ≤ (k:ℝ)+2 := by linarith
        have H : t ≤ (k:ℝ)+2 := ht.2.trans (max_le K1 (by push_cast at hx; linarith))
        change kernel (k+1) t / t = 0
        rw [ih H,zero_div]
      _ = 0 := by simp

theorem kernel_nonneg (k : ℕ) (x : ℝ) : 0 ≤ kernel k x := by
  induction k generalizing x with
  | zero => simp [kernel]
  | succ k ih =>
    change 0 ≤ ∫ t in 1..max 1 (x-1), kernel k t / t
    apply integral_nonneg (le_max_left _ _)
    intro t ht
    exact div_nonneg (ih t) (by linarith [ht.1])


end
end SuperPolyChar2.Part53HarmonicLimit

#print axioms SuperPolyChar2.Part53HarmonicLimit.right_mesh_error

#print axioms SuperPolyChar2.Part53HarmonicLimit.harmonic_uniform
#print axioms SuperPolyChar2.Part53HarmonicLimit.harmonic_layer_tendsto

#print axioms SuperPolyChar2.Part53HarmonicLimit.kernel_support

