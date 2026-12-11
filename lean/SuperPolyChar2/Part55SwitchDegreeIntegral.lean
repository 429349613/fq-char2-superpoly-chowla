import SuperPolyChar2.Part55SwitchTriple
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Reciprocal degree masses for the actual switched triangle -/
namespace SuperPolyChar2.Part55SwitchDegreeIntegral
open Finset Filter
open Part55SwitchTriple
open scoped Classical Topology
set_option linter.unusedSectionVars false

private theorem reflect_mem {N y b : ℕ} (hb : b∈Icc y (N-y)) :
    N-b∈Icc y (N-y) := by
  obtain ⟨a,c⟩ := mem_Icc.mp hb
  exact mem_Icc.mpr ⟨by omega,by omega⟩

private theorem reflect_sum (N y : ℕ) (f : ℕ→ℝ) :
    (∑ b∈Icc y (N-y),f (N-b)) = ∑ b∈Icc y (N-y),f b := by
  refine sum_bij (fun b _=>N-b) (fun b hb=>reflect_mem hb) ?_ ?_ (fun _ _=>rfl)
  · intro a ha b hb he
    have ha' := (mem_Icc.mp ha).2
    have hb' := (mem_Icc.mp hb).2
    omega
  · intro b hb
    have bl := (mem_Icc.mp hb).2
    exact ⟨N-b,reflect_mem hb,by omega⟩

/-- Harmonic inner sum. Both high-prime orders are present in the
actual window, and the factor 1/2 cancels exactly by reflection. -/
theorem inverse_degree_mass_harmonic (n z y : ℕ) (zp : 0<z) (yz : z≤y) :
    inverseDegreeMass n z y =
      ∑ a∈(Ico z y).filter (fun a => a+2*y≤n),
        ((n:ℝ)/((a:ℝ)*((n-a:ℕ):ℝ)))*∑ b∈Icc y (n-a-y), (b:ℝ)⁻¹ := by
  unfold inverseDegreeMass window
  rw [sum_filter,sum_product,mul_sum,sum_filter]
  apply sum_congr rfl
  intro a ha
  change (n:ℝ)/2 * (∑ b∈Icc y n,
    if a+b+y≤n then 1/((a:ℝ)*b*(n-a-b:ℕ)) else 0) = _
  rw [←sum_filter]
  have eq : (Icc y n).filter (fun b=>a+b+y≤n) =
      if a+2*y≤n then Icc y (n-a-y) else ∅ := by
    ext b
    by_cases ok : a+2*y≤n
    · rw [ite_eq_left ok]
      simp only [mem_filter,mem_Icc]
      omega
    · rw [ite_eq_right ok]
      constructor
      · intro hb
        obtain ⟨B,C⟩ := mem_filter.mp hb
        have h := (mem_Icc.mp B).1
        exact (ok (by omega)).elim
      · intro hb
        exact (Finset.notMem_empty _ hb).elim
  rw [eq]
  by_cases ok : a+2*y≤n
  · rw [ite_eq_left ok,ite_eq_left ok]
    let N := n-a
    have ap : (0:ℝ)<a := by exact_mod_cast (show 0<a by have := (mem_Ico.mp ha).1;omega)
    have np : (0:ℝ)<N := by exact_mod_cast (show 0<N by dsimp [N]; omega)
    have row (b : ℕ) (hb : b∈Icc y (N-y)) :
        1/((a:ℝ)*b*(N-b:ℕ)) =
          (1/((a:ℝ)*N))*((b:ℝ)⁻¹+((N-b:ℕ):ℝ)⁻¹) := by
      obtain ⟨by',bn⟩ := mem_Icc.mp hb
      have bp : (0:ℝ)<b := by exact_mod_cast (show 0<b by omega)
      have cp : (0:ℝ)<(N-b:ℕ) := by exact_mod_cast (show 0<N-b by omega)
      have nc : (N:ℝ)=(b:ℝ)+(N-b:ℕ) := by exact_mod_cast (show N=b+(N-b) by omega)
      field_simp [ap.ne',bp.ne',cp.ne',np.ne']
      linarith only [nc]
    rw [sum_congr rfl row,←mul_sum,sum_add_distrib,reflect_sum N y (fun b : ℕ => (b:ℝ)⁻¹)]
    ring
  · rw [ite_eq_right ok,ite_eq_right ok,sum_empty,mul_zero]

theorem harmonic_interval_bracket {a b : ℕ} (a0 : 0<a) (ab : a≤b) :
    Real.log ((b:ℝ)/a) ≤ (∑ j∈Icc a b,(j:ℝ)⁻¹) ∧
    (∑ j∈Icc a b,(j:ℝ)⁻¹) ≤ Real.log ((b:ℝ)/a)+(a:ℝ)⁻¹ := by
  let f (x : ℝ) := x⁻¹
  have ap : (0:ℝ)<a := by exact_mod_cast a0
  have bp : (0:ℝ)<b := by exact_mod_cast a0.trans_le ab
  have anti : AntitoneOn f (Set.Icc (a:ℝ) (b:ℝ)) := by
    intro u hu v hv uv
    have A : 0<u := ap.trans_le hu.1
    have B : 0<v := ap.trans_le hv.1
    exact (inv_le_inv₀ B A).mpr uv
  have intg : (∫ x in (a:ℝ)..b,f x)=Real.log ((b:ℝ)/a) :=
    integral_inv_of_pos ap bp
  have below := anti.integral_le_sum_Ico ab
  rw [intg] at below
  have above := anti.sum_le_integral_Ico ab
  rw [intg] at above
  constructor
  · exact below.trans (sum_le_sum_of_subset_of_nonneg
      (by intro j hj; exact mem_Icc.mpr ⟨(mem_Ico.mp hj).1,(mem_Ico.mp hj).2.le⟩)
      (fun _ _ _ => by positivity))
  · have E : (∑ j∈Ico a b, f ((j+1:ℕ):ℝ)) =
        ∑ j∈Ioc a b,f j := by
      refine sum_bij (fun j _ => j+1) ?_ ?_ ?_ (fun _ _=>rfl)
      · intro j hj
        obtain ⟨l,u⟩ := mem_Ico.mp hj
        exact mem_Ioc.mpr ⟨by omega,by omega⟩
      · intro i _ j _ e
        omega
      · intro j hj
        obtain ⟨l,u⟩ := mem_Ioc.mp hj
        exact ⟨j-1,mem_Ico.mpr ⟨by omega,by omega⟩,by omega⟩
    rw [E] at above
    have I : Icc a b = insert a (Ioc a b) := by
      ext j
      simp only [mem_Icc,mem_insert,mem_Ioc]
      omega
    rw [I,sum_insert (by simp)]
    exact (add_le_add_right above _).trans_eq (add_comm _ _)

noncomputable def switchedKernel (Y t : ℝ) : ℝ :=
  Real.log ((1-t-Y)/Y)/(t*(1-t))

theorem kernel_nonneg {Y t : ℝ} (Yp : 0<Y) (tp : 0<t) (hi : t≤1-2*Y) :
    0 ≤ switchedKernel Y t := by
  have a : (1:ℝ)≤(1-t-Y)/Y := (le_div_iff₀ Yp).mpr (by linarith)
  unfold switchedKernel
  exact div_nonneg (Real.log_nonneg a) (mul_nonneg tp.le (by linarith))

theorem kernel_antitone {Y z : ℝ} (Yp : 1/4≤Y) (zp : 0<z) :
    AntitoneOn (switchedKernel Y) (Set.Icc z (1-2*Y)) := by
  intro a ha b hb ab
  have yp : 0<Y := by linarith
  have ap : 0<a := zp.trans_le ha.1
  have bp : 0<b := zp.trans_le hb.1
  have aban : a*(1-a)≤b*(1-b) := by
    have NN : 0≤(b-a)*(1-(a+b)) := by
      apply mul_nonneg (sub_nonneg.mpr ab)
      linarith [ha.2,hb.2]
    nlinarith only [NN]
  have P : 0<a*(1-a) := mul_pos ap (by linarith [ha.2])
  have Q : 0<b*(1-b) := mul_pos bp (by linarith [hb.2])
  have hb1 : 1≤(1-b-Y)/Y := (le_div_iff₀ yp).mpr (by linarith [hb.2])
  have NL : Real.log ((1-b-Y)/Y) ≤ Real.log ((1-a-Y)/Y) :=
      Real.log_le_log (zero_lt_one.trans_le hb1) (div_le_div_of_nonneg_right (by linarith) yp.le)
  unfold switchedKernel
  exact (div_le_div_of_nonneg_right NL Q.le).trans
    (div_le_div_of_nonneg_left ((Real.log_nonneg hb1).trans NL) P aban)

/-- Exact finite mesh error, valid for every antitone real kernel on the
actual mesh interval (including the degenerate one-point interval). -/
theorem antitone_grid_bracket (f : ℝ→ℝ) {n a b : ℕ}
    (hn : 0<n) (ab : a≤b)
    (anti : AntitoneOn f (Set.Icc ((a:ℝ)/n) ((b:ℝ)/n)))
    (end0 : 0≤f ((b:ℝ)/n)) :
    (∫ x in (a:ℝ)/n..(b:ℝ)/n,f x) ≤
        (∑ j∈Icc a b,f ((j:ℝ)/n))/n ∧
      (∑ j∈Icc a b,f ((j:ℝ)/n))/n ≤
        (∫ x in (a:ℝ)/n..(b:ℝ)/n,f x)+f ((a:ℝ)/n)/n := by
  have np : (0:ℝ)<n := by exact_mod_cast hn
  let g (x : ℝ) := f (x/n)
  have ag : AntitoneOn g (Set.Icc (a:ℝ) b) := by
    intro x hx y hy xy
    have cut (t : ℝ) (ht : t∈Set.Icc (a:ℝ) b) : t/n∈Set.Icc ((a:ℝ)/n) ((b:ℝ)/n) :=
      ⟨div_le_div_of_nonneg_right ht.1 np.le,div_le_div_of_nonneg_right ht.2 np.le⟩
    exact anti (cut x hx) (cut y hy) (div_le_div_of_nonneg_right xy np.le)
  have use : (∫ x in (a:ℝ)..b,g x) = (n:ℝ)*(∫ x in (a:ℝ)/n..(b:ℝ)/n,f x) := by
    exact intervalIntegral.integral_comp_div (f:=f) np.ne'
  have low := ag.integral_le_sum_Ico ab
  have up := ag.sum_le_integral_Ico ab
  rw [use] at low up
  have E : (∑ j∈Ico a b,g ((j+1:ℕ):ℝ)) = ∑ j∈Ioc a b,g j := by
    refine sum_bij (fun j _ => j+1) ?_ ?_ ?_ (fun _ _=>rfl)
    · intro j hj
      obtain ⟨l,u⟩ := mem_Ico.mp hj
      exact mem_Ioc.mpr ⟨by omega,by omega⟩
    · intro i _ j _ e; omega
    · intro j hj
      obtain ⟨l,u⟩ := mem_Ioc.mp hj
      exact ⟨j-1,mem_Ico.mpr ⟨by omega,by omega⟩,by omega⟩
  -- The endpoint at b may be negative, so add it explicitly to the
  -- raw lower bound instead of assuming it has a sign.
  have hi : Icc a b = insert a (Ioc a b) := by
    ext j; simp only [mem_Icc,mem_insert,mem_Ioc]; omega
  rw [E] at up
  constructor
  · change _ ≤ (∑ j∈Icc a b,g j)/n
    apply (le_div_iff₀ np).mpr
    rw [mul_comm]
    have sub : Ico a b ⊆ Icc a b :=
      fun j hj => mem_Icc.mpr ⟨(mem_Ico.mp hj).1,(mem_Ico.mp hj).2.le⟩
    apply low.trans (sum_le_sum_of_subset_of_nonneg sub ?_)
    intro j hj hn
    have eq : j=b := by
      have jj := (mem_Icc.mp hj)
      by_contra h
      exact hn (mem_Ico.mpr ⟨jj.1,jj.2.lt_of_ne h⟩)
    subst j
    exact end0
  · change (∑ j∈Icc a b,g j)/n ≤ _
    rw [hi,sum_insert (by simp),add_div]
    apply le_of_le_of_eq (add_le_add_right (div_le_div_of_nonneg_right up np.le) _)
    rw [mul_comm (n:ℝ),mul_div_cancel_right₀ _ np.ne',add_comm]

/-- Finite reciprocal-degree mass versus the true Chen switching
integral. The endpoint and harmonic errors are explicit O(1/n)
whenever the two cutoffs are positive linear functions of n. -/
theorem inverse_degree_mass_integral_bracket {n z y : ℕ} (zp : 0<z)
    (yz : z≤y) (inj : n<3*y) (top : 4*y≥n)
    (nz : z+2*y≤n) :
    (∫ t in ((z:ℝ)/n)..(((n-2*y:ℕ):ℝ)/n), switchedKernel ((y:ℝ)/n) t) ≤
      inverseDegreeMass n z y ∧
    inverseDegreeMass n z y ≤
      (∫ t in ((z:ℝ)/n)..(((n-2*y:ℕ):ℝ)/n), switchedKernel ((y:ℝ)/n) t)+
       switchedKernel ((y:ℝ)/n) ((z:ℝ)/n)/n+2*(n:ℝ)/((z:ℝ)*y) := by
  let b := n-2*y
  let Y : ℝ := (y:ℝ)/n
  let f := switchedKernel Y
  have np : 0<n := by omega
  have nr : (0:ℝ)<n := by exact_mod_cast np
  have yr : (0:ℝ)<y := by exact_mod_cast (show 0<y by omega)
  have zr : (0:ℝ)<z := by exact_mod_cast zp
  have zb : z≤b := by dsimp [b]; omega
  have half : (1/4:ℝ)≤Y := by
    unfold Y
    apply (le_div_iff₀ nr).mpr
    have t : (n:ℝ)≤4*(y:ℝ) := by exact_mod_cast top
    linarith
  have endp : (b:ℝ)/n=1-2*Y := by
    dsimp [b,Y]
    rw [Nat.cast_sub (show 2*y≤n by omega),Nat.cast_mul,Nat.cast_ofNat]
    field_simp
  have aF : AntitoneOn f (Set.Icc ((z:ℝ)/n) ((b:ℝ)/n)) := by
    rw [endp]
    exact kernel_antitone half (div_pos zr nr)
  have E0 : 0≤f ((b:ℝ)/n) :=
    kernel_nonneg (div_pos yr nr) (div_pos (by exact_mod_cast zp.trans_le zb) nr) endp.le
  have grid := antitone_grid_bracket f np zb aF E0
  have domain : (Ico z y).filter (fun a=>a+2*y≤n)=Icc z b := by
    ext a
    simp only [mem_filter,mem_Ico,mem_Icc,b]
    omega
  rw [inverse_degree_mass_harmonic n z y zp yz,domain]
  have line (a : ℕ) (ha : a∈Icc z b) :
      f ((a:ℝ)/n)/n ≤ ((n:ℝ)/((a:ℝ)*(n-a:ℕ)))*∑ j∈Icc y (n-a-y),(j:ℝ)⁻¹ ∧
      ((n:ℝ)/((a:ℝ)*(n-a:ℕ)))*∑ j∈Icc y (n-a-y),(j:ℝ)⁻¹ ≤
        f ((a:ℝ)/n)/n+2/((z:ℝ)*y) := by
    obtain ⟨alo,ahi⟩ := mem_Icc.mp ha
    have ay : y≤n-a-y := by dsimp [b] at ahi; omega
    have ar : (0:ℝ)<a := by exact_mod_cast zp.trans_le alo
    have an : a≤n := by dsimp [b] at ahi; omega
    have ltp : (0:ℝ)<(n-a:ℕ) := by exact_mod_cast (show 0<n-a by omega)
    have dy : y≤n-a := by omega
    have cmp := harmonic_interval_bracket (show 0<y by omega) ay
    let t := (n:ℝ)/((a:ℝ)*(n-a:ℕ))
    have t0 : 0≤t := div_nonneg nr.le (mul_nonneg ar.le ltp.le)
    have raw : t*Real.log (((n-a-y:ℕ):ℝ)/y) = f ((a:ℝ)/n)/n := by
      have arg : (((n-a-y:ℕ):ℝ)/y)=(1-(a:ℝ)/n-Y)/Y := by
        dsimp [Y]
        rw [Nat.cast_sub dy,Nat.cast_sub an]
        field_simp [nr.ne',yr.ne']
      rw [arg]
      dsimp only [f,switchedKernel,t]
      rw [Nat.cast_sub an]
      have na : (n:ℝ)-(a:ℝ)≠0 := sub_ne_zero.mpr (by exact_mod_cast (show n≠a by omega))
      field_simp [nr.ne',ar.ne',na]
    constructor
    · rw [←raw]
      exact mul_le_mul_of_nonneg_left cmp.1 t0
    · have hn2 : n≤2*(n-a) := by dsimp [b] at ahi; omega
      have hi : t≤2/(z:ℝ) := by
        apply (div_le_div_iff₀ (mul_pos ar ltp) zr).mpr
        have D1 : (z:ℝ)*n ≤ (a:ℝ)*n :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast alo) nr.le
        have D2 : (a:ℝ)*n ≤ (a:ℝ)*(2*((n-a:ℕ):ℝ)) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hn2) ar.le
        nlinarith only [D1.trans D2]
      have hi2 : t*(y:ℝ)⁻¹≤2/((z:ℝ)*y) := by
        apply (mul_le_mul_of_nonneg_right hi (by positivity)).trans_eq
        rw [div_eq_mul_inv,mul_assoc,←mul_inv,←div_eq_mul_inv]
      calc _ ≤ t*(Real.log (((n-a-y:ℕ):ℝ)/y)+(y:ℝ)⁻¹) :=
                mul_le_mul_of_nonneg_left cmp.2 t0
           _ ≤ _ := by rw [mul_add,raw]; exact add_le_add_right hi2 _
  have upper := (sum_le_sum (fun a ha => (line a ha).2))
  have lower := (sum_le_sum (fun a ha => (line a ha).1))
  simp_rw [←sum_div] at lower
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at upper
  rw [←sum_div] at upper
  refine ⟨grid.1.trans lower,upper.trans ?_⟩
  have cb : ((Icc z b).card:ℝ)≤n := by
    rw [Nat.card_Icc]
    exact_mod_cast (show b+1-z≤n by dsimp [b]; omega)
  exact add_le_add grid.2 (by
    have L := mul_le_mul_of_nonneg_right cb (show (0:ℝ)≤2/((z:ℝ)*y) by positivity)
    exact L.trans_eq (by ring))

end SuperPolyChar2.Part55SwitchDegreeIntegral
