import SuperPolyChar2.Part49c2BonferroniModuli
import SuperPolyChar2.Part49c3FastSchedule
import SuperPolyChar2.Part46j2SmallTypeI
import SuperPolyChar2.Part47e2SieveTypeI
import SuperPolyChar2.Part46h1MarkedSwap

/-! # From degree-pair bounds to the actual two Bonferroni Type I sums -/

namespace SuperPolyChar2.Part49c

open Finset Filter Polynomial Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part46a Part46f Part46i Part46j2 Part47a Part47e Part46h1
open scoped Classical Topology

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- At the fast schedule, the actual unmarked sieve already has arbitrarily
strong polynomial cancellation from the elementary individual Walsh bound. -/
theorem rapid_unmarked {f : K[X]→ℤ} (ap : ElementaryAP f) (h : K[X]) :
    ∀ᶠ n : ℕ in atTop,
      |∑ F ∈ monics K n, roughWeight K (cutoff (qK K) n) (depth n) F*(f (F+h):ℝ)| ≤
          (qK K:ℝ)^n/(n:ℝ)^5 := by
  classical
  obtain ⟨δ,hd,H⟩ := ap
  let Q := (qK K:ℝ)
  have hq : 2≤Q := by dsimp [Q];exact_mod_cast two_le_qK (K:=K)
  have hp : 0<Q := by linarith
  have hlog : 0<Real.log Q := Real.log_pos (by linarith)
  let u := δ*Real.log Q/2
  have hu : 0<u := by dsimp [u]; positivity
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  have logs := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ)<1)).bound
    (show 0<δ*Real.log Q/320 by positivity)
  have saving := (isLittleO_pow_exp_pos_mul_atTop 5 hu).bound (by norm_num : (0:ℝ)<1/2)
  filter_upwards [parameter_bounds (two_le_qK (K:=K)),ht.eventually logs,ht.eventually saving,
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp ht)).eventually_ge_atTop 1,
    H,eventually_ge_atTop (h.natDegree+1)] with n sched hlogsmall hdec hll rows hn
  let D := modulusBudget (qK K) n
  let z := cutoff (qK K) n
  let k := depth n
  have np : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have small : (Real.log (n:ℝ))^2 ≤ (δ*Real.log Q/320)*(n:ℝ) := by
    simpa only [Real.rpow_two,Real.rpow_one,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (Real.log (n:ℝ))),
      abs_of_nonneg np.le] using hlogsmall
  have budget : (D:ℝ) ≤ δ*n/2 := by
    have bd := sched.2.2.2.2.2
    change (D:ℝ) ≤ (160/Real.log Q)*(Real.log n)^2/Real.log (Real.log n) at bd
    have hr : 0 ≤ (160/Real.log Q)*(Real.log n)^2 := by positivity
    have ll : 1 ≤ Real.log (Real.log n) := hll
    have bd' := bd.trans (div_le_self hr ll)
    have bound := mul_le_mul_of_nonneg_left small (show 0≤160/Real.log Q by positivity)
    apply bd'.trans (bound.trans_eq ?_)
    field_simp;ring
  let T := supports K z k
  let m := fun U : Finset K[X] => ∏ P ∈ U,P
  let w := fun U : Finset K[X] => (-1:ℝ)^U.card
  have hmod (U) (hU : U∈T) : (m U).Monic ∧ (m U).natDegree≤D :=
    ⟨(modulus_spec K hU).1,(modulus_spec K hU).2.1.trans (Nat.mul_le_mul (Nat.sub_le ..) (Nat.sub_le ..))⟩
  have hrow (M : K[X]) (_ : M.Monic) :
      |(progressionSum n M h f:ℝ)| ≤ Q^n*Q^(-δ*n) := by
    have eq := shifted_divisor_row f h (m:=M) (show h.natDegree<n by omega)
    have eq' : (progressionSum n M h f:ℝ)=(classSum f n M 0 h:ℝ) := by
      rw [←eq]; simp [classSum]
    rw [eq']
    exact rows M 0 h ‹M.Monic› (by omega)
  have main := small_typeI_weight_bound f h (show h.natDegree<n by omega) T m
    (modulus_injective K) hmod w (fun i _ => by simp [w,abs_pow])
    (show 0≤Q^n*Q^(-δ*n) by positivity) (fun M hm _ => hrow M hm)
  have he (F : K[X]) : divisorWeight T m w F = roughWeight K z k F :=
    (rough_weight_eq_moduli K z k F).symm
  simp_rw [he] at main
  apply main.trans
  have hpow : Q^D*Q^(-δ*n) ≤ Real.exp (-u*n) := by
    rw [←Real.rpow_natCast, ←Real.rpow_add hp, Real.rpow_def_of_pos hp]
    apply Real.exp_le_exp.mpr
    dsimp [u]
    nlinarith [mul_le_mul_of_nonneg_left budget hlog.le]
  have de : (n:ℝ)^5 ≤ (1/2:ℝ)*Real.exp (u*n) := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg np.le 5),abs_of_pos (Real.exp_pos _)] using hdec
  change 2*Q^D*(Q^n*Q^(-δ*n)) ≤ Q^n/(n:ℝ)^5
  apply (le_div_iff₀ (pow_pos np 5)).mpr
  have he' : 2*Real.exp (-u*n)*(n:ℝ)^5 ≤ 1 := by
    rw [neg_mul,Real.exp_neg]
    field_simp
    linarith
  calc
    _ = Q^n*(2*(n:ℝ)^5*(Q^D*Q^(-δ*n))) := by ring
    _ ≤ Q^n*(2*(n:ℝ)^5*Real.exp (-u*n)) := by gcongr
    _ ≤ Q^n*1 := by gcongr;linarith
    _ = _ := mul_one _

omit [CharP K 2] in
private theorem full_marked (f : K[X]→ℤ) (h : K[X]) (n z k lo hi : ℕ) :
    (∑ F ∈ monics K n, (∑ P ∈ band lo hi F, roughWeight K z k (F/P))*(f (F+h):ℝ)) =
      ∑ D ∈ Icc lo hi, ∑ F ∈ monics K n, (∑ P ∈ monicIrredFinsetK K D,
        if P∣F then roughWeight K z k (F /ₘ P) else 0)*(f (F+h):ℝ) := by
  classical
  rw [sum_comm]
  apply sum_congr rfl
  intro F hF
  rw [←sum_mul]
  congr 1
  have hm := (mem_monic_layer.mp hF).1
  have maps (P : K[X]) (hp : P∈band lo hi F) : P.natDegree∈Icc lo hi := mem_Icc.mpr (mem_filter.mp hp).2
  rw [←sum_fiberwise_of_maps_to maps]
  apply sum_congr rfl
  intro d hd
  rw [←sum_filter]
  have he : (band lo hi F).filter (fun P => P.natDegree=d) =
      (monicIrredFinsetK K d).filter (fun P => P∣F) := by
    ext P
    simp only [band,mem_filter,Multiset.mem_toFinset,Polynomial.mem_normalizedFactors_iff hm.ne_zero,
      mem_monicIrredFinsetK_iff]
    have := mem_Icc.mp hd
    aesop
  rw [he]
  apply sum_congr rfl
  intro P hP
  rw [divByMonic_eq_div _ (mem_monicIrredFinsetK_iff.mp (mem_filter.mp hP).1).1]

/-- Per-layer BV on the signed modulus weights pays one count of each
degree index. No unmarked BV or principal-character estimate is assumed. -/
theorem rough_typeI_from_degree_pairs {f : K[X]→ℤ} (ap : ElementaryAP f) (h : K[X]) :
    ∀ᶠ n : ℕ in atTop,
      let q := qK K
      let z := cutoff q n
      let k := depth n
      ∀ lo hi : ℕ, hi≤n →
        (∀ D∈Icc lo hi, ∀ l∈range (k*z+1),
          |∑ P ∈ monicIrredFinsetK K D, ∑ d ∈ smallModuli K z k l,
            smallSign d*(progressionSum n (P*d) h f:ℝ)| ≤ (q:ℝ)^n/(n:ℝ)^7) →
        roughTypeIMass K f h n z k lo hi ≤ (q:ℝ)^n/(n:ℝ)^4 := by
  filter_upwards [rapid_unmarked ap h,(fast_geometry (two_le_qK (K:=K)) 0).choose_spec.2,
    eventually_ge_atTop (max (h.natDegree+1) 20)] with n unmarked geo hn
  intro q z k lo hi hhi rows
  let D := k*z
  have hh : h.natDegree<n := by omega
  have p : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have qpos : 0<(q:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K))
  have ss := marked_layers_bound f hh z k lo hi rows
  rw [←full_marked] at ss
  have dsmall : 200*D≤n := geo.2.2.2.2.2.2.1
  have hd : k*z+1≤n := by dsimp only [D] at dsmall;omega
  have hi' : (Icc lo hi).card≤n+1 := by rw [Nat.card_Icc];omega
  have cost : ((Icc lo hi).card:ℝ)*((k*z+1:ℕ):ℝ) ≤ ((n:ℝ)+1)*n := by
    exact_mod_cast Nat.mul_le_mul hi' hd
  have scaled := mul_le_mul_of_nonneg_right cost
    (show 0≤(q:ℝ)^n/(n:ℝ)^7 by positivity)
  push_cast at scaled
  change _ ≤ (q:ℝ)^n/(n:ℝ)^4
  apply (add_le_add unmarked (ss.trans scaled)).trans
  have nbig : 20≤(n:ℝ) := by exact_mod_cast (by omega : 20≤n)
  have slack : 1/(n:ℝ)^5 + ((n:ℝ)+1)*n*(1/(n:ℝ)^7) ≤ 1/(n:ℝ)^4 := by
    field_simp
    nlinarith only [nbig, mul_nonneg (by linarith : 0≤(n:ℝ)-3) p.le]
  calc
    _ = (q:ℝ)^n*(1/(n:ℝ)^5 + ((n:ℝ)+1)*n*(1/(n:ℝ)^7)) := by ring
    _ ≤ (q:ℝ)^n*(1/(n:ℝ)^4) := mul_le_mul_of_nonneg_left slack (by positivity)
    _ = _ := by ring

end SuperPolyChar2.Part49c
