import SuperPolyChar2.Part41n6DilatedSchedule

/-! # A leading coefficient slice of an additive Walsh estimate -/
namespace SuperPolyChar2.Part42w
open Polynomial Finset Filter Char2Chowla.Part1 Char2Chowla.Part25d1 Char2Chowla.Part27a1
open SuperPolyChar2.Part32d SuperPolyChar2.Part34 SuperPolyChar2.Part37f
open SuperPolyChar2.Part39a SuperPolyChar2.Part41n SuperPolyChar2.Part41n6
open scoped Classical Topology
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK fintypeDegreeLTK

private theorem real_sign (x : ZMod 2) : (signZ2 x : ℝ) = walshSign x := by
  fin_cases x <;> rfl

private theorem orthogonal_coeff (x : K) :
    ∑ t : K, walshSign (trK (t*(x+1))) = if x=1 then (qK K:ℝ) else 0 := by
  classical
  let γ : K →+ ZMod 2 := trK.comp (AddMonoidHom.mulRight (x+1))
  have e := sum_primal_walshSign γ
  by_cases hx : x=1
  · subst x; simp [CharTwo.add_self_eq_zero,walshSign_zero,qK]
  · have ha : x+1 ≠ 0 := by
      intro h
      apply hx
      calc x = (x+1)+1 := by rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
           _ = 1 := by rw [h,zero_add]
    have hγ : γ≠0 := by
      obtain ⟨u,hu⟩ := trK_ne_zero (K:=K)
      intro hz
      have H := DFunLike.congr_fun hz (u/(x+1))
      change trK ((u/(x+1))*(x+1))=0 at H
      exact hu (by simpa only [div_mul_cancel₀ _ ha] using H)
    simpa only [γ,AddMonoidHom.comp_apply,AddMonoidHom.mulRight_apply,ite_eq_right hx,
      ite_eq_right hγ] using e

omit [Fintype K] in
private theorem trace_sum (x t : K) :
    walshSign (trK (t*(x+1))) = walshSign (trK t) * walshSign (trK (t*x)) := by
  rw [mul_add,mul_one,add_comm,map_add,walshSign_add]

private noncomputable def coeffChar (t : K) (n : ℕ) : K[X] →+ ZMod 2 :=
  trK.comp ((AddMonoidHom.mulLeft t).comp (Polynomial.lcoeff K n).toAddMonoidHom)

omit [Fintype K] [CharP K 2] in
private theorem coeff_is_monic {n : ℕ} {x : degreeLT K (n+1)} (hx : x.1.coeff n=1) :
    x.1.Monic ∧ x.1.natDegree=n := by
  have h0 : x.1≠0 := by intro hz;rw [hz,coeff_zero] at hx;exact zero_ne_one hx
  have hdeg := natDegree_lt_of_mem_degreeLTK x.2 h0
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one n (by omega) hx,
    natDegree_eq_of_le_of_coeff_ne_zero (by omega) (hx ▸ one_ne_zero)⟩

omit [CharP K 2] in
private theorem sum_on_slice (n : ℕ) (f : K[X] → ℝ) :
    (∑ x : degreeLT K (n+1), if x.1.coeff n=1 then f x.1 else 0) =
      ∑ x : MonicDegK K n, f x.1 := by
  classical
  rw [←Finset.sum_filter]
  refine Finset.sum_bij (fun x hx => (⟨x.1,coeff_is_monic (mem_filter.mp hx).2⟩ : MonicDegK K n))
    (fun _ _ => mem_univ _) (fun _ _ _ _ H => Subtype.ext (congrArg (fun v : MonicDegK K n => v.1) H)) ?_ (fun _ _ => rfl)
  intro a _
  let x : degreeLT K (n+1) := ⟨a.1,mem_degreeLTK_of_natDegree_lt (by rw [a.2.2];omega)⟩
  have htop := a.2.1.coeff_natDegree
  rw [a.2.2] at htop
  exact ⟨x,mem_filter.mpr ⟨mem_univ _,htop⟩,rfl⟩

/-- The coefficient cut costs a factor equal to the size of its residue field. -/
theorem leading_slice {n : ℕ} (f : K[X] → ℝ) {E : ℝ}
    (H : ∀ t : K, |wAvg (fun x : degreeLT K (n+1) =>
      f x.1*walshSign (trK (t*x.1.coeff n)))| ≤ E) :
    |wAvg (fun a : MonicDegK K n => f a.1)| ≤ (qK K:ℝ)*E := by
  let V := degreeLT K (n+1)
  have hq : 0<(qK K:ℝ) := by exact_mod_cast qK_pos (K:=K)
  have row (x : V) : ∑ t : K, f x.1*walshSign (trK (t*(x.1.coeff n+1))) =
      (qK K:ℝ)*(if x.1.coeff n=1 then f x.1 else 0) := by
    rw [←Finset.mul_sum,orthogonal_coeff]
    split <;> ring
  have eqn : wAvg (fun a : MonicDegK K n => f a.1) =
      ∑ t : K, walshSign (trK t)*wAvg (fun x : V => f x.1*walshSign (trK (t*x.1.coeff n))) := by
    unfold wAvg
    rw [card_monicDegK]
    change _ = ∑ t : K, walshSign (trK t)*((∑ x : V, f x.1*walshSign (trK (t*x.1.coeff n)))/
      (Fintype.card (degreeLT K (n+1)):ℝ))
    rw [card_degreeLTK]
    simp only [Nat.cast_pow,←mul_div_assoc,Finset.mul_sum,←Finset.sum_div]
    rw [Finset.sum_comm]
    have hrow (x : V) : (∑ t : K, walshSign (trK t)*(f x.1*walshSign (trK (t*x.1.coeff n)))) =
        (qK K:ℝ)*(if x.1.coeff n=1 then f x.1 else 0) := by
      rw [←row x]
      exact Finset.sum_congr rfl (fun t _ => by rw [trace_sum];ring)
    simp_rw [hrow]
    rw [←Finset.mul_sum,sum_on_slice,pow_succ]
    field_simp
  rw [eqn]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  have hs (t : K) : |walshSign (trK t)|=1 := by unfold walshSign;split <;> norm_num
  apply (Finset.sum_le_sum (g:=fun _ => E) (fun t _ => by rw [abs_mul,hs,one_mul];exact H t)).trans_eq
  simp [qK,nsmul_eq_mul]

omit [Fintype K] [CharP K 2] in
private theorem upper_degree_drop {n : ℕ} (c z : K[X]) (hc : c.Monic)
    (hz : z.Monic) (hdz : z.natDegree=n+1+2*c.natDegree) :
    (z-c^2*X^(n+1)).natDegree<n+1+2*c.natDegree := by
  have hm := (hc.pow 2).mul (monic_X_pow (n+1))
  have hd : (c^2*X^(n+1)).natDegree=z.natDegree := by
    rw [natDegree_mul (hc.pow 2).ne_zero (pow_ne_zero _ X_ne_zero),
      hc.natDegree_pow,natDegree_X_pow,hdz]
    omega
  have he : z.degree=(c^2*X^(n+1)).degree := by
    rw [degree_eq_natDegree hz.ne_zero,degree_eq_natDegree hm.ne_zero,hd]
  have hv := degree_sub_lt_left he hz.ne_zero (hz.leadingCoeff.trans hm.leadingCoeff.symm)
  by_cases hzero : z-c^2*X^(n+1) = 0
  · rw [hzero,natDegree_zero];omega
  · rw [degree_eq_natDegree hzero,degree_eq_natDegree hz.ne_zero,hdz] at hv
    exact WithBot.coe_lt_coe.mp hv

omit [Fintype K] in
private theorem upper_core {n k : ℕ} (c z : Fin k → K[X]) (i j : Fin k) :
    rowCore c (fun l => z l-(c l)^2*X^(n+1)) i j = rowCore c z i j := by
  dsimp only [rowCore]
  linear_combination -(c i^2*c j^2*X^(n+1)) * (two_eq_zero_polyK (K:=K))

omit [Fintype K] in
private theorem lifted_phase (n : ℕ) (t : K) (x : degreeLT K (n+1)) :
    (coeffChar t n) (monicOfDegLT (n+1) x).1=trK (t*x.1.coeff n) := by
  change trK (t*(X^(n+1)+x.1).coeff n)=_
  rw [coeff_add,coeff_X_pow,ite_eq_right (by omega),zero_add]

omit [Fintype K] in
private theorem lifted_row (n : ℕ) (c z : K[X]) (x : degreeLT K (n+1)) :
    c^2*(monicOfDegLT (n+1) x).1+(z-c^2*X^(n+1))=c^2*x.1+z := by
  change c^2*(X^(n+1)+x.1)+(z-c^2*X^(n+1))=_
  ring

private theorem monic_mean_eq {n : ℕ} (f : K[X]→ℝ) :
    wAvg (fun x : degreeLT K n => f (monicOfDegLT n x).1)=
      wAvg (fun a : MonicDegK K n => f a.1) := by
  have he := (monicOfDegLT (K:=K) n).sum_comp (fun a : MonicDegK K n => f a.1)
  rw [wAvg,wAvg,card_degreeLTK,card_monicDegK,he]

/-- Embedding a monic polynomial as the next coefficient slice lowers every
upper shift while preserving all determinant conditions. -/
theorem upper_dilated_walsh_transfer {k n : ℕ} (c z : Fin k → K[X])
    (hc : ∀ i, (c i).Monic) (high : ∀ i, (z i).Monic ∧ (z i).natDegree=n+1+2*(c i).natDegree)
    (hdet : ∀ i j, i≠j → rowCore c z i j≠0) {E : ℝ}
    (H : ∀ v : Fin k → K[X], (∀ i,(v i).natDegree<n+1+2*(c i).natDegree) →
      (∀ i j,i≠j → rowCore c v i j≠0) → ∀ γ : K[X] →+ ZMod 2,
      |wAvg (dilWalsh c v (n+1) γ)| ≤ E) :
    |wAvg (dilCorrIntegrandK c z n)| ≤ (qK K:ℝ)*E := by
  let v i := z i-(c i)^2*X^(n+1)
  let f (x : K[X]) := ((∏ i,muK ((c i)^2*x+z i):ℤ):ℝ)
  have ho (i) : (v i).natDegree<n+1+2*(c i).natDegree :=
    upper_degree_drop (c i) (z i) (hc i) (high i).1 (high i).2
  have det (i j : Fin k) (hne : i≠j) : rowCore c v i j≠0 := by
    rw [show rowCore c v i j = rowCore c z i j from upper_core (n:=n) c z i j]
    exact hdet i j hne
  have eqn (t : K) : (fun x : degreeLT K (n+1) => f x.1*walshSign (trK (t*x.1.coeff n))) =
      dilWalsh c v (n+1) (coeffChar t n) := by
    funext x
    simp only [dilWalsh,dilCorrIntegrandK,v,lifted_row,lifted_phase,real_sign,f]
  change |wAvg (fun x : degreeLT K n => f (monicOfDegLT n x).1)| ≤ _
  rw [monic_mean_eq]
  apply leading_slice (n:=n) f
  intro t
  rw [eqn]
  exact H v ho det (coeffChar t n)

/-- The estimate holds on the full original monic space, uniformly over all
monic upper shifts and all nondegenerate square slopes of the indicated size. -/
theorem dilated_upper_exponential (k : ℕ) (hk : 1≤k) :
    ∀ᶠ n : ℕ in atTop, ∀ c z : Fin k → K[X], (∀ i,(c i).Monic) →
      (∀ i,(c i).natDegree ≤ Part41i.unitWidth k (n+1)) →
      (∀ i, (z i).Monic ∧ (z i).natDegree=n+2*(c i).natDegree+1) →
      (∀ i j,i≠j → rowCore c z i j≠0) →
      |wAvg (dilCorrIntegrandK c z n)| ≤ (qK K:ℝ)*(qK K:ℝ)^(-(rate k/2)*(n+1:ℕ)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (dilated_rows_exponential_walsh (K:=K) k hk)
  filter_upwards [eventually_ge_atTop N] with n hn c z hc hB hz hd
  apply upper_dilated_walsh_transfer c z hc (fun i => ⟨(hz i).1,by rw [(hz i).2];omega⟩) hd
  intro v hv hdet γ
  exact hN (n+1) (by omega) c v γ hc hB hv hdet

end SuperPolyChar2.Part42w
