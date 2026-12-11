import SuperPolyChar2.Part55OrdinaryMesh

/-! # Finite-depth RI kernel mesh with varying residual parameter -/
namespace SuperPolyChar2.Part55OrdinaryRIParameterMesh

open Filter MeasureTheory Set Finset Part55OrdinaryMesh
open scoped Classical Topology

/-- Joint continuity on a compact parameter–mesh box allows the integrand
and both grid endpoints to vary. This is the finite-depth input for a
fixed cutoff away from t=0; it does not assert the terminal-path limit. -/
theorem meshSum_parameter_tendsto (f : ℝ×ℝ → ℝ) (s : ℕ→ℝ) (l u : ℕ→ℕ)
    {S T A B σ a b : ℝ} (AB : A≤B) (cf : ContinuousOn f (Set.Icc S T ×ˢ Set.Icc A B))
    (sm : σ∈Set.Icc S T) (ha : a∈Set.Icc A B) (hb : b∈Set.Icc A B)
    (st : Tendsto s atTop (𝓝 σ)) (sf : ∀ᶠ n in atTop,s n∈Set.Icc S T)
    (lt : Tendsto (fun n=>mesh n (l n)) atTop (𝓝 a))
    (ut : Tendsto (fun n=>mesh n (u n)) atTop (𝓝 b))
    (fit : ∀ᶠ n in atTop, l n≤u n ∧ A≤mesh n (l n) ∧ mesh n (u n)≤B) :
    Tendsto (fun n=>meshSum (fun x=>f (s n,x)) n (l n) (u n))
      atTop (𝓝 (∫ x in a..b, f (σ,x))) := by
  have cf0 : ContinuousOn (fun x=>f (σ,x)) (Set.Icc A B) :=
    cf.comp ((continuous_const.prodMk continuous_id).continuousOn) (fun x h=>⟨sm,h⟩)
  have base := meshSum_tendsto (fun x=>f (σ,x)) l u AB cf0 ha hb lt ut fit
  let E (n : ℕ) := meshSum (fun x=>f (s n,x)) n (l n) (u n) -
    meshSum (fun x=>f (σ,x)) n (l n) (u n)
  have L : Tendsto E atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    let e := ε/(1+B-A)
    have epos : 0<e := div_pos ep (by linarith)
    have unif := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous cf
    obtain ⟨δ,δpos,hδ⟩ := Metric.uniformContinuousOn_iff.mp unif e epos
    have sn := (Metric.tendsto_nhds.mp st) δ δpos
    filter_upwards [sf,sn,fit,eventually_gt_atTop (0:ℕ)] with n ns close nf npos
    have np : (0:ℝ)<n := by exact_mod_cast npos
    have mono : Monotone (mesh n) := fun i j ij =>
      div_le_div_of_nonneg_right (by exact_mod_cast ij) np.le
    have hg (j : ℕ) (hj : j∈Finset.Ico (l n) (u n)) :
        |f (s n,mesh n j)-f (σ,mesh n j)| ≤ e := by
      have tt : mesh n j ∈ Set.Icc A B :=
        ⟨nf.2.1.trans (mono (mem_Ico.mp hj).1),(mono (mem_Ico.mp hj).2.le).trans nf.2.2⟩
      have c : dist (s n,mesh n j) (σ,mesh n j)<δ := by rwa [dist_prod_same_right]
      exact (Real.dist_eq (f (s n,mesh n j)) (f (σ,mesh n j)) ▸
        hδ _ ⟨ns,tt⟩ _ ⟨sm,tt⟩ c).le
    rw [Real.dist_eq,sub_zero]
    unfold E meshSum
    rw [←sum_sub_distrib]
    calc _ ≤ ∑ j∈Finset.Ico (l n) (u n), |f (s n,mesh n j)/(n:ℝ)-f (σ,mesh n j)/(n:ℝ)| :=
         abs_sum_le_sum_abs _ _
       _ ≤ ∑ _j∈Finset.Ico (l n) (u n), e/(n:ℝ) := by
         apply sum_le_sum
         intro j hj
         rw [←sub_div,abs_div,abs_of_pos np]
         exact div_le_div_of_nonneg_right (hg j hj) np.le
       _ = e*(mesh n (u n)-mesh n (l n)) := by
         rw [sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.cast_sub nf.1]
         unfold mesh
         ring
       _ ≤ e*(B-A) := mul_le_mul_of_nonneg_left (by linarith [nf.2.1,nf.2.2]) epos.le
       _ < ε := by
         dsimp [e]
         have a : 0<1+B-A := by linarith
         rw [div_mul_eq_mul_div]
         apply (div_lt_iff₀ a).mpr
         nlinarith
  have F := base.add L
  simp only [add_zero] at F
  exact F.congr (fun n=>by unfold E; ring)

end SuperPolyChar2.Part55OrdinaryRIParameterMesh

#print axioms SuperPolyChar2.Part55OrdinaryRIParameterMesh.meshSum_parameter_tendsto
