import SuperPolyChar2.Part55OrdinaryRICohortMesh
import SuperPolyChar2.Part55OrdinaryRIWalk

/-! # Turning compact uniform child convergence into an actual labelled row limit -/
namespace SuperPolyChar2.Part55OrdinaryRICompactRow

open Finset Filter Polynomial Set
open Part55OrdinaryMesh Part55OrdinaryRIWindows Part55OrdinaryRITransitions
open Part55OrdinaryRICohortMesh Part55OrdinaryRIHighContract
open scoped Classical Topology

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

theorem row_groups (P : List K[X]) (l u : ℕ) (f : ℕ→ℝ) :
    (∑ p ∈ P.toFinset.filter (fun p=>p.natDegree∈Finset.Ico l u), wt P p*f p.natDegree) =
      ∑ d∈Finset.Ico l u,degreeCoefficient P d (fun _=>True)*f d := by
  let S := P.toFinset.filter (fun p=>p.natDegree∈Finset.Ico l u)
  calc
    _ = ∑ d∈Finset.Ico l u,∑ p∈S.filter (fun p=>p.natDegree=d),wt P p*f p.natDegree :=
      (sum_fiberwise_of_maps_to (fun p hp=>(mem_filter.mp hp).2) _).symm
    _ = _ := by
      apply sum_congr rfl
      intro d hd
      have e : S.filter (fun p=>p.natDegree=d) =
          P.toFinset.filter (fun p=>p.natDegree=d ∧ (fun _ : K[X]=>True) p) := by
        ext p
        simp only [S,mem_filter]
        aesop
      unfold degreeCoefficient
      rw [e,sum_mul]
      refine sum_congr (by ext q; simp) ?_
      intro q hq
      simp only [mem_filter] at hq
      rw [hq.2.1]
      rfl

/-- Fixed separated child band, with no averaging over tied prime labels.
One may feed this theorem a compact uniform error obtained by the separate
sequential compactness lemma. -/
theorem compact_row_tendsto (h : K[X]) (hn : h≠0) (F : ℝ×ℝ→ℝ)
    (f : ℕ→K[X]→ℝ) (s : ℕ→ℝ) (Z l u : ℕ→ℕ) (P : ℕ→List K[X])
    {S T A B σ a b M : ℝ} (Ap : 0< A) (AB : A≤ B) (B1 : B≤1)
    (cf : ContinuousOn F (Set.Icc S T ×ˢ Set.Icc A B))
    (bF : ∀ x ∈ Set.Icc S T ×ˢ Set.Icc A B, |F x|≤ M) (M0 : 0≤ M)
    (sm : σ∈Set.Icc S T) (ha : a∈Set.Icc A B) (hb : b∈Set.Icc A B)
    (st : Tendsto s atTop (𝓝 σ)) (sf : ∀ᶠ n in atTop,s n∈Set.Icc S T)
    (zt : Tendsto Z atTop atTop)
    (lt : Tendsto (fun n=>mesh (Z n) (l n)) atTop (𝓝 a))
    (ut : Tendsto (fun n=>mesh (Z n) (u n)) atTop (𝓝 b))
    (fit : ∀ᶠ n in atTop, l n≤ u n ∧ A≤ mesh (Z n) (l n) ∧ mesh (Z n) (u n)≤ B)
    (data : ∀ᶠ n in atTop, (P n).Nodup ∧
      (P n).Pairwise (fun x y=>y.natDegree≤ x.natDegree) ∧ IsEulerWindow h (Z n) (P n))
    (err : ∀ ε : ℝ, 0< ε → ∀ᶠ n in atTop, ∀ p∈P n,
      p.natDegree∈Finset.Ico (l n) (u n) → |f n p - F (s n,mesh (Z n) p.natDegree)| ≤ ε) :
    Tendsto (fun n=>∑ p∈(P n).toFinset.filter (fun p=>p.natDegree∈Finset.Ico (l n) (u n)),
      wt (P n) p*f n p) atTop (𝓝 (∫ t in a..b, F (σ,t)/t^2)) := by
  obtain ⟨w,_,env⟩ := actual_degree_envelope h hn
  let E (n : ℕ) := ∑ p∈(P n).toFinset.filter (fun p=>p.natDegree∈Finset.Ico (l n) (u n)),
    wt (P n) p*(f n p-F (s n,mesh (Z n) p.natDegree))
  have row0 : Tendsto E atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    let α : ℝ := 10001/10000
    let δ := ε*A^2/(2*α)
    have δp : 0<δ := by dsimp [δ,α]; positivity
    filter_upwards [fit,data,err δ δp,zt.eventually_ge_atTop (max 1 ⌈(w:ℝ)/A⌉₊)] with n ft dat er Zbig
    have Zp : (0:ℝ)< Z n := by exact_mod_cast (show 0< Z n by omega)
    have hz : u n≤ Z n := by
      have Q : (u n:ℝ)/(Z n:ℝ)≤1 := ft.2.2.trans B1
      exact_mod_cast (show (u n:ℝ)≤(Z n:ℝ) by simpa using (div_le_iff₀ Zp).mp Q)
    have scale (d : ℕ) (hd : d∈Finset.Ico (l n) (u n)) :
        w≤ d ∧ (Z n:ℝ)/(d:ℝ)^2 ≤ 1/(A^2*(Z n:ℝ)) := by
      have dl := (mem_Ico.mp hd).1
      have H : A≤ mesh (Z n) d := ft.2.1.trans (div_le_div_of_nonneg_right (by exact_mod_cast dl) Zp.le)
      have D : A*(Z n:ℝ)≤ d := (le_div_iff₀ Zp).mp H
      have W : (w:ℝ)/A ≤ (Z n:ℝ) := (Nat.le_ceil _).trans
        (by exact_mod_cast ((le_max_right 1 _).trans Zbig))
      have WD : (w:ℝ)≤ d := ((div_le_iff₀ Ap).mp W).trans (by simpa only [mul_comm] using D)
      have dp := (mul_pos Ap Zp).trans_le D
      refine ⟨by exact_mod_cast WD,?_⟩
      have H2 := pow_le_pow_left₀ (mul_pos Ap Zp).le D 2
      apply (div_le_div_iff₀ (pow_pos dp _) (by positivity)).mpr
      nlinarith only [H2]
    have pos (p : K[X]) (hp : p∈ P n) : 0≤ wt (P n) p := by
      let S0 : Part55OrdinaryRIWalk.State h :=
        ⟨Z n,Z n,P n,by omega,le_rfl,dat.1,dat.2.1,dat.2.2⟩
      exact Part55OrdinaryRIWalk.selection_nonneg S0 p hp
    have coeffB : (∑ p∈(P n).toFinset.filter (fun p=>p.natDegree∈Finset.Ico (l n) (u n)),wt (P n) p) ≤ α/A^2 := by
      have eq := row_groups (P n) (l n) (u n) (fun _=>1)
      simp only [mul_one] at eq
      rw [eq]
      calc
        _ ≤ ∑ _d∈Finset.Ico (l n) (u n), α/(A^2*(Z n:ℝ)) := by
          apply sum_le_sum
          intro d hd
          have R := env d (Z n) (scale d hd).1 ((mem_Ico.mp hd).2.le.trans hz) (P n) dat.1 dat.2.1 dat.2.2 (fun _=>True)
          exact R.trans (by
            rw [show α*(Z n:ℝ)/(d:ℝ)^2=α*((Z n:ℝ)/(d:ℝ)^2) by ring,
              show α/(A^2*(Z n:ℝ))=α*(1/(A^2*(Z n:ℝ))) by ring]
            exact mul_le_mul_of_nonneg_left (scale d hd).2 (by positivity))
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul,Nat.card_Ico]
          calc
            _ ≤ (Z n:ℝ)*(α/(A^2*(Z n:ℝ))) := mul_le_mul_of_nonneg_right
              (by exact_mod_cast ((Nat.sub_le (u n) (l n)).trans hz)) (by positivity)
            _ = _ := by field_simp [Zp.ne',Ap.ne']
    rw [Real.dist_eq,sub_zero]
    unfold E
    calc
      _ ≤ ∑ p∈(P n).toFinset.filter (fun p=>p.natDegree∈Finset.Ico (l n) (u n)),
        |wt (P n) p*(f n p-F (s n,mesh (Z n) p.natDegree))| := abs_sum_le_sum_abs ..
      _ ≤ ∑ p∈(P n).toFinset.filter (fun p=>p.natDegree∈Finset.Ico (l n) (u n)),wt (P n) p*δ := by
        apply sum_le_sum
        intro p hp
        have pP := List.mem_toFinset.mp (mem_filter.mp hp).1
        rw [abs_mul,abs_of_nonneg (pos p pP)]
        exact mul_le_mul_of_nonneg_left (er p pP (mem_filter.mp hp).2) (pos p pP)
      _ ≤ (α/A^2)*δ := by rw [←sum_mul]; exact mul_le_mul_of_nonneg_right coeffB δp.le
      _ < ε := by
        have E0 : (α/A^2)*δ=ε/2 := by dsimp [δ,α]; field_simp [Ap.ne']
        rw [E0]; linarith
  have limit := cohort_mesh_tendsto h hn F s Z l u P Ap AB B1 cf bF M0 sm ha hb st sf zt lt ut fit data
  have lim := row0.add limit
  simp only [zero_add] at lim
  apply lim.congr
  intro n
  rw [←row_groups]
  unfold E
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro p _
  ring

end SuperPolyChar2.Part55OrdinaryRICompactRow

#print axioms SuperPolyChar2.Part55OrdinaryRICompactRow.compact_row_tendsto
