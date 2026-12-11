import SuperPolyChar2.Part55OrdinaryRIHighContract

/-! # Quantitative high/high contraction of the actual polynomial RI walk -/
namespace SuperPolyChar2.Part55OrdinaryRITruePair

open Finset Polynomial Part55OrdinaryRIGrid Part55OrdinaryRIDiscrete
open Part55OrdinaryRITransitions Part55OrdinaryRIHighContract Part55OrdinaryRIDiscretePair
open Part55OrdinaryRIWindows
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000

noncomputable def highPair (w z R : ℕ) (P : List K[X]) : ℝ :=
  ∑ p ∈ P.toFinset.filter (fun p=>p.natDegree∈Icc w (min z ((R-1)/3))),
    wt P p*highLowerExp w p.natDegree ((R:ℝ)-p.natDegree) (after p P)

private theorem lattice_nat {w m : ℕ} (wm : w ≤ m) (f : ℝ→ℝ) :
    (∑ d ∈ Icc w m, f d) = lattice w m f := by
  rw [show Icc w m = Ico w (m+1) by ext d; simp,
    sum_Ico_eq_sum_range,show m+1-w=m-w+1 by omega]
  simp only [lattice,Nat.cast_add]

/-- The actual two admitted selections contract, with all degree ties
retained, and no assumption on the distribution of primes in each same
degree prefix. The coefficient estimate is the previously verified
aggregate over true suffix Euler ratios. -/
theorem true_pair_contract (h : K[X]) (hn : h≠0) :
    ∃ w : ℕ, 100000≤w ∧ ∀ z R : ℕ, w ≤ z → z≤R → ∀ P : List K[X],
      P.Nodup → P.Pairwise (fun x y=>y.natDegree≤x.natDegree) → IsEulerWindow h z P →
      Real.exp ((R:ℝ)/z) * highPair w z R P < (993/1000:ℝ) := by
  obtain ⟨w,wbig,W⟩ := actual_degree_envelope h hn
  refine ⟨w,wbig,?_⟩
  intro z R wz zR P nd sort win
  let m := min z ((R-1)/3)
  let α : ℝ := 10001/10000
  let G (d : ℕ) : ℝ :=
    α*Real.exp 1^2*Real.exp (-((R:ℝ)/d))*(1/((R:ℝ)/d-1)+1/(w:ℝ))
  have α0 : 0≤α := by dsimp [α]; norm_num
  have w1 : 1≤w := by omega
  have wp : (0:ℝ)<w := by exact_mod_cast (show 0<w by omega)
  have mz : m ≤ z := min_le_left ..
  have mR : 3*m≤R := by
    have e : m≤(R-1)/3 := min_le_right ..
    omega
  have r0 : (0:ℝ)<R := by exact_mod_cast (show 0<R by omega)
  have hr (d : ℕ) (hd : d ≤ m) : 3*(d:ℝ)≤R := by exact_mod_cast (show 3*d≤R by omega)
  have dom (p : K[X]) (pP : p∈P) (d0 : w≤p.natDegree) (d1 : p.natDegree ≤ m) :
    highLowerExp w p.natDegree ((R:ℝ)-p.natDegree) (after p P) ≤ G p.natDegree := by
    let d := p.natDegree
    have dp : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
    obtain ⟨H,e⟩ := after_exists pP
    have tail := (tail_window (e ▸ win) (e ▸ sort)).2
    have nd' : (after p P).Nodup := (List.nodup_cons.mp (List.nodup_append.mp (e ▸ nd)).2.1).2
    have sort' : (after p P).Pairwise (fun x y=>y.natDegree≤x.natDegree) :=
      (List.pairwise_cons.mp (List.pairwise_append.mp (e ▸ sort)).2.1).2
    have zfit : 2*(d:ℝ) ≤ (R:ℝ)-d := by linarith [hr _ d1]
    have B := high_lower_envelope w1 d0 zfit α0 (after p P) tail
      (fun j hj jd => W j d hj jd _ nd' sort' tail)
    have div_eq : ((R:ℝ)-d)/d=(R:ℝ)/d-1 := by rw [sub_div,div_self dp.ne']
    change highLowerExp w d ((R:ℝ)-d) (after p P) ≤
      α*Real.exp 1*Real.exp (-((R:ℝ)-d)/d)*(1/(((R:ℝ)-d)/d)+1/(d:ℝ)) at B
    rw [neg_div,div_eq] at B
    have eq : Real.exp (-((R:ℝ)/d-1)) = Real.exp 1*Real.exp (-((R:ℝ)/d)) := by
      rw [show -((R:ℝ)/d-1)=1+(-((R:ℝ)/d)) by ring,Real.exp_add]
    rw [eq] at B
    have L : 1/(d:ℝ) ≤ 1/w := one_div_le_one_div_of_le wp (by exact_mod_cast d0)
    apply B.trans
    change _ ≤ G d
    unfold G
    rw [show α*Real.exp 1*(Real.exp 1*Real.exp (-((R:ℝ)/d))) =
      α*Real.exp 1^2*Real.exp (-((R:ℝ)/d)) by ring]
    exact mul_le_mul_of_nonneg_left (add_le_add_right L _) (by positivity)
  by_cases wm : w ≤ m
  · have G0 (d : ℕ) (dw : w≤d) (dm : d ≤ m) : 0≤G d := by
      have dp : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
      have h : 3≤(R:ℝ)/d := (le_div_iff₀ dp).mpr (hr d dm)
      unfold G
      have E : 0≤(R:ℝ)/d-1 := by linarith
      positivity
    have B := group_envelope wm mz P win
      (fun d hd dm => W d z hd (dm.trans mz) P nd sort win)
      (fun _=>True) (fun p=>highLowerExp w p.natDegree ((R:ℝ)-p.natDegree) (after p P)) G
      (fun p pP _ hd hdm=>dom p pP hd hdm) G0
    simp only [and_true] at B
    change highPair w z R P ≤ _ at B
    apply (mul_le_mul_of_nonneg_left B (Real.exp_pos _).le).trans_lt
    have M : Real.exp ((R:ℝ)/z) * (∑ d∈Icc w m, (α*(z:ℝ)/(d:ℝ)^2)*G d) =
      α^2*pairBudget (R:ℝ) w m z := by
      unfold pairBudget
      rw [←lattice_nat wm (outer (R:ℝ)),←lattice_nat wm (Part55OrdinaryRIGrid.inner (R:ℝ)),
        sum_div,←sum_add_distrib]
      simp only [←mul_assoc,mul_sum]
      apply sum_congr rfl
      intro d hd
      have dp : (0:ℝ)<d := by exact_mod_cast (show 0<d from Nat.lt_of_lt_of_le (by omega : 0<w) (mem_Icc.mp hd).1)
      have fit := hr d (mem_Icc.mp hd).2
      have posR : 0<(R:ℝ)-d := by linarith
      have U : 1/((R:ℝ)/d-1) = (d:ℝ)/((R:ℝ)-d) := by
        rw [show (R:ℝ)/d-1=((R:ℝ)-d)/d by rw [sub_div,div_self dp.ne']]
        field_simp [dp.ne',posR.ne']
      unfold G outer Part55OrdinaryRIGrid.inner
      rw [U]
      simp only [neg_div]
      ring
    rw [M]
    exact strict_presieve_budget wbig wm mz (by exact_mod_cast zR) (by exact_mod_cast mR) α0 (by rfl)
  · have emp : Icc w m = ∅ := Icc_eq_empty wm
    unfold highPair
    change _ * (∑ p ∈ P.toFinset.filter (fun p=>p.natDegree∈Icc w m),_) < _
    simp [emp]

end SuperPolyChar2.Part55OrdinaryRITruePair

#print axioms SuperPolyChar2.Part55OrdinaryRITruePair.true_pair_contract
