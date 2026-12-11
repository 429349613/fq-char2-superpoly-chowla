import SuperPolyChar2.Part52PrimeBudget

/-! # One cube cutoff for the entire strip -/
namespace SuperPolyChar2.Part52StripBudget
open Filter Real Char2Chowla.Part27a1 Part52PrimeBudget Part52PrimeSieveError
open scoped Topology
variable {K : Type*} [Field K] [Fintype K]

theorem uniform (R b z : ℕ→ℕ) (bg : Tendsto b atTop atTop)
    (room : ∀ᶠ n in atTop, 6*R n≤b n ∧ n≤4*b n ∧ z n≤n) :
    ∀ᶠ n in atTop, ∀ m∈Finset.Icc (b n) n,
      scaledBudget K (R n) (cubeCut (b n)) m≤(qK K:ℝ)^m/(z n:ℝ) ∨ z n=0 := by
  let q : ℝ := qK K
  have q1 : 1<q := by dsimp [q]; exact_mod_cast (Fintype.one_lt_card : 1<Fintype.card K)
  have qp : 0<q := zero_lt_one.trans q1
  have hc0 : Tendsto cubeCut atTop atTop := by
    unfold cubeCut
    exact (tendsto_nat_floor_atTop (α:=ℝ)).comp
      ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp tendsto_natCast_atTop_atTop)
  have hc := hc0.comp bg
  have ht : Tendsto (fun n => (cubeCut (b n):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hc
  have hu : Tendsto (fun n => (cubeCut (b n):ℝ)+1) atTop atTop := by
    refine tendsto_atTop.mpr (fun x => ?_)
    filter_upwards [ht.eventually_ge_atTop x] with _ hx
    linarith
  let g (n : ℕ) :=
    (3*Real.exp 3*4^8*q)*((cubeCut (b n):ℝ)+1)^24 *
     Real.exp (-Real.log q*((cubeCut (b n):ℝ)+1))
  have hg : Tendsto g atTop (𝓝 0) := by
    have e := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (24:ℝ) (Real.log q)
      (Real.log_pos q1)).comp hu).const_mul (3*Real.exp 3*4^8*q)
    simpa only [g, Function.comp_apply, show (24:ℝ)=((24:ℕ):ℝ) by norm_num, Real.rpow_natCast, mul_zero, mul_assoc] using e
  filter_upwards [room,bg.eventually_ge_atTop 4,hc.eventually_ge_atTop 2,
    ht.eventually_ge_atTop (224*Real.log q),(tendsto_order.mp hg).2 1 (by norm_num)]
    with n ⟨Rlo,nB,zn⟩ B4 T2 Tlog cost
  intro m hm
  by_cases zz : z n=0
  · exact Or.inr zz
  left
  obtain ⟨ml,mh⟩ := Finset.mem_Icc.mp hm
  have mp : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
  have zp : (0:ℝ)<z n := by exact_mod_cast (show 0<z n by omega)
  have cubes := cubeCut_cubes (b n)
  have H := normalized_budget_le (K:=K) 2 T2 (cubes.1.trans ml) (Rlo.trans ml) Tlog
  let t := cubeCut (b n)
  have near : 1+(m:ℝ)≤4*((t:ℝ)+1)^3 := by
    have Hn : (m:ℝ)≤4*(b n:ℝ) := by exact_mod_cast (mh.trans nB)
    have Hc : (b n:ℝ)+1≤((t:ℝ)+1)^3 := by
      dsimp [t]
      exact_mod_cast cubes.2
    linarith
  have eq : q*Real.exp (-Real.log q*((t:ℝ)+1))=(q^t)⁻¹ := by
    rw [show -Real.log q*((t:ℝ)+1) = -((t:ℝ)*Real.log q)+(-Real.log q) by ring]
    simp only [Real.exp_add,Real.exp_neg,Real.exp_nat_mul,Real.exp_log qp]
    field_simp [qp.ne']
  have bound : (3*Real.exp 3)*(1+(m:ℝ))^8*(q^t)⁻¹≤g n := by
    calc
      _ ≤ (3*Real.exp 3)*(4*((t:ℝ)+1)^3)^8*(q^t)⁻¹ := by gcongr
      _ = _ := by rw [mul_pow,←pow_mul,←eq]; dsimp [g,t]; ring
  have J := (H.trans bound).trans cost.le
  change scaledBudget K (R n) t m/q^m*(m:ℝ)^2≤1 at J
  have mz : (z n:ℝ)≤(m:ℝ)^2 := by
    have Z : (z n:ℝ)≤4*(m:ℝ) := by exact_mod_cast (zn.trans (nB.trans (Nat.mul_le_mul_left 4 ml)))
    have M : (4:ℝ)≤m := by exact_mod_cast (B4.trans ml)
    nlinarith only [Z,mul_le_mul_of_nonneg_right M mp.le]
  have J' : scaledBudget K (R n) t m*(m:ℝ)^2≤q^m := by
    rw [div_mul_eq_mul_div] at J
    exact (div_le_one (pow_pos qp m)).mp J
  apply (le_div_iff₀ zp).mpr
  by_cases A : 0≤scaledBudget K (R n) t m
  · exact (mul_le_mul_of_nonneg_left mz A).trans J'
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge A) zp.le).trans (pow_nonneg qp.le _)

end SuperPolyChar2.Part52StripBudget
#print axioms SuperPolyChar2.Part52StripBudget.uniform

