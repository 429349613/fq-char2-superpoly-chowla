import SuperPolyChar2.Part53GeneralRoughPopulation

/-! # Harmonic simplex: reduction to a one-dimensional discrete Volterra recurrence -/
namespace SuperPolyChar2.Part53HarmonicSimplex
open Finset
open Part53GeneralRoughPopulation
open scoped Classical BigOperators
noncomputable section

def harmonicProduct {r : ℕ} (d : Fin r → ℕ) : ℝ :=
  ∏ i, (d i : ℝ)⁻¹

def harmonicSum (n z r : ℕ) : ℝ :=
  ∑ d ∈ degreeSimplex n z r, harmonicProduct d

def harmonicLayer (n z r : ℕ) : ℝ :=
  (n : ℝ) / (r.factorial : ℝ) * harmonicSum n z r

private theorem preperm_mem {n z r : ℕ} (e : Equiv.Perm (Fin r)) {d : Fin r → ℕ}
    (h : d ∈ degreeSimplex n z r) : d ∘ e ∈ degreeSimplex n z r := by
  obtain ⟨hl,hs⟩ := mem_degreeSimplex.mp h
  exact mem_degreeSimplex.mpr ⟨fun i => hl (e i),(Equiv.sum_comp e d).trans hs⟩

private theorem preperm_prod {r : ℕ} (e : Equiv.Perm (Fin r)) (d : Fin r → ℕ) :
    harmonicProduct (d ∘ e) = harmonicProduct d := Equiv.prod_comp e fun i => (d i : ℝ)⁻¹

private theorem coordinate_weight_same {n z r : ℕ} (i j : Fin r) :
    (∑ d ∈ degreeSimplex n z r, (d i : ℝ) * harmonicProduct d) =
     ∑ d ∈ degreeSimplex n z r, (d j : ℝ) * harmonicProduct d := by
  let e := Equiv.swap j i
  apply Finset.sum_bij' (fun d _ => d ∘ e) (fun d _ => d ∘ e)
  · exact fun _ h => preperm_mem e h
  · exact fun _ h => preperm_mem e h
  · intro d _
    exact funext fun k => congrArg d (Equiv.swap_apply_self j i k)
  · intro d _
    exact funext fun k => congrArg d (Equiv.swap_apply_self j i k)
  · intro d _
    rw [preperm_prod]
    simp [e]

/-- The factor n cancels one of the r coordinate reciprocals by symmetry. -/
theorem symmetric_cancel (n z r : ℕ) :
    (n : ℝ) * harmonicSum n z (r+1) =
      (r+1 : ℝ) *
        ∑ d ∈ degreeSimplex n z (r+1), (d 0 : ℝ) * harmonicProduct d := by
  unfold harmonicSum
  rw [mul_sum]
  calc
    _ = ∑ d ∈ degreeSimplex n z (r+1), ∑ i, (d i : ℝ) * harmonicProduct d := by
      apply sum_congr rfl
      intro d hd
      rw [←sum_mul,←Nat.cast_sum,(mem_degreeSimplex.mp hd).2]
    _ = _ := by
      rw [sum_comm]
      simp_rw [coordinate_weight_same (j := 0)]
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ]

private theorem eraseFirst_inv {r : ℕ} (d : Fin (r+1) → ℕ) (h : 0 < d 0) :
    (d 0 : ℝ) * harmonicProduct d = harmonicProduct (fun i : Fin r => d i.succ) := by
  unfold harmonicProduct
  rw [Fin.prod_univ_succ, ←mul_assoc,
    mul_inv_cancel₀ (by exact_mod_cast (Nat.ne_of_gt h)),one_mul]

private def tails (n z r : ℕ) : Finset (Fin r → ℕ) :=
  (Fintype.piFinset (fun _ : Fin r => Icc z n)).filter (fun d => (∑ i, d i)+z ≤ n)

private theorem mem_tails {n z r : ℕ} {d : Fin r → ℕ} :
    d ∈ tails n z r ↔ (∀ i, z ≤ d i) ∧ (∑ i, d i)+z ≤ n := by
  rw [tails,mem_filter,Fintype.mem_piFinset]
  simp_rw [mem_Icc]
  constructor
  · exact fun ⟨h,hs⟩ => ⟨fun i => (h i).1,hs⟩
  · rintro ⟨hl,hs⟩
    refine ⟨fun i => ⟨hl i,?_⟩,hs⟩
    exact (single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans (by omega)

private theorem weighted_tails {n z r : ℕ} (hz : 0 < z) :
    (∑ d ∈ degreeSimplex n z (r+1), (d 0 : ℝ) * harmonicProduct d) =
      ∑ d ∈ tails n z r, harmonicProduct d := by
  refine Finset.sum_bij' (fun d _ i => d i.succ)
    (fun d _ => Fin.cons (n - ∑ i, d i) d) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    obtain ⟨hl,hs⟩ := mem_degreeSimplex.mp hd
    rw [Fin.sum_univ_succ] at hs
    exact mem_tails.mpr ⟨fun i => hl i.succ,by
      have := hl 0
      omega⟩
  · intro d hd
    obtain ⟨hl,hs⟩ := mem_tails.mp hd
    refine mem_degreeSimplex.mpr ⟨?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · rw [Fin.cons_zero]
        omega
      · simpa only [Fin.cons_succ] using hl i
    · rw [Fin.sum_univ_succ,Fin.cons_zero]
      simp_rw [Fin.cons_succ]
      omega
  · intro d hd
    have hs := (mem_degreeSimplex.mp hd).2
    rw [Fin.sum_univ_succ] at hs
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [Fin.cons_zero]
      change n - (∑ i : Fin r, d i.succ) = d 0
      omega
    · rw [Fin.cons_succ]
  · intro d _
    funext i
    exact Fin.cons_succ _ _ _
  · intro d hd
    exact eraseFirst_inv d (hz.trans_le ((mem_degreeSimplex.mp hd).1 0))

private theorem tails_sum_sliced {n z r : ℕ} (hr : 0 < r) :
    (∑ d ∈ tails n z r, harmonicProduct d) =
      ∑ m ∈ Icc z (n-z), harmonicSum m z r := by
  have maps (d) (hd : d ∈ tails n z r) : ∑ i, d i ∈ Icc z (n-z) := by
    obtain ⟨hl,hs⟩ := mem_tails.mp hd
    let i : Fin r := ⟨0,hr⟩
    exact mem_Icc.mpr ⟨(hl i).trans (single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (mem_univ i)),
      by omega⟩
  rw [←sum_fiberwise_of_maps_to maps harmonicProduct]
  apply sum_congr rfl
  intro m hm
  unfold harmonicSum
  congr 1
  ext d
  rw [mem_filter,mem_tails,mem_degreeSimplex]
  have H := (mem_Icc.mp hm).2
  constructor
  · exact fun ⟨⟨hl,_⟩,he⟩ => ⟨hl,he⟩
  · rintro ⟨hl,he⟩
    refine ⟨⟨hl,?_⟩,he⟩
    rw [he]
    have := (mem_Icc.mp hm).1
    omega

theorem harmonic_recurrence (n z r : ℕ) (hz : 0 < z) (hr : 0 < r) :
    harmonicLayer n z (r+1) =
      ∑ m ∈ Icc z (n-z), harmonicLayer m z r/(m : ℝ) := by
  unfold harmonicLayer
  rw [div_mul_eq_mul_div, symmetric_cancel, weighted_tails hz, tails_sum_sliced hr,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have f0 : (r.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero r)
  have r0 : (r : ℝ)+1 ≠ 0 := by positivity
  rw [show ((r:ℝ)+1) * (∑ m ∈ Icc z (n-z), harmonicSum m z r) /
    (((r:ℝ)+1)*(r.factorial:ℝ)) =
      (∑ m ∈ Icc z (n-z), harmonicSum m z r)/(r.factorial:ℝ) by
      field_simp [f0,r0],sum_div]
  apply sum_congr rfl
  intro m hm
  have m0 : (m:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (hz.trans_le (mem_Icc.mp hm).1)
  field_simp [f0,m0]

theorem harmonic_one {n z : ℕ} (hz : 0 < z) (hn : z ≤ n) :
    harmonicLayer n z 1 = 1 := by
  have H : degreeSimplex n z 1 = {fun _ => n} := by
    ext d
    rw [mem_degreeSimplex,mem_singleton,Fin.sum_univ_one]
    constructor
    · exact fun h => funext fun i => Subsingleton.elim i 0 ▸ h.2
    · rintro rfl
      exact ⟨fun _ => hn,rfl⟩
  unfold harmonicLayer harmonicSum
  rw [H,sum_singleton,harmonicProduct,Fin.prod_univ_one]
  have nz : (n:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (hz.trans_le hn)
  simp [nz]


end
end SuperPolyChar2.Part53HarmonicSimplex

#print axioms SuperPolyChar2.Part53HarmonicSimplex.harmonic_recurrence

