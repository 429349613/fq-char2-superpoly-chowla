import SuperPolyChar2.ExtensionDigits

/-! # Square-root error in the valuation-two count

A finite two-scale comparison avoids estimating an infinite series.  The
Möbius expansion is evaluated at N and M ≥ N and the resulting difference
is majorised by a telescoping kernel. -/

namespace SuperPolyChar2.ExtensionDensity
open Finset Filter ArithmeticFunction Part43b Part43a Part43e
open scoped Topology ArithmeticFunction.Moebius Classical

private theorem count_expansion {N M : ℕ} (hle : N ≤ M) :
    (countThrough Squarefree N : ℝ) =
      ∑ d ∈ Icc 1 M, (μ d:ℝ) * ((N/d^2:ℕ):ℝ) := by
  have he := congrArg (Int.castRingHom ℝ) (squarefree_count_moebius N)
  simp only [map_sum,map_mul] at he
  change ((↑(countThrough Squarefree N):ℤ):ℝ) =
    ∑ d ∈ Icc 1 N, (μ d:ℝ)*((↑(N/d^2):ℤ):ℝ) at he
  simp only [Int.cast_natCast] at he
  rw [he]
  apply Finset.sum_subset (Finset.Icc_subset_Icc (le_refl 1) hle)
  intro d hd hn
  simp only [mem_Icc] at hd hn
  have hsq : d ≤ d^2 := by rw [sq]; exact Nat.le_mul_of_pos_left d hd.1
  rw [Nat.div_eq_of_lt (by omega : N < d^2)]
  simp

private theorem floor_bracket (x d : ℕ) (hd : 1 ≤ d) :
    (↑(x/d^2:ℕ) : ℝ) ≤ (x:ℝ)/(d:ℝ)^2 ∧
    (x:ℝ)/(d:ℝ)^2 ≤ ↑(x/d^2:ℕ) + 1 := by
  have dp : 0 < (d:ℝ)^2 := by positivity
  refine ⟨(le_div_iff₀ dp).mpr ?_, (div_le_iff₀ dp).mpr ?_⟩
  · exact_mod_cast Nat.div_mul_le_self x (d^2)
  · have h1 := Nat.mod_add_div x (d^2)
    have h2 := Nat.mod_lt x (show 0 < d^2 by positivity)
    have h3 : x ≤ (x/d^2 + 1)*d^2 := by rw [Nat.add_mul,one_mul,mul_comm]; omega
    exact_mod_cast h3

private theorem term_bound {N M d : ℕ} (hn : 1 ≤ N) (hm : N ≤ M) (hd : 1 ≤ d) :
    |(μ d:ℝ)*((N/d^2:ℕ):ℝ) - (N:ℝ) / M * ((μ d:ℝ)*((M/d^2:ℕ):ℝ))| ≤
    4*N/(Real.sqrt N + d - 1) - 4*N/(Real.sqrt N + d) := by
  have np : 0 < (N:ℝ) := by positivity
  have mp : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have dp : (1:ℝ) ≤ d := by exact_mod_cast hd
  have q1 : (N:ℝ)/M ≤ 1 := (div_le_one mp).mpr (by exact_mod_cast hm)
  have q0 : 0 ≤ (N:ℝ)/M := by positivity
  obtain ⟨a,b⟩ := floor_bracket N d hd
  obtain ⟨c,e⟩ := floor_bracket M d hd
  have c' := mul_le_mul_of_nonneg_left c q0
  have e' := mul_le_mul_of_nonneg_left e q0
  have ident : (N:ℝ)/M * ((M:ℝ)/(d:ℝ)^2) = (N:ℝ)/(d:ℝ)^2 := by
    rw [←mul_div_assoc,div_mul_cancel₀ _ mp.ne']
  rw [ident] at c'
  rw [ident,mul_add,mul_one] at e'
  rw [mul_left_comm ((N:ℝ)/M), ←mul_sub,abs_mul]
  have hab : |(μ d:ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=d)
  apply (mul_le_of_le_one_left (abs_nonneg _) hab).trans
  have hh : 0 ≤ (N:ℝ)/M*((M/d^2:ℕ):ℝ) := by positivity
  have hj : 0 ≤ ((N/d^2:ℕ):ℝ) := by positivity
  let r := Real.sqrt N
  have hr : 0 < r := Real.sqrt_pos.mpr np
  have hr2 : r^2 = N := Real.sq_sqrt np.le
  have p : 0 < r + d - 1 := by linarith
  have p' : 0 < r + d := by linarith
  have heq : 4*(N:ℝ)/(r+d-1) - 4*N/(r+d) = 4*N/((r+d-1)*(r+d)) := by
    field_simp
    ring
  rw [heq]
  rcases le_total (d:ℝ) r with dl|dl
  · apply le_trans (b:= (1:ℝ))
    · rw [abs_le]; constructor <;> linarith
    rw [le_div_iff₀ (mul_pos p p'),one_mul]
    calc
      _ ≤ (2*r)*(2*r) := mul_le_mul (by linarith) (by linarith) p'.le (by positivity)
      _ = _ := by nlinarith
  · apply le_trans (b:= (N:ℝ)/(d:ℝ)^2)
    · rw [abs_le]; constructor <;> linarith
    rw [div_le_div_iff₀ (by positivity) (mul_pos p p')]
    calc
      _ ≤ (N:ℝ)*((2*d)*(2*d)) := by
        apply mul_le_mul_of_nonneg_left _ np.le
        exact mul_le_mul (by linarith) (by linarith) p'.le (by positivity)
      _ = _ := by ring

theorem squarefree_count_error (N : ℕ) :
    |(countThrough Squarefree N : ℝ) - (N:ℝ)*(6/Real.pi^2)| ≤ 4*Real.sqrt N := by
  by_cases hn : N = 0
  · simp [hn,countThrough]
  have hp := Nat.pos_of_ne_zero hn
  apply le_of_tendsto (((tendsto_const_nhds (x:=(countThrough Squarefree N:ℝ))).sub
    (squarefree_density.const_mul (N:ℝ))).abs)
  filter_upwards [eventually_ge_atTop N] with M hm
  rw [count_expansion hm,count_expansion (le_refl M),←mul_div_assoc,←div_mul_eq_mul_div,
    Finset.mul_sum,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  let f (d : ℕ) := 4*(N:ℝ)/(Real.sqrt N + d)
  calc
    _ ≤ ∑ d ∈ Icc 1 M, (f (d-1) - f d) := by
      apply Finset.sum_le_sum
      intro d hd
      have hd' := (Finset.mem_Icc.mp hd).1
      simpa only [f,Nat.cast_sub hd',Nat.cast_one,←add_sub_assoc] using term_bound hp hm hd'
    _ = f 0 - f M := by
      clear hm
      induction M with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), Nat.add_sub_cancel, ih]
        ring
    _ ≤ f 0 := sub_le_self _ (by unfold f; positivity)
    _ = 4*Real.sqrt N := by
      have hpos : 0 < Real.sqrt N := by positivity
      simp only [f,Nat.cast_zero,add_zero]
      rw [div_eq_iff hpos.ne',mul_assoc,←sq,Real.sq_sqrt (Nat.cast_nonneg _)]

private theorem offset_count (a N : ℕ) (ha : 1 ≤ a) (hb : a ≤ 2) :
    countThrough (fun n => ∃ s, Squarefree s ∧ n = 4*s+a) N =
      countThrough Squarefree ((N-a)/4) := by
  unfold countThrough
  have hh : (Icc 1 N).filter (fun n => ∃ s, Squarefree s ∧ n = 4*s+a) =
      ((Icc 1 ((N-a)/4)).filter Squarefree).image (fun t => 4*t+a) := by
    ext n
    simp only [mem_filter,mem_Icc,mem_image]
    constructor
    · rintro ⟨⟨_,hN⟩,t,ht,rfl⟩
      exact ⟨t,⟨⟨Nat.pos_of_ne_zero ht.ne_zero,by omega⟩,ht⟩,rfl⟩
    · rintro ⟨t,⟨⟨_,hN⟩,hP⟩,rfl⟩
      exact ⟨⟨by omega,by omega⟩,t,hP,rfl⟩
  rw [hh,card_image_of_injective _ (fun _ _ h => by omega)]
  congr 1
  ext x
  simp

theorem count_union_offsets (N : ℕ) :
    countThrough (fun n => ∃ t, Squarefree t ∧ (n=4*t+1 ∨ n=4*t+2)) N =
      countThrough Squarefree ((N-1)/4) + countThrough Squarefree ((N-2)/4) := by
  rw [←offset_count 1 N (by decide) (by decide),←offset_count 2 N (by decide) (by decide)]
  let s := Icc 1 N
  let P (a n : ℕ) := ∃ t, Squarefree t ∧ n=4*t+a
  have hsets : s.filter (fun n => ∃ t, Squarefree t ∧ (n=4*t+1 ∨ n=4*t+2)) =
      s.filter (P 1) ∪ s.filter (P 2) := by
    ext n
    simp only [mem_filter,mem_union,P,and_or_left,exists_or]
  have hdis : Disjoint (s.filter (P 1)) (s.filter (P 2)) := by
    rw [Finset.disjoint_left]
    intro n hn hn'
    obtain ⟨t,_,h⟩ := (Finset.mem_filter.mp hn).2
    obtain ⟨u,_,h'⟩ := (Finset.mem_filter.mp hn').2
    omega
  unfold countThrough
  convert (congrArg Finset.card hsets).trans (Finset.card_union_of_disjoint hdis) using 1

theorem offset_error (a N : ℕ) (ha : 1 ≤ a) (hb : a ≤ 2) (hn : 4 ≤ N) :
    |(countThrough Squarefree ((N-a)/4) : ℝ) - (N:ℝ)/4*(6/Real.pi^2)| ≤
      4*Real.sqrt N + 2 := by
  let m := (N-a)/4
  have hm : m ≤ N := by dsimp [m]; omega
  have h₁ : (4:ℝ)*m ≤ N := by exact_mod_cast (show 4*m ≤ N by dsimp [m]; omega)
  have h₂ : (N:ℝ) ≤ 4*m+5 := by exact_mod_cast (show N ≤ 4*m+5 by dsimp [m]; omega)
  have h₃ : 6/Real.pi^2 ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_three]
  refine (abs_sub_le _ ((m:ℝ)*(6/Real.pi^2)) _).trans (add_le_add ?_ ?_)
  · refine (squarefree_count_error m).trans ?_
    gcongr
  · rw [←sub_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 6/Real.pi^2)]
    apply (mul_le_of_le_one_right (abs_nonneg _) h₃).trans
    rw [abs_le]
    constructor <;> linarith


theorem exact_count_aux (P : ℕ → Prop) (N : ℕ) (hn : 4 ≤ N)
    (h : ∀ n, 1 ≤ n → (P n ↔ n=4 ∨ ∃ t, Squarefree t ∧ (n=4*t+1 ∨ n=4*t+2))) :
    countThrough P N =
      1 + (countThrough Squarefree ((N-1)/4) + countThrough Squarefree ((N-2)/4)) := by
  rw [←count_union_offsets]
  let Q (n : ℕ) := ∃ t, Squarefree t ∧ (n=4*t+1 ∨ n=4*t+2)
  have he : (Icc 1 N).filter P = insert 4 ((Icc 1 N).filter Q) := by
    ext n
    simp only [mem_filter,mem_Icc,mem_insert]
    by_cases hp : 1 ≤ n
    · rw [h n hp]
      dsimp [Q]
      grind
    · omega
  have h4 : 4 ∉ (Icc 1 N).filter Q := by
    intro hh
    obtain ⟨t,_,hh'⟩ := (mem_filter.mp hh).2
    omega
  unfold countThrough
  rw [he,card_insert_of_notMem h4,add_comm]

theorem error_of_count (m N : ℕ) (hn : 4 ≤ N)
    (he : m = 1 + (countThrough Squarefree ((N-1)/4) + countThrough Squarefree ((N-2)/4))) :
    |(m : ℝ) - (N:ℝ)*(3/Real.pi^2)| ≤ 12*Real.sqrt N := by
  rw [he]
  push_cast
  have ha := abs_le.mp (offset_error 1 N (by decide) (by decide) hn)
  have hb := abs_le.mp (offset_error 2 N (by decide) (by decide) hn)
  have hp : 2 ≤ Real.sqrt N := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    norm_num
    exact_mod_cast hn
  rw [show (N:ℝ)*(3/Real.pi^2) = 2*((N:ℝ)/4*(6/Real.pi^2)) by ring,abs_le]
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,hp]


/-- The exceptional degree four contributes a single additional term. -/
theorem valuation_two_count (N : ℕ) (hn : 4 ≤ N) :
    countThrough (fun n => padicValInt 2 (correlationSum n) = 2) N =
      1 + (countThrough Squarefree ((N-1)/4) + countThrough Squarefree ((N-2)/4)) := by
  apply exact_count_aux _ N hn
  intro n hp
  by_cases hn5 : 5 ≤ n
  · rw [ExtensionDigits.valuation_two_iff hn5,or_iff_right (by omega : n ≠ 4)]
  have hns : ¬ ∃ t : ℕ, Squarefree t ∧ (n=4*t+1 ∨ n=4*t+2) := by
    rintro ⟨t,ht,he⟩
    have := ht.ne_zero
    omega
  rw [or_iff_left hns]
  obtain ⟨_,h1,h2,h3,h4⟩ := ExtensionDigits.initial_values
  have hval : ∀ z : ℤ, padicValInt 2 z=2 ↔ z%8=4 := by
    intro z
    have hd := padicValInt_dvd_iff_of_ne_one (p := 2) (by decide) 2 z
    have ht := padicValInt_dvd_iff_of_ne_one (p := 2) (by decide) 3 z
    norm_num at hd ht
    by_cases hz : z=0
    · simp [hz]
    · omega
  rw [hval]
  have hd : n=1 ∨ n=2 ∨ n=3 ∨ n=4 := by omega
  rcases hd with rfl|rfl|rfl|rfl <;> norm_num [h1,h2,h3,h4]

/-- A square-root bound with an absolute constant for every N ≥ 4. -/
theorem valuation_two_error (N : ℕ) (hn : 4 ≤ N) :
    |(countThrough (fun n => padicValInt 2 (correlationSum n) = 2) N : ℝ) -
      (N:ℝ)*(3/Real.pi^2)| ≤ 12*Real.sqrt N :=
  error_of_count _ _ hn (valuation_two_count N hn)

end SuperPolyChar2.ExtensionDensity
