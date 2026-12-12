import SuperPolyChar2.Part58BExceptionDifferentialBudget

/-! # Part 58B: valuation strata of the cofactor difference
The base solution costs one per row. For all further solutions we
average the congruence by exposing the difference before c.
-/
namespace SuperPolyChar2.Part58BExceptionDifferential
open Polynomial Finset Char2Chowla.Part27a1 Part58BExceptionWronskian
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
variable {P w u M b c h : K[X]} {N j A z : ℕ}

/-- Exact order capped at two; zero is excluded. -/
def slice (P : K[X]) (N z : ℕ) : Finset K[X] :=
  (layer K false N).filter (fun w => w ≠ 0 ∧ P^z ∣ w ∧ (z = 2 ∨ ¬ P^(z+1) ∣ w))

def solutions (b c h P : K[X]) (N z : ℕ) (g : K[X]) : Finset K[X] :=
  (slice P N z).filter (fun w => P^2 ∣ w * W b c - W (g*h) w)

omit [CharP K 2] in
private theorem cover_order (h₀ : w ≠ 0) (hw : w ∈ layer K false N) (P : K[X]) :
    ∃ z ∈ range 3, w ∈ slice P N z := by
  by_cases hp : P ∣ w
  · by_cases hp2 : P^2 ∣ w
    · exact ⟨2, by decide, mem_filter.mpr ⟨hw,h₀,hp2,Or.inl rfl⟩⟩
    · exact ⟨1, by decide, mem_filter.mpr ⟨hw,h₀,by simpa using hp,Or.inr hp2⟩⟩
  · exact ⟨0, by decide, mem_filter.mpr ⟨hw,h₀,by simp,Or.inr (by simpa using hp)⟩⟩

/-- Remove the canonical solution before stratification. -/
theorem row_difference (hb : b ≠ 0) (hh : h ≠ 0) (hdeg : h.natDegree ≤ 2)
    (c P : K[X]) (j : ℕ) :
    (squareRow j b c h P).card ≤ 1 +
      ∑ g ∈ layer K false 3, ∑ z ∈ range 3,
        (solutions b c h P (j - b.natDegree + 2) z g).card := by
  rcases (squareRow j b c h P).eq_empty_or_nonempty with he | ⟨d₀,hd₀⟩
  · simp [he]
  let g := EuclideanDomain.gcd b c
  obtain ⟨B, hB⟩ := EuclideanDomain.gcd_dvd_left b c
  obtain ⟨hg, r, hi, hr⟩ := row_to_kernel hb hh hdeg (g := g) (c := c) rfl hB hd₀
  have hgmem : g ∈ layer K false 3 :=
    mem_low.mpr (mem_degreeLTK_of_natDegree_lt (by
      have := natDegree_le_of_dvd hg hh
      omega))
  let T := (range 3).biUnion fun z => solutions b c h P (j-b.natDegree+2) z g
  have hinj : (squareRow j b c h P).card ≤ (insert 0 T).card := by
    apply card_le_card_of_injOn (fun d => (r d).val)
    · intro d hd
      by_cases hz : (r d).val = 0
      · exact mem_insert.mpr (.inl hz)
      obtain ⟨z,hz',hmem⟩ := cover_order hz (mem_low.mpr (r d).property) P
      exact mem_insert.mpr (.inr (mem_biUnion.mpr
        ⟨z,hz',mem_filter.mpr ⟨hmem,(hr d hd).2⟩⟩))
    · intro d hd e he hde
      exact hi hd he (Subtype.ext hde)
  apply (hinj.trans (card_insert_le _ _)).trans
  rw [add_comm T.card]
  apply Nat.add_le_add_left
  apply (show T.card ≤ ∑ z ∈ range 3, (solutions b c h P (j-b.natDegree+2) z g).card from
    card_biUnion_le).trans
  exact single_le_sum (f := fun g => ∑ z ∈ range 3,
    (solutions b c h P (j-b.natDegree+2) z g).card) (fun _ _ => Nat.zero_le _) hgmem

omit [Fintype K] [CharP K 2] in
private theorem cancel_cap {V : K[X]} (hp : Irreducible P) (hu : ¬ P ∣ u)
    (hz : z < 3) (hw : P^z ∣ w) (hw' : z=2 ∨ ¬ P^(z+1) ∣ w)
    (hd : P^2 ∣ w * (u*V)) : P^(2-z) ∣ V := by
  have hc : IsCoprime (P^(2-z)) u := (hp.coprime_iff_not_dvd.mpr hu).pow_left
  apply hc.dvd_of_dvd_mul_left
  rcases hw' with h | h
  · simp [h]
  obtain ⟨r,hr⟩ := hw
  have hn : ¬ P ∣ r := by
    intro hdv
    apply h
    rw [pow_succ,hr]
    exact mul_dvd_mul_left _ hdv
  have hcop : IsCoprime (P^(2-z)) r := (hp.coprime_iff_not_dvd.mpr hn).pow_left
  apply hcop.dvd_of_dvd_mul_left
  have he : P^2 = P^z * P^(2-z) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
  rw [hr, mul_assoc, he] at hd
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)).mp hd

private theorem slice_c_count (hp : Irreducible P) (hm : P.Monic)
    (hu : ¬ P ∣ u) (hM : M.Monic) (hs : Squarefree M) (hA : M.natDegree ≤ A)
    (hz : z < 3) (hw : w ∈ slice P N z) (E : K[X]) :
    ((layer K true A).filter (fun c => P^2 ∣ w * W (u^2*M) c - E)).card ≤
      qK K ^ (A - min ((2-z)*P.natDegree) ((A+M.natDegree)/2)) := by
  rcases ((layer K true A).filter (fun c => P^2 ∣ w * W (u^2*M) c - E)).eq_empty_or_nonempty
    with he | ⟨c₀,hc₀⟩
  · rw [he,card_empty]
    exact Nat.zero_le _
  obtain ⟨_,_,hd,hv⟩ := mem_filter.mp hw
  rw [← hm.natDegree_pow (2-z)]
  refine (card_le_card ?_).trans (W_residue_le hM hs hA (hm.pow (2-z)) true (- W M c₀))
  intro c hc
  refine mem_filter.mpr ⟨(mem_filter.mp hc).1, ?_⟩
  apply cancel_cap hp hu hz hd hv
  have hh := dvd_sub (mem_filter.mp hc).2 (mem_filter.mp hc₀).2
  rw [W_sq_mul,W_sq_mul] at hh
  convert hh using 1
  ring

private theorem one_slice (hp : Irreducible P) (hm : P.Monic)
    (hu : ¬ P ∣ u) (hM : M.Monic) (hs : Squarefree M) (hA : M.natDegree ≤ A)
    (hz : z < 3) (g h : K[X]) (N : ℕ) :
    ∑ c ∈ layer K true A, (solutions (u^2*M) c h P N z g).card ≤
      qK K ^ (N+A - min (2*P.natDegree) ((A+M.natDegree)/2)) := by
  rcases (slice P N z).eq_empty_or_nonempty with he | ⟨w,hw⟩
  · simp [solutions,he]
  obtain ⟨hmem, hw0, hd, _⟩ := mem_filter.mp hw
  have hlt := (natDegree_le_of_dvd hd hw0).trans_lt
    (natDegree_lt_of_mem_degreeLTK (mem_low.mp hmem) hw0)
  rw [hm.natDegree_pow] at hlt
  have hc : (slice P N z).card ≤ qK K ^ (N - z*P.natDegree) := by
    rw [← hm.natDegree_pow]
    refine (card_le_card ?_).trans (layer_residue_le (hm.pow z) 0 false N)
    intro a ha
    exact mem_filter.mpr ⟨(mem_filter.mp ha).1, by simpa using (mem_filter.mp ha).2.2.1⟩
  unfold solutions
  simp only [card_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ _w ∈ slice P N z, qK K ^ (A - min ((2-z)*P.natDegree) ((A+M.natDegree)/2)) := by
      apply sum_le_sum
      intro r hr
      simpa only [card_filter] using slice_c_count hp hm hu hM hs hA hz hr (W (g*h) r)
    _ ≤ _ := by
      rw [sum_const, smul_eq_mul]
      apply (Nat.mul_le_mul_right _ hc).trans
      rw [← pow_add]
      apply Nat.pow_le_pow_right qK_pos
      interval_cases z <;> simp only [Nat.reduceSub, zero_mul, one_mul] at * <;> omega


local notation "𝔽" => ZMod 2

theorem difference_c_sum {u M h P : 𝔽[X]} {A : ℕ}
    (hu : ¬ P ∣ u) (hM : M.Monic) (hs : Squarefree M) (hA : M.natDegree ≤ A)
    (hh : h ≠ 0) (hdeg : h.natDegree ≤ 2) (hp : Irreducible P)
    (hm : P.Monic) (j : ℕ) :
    let v := j - (u^2*M).natDegree
    ∑ c ∈ layer 𝔽 true A, (squareRow j (u^2*M) c h P).card ≤
      2^A + 2^(v+2+A - min (2*P.natDegree) ((A+M.natDegree)/2) + 5) := by
  intro v
  let C := layer 𝔽 true A
  let G := layer 𝔽 false 3
  let Z := range 3
  let F := fun (c g : 𝔽[X]) (z : ℕ) => (solutions (u^2*M) c h P (v+2) z g).card
  let k := v+2+A - min (2*P.natDegree) ((A+M.natDegree)/2)
  have hu0 : u ≠ 0 := fun h => hu (by rw [h]; exact dvd_zero _)
  have hb := mul_ne_zero (pow_ne_zero 2 hu0) hM.ne_zero
  calc
    _ ≤ ∑ c ∈ C, (1 + ∑ g ∈ G, ∑ z ∈ Z, F c g z) :=
      sum_le_sum fun c _ => row_difference hb hh hdeg c P j
    _ = 2^A + ∑ g ∈ G, ∑ z ∈ Z, ∑ c ∈ C, F c g z := by
      rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, sum_comm]
      rw [show C.card = 2^A from card_layer (K := 𝔽) true A]
      apply congrArg (fun t : ℕ => 2^A+t)
      apply sum_congr rfl
      intro g _
      rw [sum_comm]
    _ ≤ 2^A + ∑ _g ∈ G, ∑ _z ∈ Z, 2^k := by
      apply Nat.add_le_add_left
      exact sum_le_sum fun g _ => sum_le_sum fun z hz =>
        one_slice hp hm hu hM hs hA (mem_range.mp hz) g h (v+2)
    _ ≤ _ := by
      rw [pow_add (2:ℕ) k 5]
      apply Nat.add_le_add_left
      simp only [sum_const, smul_eq_mul, G, Z, card_layer, card_range, show qK 𝔽 = 2 by decide]
      rw [←mul_assoc, mul_comm (2^k)]
      exact Nat.mul_le_mul_right _ (by decide)

theorem difference_block_bound {h : 𝔽[X]} {n i j x e : ℕ}
    (hh : h ≠ 0) (hdeg : h.natDegree ≤ 2)
    (hij : i ≤ j) (hn : i+j ≤ n) (he : 2*e ≤ i) :
    let v := j-i
    blockCount h n i j x e ≤
      2^(n+x-v) +
      2^(n+x - min (2*x) ((n-v)/2) + 7) := by
  intro v
  let U := n-j
  let D := v+2+(n-j) - min (2*x) ((n-j + (i-2*e))/2) + 5
  have hcard : (rowIndices i x e).card ≤ 2^(x+e+(i-2*e)) := by
    unfold rowIndices
    apply (card_filter_le _ _).trans
    simp only [card_product, card_layer, show qK 𝔽 = 2 by decide, pow_add, mul_assoc, le_refl]
  have hbound : blockCount h n i j x e ≤ (rowIndices i x e).card * (2^U + 2^D) := by
    rw [← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    rintro ⟨P,u,M⟩ hp
    obtain ⟨hmem, hir, hpu, hsf⟩ := mem_filter.mp hp
    obtain ⟨hP, huM⟩ := mem_product.mp hmem
    obtain ⟨hu, hM⟩ := mem_product.mp huM
    obtain ⟨hpm, hpx⟩ := mem_top.mp hP
    obtain ⟨hum, hue⟩ := mem_top.mp hu
    obtain ⟨hmm, hmi⟩ := mem_top.mp hM
    have hb : (u^2 * M).natDegree = i := by
      rw [natDegree_mul (pow_ne_zero _ hum.ne_zero) hmm.ne_zero, hum.natDegree_pow, hue, hmi]
      omega
    have hbnd := difference_c_sum (A := n-j) hpu hmm hsf (by omega) hh hdeg hir hpm j
    simpa only [hb,hmi,hpx,U,D,v] using hbnd
  apply (hbound.trans (Nat.mul_le_mul_right _ hcard)).trans
  rw [mul_add, ← pow_add, ← pow_add]
  apply Nat.add_le_add
  · apply Nat.pow_le_pow_right (by decide)
    unfold U v
    omega
  · apply Nat.pow_le_pow_right (by decide)
    unfold D v
    omega



def differenceExp (n v x : ℝ) : ℝ := max (x-v) (max (-x) (x-(n-v)/2))

theorem block_difference {h : (ZMod 2)[X]} {n i j x e : ℕ}
    (hh : h ≠ 0) (hdeg : h.natDegree ≤ 2)
    (hij : i ≤ j) (hn : i+j ≤ n) (he : 2*e ≤ i) :
    (blockCount h n i j x e : ℝ) / 2^n ≤
      (2:ℝ) ^ (differenceExp n (j-i : ℕ) x + 9) := by
  let v := j-i
  let U := n+x-v
  let D := n+x - min (2*x) ((n-v)/2) + 7
  let k := differenceExp n v x
  have hv : v ≤ n := by unfold v; omega
  have hU : (U : ℝ) ≤ (n:ℝ)+k+8 := by
    have hid : (U : ℝ) + (v:ℝ) = (n:ℝ) + x := by
      exact_mod_cast (show U+v = n+x by unfold U; omega)
    have hle : (x:ℝ) - (v:ℝ) ≤ k := le_max_left _ _
    linarith
  have hD : (D : ℝ) ≤ (n:ℝ)+k+8 := by
    rcases le_total (2*x) ((n-v)/2) with h | h
    · have hid : (D : ℝ) + 2*(x:ℝ) = (n:ℝ)+x+7 := by
        exact_mod_cast (show D+2*x=n+x+7 by unfold D; omega)
      have hle : -(x:ℝ) ≤ k := le_trans (le_max_left _ _) (le_max_right _ _)
      linarith
    · have hid : (D : ℝ) + (((n-v)/2 : ℕ) : ℝ) = (n:ℝ)+x+7 := by
        exact_mod_cast (show D+(n-v)/2=n+x+7 by unfold D; omega)
      have hhalf : (n:ℝ) ≤ 2*(((n-v)/2 : ℕ) : ℝ)+(v:ℝ)+1 := by
        exact_mod_cast (show n ≤ 2*((n-v)/2)+v+1 by omega)
      have hle : (x:ℝ) - ((n:ℝ)-v)/2 ≤ k :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      linarith
  have hb : (blockCount h n i j x e : ℝ) ≤ (2:ℝ)^U + (2:ℝ)^D := by
    exact_mod_cast difference_block_bound hh hdeg hij hn he
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 2^n)).mpr
  apply hb.trans
  rw [← Real.rpow_natCast (2:ℝ) U, ← Real.rpow_natCast (2:ℝ) D,
      ← Real.rpow_natCast (2:ℝ) n]
  apply (add_le_add (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hU)
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hD)).trans
  change _ ≤ (2:ℝ)^(k+9) * (2:ℝ)^(n:ℝ)
  rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2),
    show k+9+(n:ℝ) = (n:ℝ)+k+8+1 by ring, Real.rpow_add (by norm_num : (0:ℝ) < 2) _ 1,
    Real.rpow_one, mul_two]

/-- Sum over every square-root degree, with no sparsity loss in the
exponent. This is the valuation alternative, not all exceptions. -/
theorem all_squares_difference {h : (ZMod 2)[X]} {n i j x : ℕ}
    (hh : h ≠ 0) (hdeg : h.natDegree ≤ 2)
    (hij : i ≤ j) (hn : i+j ≤ n) :
    (∑ e ∈ range (i/2+1), (blockCount h n i j x e : ℝ)) / 2^n ≤
      ((i/2+1 : ℕ) : ℝ) * (2:ℝ) ^ (differenceExp n (j-i : ℕ) x + 9) := by
  rw [sum_div]
  apply (sum_le_sum (s := range (i/2+1))
    (fun e hmem => block_difference (e := e) hh hdeg hij hn
      (by have := mem_range.mp hmem; omega))).trans
  rw [sum_const, card_range, nsmul_eq_mul]


#print axioms row_difference
#print axioms difference_c_sum
#print axioms difference_block_bound
#print axioms all_squares_difference


end
end SuperPolyChar2.Part58BExceptionDifferential
