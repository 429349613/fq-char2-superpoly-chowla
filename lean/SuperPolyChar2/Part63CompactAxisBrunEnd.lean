import SuperPolyChar2.Part63CompactAxisBrunTags
import SuperPolyChar2.Part63CompactBrunExceptional
import SuperPolyChar2.Part63CompactAxisEndpoint

/-!
# Compact thin seam: migration, short-label LA and the complete bracket

Each nonempty migration branch has a genuine long-axis source sum.
The estimate is for the full real moving cofactor cell, including the fifth
branch and the correction from restoring short squares.
-/
namespace SuperPolyChar2.Part63
open Filter Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical Topology
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {n i j u R y z e : ℕ} {I : Finset K[X]} {h : K[X]}

private theorem compact_axis_brun_cost {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, (((24*Nat.clog 2 n)*(n/(Nat.clog 2 n)^3):ℕ):ℝ)+1 ≤ η*n := by
  obtain ⟨b,hb⟩ := exists_nat_gt (48/η)
  filter_upwards [compactBrun_clog_budget,compactBrun_clog_atTop.eventually
    (eventually_ge_atTop b),eventually_ge_atTop b] with n hn hb' hnb
  let u := Nat.clog 2 n
  let L := (24*u)*(n/u^3)
  have hu : 1 ≤ u := le_trans (by decide : 1 ≤ 22) hn.2.1
  have hb2 : (b:ℝ) ≤ (u:ℝ)^2 := by
    exact_mod_cast (show b ≤ u^2 from hb'.trans (le_self_pow₀ hu (by decide)))
  have h1 := (div_lt_iff₀ hη).mp (hb.trans_le hb2)
  have h2 := (div_lt_iff₀ hη).mp (hb.trans_le (Nat.cast_le.mpr hnb))
  have h0 : u^2 * L ≤ 24*n := by
    calc
      _ = 24*((n/u^3)*u^3) := by dsimp only [L]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)
  have hc : (u:ℝ)^2 * L ≤ 24*(n:ℝ) := by exact_mod_cast h0
  have hh : 48*(L:ℝ) ≤ 24*((n:ℝ)*η) := by
    calc
      _ ≤ ((u:ℝ)^2*η)*L := mul_le_mul_of_nonneg_right h1.le (by positivity)
      _ = (u:ℝ)^2*L*η := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hc hη.le).trans (le_of_eq (by ring))
  change (L:ℝ)+1 ≤ η*n
  linarith

set_option maxHeartbeats 500000 in
/-- The geometric degree condition after migration. Its shift degree is
already absorbed by the long-axis argument; the short margin is absolute. -/
private theorem compact_axis_brun_four_cost
    {δ : ℝ} (hd : h.degree < n) (hu : 1 ≤ u)
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P ∧ 30*u^4 ≤ P.natDegree ∧ P.natDegree ≤ z)
    (hfit : (24*u)*z ≤ min i j) (hL : (((24*u)*z:ℕ):ℝ) ≤ δ/2*n)
    (hi : (i:ℝ) ≤ (1/2-δ)*n) (hj : (j:ℝ) ≤ (1/2-δ)*n)
    (hij : i ≤ j+6*u^4) (hji : j ≤ i+6*u^4)
    (haxis : ∀ d l : ℕ, ∀ b : ℝ, 3*u^2+l ≤ d → (d:ℝ) ≤ (1/2-δ/2)*n →
      CompactBrunAxisShape n h d l ((24*u)*z) b →
      |b / (qK K:ℝ)^n| * (n:ℝ)^6 ≤ 1) :
    |(movingGatedBracket n h (compactBrunPlain j) (compactBrunDown I (24*u) i e) +
      movingGatedBracket n h (compactBrunShort I (24*u) i) (compactBrunDown I (24*u) j e) +
      movingGatedBracket n h (compactBrunUp I (24*u) i e) (compactBrunShort I (24*u) j) +
      movingGatedBracket n h (compactBrunUp I (24*u) j e) (compactBrunDouble I (24*u) i)) /
        (qK K:ℝ)^n| * (n:ℝ)^6 ≤ 4 := by
  by_cases he : (compactBrunTags I (24*u) e).Nonempty
  · obtain ⟨S,hS⟩ := he
    obtain ⟨hy,he'⟩ := compactBrun_tag_degree
      (fun P hp => And.intro (hI P hp).1 (hI P hp).2.2) hS
    have hre : (e:ℝ) ≤ δ/2*n := (Nat.cast_le.mpr he').trans hL
    have hle : i+j+e ≤ n := by
      exact_mod_cast (show (i:ℝ)+j+e ≤ n by linarith [Nat.cast_nonneg (α:=ℝ) e])
    have hI' (P : K[X]) (hp : P ∈ I) :=
      And.intro (hI P hp).1 (And.intro (hI P hp).2.1 (hI P hp).2.2.2)
    obtain ⟨ha,hb,hc,hf⟩ := compact_axis_four_shapes hd hI' he' hle
    have hu' : u^2 ≤ u^4 := Nat.pow_le_pow_right hu (by decide)
    have hne := Nat.cast_nonneg (α:=ℝ) e
    have ha' := haxis _ _ _ (by omega) (by linarith) ha
    have hb' := haxis _ _ _ (by omega) (by linarith) hb
    have hc' := haxis _ _ _ (by omega) (by push_cast; linarith) hc
    have hf' := haxis _ _ _ (by omega) (by push_cast; linarith) hf
    have four (a b c f : ℝ) (A : |a| * (n:ℝ)^6 ≤ 1) (B : |b| * (n:ℝ)^6 ≤ 1)
        (C : |c| * (n:ℝ)^6 ≤ 1) (D : |f| * (n:ℝ)^6 ≤ 1) :
        |a+b+c+f| * (n:ℝ)^6 ≤ 4 := by
      have ht : |a+b+c+f| ≤ |a|+|b|+|c|+|f| := by
        linarith [abs_add_le a b,abs_add_le (a+b) c,abs_add_le (a+b+c) f]
      exact (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (n:ℝ)^6)).trans (by linarith)
    rw [add_div,add_div,add_div]
    exact four _ _ _ _ ha' hb' hc' hf'
  · have h0 := not_nonempty_iff_eq_empty.mp he
    simp [movingGatedBracket,compactBrunUp,compactBrunDown,compactBrunRow,compactBrunTagsOn,h0]

/-- Cost over the full short-label range, before the O(n²) outer sum. -/
private theorem compact_axis_brun_four_row {δ : ℝ}
    (hd : h.degree < n) (hn : 1 ≤ n) (hu : 1 ≤ u)
    (hi0 : n ≤ 10*i) (hj0 : n ≤ 10*j)
    (hsmall : (((24*u)*z:ℕ):ℝ) ≤ (1/10:ℝ)*n)
    (hL : (((24*u)*z:ℕ):ℝ) ≤ δ/2*n)
    (hi : (i:ℝ) ≤ (1/2-δ)*n) (hj : (j:ℝ) ≤ (1/2-δ)*n)
    (hij : i ≤ j+6*u^4) (hji : j ≤ i+6*u^4)
    (haxis : ∀ d l : ℕ, ∀ b : ℝ, 3*u^2+l ≤ d → (d:ℝ) ≤ (1/2-δ/2)*n →
      CompactBrunAxisShape n h d l ((24*u)*z) b →
      |b / (qK K:ℝ)^n| * (n:ℝ)^6 ≤ 1) :
    |compactBrunFourCells (compactBrunBand K (30*u^4) z) (24*u) z n i j h /
      (qK K:ℝ)^n| * (n:ℝ)^6 ≤ 8*n := by
  have h10 : 10*((24*u)*z) ≤ n := by
    exact_mod_cast (show (10:ℝ)*(((24*u)*z:ℕ):ℝ) ≤ n by linarith)
  have hfit : (24*u)*z ≤ min i j := by omega
  rw [compactBrunFourCells,sum_div]
  refine le_trans (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _)
    (by positivity : 0 ≤ (n:ℝ)^6)) ?_
  rw [sum_mul]
  refine le_trans (sum_le_sum (fun e _ => compact_axis_brun_four_cost (e:=e) hd hu
    (fun P hp => mem_compactBrunBand.mp hp) hfit hL hi hj hij hji haxis)) ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  exact_mod_cast (show ((24*u)*z+1)*4 ≤ 8*n by omega)

private theorem compact_axis_brun_sum {S : Finset (ℕ × ℕ)} {ε : ℝ}
    (hS : S ⊆ (range (n+1)) ×ˢ (range (n+1)))
    (hn : 1 ≤ n) (hεn : 32 < ε*(n:ℝ)) (f : ℕ × ℕ → ℝ)
    (hf : ∀ p ∈ S, |f p| * (n:ℝ)^6 ≤ 8*n) :
    (n:ℝ)^2 * ∑ p ∈ S, |f p| < ε := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hc : (S.card:ℝ) ≤ 4*(n:ℝ)^2 := by
    have h := card_le_card hS
    rw [card_product,card_range] at h
    have hr : (S.card:ℝ) ≤ ((n:ℝ)+1)*((n:ℝ)+1) := by exact_mod_cast h
    exact hr.trans (by nlinarith)
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ (n:ℝ)^4)
  calc
    _ = (∑ p ∈ S, |f p|) * (n:ℝ)^6 := by ring
    _ ≤ ∑ _ ∈ S, (8:ℝ)*n := by rw [sum_mul]; exact sum_le_sum hf
    _ = (S.card:ℝ)*(8*n) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ 4*(n:ℝ)^2*(8*n) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = 32*(n:ℝ)^3 := by ring
    _ < ε*(n:ℝ)*(n:ℝ)^3 := mul_lt_mul_of_pos_right hεn (by positivity)
    _ = ε*(n:ℝ)^4 := by ring

/-- A thin-seam cell with the full migrated four-way Brun contribution. -/
def compactAxisBrunFour (n i j : ℕ) (h : K[X]) : ℝ :=
  let u := Nat.clog 2 n
  compactBrunFourCells (compactBrunBand K (30*u^4) (n/u^3)) (24*u) (n/u^3) n i j h

set_option maxHeartbeats 500000 in
/-- Four migrated branches after summing their complete E-ranges and then
arbitrary subsets of the full thin seam; the signed LA is used first. -/
theorem compact_axis_brun_four_uniform {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ h : K[X], h ≠ 0 → h.degree < n →
      ∀ S ⊆ compactBrunThinSeam δ n,
        (n:ℝ)^2 * (∑ p ∈ S, |compactAxisBrunFour n p.1 p.2 h / (qK K:ℝ)^n|) < ε := by
  obtain ⟨η,hη,N,hN⟩ := compact_axis_long_delta K (by positivity : 0 < δ/2) 2 6
  obtain ⟨b,hb⟩ := exists_nat_gt (32/ε)
  filter_upwards [compactBrun_clog_budget,compact_axis_brun_cost hη,
    compact_axis_brun_cost (by positivity : 0 < δ/2),
    compact_axis_brun_cost (by norm_num : 0 < (1/10:ℝ)),
    eventually_ge_atTop N,eventually_ge_atTop b] with n hn hcost hL hs hn' hnb
  intro h hh hd S hS
  let u := Nat.clog 2 n
  let z := n/u^3
  have hεn : 32 < ε*(n:ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hε).mp (hb.trans_le (Nat.cast_le.mpr hnb))
  have haxis (d l : ℕ) (b : ℝ) (hg : 3*u^2+l ≤ d) (hm : (d:ℝ) ≤ (1/2-δ/2)*n)
      (hshape : CompactBrunAxisShape n h d l ((24*u)*z) b) :
      |b / (qK K:ℝ)^n| * (n:ℝ)^6 ≤ 1 := by
    obtain ⟨α,β,L,γ,hα,hβ,hlist,hγ,hb'⟩ := hshape
    rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_div,Complex.ofReal_pow,
      Complex.ofReal_natCast,hb']
    exact hN n hn' d l ((24*u)*z) hg hm hcost h hh hd α β L γ hα hβ hlist hγ
  refine compact_axis_brun_sum (hS.trans (filter_subset _ _)) hn.1 hεn _ ?_
  intro p hp
  obtain ⟨hi0,hj0,hi,hj,hij,hji⟩ := (mem_filter.mp (hS hp)).2
  have hu : 1 ≤ u := le_trans (by decide : 1 ≤ 22) hn.2.1
  exact compact_axis_brun_four_row (z:=z) hd hn.1 hu hi0 hj0 (by dsimp only [z,u]; linarith only [hs])
    (by dsimp only [z,u]; linarith only [hL]) hi hj hij hji haxis

set_option maxHeartbeats 500000 in
/-- Actual thin-seam moving cells. No squarefree, short-list, or coprimality
exception is omitted: the exact fifth-minus-four-plus-restoration identity
precedes the outer triangle inequality. -/
theorem compact_axis_thin_uniform {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ h : K[X], h ≠ 0 → h.degree < n →
      ∀ S ⊆ compactBrunThinSeam δ n,
        (n:ℝ)^2 * (∑ p ∈ S, |moveCofactorCell n h p.1 p.2 / (qK K:ℝ)^n|) < ε := by
  have hε' : 0 < ε/3 := by positivity
  filter_upwards [compactBrunFifth_uniform (K:=K) hδ hε',
    compact_axis_brun_four_uniform (K:=K) hδ hε',
    compactBrunActualCorrection_uniform (K:=K) hε',
    compact_axis_brun_cost (by norm_num : 0 < (1/10:ℝ))] with n h5 h4 h0 hsmall
  intro h hh hd S hS
  have hsub : S ⊆ (range (n+1)) ×ˢ (range (n+1)) := hS.trans (filter_subset _ _)
  have hF := h5 h hh hd S hS
  have hG := h4 h hh hd S hS
  have hC := h0 h hd S hsub
  let u := Nat.clog 2 n
  let z := n/u^3
  let y := 30*u^4
  have h10 : 10*((24*u)*z) ≤ n := by
    exact_mod_cast (show (10:ℝ)*(((24*u)*z:ℕ):ℝ) ≤ n by
      dsimp only [z,u]
      linarith only [hsmall])
  have he (p : ℕ × ℕ) (hp : p ∈ S) :
      moveCofactorCell n h p.1 p.2 = compactBrunFifth n p.1 p.2 u y z h -
        compactAxisBrunFour n p.1 p.2 h + compactBrunActualCorrection n u p.1 p.2 h := by
    obtain ⟨hi,hj,_⟩ := (mem_filter.mp (hS hp)).2
    obtain ⟨hi',hj'⟩ := mem_product.mp (hsub hp)
    exact compactBrun_cell_reindex (u:=u) (y:=y) (z:=z) hd
      (Nat.le_of_lt_succ (mem_range.mp hi')) (Nat.le_of_lt_succ (mem_range.mp hj')) (by omega)
  let qn := (qK K:ℝ)^n
  calc
    _ ≤ (n:ℝ)^2 * ∑ p ∈ S, (|compactBrunFifth n p.1 p.2 u y z h / qn| +
        |compactAxisBrunFour n p.1 p.2 h / qn| +
        |compactBrunActualCorrection n u p.1 p.2 h / qn|) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      refine sum_le_sum fun p hp => ?_
      rw [he p hp,add_div,sub_div]
      exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ < ε := by
      rw [sum_add_distrib,sum_add_distrib,mul_add,mul_add]
      exact (add_lt_add (add_lt_add hF hG) hC).trans_le (by linarith)

/-- The full seam estimate is stable under arbitrary two-dimensional degree
multipliers bounded by n². No separation or regularity of them is required. -/
theorem compact_axis_thin_bounded {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ h : K[X], MovingPrimePower.Admissible n h →
      ∀ S ⊆ compactBrunThinSeam δ n, ∀ W : ℕ × ℕ → ℝ, (∀ p ∈ S, |W p| ≤ (n:ℝ)^2) →
      |(∑ p ∈ S, W p * moveCofactorCell n h p.1 p.2) /
        ((qK K:ℝ)^n * movingSingular h)| < ε := by
  filter_upwards [compact_axis_thin_uniform (K:=K) hδ (by positivity : 0 < ε/9)] with n hn
  intro h hh S hS W hW
  have hb := hn h hh.1 hh.2.1 S hS
  have hl := movingSingular_ge_ninth hh.2.2
  have hp : 0 < movingSingular h := lt_of_lt_of_le (by norm_num) hl
  let A (p : ℕ × ℕ) := moveCofactorCell n h p.1 p.2 / (qK K:ℝ)^n
  rw [← div_div,abs_div,abs_of_pos hp,div_lt_iff₀ hp,sum_div]
  calc
    _ ≤ ∑ p ∈ S, |W p * moveCofactorCell n h p.1 p.2 / (qK K:ℝ)^n| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ S, (n:ℝ)^2 * |A p| := by
      refine sum_le_sum fun p hp' => ?_
      rw [mul_div_assoc,abs_mul]
      exact mul_le_mul_of_nonneg_right (hW p hp') (abs_nonneg _)
    _ = (n:ℝ)^2 * ∑ p ∈ S, |A p| := (mul_sum ..).symm
    _ < ε/9 := hb
    _ ≤ ε * movingSingular h := by nlinarith

/-- S94's actual smooth two-weight sum, at its actual singular normalization. -/
theorem compact_axis_thin_smooth_uniform {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ h : K[X], MovingPrimePower.Admissible n h →
      ∀ S ⊆ compactBrunThinSeam δ n, ∀ x : ℝ,
      |(∑ p ∈ S, s86SmoothDegreeWeight x n p.1 * s86SmoothDegreeWeight x n p.2 *
        moveCofactorCell n h p.1 p.2) / ((qK K:ℝ)^n * movingSingular h)| < ε := by
  filter_upwards [compact_axis_thin_bounded (K:=K) hδ hε] with n hn
  intro h hh S hS x
  refine hn h hh S hS (fun p => s86SmoothDegreeWeight x n p.1 *
    s86SmoothDegreeWeight x n p.2) ?_
  intro p _
  have hw (d : ℕ) : s86SmoothDegreeWeight x n d ≤ n :=
    (s94_smooth_weight_le_half x n d).trans (by linarith [Nat.cast_nonneg (α := ℝ) n])
  rw [abs_of_nonneg (mul_nonneg (s94_smooth_weight_nonneg x n p.1)
    (s94_smooth_weight_nonneg x n p.2)),sq]
  exact mul_le_mul (hw _) (hw _) (s94_smooth_weight_nonneg x n p.2) (by positivity)

end
end SuperPolyChar2.Part63
#print axioms SuperPolyChar2.Part63.compact_axis_brun_cost
#print axioms SuperPolyChar2.Part63.compact_axis_brun_four_cost
#print axioms SuperPolyChar2.Part63.compact_axis_brun_four_row
#print axioms SuperPolyChar2.Part63.compact_axis_brun_sum
#print axioms SuperPolyChar2.Part63.compact_axis_brun_four_uniform
#print axioms SuperPolyChar2.Part63.compact_axis_thin_uniform
#print axioms SuperPolyChar2.Part63.compact_axis_thin_bounded
#print axioms SuperPolyChar2.Part63.compact_axis_thin_smooth_uniform
