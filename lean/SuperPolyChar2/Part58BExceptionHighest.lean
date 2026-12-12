import SuperPolyChar2.Part58BExceptionDifferentialRows

/-! # Highest-degree bound for the binary difference row -/
namespace SuperPolyChar2.Part58BExceptions
open Polynomial Finset
open Char2Chowla.Part27a1 Part33a Part58BExceptionWronskian
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

private abbrev polyGcd {F : Type*} [Field F] (b c : F[X]) := EuclideanDomain.gcd b c

private theorem polyGcd_dvd {F : Type*} [Field F] (b c : F[X]) : polyGcd b c ∣ b :=
  EuclideanDomain.gcd_dvd_left b c

private theorem W_deg {H w : K[X]} :
    2*(W H w).natDegree ≤ H.natDegree+w.natDegree := by
  rw [←natDegree_pow,W_sq]
  exact ((natDegree_derivative_le (H*w)).trans (Nat.sub_le _ _)).trans natDegree_mul_le

/-- Low coordinates in the homogeneous difference kernel are bounded by
the fixed shift degree once the square modulus exceeds the product degree. -/
theorem highest_degree_kernel {P H Q w : K[X]}
    (hq : Q ≠ 0) (hl : H.natDegree < P.natDegree)
    (hw : w ∈ degreeLT K (2*P.natDegree-Q.natDegree))
    (hc : P^2 ∣ w*Q - W H w) :
    w ∈ degreeLT K (H.natDegree+1) := by
  by_cases zw : w=0
  · simp [zw]
  have wd := natDegree_lt_of_mem_degreeLTK hw zw
  have wd' : (w*Q).natDegree < (P^2).natDegree := by
    rw [natDegree_mul zw hq,natDegree_pow]
    omega
  have dv : (W H w).natDegree < (P^2).natDegree := by
    rw [natDegree_pow]
    have := W_deg (H:=H) (w:=w)
    omega
  have he : w*Q = W H w := by
    apply sub_eq_zero.mp
    by_contra hz
    have hz' : w*Q - W H w ∈ degreeLT K (P^2).natDegree :=
      sub_mem (mem_degreeLTK_of_natDegree_lt wd') (mem_degreeLTK_of_natDegree_lt dv)
    exact (natDegree_lt_of_mem_degreeLTK hz' hz).not_ge (natDegree_le_of_dvd hc hz)
  have deg := W_deg (H:=H) (w:=w)
  rw [←he,natDegree_mul zw hq] at deg
  exact mem_degreeLTK_of_natDegree_lt (by omega)

theorem highest_degree_card {N : ℕ} {P H Q : K[X]}
    (hq : Q ≠ 0) (hl : H.natDegree < P.natDegree) :
    ((layer K false N).filter (fun w => P^2 ∣ w*Q-W H w)).card ≤
      qK K ^ (N - (2*P.natDegree-Q.natDegree) + (H.natDegree+1)) := by
  let D := (X:K[X])^(2*P.natDegree-Q.natDegree)
  let A := (layer K false N).filter (fun w => P^2 ∣ w*Q-W H w)
  let B := layer K false (N-(2*P.natDegree-Q.natDegree))
  have dm : D.Monic := monic_X.pow _
  have dd : D.natDegree = 2*P.natDegree-Q.natDegree := natDegree_X_pow _
  have map : ∀ w ∈ A, w /ₘ D ∈ B := by
    intro w hw
    apply mem_low.mpr
    rw [←dd]
    exact divByMonic_mem_degreeLTK_33a dm (mem_low.mp (mem_filter.mp hw).1)
  have slice (y : K[X]) :
      (A.filter (fun w => w /ₘ D = y)).card ≤ (layer K false (H.natDegree+1)).card := by
    let C := A.filter (fun w => w /ₘ D = y)
    by_cases hc : C.Nonempty
    · obtain ⟨w₀,h0⟩ := hc
      refine card_le_card_of_injOn (fun w => w-w₀) ?_ (fun a _ b _ hab => sub_left_inj.mp hab)
      intro w hw
      have fq : w /ₘ D = w₀ /ₘ D := (mem_filter.mp hw).2.trans (mem_filter.mp h0).2.symm
      have low : w-w₀ ∈ degreeLT K (2*P.natDegree-Q.natDegree) := by
        rw [show w-w₀=w %ₘ D-w₀ %ₘ D by
          have E := modByMonic_add_div w D
          have E0 := modByMonic_add_div w₀ D
          rw [←fq] at E0
          linear_combination E0 - E]
        rw [←dd]
        exact sub_mem (modByMonic_mem_degreeLTK_33a dm _) (modByMonic_mem_degreeLTK_33a dm _)
      have hx : W H (w-w₀) = W H w-W H w₀ := by
        rw [CharTwo.sub_eq_add, W_add, CharTwo.sub_eq_add]
      have H : P^2 ∣ (w-w₀)*Q-W H (w-w₀) := by
        rw [hx,show (w-w₀)*Q-(W H w-W H w₀) = (w*Q-W H w)-(w₀*Q-W H w₀) by ring]
        exact dvd_sub (mem_filter.mp ((mem_filter.mp hw).1)).2
          (mem_filter.mp ((mem_filter.mp h0).1)).2
      exact mem_low.mpr (highest_degree_kernel hq hl low H)
    · change C.card ≤ _
      rw [not_nonempty_iff_eq_empty.mp hc,card_empty]
      exact Nat.zero_le _
  change A.card ≤ _
  rw [card_eq_sum_card_fiberwise map]
  calc
    _ ≤ ∑ _y ∈ B, (layer K false (H.natDegree+1)).card :=
      sum_le_sum (fun y _ => slice y)
    _ = _ := by simp only [B,sum_const,nsmul_eq_mul,card_layer,Nat.cast_id,pow_add]


open Part58BExceptionDifferential
set_option maxHeartbeats 700000

/-- Upper bound in a fixed genuine d-row, before summing the b,c and P layers. -/
theorem highest_row_card {n i j x : ℕ} {H P b c : (ZMod 2)[X]}
    (hh : H ≠ 0) (hdeg : H.natDegree ≤ 2) (pd : P.natDegree=x) (hx : 4<x)
    (hb : b ∈ layer (ZMod 2) true i) (hc : c ∈ layer (ZMod 2) true (n-j))
    (q0 : W b c ≠ 0) :
    (squareRow j b c H P).card ≤ 2^(j-i-(2*x-((n-j+i)/2))+7) := by
  obtain ⟨bm,bd⟩ := mem_top.mp hb
  obtain ⟨cm,cd⟩ := mem_top.mp hc
  let g := polyGcd b c
  obtain ⟨B,hB⟩ := polyGcd_dvd b c
  rcases (squareRow j b c H P).eq_empty_or_nonempty with he | ⟨d₀, hd₀⟩
  · rw [he,card_empty]; exact Nat.zero_le _
  obtain ⟨hg, r, hi, hr⟩ := row_to_kernel bm.ne_zero hh hdeg (g:=g) (c:=c) (by rfl) hB hd₀
  have hgh : (g*H).natDegree ≤ 4 := natDegree_mul_le.trans (by
    have hd := natDegree_le_of_dvd hg hh
    omega)
  have hQ : (W b c).natDegree ≤ (n-j+i)/2 := by
    have v := W_deg (H:=b) (w:=c)
    omega
  have inc : ((squareRow j b c H P).image fun d => (r d).val) ⊆
      (layer (ZMod 2) false (j-b.natDegree+2)).filter
        (fun w => P^2 ∣ w*W b c-W (g*H) w) := by
    intro w hw
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hw
    exact mem_filter.mpr ⟨mem_low.mpr (r d).2,(hr d hd).2⟩
  have inj : Set.InjOn (fun d => (r d).val) ↑(squareRow j b c H P) :=
    fun _ h₁ _ h₂ e => hi h₁ h₂ (Subtype.ext e)
  rw [←card_image_of_injOn inj]
  refine (card_le_card inc).trans ?_
  refine (highest_degree_card q0 (by omega : (g*H).natDegree < P.natDegree)).trans ?_
  simp only [qK,ZMod.card]
  exact Nat.pow_le_pow_right (by decide) (by omega)
end
end SuperPolyChar2.Part58BExceptions
#print axioms SuperPolyChar2.Part58BExceptions.highest_degree_kernel
#print axioms SuperPolyChar2.Part58BExceptions.highest_degree_card




#print axioms SuperPolyChar2.Part58BExceptions.highest_row_card
