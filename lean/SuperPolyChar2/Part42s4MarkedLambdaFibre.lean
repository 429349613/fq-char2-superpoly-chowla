import SuperPolyChar2.Part42s3SlicedHead

/-! # A signed Liouville-head bound on every regular prime-marked fibre -/
namespace SuperPolyChar2.Part42s
open Polynomial Finset Char2Chowla.Part27a1
open Part32a Part34 Part36b1b Part36b2b Part37 Part39a Part42k
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance fibreBox (m : ℕ) : Fintype (degreeLT K m) := fintypeDegreeLTK K m

private theorem head_count (k : ℕ) : ((monicDegLeFinsetK K k).card:ℝ)≤2*(qK K:ℝ)^k := by
  have hnat : (monicDegLeFinsetK K k).card ≤ ∑ j ∈ range (k+1), qK K ^ j := by
    unfold monicDegLeFinsetK
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => ?_)
    let _ : Fintype (MonicDegK K j) := fintypeMonicDegK K j
    rw [Finset.card_image_of_injective _ Subtype.val_injective,card_univ,card_monicDegK]
  have hq := qK_cast_ge_two (K:=K)
  calc _ ≤ ∑ j ∈ range (k+1), (qK K:ℝ)^j := by exact_mod_cast hnat
       _ = ((qK K:ℝ)^(k+1)-1)/((qK K:ℝ)-1) := geom_sum_eq (by linarith) _
       _ ≤ 2*(qK K:ℝ)^k := by
         apply (div_le_iff₀ (by linarith)).mpr
         rw [pow_succ]
         nlinarith [mul_nonneg (sub_nonneg.mpr hq) (pow_nonneg (qK_cast_pos (K:=K)).le k)]

set_option maxHeartbeats 700000 in
/-- The head is truncated in the original primitive row. A compatible square
divisor has both Frobenius coordinates divisible by its square root.
The resulting conductor has the same two large prime markers. -/
theorem marked_lambdaHead_fibre {m j J : ℕ} {π a : K[X]} {Z : RetainedInput K}
    {p : Fin 2→K[X]} (C : AxisCertificate m (4*j) π a Z p)
    (hi : Irreducible π) (hπS : ∀ i, ¬π ∣ Z.core i)
    (hj : 0<j) (hJ : 2*J+j≤4*j) (large : ∀i,2*J<(p i).natDegree) :
    |wAvg (fun x : degreeLT K m => ∏i,
      (lambdaHeadK K J ((Z.core i*(Z.root i)^2)*(a+π*x.1^2)+Z.reduced i):ℝ))| ≤
      (2*(qK K:ℝ)^J)^2 * (2*Real.exp (-(Real.log (qK K:ℝ))*(j:ℝ)/2048)) := by
  classical
  let b i := Z.core i*(Z.root i)^2
  let V i (x : K[X]) := b i*(a+π*x^2)+Z.reduced i
  let F i := (Z.core i*Z.root i)^2*a+Z.core i*Z.reduced i
  let N i := π*Z.core i
  let E := 2*Real.exp (-(Real.log (qK K:ℝ))*(j:ℝ)/2048)
  have hE : 0≤E := by dsimp [E];positivity
  have norm (i) (x : K[X]) : N i*V i x=(C.w.U i+C.w.c i*x)^2+X*(C.w.D i)^2 := by
    rw [C.offset,C.slope,C.conductor,CharTwo.add_sq]
    have h := axis_frob_identity π (F i)
    dsimp only [F] at h
    dsimp only [N,V,b]
    linear_combination h
  have sqf (i) : Squarefree (N i) :=
    squarefree_mul_of_isCoprime (hi.coprime_iff_not_dvd.mpr (hπS i)) hi.squarefree (Z.sqfree i)
  have cop (i) (x : K[X]) : IsCoprime (N i) (V i x) := by
    have hπ : ¬π∣V i x := by
      intro hv
      have hp : π^2∣N i*V i x := by
        rw [sq]
        exact mul_dvd_mul (dvd_mul_right _ _) hv
      rw [norm] at hp
      exact C.axis_unit i ((square_dvd_coordinates π _ _).mp hp).2
    have hS : IsCoprime (Z.core i) (V i x) := by
      have hc : IsCoprime (b i) (b i*(a+π*x^2)+Z.reduced i) := by
        rw [IsCoprime.mul_add_left_right_iff]
        exact Z.coprime i
      exact hc.of_isCoprime_of_dvd_left (dvd_mul_right _ _)
    exact (hi.coprime_iff_not_dvd.mpr hπ).mul_left hS
  have heights i (x : degreeLT K (C.w.α+C.w.β)) :
      (C.w.U i+C.w.c i*x.1).natDegree≤(C.w.D i).natDegree := by
    apply row_height (C.height i).1 _ x
    rw [C.box];exact (C.height i).2
  let S := Fintype.piFinset (fun _ : Fin 2 => monicDegLeFinsetK K J)
  let term (d : Fin 2→K[X]) (x : K[X]) : ℝ :=
    if ∀i,(d i)^2∣V i x then ∏i,(muK (V i x /ₘ(d i)^2):ℝ) else 0
  have cell (d) (hd : d∈S) : |wAvg (fun x : degreeLT K m => term d x.1)|≤E := by
    have hm i := mem_monicDegLeFinsetK.mp (Fintype.mem_piFinset.mp hd i)
    have dl : (d 0*d 1).natDegree≤2*J := (natDegree_mul_le (p:=d 0) (q:=d 1)).trans
      (by have := (hm 0).2; have := (hm 1).2;omega)
    have inv (i : Fin 2) (x y : K[X]) : (d i)^2∣V i (x+d 0*d 1*y) ↔ (d i)^2∣V i x := by
      have dd : d i∣d 0*d 1 := by fin_cases i <;> first | apply dvd_mul_left | apply dvd_mul_right
      have he : V i (x+d 0*d 1*y) = V i x + ((d 0*d 1)^2)*(b i*π*y^2) := by
        dsimp only [V];rw [CharTwo.add_sq];ring
      rw [he]
      exact dvd_add_left (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd dd 2) _)
    have hc := tuple_sliced_mean C.w V N norm sqf cop heights hj d (fun i => (hm i).1)
      (fun i => by rw [C.marker];exact dl.trans_lt (large i)) (by rw [C.margin];omega) inv
    let value (l : ℕ) := |wAvg (fun x : degreeLT K l => term d x.1)|
    exact (congrArg value C.box).symm.le.trans hc
  have head (x : K[X]) : (∏ i,(lambdaHeadK K J (V i x):ℝ))=∑ d∈S,term d x := by
    have h := congrArg (Int.cast : ℤ→ℝ) (affine_head_tuple_expansion (J:=J) b Z.reduced (a+π*x^2))
    push_cast at h
    simpa only [V,S,term,apply_ite,Int.cast_prod,Int.cast_zero] using h
  change |wAvg (fun x : degreeLT K m => ∏i,(lambdaHeadK K J (V i x.1):ℝ))|≤_
  simp_rw [head]
  have eq : wAvg (fun x : degreeLT K m => ∑d∈S,term d x.1)=∑d∈S,wAvg (fun x : degreeLT K m => term d x.1) := by
    simp only [wAvg,←Finset.sum_div];rw [Finset.sum_comm]
  rw [eq]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply (Finset.sum_le_sum cell).trans
  simp only [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hE
  rw [show S.card=(monicDegLeFinsetK K J).card^2 by simp [S,Fintype.card_piFinset]]
  push_cast
  exact pow_le_pow_left₀ (by positivity) (head_count (K:=K) J) _

end SuperPolyChar2.Part42s
