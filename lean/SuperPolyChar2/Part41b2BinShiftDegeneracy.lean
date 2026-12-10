import SuperPolyChar2.Part41aInvariant
import SuperPolyChar2.Part33aSelberg1DApModQ
import Char2Chowla.Part22a2PowerSumsAndPostShear

/-! # Degenerate binary increments in the polynomial bin subgroups -/

namespace SuperPolyChar2.Part41b2

open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27b1A
open SuperPolyChar2.Part41a SuperPolyChar2.Part33a
open scoped Classical

section Counting

variable {G E : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  [Field E] [Fintype E] [CharP E 2] [Module (ZMod 2) E]

/-- Binary increments are indexed by their positions; repeated positions are retained. -/
def increments (φ : G → E) (ds : List G) : Fin ds.length → E := fun i => φ (ds.get i)

omit [AddCommGroup G] [Fintype G] [DecidableEq G] [Field E] [Fintype E] [CharP E 2] [Module (ZMod 2) E] in
private theorem increments_cons (φ : G → E) (x : G) (xs : List G) :
    increments φ (x::xs) = Fin.cons (φ x) (increments φ xs) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

omit [CharP E 2] in
private theorem count_in_span (H : AddSubgroup G) (φ : G → E) (ds : List G) (p : ℝ)
    (hφ : ∀ y : E, (((univ : Finset G).filter (fun x => x ∈ H ∧ φ x = y)).card : ℝ) ≤
      (subgroupCard H : ℝ)*p) :
    (∑ x ∈ (univ : Finset G).filter (· ∈ H),
      if φ x ∈ Submodule.span (ZMod 2) (Set.range (increments φ ds)) then (1:ℝ) else 0) ≤
      (2:ℝ)^ds.length * ((subgroupCard H : ℝ)*p) := by
  classical
  let V := Submodule.span (ZMod 2) (Set.range (increments φ ds))
  let S := (univ : Finset E).filter fun y => y ∈ V
  have hc : S.card ≤ 2^ds.length := by
    have hr := finrank_range_le_card (R:=ZMod 2) (increments φ ds)
    have hv : Module.finrank (ZMod 2) V ≤ ds.length := by simpa only [V,Set.finrank,Fintype.card_fin] using hr
    have he : S.card = Fintype.card V := (Fintype.card_subtype _).symm
    rw [he,Module.card_eq_pow_finrank (K:=ZMod 2),ZMod.card]
    exact Nat.pow_le_pow_right (by decide) hv
  have hnon : 0 ≤ (subgroupCard H : ℝ)*p := (Nat.cast_nonneg _).trans (hφ 0)
  calc _ = ∑ y ∈ S, ((univ.filter (fun x : G => x∈H ∧ φ x=y)).card : ℝ) := by
         simp_rw [← Finset.sum_boole]
         rw [Finset.sum_comm]
         rw [Finset.sum_filter]
         apply Finset.sum_congr rfl
         intro x _
         by_cases hx : x∈H
         · simp [hx,S,V,eq_comm]
         · simp [hx]
       _ ≤ ∑ _y ∈ S, (subgroupCard H : ℝ)*p := Finset.sum_le_sum fun y _ => hφ y
       _ ≤ _ := by
         rw [Finset.sum_const,nsmul_eq_mul]
         exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hnon

omit [Field E] [Fintype E] [CharP E 2] [Module (ZMod 2) E] in
theorem normalized_mass (Hs : List (AddSubgroup G)) :
    (Hs.map (fun H => 1/(subgroupCard H:ℝ))).prod * ((listProd Hs).card:ℝ) = 1 := by
  rw [card_listProd]
  induction Hs with
  | nil => simp
  | cons J Js ih =>
    simp only [List.map_cons,List.prod_cons]
    have hJ : (subgroupCard J : ℝ) ≠ 0 := by exact_mod_cast (subgroupCard_pos J).ne'
    rw [mul_mul_mul_comm,one_div_mul_cancel hJ,one_mul]
    exact ih

omit [CharP E 2] in
/-- Exact-product uniform measure on any ordered sequence of subgroups.
One atom bound per subgroup suffices; different directions can have
different images in the residue field. -/
theorem listProd_dependent_le (Hs : List (AddSubgroup G)) (φ : G → E) {p : ℝ}
    (hp : 0 ≤ p)
    (hatom : ∀ H ∈ Hs, ∀ y : E,
      (((univ : Finset G).filter (fun x => x∈H ∧ φ x=y)).card : ℝ) ≤
        (subgroupCard H : ℝ)*p) :
    (Hs.map (fun H => 1/(subgroupCard H : ℝ))).prod *
        ∑ ds ∈ listProd Hs, (if LinearIndependent (ZMod 2) (increments φ ds) then (0:ℝ) else 1) ≤
      ((2:ℝ)^Hs.length-1)*p := by
  classical
  induction Hs with
  | nil => simp [listProd,increments]
  | cons H Hs ih =>
    let g := fun ds : List G => if LinearIndependent (ZMod 2) (increments φ ds) then (0:ℝ) else 1
    let nH : ℝ := subgroupCard H
    let w := (Hs.map (fun H => 1/(subgroupCard H:ℝ))).prod
    have hw : 0 ≤ w := List.prod_nonneg (fun t ht => by
      obtain ⟨H,_,rfl⟩ := List.mem_map.mp ht
      positivity)
    have hH : 0 < nH := by dsimp only [nH];exact_mod_cast subgroupCard_pos H
    have hmass : w * ((listProd Hs).card:ℝ) = 1 := normalized_mass Hs
    have hsum (ds : List G) (hds : ds ∈ listProd Hs) :
        (∑ x ∈ (univ : Finset G).filter (· ∈ H), g (x::ds)) ≤
          nH*g ds + (2:ℝ)^Hs.length*(nH*p) := by
      by_cases hli : LinearIndependent (ZMod 2) (increments φ ds)
      · have hpoint (x : G) : g (x::ds) =
            if φ x ∈ Submodule.span (ZMod 2) (Set.range (increments φ ds)) then 1 else 0 := by
          dsimp only [g]
          rw [increments_cons]
          by_cases hz : φ x ∈ Submodule.span (ZMod 2) (Set.range (increments φ ds))
          · rw [ite_eq_right (fun hc => (linearIndependent_finCons.mp hc).2 hz),ite_eq_left hz]
          · rw [ite_eq_left (linearIndependent_finCons.mpr ⟨hli,hz⟩),ite_eq_right hz]
        simp_rw [hpoint]
        dsimp only [g]
        rw [ite_eq_left hli,mul_zero,zero_add,← mem_listProd_length hds]
        exact count_in_span H φ ds p (hatom H (List.mem_cons_self ..))
      · have hpoint (x : G) : g (x::ds) ≤ 1 := by dsimp only [g];split_ifs <;> norm_num
        calc _ ≤ ∑ _x ∈ (univ : Finset G).filter (· ∈ H), (1:ℝ) := Finset.sum_le_sum fun x _ => hpoint x
             _ = nH := by simp [nH,subgroupCard]
             _ ≤ _ := by dsimp only [g];rw [ite_eq_right hli,mul_one];exact le_add_of_nonneg_right (by positivity)
    have hrec := ih (fun H hH => hatom H (List.mem_cons_of_mem _ hH))
    change w * ∑ ds ∈ listProd Hs, g ds ≤ _ at hrec
    change _ * (∑ ds ∈ listProd (H::Hs), g ds) ≤ _
    rw [List.map_cons,List.prod_cons,sum_listProd_cons,Finset.sum_comm]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hsum)
      (mul_nonneg (one_div_nonneg.mpr hH.le) hw)).trans ?_
    rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
    change 1/nH*w*(nH*(∑ ds ∈ listProd Hs,g ds) +
      ((listProd Hs).card:ℝ)*((2:ℝ)^Hs.length*(nH*p))) ≤ _
    have he : 1/nH*w*(nH*(∑ ds ∈ listProd Hs,g ds) +
        ((listProd Hs).card:ℝ)*((2:ℝ)^Hs.length*(nH*p))) =
        w*(∑ ds ∈ listProd Hs,g ds) + (2:ℝ)^Hs.length*p := by
      calc _ = w*(∑ ds ∈ listProd Hs,g ds) + (w*((listProd Hs).card:ℝ))*((2:ℝ)^Hs.length*p) := by
             field_simp [hH.ne']
           _ = _ := by rw [hmass,one_mul]
    rw [he,List.length_cons,pow_succ]
    linarith only [hrec]

end Counting

section Polynomial

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance (L : Type*) [Field L] [Fintype L] (n : ℕ) :
    Fintype (degreeLT L n) := fintypeDegreeLTK L n

omit [Fintype K] [CharP K 2] in
/-- A polynomial bin direction is multiplication by the bin modulus of an
unconstrained low-degree polynomial. -/
noncomputable def binParam {m : ℕ} {B : K[X]} (hn : B ≠ 0) :
    degreeLT K (m-B.natDegree) ≃ binSubgroup m B where
  toFun u := ⟨⟨B*u.1, by
    by_cases h : u.1 = 0
    · rw [h,mul_zero];exact zero_mem _
    · apply mem_degreeLTK_of_natDegree_lt
      rw [Polynomial.natDegree_mul hn h]
      have := natDegree_lt_of_mem_degreeLTK u.2 h;omega⟩,dvd_mul_right ..⟩
  invFun x := ⟨Classical.choose x.2, by
    have he : x.1.1 = B*Classical.choose x.2 := Classical.choose_spec x.2
    by_cases hz : Classical.choose x.2 = 0
    · rw [hz];exact zero_mem _
    · apply mem_degreeLTK_of_natDegree_lt
      have hx : x.1.1 ≠ 0 := he.symm ▸ mul_ne_zero hn hz
      have hd := natDegree_lt_of_mem_degreeLTK x.1.2 hx
      rw [he,Polynomial.natDegree_mul hn hz] at hd;omega⟩
  left_inv u := by
    apply Subtype.ext
    apply mul_left_cancel₀ hn
    exact (Classical.choose_spec (show B ∣ B*u.1 from dvd_mul_right ..)).symm
  right_inv x := by
    apply Subtype.ext;apply Subtype.ext
    exact (Classical.choose_spec x.2).symm

variable {P : K[X]} [Fact (Irreducible P)] [Fintype (AdjoinRoot P)] [CharP (AdjoinRoot P) 2]

/-- The actual translated pole labels in the residue field. -/
noncomputable def poleIncrement (L : K[X]) {m : ℕ} (h : degreeLT K m) : AdjoinRoot P :=
  sqrtK (AdjoinRoot.mk P (L*h.1))

/-- The point mass costs the inverse size of the image of a bin direction.
This covers short bins with quotient length less than the target prime degree. -/
theorem bin_atom_le {m J : ℕ} {B L : K[X]} (hPm : P.Monic)
    (hB : B ≠ 0) (hcop : IsCoprime (L*B) P)
    (hJ1 : J ≤ P.natDegree) (hJ2 : J ≤ m-B.natDegree) (y : AdjoinRoot P) :
    (((univ : Finset (degreeLT K m)).filter
      (fun x => x∈binSubgroup m B ∧ poleIncrement (P:=P) L x = y)).card : ℝ) ≤
      (subgroupCard (binSubgroup m B) : ℝ) * ((qK K:ℝ)^J)⁻¹ := by
  classical
  let H := binSubgroup m B
  let N := m-B.natDegree
  let e := binParam (m:=m) hB
  obtain ⟨z,hz⟩ := AdjoinRoot.mk_surjective (y^2)
  let base := (univ : Finset (degreeLT K N)).filter (fun u => P ∣ (L*B)*u.1 + (-z))
  have hcard : ((univ : Finset (degreeLT K m)).filter
      (fun x => x∈H ∧ poleIncrement (P:=P) L x=y)).card ≤ base.card := by
    apply Finset.card_le_card_of_injOn (fun x => if hx : x∈H then e.symm ⟨x,hx⟩ else 0)
    · intro x hx
      obtain ⟨hmem,hy⟩ := (mem_filter.mp hx).2
      change (if hx : x∈H then e.symm ⟨x,hx⟩ else 0) ∈ base
      rw [dite_eq_left hmem]
      apply mem_filter.mpr ⟨mem_univ _,?_⟩
      apply (AdjoinRoot.mk_eq_zero (f:=P)).mp
      have hv : B*(e.symm ⟨x,hmem⟩).1=x.1 := congrArg (fun t : H => t.1.1) (e.apply_symm_apply ⟨x,hmem⟩)
      have hlabel := congrArg (fun t : AdjoinRoot P => t^2) hy
      change (sqrtK (AdjoinRoot.mk P (L*x.1)))^2 = y^2 at hlabel
      rw [sq_sqrtK] at hlabel
      rw [mul_assoc,hv,map_add,map_neg,hlabel,hz,add_neg_cancel]
    · intro x hx x' hx' h
      have hx₀ := (mem_filter.mp hx).2.1
      have hx₁ := (mem_filter.mp hx').2.1
      simp only [dite_eq_left hx₀,dite_eq_left hx₁] at h
      exact congrArg Subtype.val (e.symm.injective h)
  have hcbase : base.card ≤ qK K ^ (N-J) := by
    by_cases hle : P.natDegree ≤ N
    · rw [show base.card=qK K ^ (N-P.natDegree) from card_degreeLTK_ap_dvd hPm hcop hle]
      exact Nat.pow_le_pow_right (qK_pos (K:=K)) (by omega)
    · exact (card_degreeLTK_ap_dvd_le_one hPm hcop (by omega : N ≤ P.natDegree)).trans
        (Nat.one_le_pow _ _ qK_pos)
  have hgroup : subgroupCard H = qK K ^ N := by
    rw [subgroupCard_eq_fintype_card]
    exact (Fintype.card_congr e).symm.trans (card_degreeLTK (K:=K) N)
  change (_:ℝ) ≤ (subgroupCard H:ℝ) * _
  rw [hgroup]
  have hj : J≤N := hJ2
  have heq : (qK K:ℝ)^N=(qK K:ℝ)^(N-J)*(qK K:ℝ)^J := by rw [←pow_add,Nat.sub_add_cancel hj]
  push_cast
  rw [heq,mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ (qK_cast_pos (K:=K)).ne'),mul_one]
  exact_mod_cast hcard.trans hcbase

/-- Three independent shifts for each bin in the order used by the iteration. -/
def threeBinDirections (m : ℕ) (bins : List K[X]) : List (AddSubgroup (degreeLT K m)) :=
  bins.flatMap fun B => [binSubgroup m B,binSubgroup m B,binSubgroup m B]

omit [Fintype K] [CharP K 2] in
theorem threeBinDirections_length (m : ℕ) (bins : List K[X]) :
    (threeBinDirections m bins).length=3*bins.length := by
  induction bins with
  | nil => rfl
  | cons B bs ih =>
    change (threeBinDirections m bs).length+1+1+1=3*(bs.length+1)
    rw [ih];omega

/-- The exceptional tuples for the actual target satisfy the exponential
union bound even if each bin has a distinct incomplete residue image. -/
theorem polynomial_bin_degeneracy [Module (ZMod 2) (AdjoinRoot P)]
    {m margin : ℕ} (Pmon : P.Monic) (L : K[X]) (bins : List K[X])
    (hB : ∀ B ∈ bins, B ≠ 0) (hmargin : ∀ B ∈ bins, margin ≤ m-B.natDegree)
    (hcop : ∀ B ∈ bins, IsCoprime (L*B) P) :
    let Hs := threeBinDirections m bins
    (Hs.map (fun H => 1/(subgroupCard H : ℝ))).prod *
      ∑ ds ∈ listProd Hs,
        (if LinearIndependent (ZMod 2) (increments (poleIncrement (P:=P) L) ds) then (0:ℝ) else 1)
        ≤ ((2:ℝ)^(3*bins.length)-1) * ((qK K:ℝ)^(min P.natDegree margin))⁻¹ := by
  intro Hs
  have hlen : Hs.length=3*bins.length := threeBinDirections_length m bins
  rw [← hlen]
  apply listProd_dependent_le Hs (poleIncrement (P:=P) L) (by positivity)
  intro H hh y
  obtain ⟨B,hb,hmem⟩ := List.mem_flatMap.mp hh
  have he : H=binSubgroup m B := by simpa only [List.mem_cons,List.not_mem_nil,or_false,or_self] using hmem
  rw [he]
  exact bin_atom_le Pmon (hB B hb) (hcop B hb) (Nat.min_le_left ..)
    ((Nat.min_le_right ..).trans (hmargin B hb)) y

end Polynomial
end SuperPolyChar2.Part41b2
