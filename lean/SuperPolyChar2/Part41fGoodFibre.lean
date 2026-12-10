import SuperPolyChar2.Part41aInvariant
import SuperPolyChar2.Part41b2BinShiftDegeneracy
import SuperPolyChar2.Part41cTargetCubic

/-! # Residue-class aggregation for the invariant-bin target -/

namespace SuperPolyChar2.Part41f

open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27a3A
open SuperPolyChar2.Part32a SuperPolyChar2.Part32b SuperPolyChar2.Part39a
open SuperPolyChar2.Part41a SuperPolyChar2.Part41c
open scoped Classical

variable {K : Type*} [Field K] [Fintype K]
noncomputable local instance goodFibreBoxFintype (n : ℕ) :
    Fintype (degreeLT K n) := fintypeDegreeLTK K n

/-- Exact Euclidean decomposition of a fixed-width coefficient box. -/
theorem sum_box_by_remainders {P : K[X]} (hP : P.Monic) {m : ℕ} (hm : P.natDegree ≤ m)
    {A : Type*} [AddCommMonoid A] (f : K[X] → A) :
    (∑ x : degreeLT K m, f x.1) =
      ∑ r : degreeLT K P.natDegree, ∑ u : degreeLT K (m-P.natDegree), f (r.1+P*u.1) := by
  classical
  let g (p : degreeLT K P.natDegree × degreeLT K (m-P.natDegree)) : degreeLT K m :=
    ⟨p.1.1+P*p.2.1, by
      apply add_mem
      · rw [Polynomial.mem_degreeLT]
        exact (Polynomial.mem_degreeLT.mp p.1.2).trans_le (WithBot.coe_le_coe.mpr hm)
      · by_cases h0 : p.2.1 = 0
        · simp [h0]
        · apply mem_degreeLTK_of_natDegree_lt
          rw [Polynomial.natDegree_mul hP.ne_zero h0]
          have h := natDegree_lt_of_mem_degreeLTK p.2.2 h0
          omega⟩
  have hbij : Function.Bijective g := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_, ?_⟩
    · rintro ⟨r,u⟩ ⟨s,v⟩ he
      have he' : r.1+P*u.1 = s.1+P*v.1 := congrArg Subtype.val he
      have hmod := congrArg (fun x => x %ₘ P) he'
      have hzero (a : K[X]) : (P*a) %ₘ P = 0 :=
        (Polynomial.modByMonic_eq_zero_iff_dvd hP).mpr (dvd_mul_right _ _)
      simp only [Polynomial.add_modByMonic, hzero,
        add_zero, modByMonic_eq_self_of_mem_degreeLTK hP r.2,
        modByMonic_eq_self_of_mem_degreeLTK hP s.2] at hmod
      have hrs : r = s := Subtype.ext hmod
      subst s
      have huv : u = v := Subtype.ext (mul_left_cancel₀ hP.ne_zero (add_left_cancel he'))
      rw [huv]
    · rw [Fintype.card_prod, card_degreeLTK, card_degreeLTK, card_degreeLTK, ←pow_add]
      congr 1
      omega
  have hsum := (Fintype.sum_equiv (Equiv.ofBijective g hbij) (fun p => f (p.1.1+P*p.2.1))
    (fun x => f x.1) (fun _ => rfl)).symm
  rwa [Fintype.sum_prod_type] at hsum

/-- A uniform normalized estimate on all residue classes gives the same estimate on the box. -/
theorem abs_box_mean_le_of_residue {P : K[X]} (hP : P.Monic) {m : ℕ} (hm : P.natDegree ≤ m)
    (f : K[X] → ℝ) (C : ℝ)
    (h : ∀ r : degreeLT K P.natDegree,
      |(∑ u : degreeLT K (m-P.natDegree), f (r.1+P*u.1))/(qK K:ℝ)^(m-P.natDegree)| ≤ C) :
    |(∑ x : degreeLT K m, f x.1) / (qK K:ℝ)^m| ≤ C := by
  have hq : (0:ℝ) < qK K := by exact_mod_cast (Fintype.card_pos (α := K))
  rw [abs_div, abs_of_pos (pow_pos hq _), div_le_iff₀ (pow_pos hq _), sum_box_by_remainders hP hm]
  calc
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r : degreeLT K P.natDegree, C*(qK K:ℝ)^(m-P.natDegree) := by
      apply Finset.sum_le_sum
      intro r _
      have hr := h r
      rwa [abs_div,abs_of_pos (pow_pos hq _),div_le_iff₀ (pow_pos hq _)] at hr
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card_degreeLTK,Nat.cast_pow]
      have hp : (qK K:ℝ)^m = (qK K:ℝ)^P.natDegree*(qK K:ℝ)^(m-P.natDegree) := by
        rw [← pow_add, Nat.add_sub_of_le hm]
      rw [hp]
      ring

section Target

variable [CharP K 2]

/-- All residues of the target prime are aggregated with their exact weights. -/
theorem target_full_box {P D : K[X]} [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] [Module (ZMod 2) (AdjoinRoot P)]
    (hPm : P.Monic) (Λ R : K[X]) (hunit : ¬ P ∣ Λ*R)
    (hD : P ∣ D) (hD2 : ¬ P^2 ∣ D) {m : ℕ} (hm : 2*P.natDegree ≤ m)
    (ds : List (K[X] × K[X])) (c_aff : K[X] × K[X]) (W s : K[X])
    (hind : LinearIndependent (ZMod 2) (fun i : Fin ds.length => genLamPoleCoordK P Λ ds[i])) :
    |wAvg (fun x : degreeLT K m => (deltaList ds (chiMultiPK_genLam Λ c_aff D {s} P)
        (splitPairK (W+R*x.1)) : ℝ))| ≤ 2 / Real.sqrt ((qK K:ℝ)^P.natDegree) := by
  unfold wAvg
  rw [card_degreeLTK,Nat.cast_pow]
  apply abs_box_mean_le_of_residue hPm (by omega)
    (fun x => (deltaList ds (chiMultiPK_genLam Λ c_aff D {s} P) (splitPairK (W+R*x)) : ℝ))
  intro r
  have ht := deltaList_genLam_singleton_target_bound hPm Λ R hunit hD hD2
    (L := m-P.natDegree) (by omega) ds c_aff (W+R*r.1) s hind
  push_cast at ht
  simpa only [show ∀ u : degreeLT K (m-P.natDegree),
    W+R*(r.1+P*u.1) = W+R*r.1+(R*P)*u.1 by intro u; ring] using ht

open Char2Chowla.Part27b1A

private theorem delta_affine {G J : Type*} [Add G] [Add J] (A B : G → J)
    (ha : ∀ x h, A (x+h) = A x + B h) (ds : List G) (f : J → ℤ) (x : G) :
    deltaList ds (fun y => f (A y)) x = deltaList (ds.map B) f (A x) := by
  induction ds generalizing f x with
  | nil => rfl
  | cons h ds ih =>
    have e : deltaOne h (fun y => f (A y)) = fun y => deltaOne (B h) f (A y) := by
      funext y
      simp [deltaOne,ha]
    simp only [deltaList_cons,List.map_cons,e,ih]

/-- The target arithmetic function on the common polynomial box. -/
noncomputable def target {m : ℕ} (P D Λ R : K[X]) (c_aff : K[X] × K[X]) (W s : K[X])
    (x : degreeLT K m) : ℝ :=
  chiMultiPK_genLam Λ c_aff D {s} P (splitPairK (W+R*x.1))

/-- Nondegenerate leaves of the actual subgroup-difference tree. -/
theorem target_leaf_bound {P D : K[X]} [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] [Module (ZMod 2) (AdjoinRoot P)]
    (hPm : P.Monic) (Λ R : K[X]) (hunit : ¬ P ∣ Λ*R)
    (hD : P ∣ D) (hD2 : ¬ P^2 ∣ D) {m : ℕ} (hm : 2*P.natDegree ≤ m)
    (ds : List (degreeLT K m)) (c_aff : K[X] × K[X]) (W s : K[X])
    (hind : LinearIndependent (ZMod 2) (fun i : Fin ds.length =>
      genLamPoleCoordK P Λ (splitPairK (R*(ds[i]:K[X]))))) :
    |wAvg (deltaListR ds (target P D Λ R c_aff W s))| ≤
      2 / Real.sqrt ((qK K:ℝ)^P.natDegree) := by
  let A (x : degreeLT K m) := splitPairK (W+R*x.1)
  let B (x : degreeLT K m) := splitPairK (R*x.1)
  have hA (x h : degreeLT K m) : A (x+h) = A x + B h := by
    change splitPairK (W+R*(x.1+h.1)) = _
    rw [mul_add, ←add_assoc,splitPairK_add]
  have hind' : LinearIndependent (ZMod 2)
      (fun i : Fin (ds.map B).length => genLamPoleCoordK P Λ (ds.map B)[i]) := by
    let e := finCongr (List.length_map B (as := ds))
    have h := hind.comp e e.injective
    convert h using 1
    funext i
    simp [e,B]
  have hf : deltaListR ds (target P D Λ R c_aff W s) = fun x =>
      (deltaList (ds.map B) (chiMultiPK_genLam Λ c_aff D {s} P) (A x) : ℝ) := by
    funext x
    change deltaListR ds (fun y => ((chiMultiPK_genLam Λ c_aff D {s} P (A y):ℤ):ℝ)) x = _
    rw [deltaListR_intCast,delta_affine A B hA]
  rw [hf]
  exact target_full_box hPm Λ R hunit hD hD2 hm (ds.map B) c_aff W s hind'

/-- The affine binary Walsh factor disappears after two differences. -/
theorem delta_affine_walsh {G : Type*} [AddCommGroup G] (l : G →+ ZMod 2) (a : ZMod 2)
    (ds : List G) (hl : 2 ≤ ds.length) (x : G) :
    deltaListR ds (fun y => (Char2Chowla.Part1.signZ2 (a+l y):ℝ)) x = 1 := by
  cases ds with
  | nil => simp at hl
  | cons u ds =>
    cases ds with
    | nil => simp at hl
    | cons v rest =>
      have hs (t : ZMod 2) : (Char2Chowla.Part1.signZ2 t:ℝ)^2 = 1 := by
        exact_mod_cast (show Char2Chowla.Part1.signZ2 t ^ 2 = 1 by
          simpa only [sq] using Char2Chowla.Part1.signZ2_sq t)
      have h₁ : deltaOneR u (fun y => (Char2Chowla.Part1.signZ2 (a+l y):ℝ)) =
          fun _ => (Char2Chowla.Part1.signZ2 (l u):ℝ) := by
        funext y
        simp only [deltaOneR,map_add,←add_assoc,Char2Chowla.Part1.signZ2_add (a+l y),Int.cast_mul]
        linear_combination (Char2Chowla.Part1.signZ2 (l u):ℝ)*hs (a+l y)
      have h₂ : deltaOneR v (fun _ : G => (Char2Chowla.Part1.signZ2 (l u):ℝ)) = fun _ => 1 := by
        funext y
        simpa only [deltaOneR, ←sq] using hs (l u)
      simp only [deltaListR,h₁,h₂]
      clear hl
      induction rest generalizing x with
      | nil => rfl
      | cons d rest ih =>
        have hd : deltaOneR d (fun _ : G => (1:ℝ)) = fun _ => 1 := by
          funext y; simp [deltaOneR]
        simpa only [deltaListR,hd] using ih x


private theorem abs_mean_le_one {G : Type*} [Fintype G] [Nonempty G]
    (f : G → ℝ) (hf : ∀ x, |f x| ≤ 1) : |wAvg f| ≤ 1 := by
  unfold wAvg
  have hcard : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  rw [abs_div,abs_of_pos hcard,div_le_iff₀ hcard,one_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum (g := fun _ => (1:ℝ))
    (fun x _ => hf x)).trans_eq (by simp)

/-- The Walsh-twisted target contributes at most one on any bad leaf. -/
theorem target_leaf_le_ind {P D : K[X]} [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] [Module (ZMod 2) (AdjoinRoot P)]
    (hPm : P.Monic) (Λ R : K[X]) (hunit : ¬ P ∣ Λ*R)
    (hD : P ∣ D) (hD2 : ¬ P^2 ∣ D) {m : ℕ} (hm : 2*P.natDegree ≤ m)
    (ds : List (degreeLT K m)) (hl : 2 ≤ ds.length) (c_aff : K[X] × K[X]) (W s : K[X])
    (l : degreeLT K m →+ ZMod 2) (a : ZMod 2) :
    |wAvg (deltaListR ds (fun x => (Char2Chowla.Part1.signZ2 (a+l x):ℝ) *
          target P D Λ R c_aff W s x))| ≤
      2 / Real.sqrt ((qK K:ℝ)^P.natDegree) +
        (if LinearIndependent (ZMod 2) (fun i : Fin ds.length =>
          genLamPoleCoordK P Λ (splitPairK (R*(ds[i]:K[X])))) then (0:ℝ) else 1) := by
  have hfun : deltaListR ds (fun x => (Char2Chowla.Part1.signZ2 (a+l x):ℝ) *
      target P D Λ R c_aff W s x) = deltaListR ds (target P D Λ R c_aff W s) := by
    funext x
    rw [delta_product,delta_affine_walsh l a ds hl,one_mul]
  rw [hfun]
  split_ifs with hind
  · rw [add_zero]
    exact target_leaf_bound hPm Λ R hunit hD hD2 hm ds c_aff W s hind
  · have hf (x : degreeLT K m) : |target P D Λ R c_aff W s x| ≤ 1 := by
      unfold target
      exact_mod_cast abs_chiMultiPK_genLam_le_one Λ c_aff D {s} P _
    exact (abs_mean_le_one _ (delta_abs_le ds _ hf)).trans (le_add_of_nonneg_left (by positivity))


/-- Transfer from the independent-leaf estimate to the actual invariant-bin tree.
All direction choices, including degeneracies, retain the upstream product measure. -/
theorem bin_target_tree {P D : K[X]} [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] [Module (ZMod 2) (AdjoinRoot P)]
    (hPm : P.Monic) (Λ R : K[X]) (hunit : ¬ P ∣ Λ*R)
    (hD : P ∣ D) (hD2 : ¬ P^2 ∣ D) {m : ℕ} (hm : 2*P.natDegree ≤ m)
    (bs : List (Bin (degreeLT K m))) (hbs : bs ≠ []) (c_aff : K[X] × K[X]) (W s : K[X])
    (l : degreeLT K m →+ ZMod 2) (a : ZMod 2) :
    let Hs := bs.flatMap (fun b => [b.subgroup,b.subgroup,b.subgroup])
    let wt := (Hs.map (fun H => (1:ℝ)/(subgroupCard H:ℝ))).prod
    let φ (x : degreeLT K m) := genLamPoleCoordK P Λ (splitPairK (R*x.1))
    |wAvg (withBins bs (fun x => (Char2Chowla.Part1.signZ2 (a+l x):ℝ) *
      target P D Λ R c_aff W s x))|^(8^bs.length) ≤
      wt * ((listProd Hs).card:ℝ) * (2 / Real.sqrt ((qK K:ℝ)^P.natDegree)) +
      wt * ∑ ds ∈ listProd Hs, if LinearIndependent (ZMod 2)
        (fun i : Fin ds.length => φ ds[i]) then (0:ℝ) else 1 := by
  classical
  let Hs := bs.flatMap fun b => [b.subgroup,b.subgroup,b.subgroup]
  let wt := (Hs.map (fun H => (1:ℝ)/(subgroupCard H:ℝ))).prod
  let φ (x : degreeLT K m) := genLamPoleCoordK P Λ (splitPairK (R*x.1))
  let bad (ds : List (degreeLT K m)) : ℝ :=
    if LinearIndependent (ZMod 2) (fun i : Fin ds.length => φ ds[i]) then 0 else 1
  let C : ℝ := 2 / Real.sqrt ((qK K:ℝ)^P.natDegree)
  let f (x : degreeLT K m) := (Char2Chowla.Part1.signZ2 (a+l x):ℝ) * target P D Λ R c_aff W s x
  change |wAvg (withBins bs f)| ^ _ ≤ wt * ((listProd Hs).card:ℝ) * C + wt * ∑ ds ∈ listProd Hs, bad ds
  have hw : 0 ≤ wt := by
    dsimp [wt]
    apply List.prod_nonneg
    intro t ht
    obtain ⟨H,_,rfl⟩ := List.mem_map.mp ht
    positivity
  have hlen : 2 ≤ Hs.length := by
    cases bs with
    | nil => exact (hbs rfl).elim
    | cons b more => simp [Hs]
  apply (bins_bound bs f).trans
  calc
    _ ≤ wt * ∑ ds ∈ listProd Hs, (C+bad ds) := by
      apply mul_le_mul_of_nonneg_left _ hw
      refine Finset.sum_le_sum (fun ds hds => ?_)
      exact target_leaf_le_ind hPm Λ R hunit hD hD2 hm ds
        ((mem_listProd_length hds).symm ▸ hlen) c_aff W s l a
    _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]; ring


/-- The slope and the frozen multiple produce exactly the pole label counted
in the bin subgroup estimate. -/
theorem genLam_bin_pole_eq {P : K[X]} [Fact (Irreducible P)] [Fintype (AdjoinRoot P)]
    [CharP (AdjoinRoot P) 2] {m : ℕ} (Λ R : K[X]) (x : degreeLT K m) :
    genLamPoleCoordK P Λ (splitPairK (R*x.1)) = Part41b2.poleIncrement (P:=P) (Λ*R) x := by
  change poleCoordK P (genLamLinearK Λ (splitPairK (R*x.1))) = _
  rw [← sqrtK_sq (poleCoordK P _),poleCoordK_sq,frobNormMapK_genLamLinearK,frobNormMapK_splitPairK]
  simp only [Part41b2.poleIncrement,mul_assoc]

/-- Finite good-fibre inequality for a genuine singleton target and arbitrary nonempty
polynomial bins. Each mask and phase is carried by the supplied invariant bin.
The Walsh factor may be affine in the coefficient box. -/
theorem good_fibre_walsh {P D : K[X]} [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] [Module (ZMod 2) (AdjoinRoot P)]
    (hPm : P.Monic) (Λ R : K[X]) (hunit : ¬ P ∣ Λ*R)
    (hD : P ∣ D) (hD2 : ¬ P^2 ∣ D) {m J : ℕ} (hm : 2*P.natDegree ≤ m) (hJ : J ≤ P.natDegree)
    (bs : List (Bin (degreeLT K m))) (hbs : bs ≠ [])
    (hbins : ∀ b ∈ bs, ∃ B : K[X], b.subgroup = binSubgroup m B ∧ B ≠ 0 ∧
      IsCoprime ((Λ*R)*B) P ∧ J ≤ m-B.natDegree)
    (c_aff : K[X] × K[X]) (W s : K[X]) (l : degreeLT K m →+ ZMod 2) (a : ZMod 2) :
    |wAvg (withBins bs (fun x => (Char2Chowla.Part1.signZ2 (a+l x):ℝ) *
        target P D Λ R c_aff W s x))|^(8^bs.length) ≤
      2 / Real.sqrt ((qK K:ℝ)^P.natDegree) + ((2:ℝ)^(3*bs.length) - 1)*((qK K:ℝ)^J)⁻¹ := by
  classical
  let Hs := bs.flatMap (fun b => [b.subgroup,b.subgroup,b.subgroup])
  let φ := Part41b2.poleIncrement (P:=P) (m:=m) (Λ*R)
  have hatom (H) (hH : H∈Hs) (y:AdjoinRoot P) :
      (((univ : Finset (degreeLT K m)).filter (fun x => x∈H ∧ φ x=y)).card:ℝ) ≤
        (subgroupCard H:ℝ)*((qK K:ℝ)^J)⁻¹ := by
    obtain ⟨b,hb,hbH⟩ := List.mem_flatMap.mp hH
    have he : H = b.subgroup := by simpa using hbH
    obtain ⟨B,hsub,hB,hcop,hfit⟩ := hbins b hb
    rw [he,hsub]
    exact Part41b2.bin_atom_le hPm hB hcop hJ hfit y
  have hlen : Hs.length = 3*bs.length := by
    simp [Hs,Nat.mul_comm]
  have hd := Part41b2.listProd_dependent_le Hs φ (p:=((qK K:ℝ)^J)⁻¹) (by positivity) hatom
  rw [hlen] at hd
  have H := bin_target_tree hPm Λ R hunit hD hD2 hm bs hbs c_aff W s l a
  dsimp only at H
  rw [Part41b2.normalized_mass,one_mul] at H
  have hlabels (ds : List (degreeLT K m)) :
      (fun i : Fin ds.length => genLamPoleCoordK P Λ (splitPairK (R*(ds[i]:K[X])))) =
        Part41b2.increments φ ds := by
    funext i
    exact genLam_bin_pole_eq Λ R ds[i]
  simp_rw [hlabels] at H
  apply H.trans
  apply add_le_add (le_refl _)
  exact hd


end Target


end SuperPolyChar2.Part41f
