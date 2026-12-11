import SuperPolyChar2.Part53ArithmeticBoxes
import SuperPolyChar2.Part53PrimePowerBox

/-! # Exact arithmetic-box fibres and their unit-pair pullback -/
namespace SuperPolyChar2.Part53ArithmeticBoxCount
open Polynomial Finset Char2Chowla.Part27a1
open Part53ArithmeticBoxes Part53HayesBinary
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000

local instance monicBin (n : ℕ) : Fintype (MonicDegK B n) := fintypeMonicDegK B n
local instance shortBin (n : ℕ) : Fintype (degreeLT B n) := fintypeDegreeLTK B n

private theorem residue_eq_iff {M a b : B[X]} (hm : M.Monic) :
    AdjoinRoot.mk M a=AdjoinRoot.mk M b ↔ a %ₘ M=b %ₘ M := by
  constructor
  · exact fun h => modByMonic_eq_of_dvd_sub hm (AdjoinRoot.mk_eq_mk.mp h)
  · intro h
    have E (Q : B[X]) : AdjoinRoot.mk M (Q %ₘ M)=AdjoinRoot.mk M Q :=
      AdjoinRoot.mk_eq_mk.mpr (dvd_modByMonic_sub Q M)
    rw [←E a,←E b,h]

private def seedDigits {n w : ℕ} (t : Digits w) : Digits n :=
  fun i => if h : n-1-i.val < w then t ⟨_,h⟩ else 0

private theorem seed_top {n w : ℕ} (W : B[X]) (wn : w≤n) (t : Digits w) :
    (absoluteBox W wn (monicOf (seedDigits (n:=n) t))).2=t := by
  funext j
  have jn : n-1-j.val<n := by have := j.isLt; omega
  let i : Fin n := ⟨n-1-j.val,jn⟩
  change (monicOf (seedDigits t)).val.coeff i.val=t j
  rw [monicOf_coeff]
  have ij : n-1-i.val=j.val := by dsimp [i]; have := j.isLt; omega
  unfold seedDigits
  rw [dite_eq_left (ij ▸ j.isLt)]
  congr 1
  exact Fin.ext ij

private theorem coeff_at_deg {n : ℕ} (P : MonicDegK B n) : P.val.coeff n=1 :=
  (congrArg P.val.coeff P.property.2.symm).trans
    ((coeff_natDegree (p:=P.val)).trans P.property.1.leadingCoeff)

private theorem short_difference_of_top {n w : ℕ} (W : B[X]) (wn : w≤n)
    {F G : MonicDegK B n}
    (e : (absoluteBox W wn F).2=(absoluteBox W wn G).2) :
    F.val-G.val ∈ degreeLT B (n-w) := by
  rw [mem_degreeLT,degree_lt_iff_coeff_zero]
  intro j hj
  rw [coeff_sub,sub_eq_zero]
  rcases lt_trichotomy j n with low|same|high
  · let k : Fin w := ⟨n-1-j,by omega⟩
    have E := congrFun e k
    change F.val.coeff (n-1-k.val)=G.val.coeff (n-1-k.val) at E
    have C : n-1-k.val=j := by dsimp [k]; omega
    simpa only [C] using E
  · subst j
    rw [coeff_at_deg,coeff_at_deg]
  · rw [coeff_eq_zero_of_natDegree_lt,coeff_eq_zero_of_natDegree_lt]
    · rw [G.property.2]; exact high
    · rw [F.property.2]; exact high

private def pack {n w : ℕ} (G : MonicDegK B n) (L : degreeLT B (n-w)) : MonicDegK B n := by
  have D : L.val.degree<G.val.degree := by
    rw [degree_eq_natDegree G.property.1.ne_zero,G.property.2]
    exact (mem_degreeLT.mp L.property).trans_le (WithBot.coe_le_coe.mpr (Nat.sub_le _ _))
  exact ⟨G.val+L.val,G.property.1.add_of_left D,
    (natDegree_add_eq_left_of_degree_lt D).trans G.property.2⟩

private theorem pack_top {n w : ℕ} (W : B[X]) (wn : w≤n)
    (G : MonicDegK B n) (L : degreeLT B (n-w)) :
    (absoluteBox W wn (pack G L)).2=(absoluteBox W wn G).2 := by
  funext j
  change (G.val+L.val).coeff (n-1-j.val)=_
  have high : n-w≤n-1-j.val := by have := j.isLt; omega
  have Z := (degree_lt_iff_coeff_zero _ _).mp (mem_degreeLT.mp L.property) _ high
  rw [coeff_add,Z,add_zero]
  rfl

/-- Every actual residue/reversed-digit box has the same cardinality.
There is no unit restriction on the residue and no squarefree restriction
on the monic modulus. The labels need not be given by an existing point. -/
theorem absolute_box_card {n w : ℕ} {W : B[X]} (hm : W.Monic)
    (size : W.natDegree+w≤n) (wn : w≤n) (r : AdjoinRoot W) (t : Digits w) :
    (univ.filter (fun F : MonicDegK B n => absoluteBox W wn F=(r,t))).card =
      2^(n-w-W.natDegree) := by
  let G := monicOf (seedDigits (n:=n) t)
  obtain ⟨a,ha⟩ := AdjoinRoot.mk_surjective r
  let S := (univ : Finset (degreeLT B (n-w))).filter (fun L => (L.val+G.val)%ₘ W=a%ₘ W)
  have cardS : S.card=2^(n-w-W.natDegree) := by
    have C := Part53HayesClasses.affine_fibre hm (show W.natDegree≤n-w by omega) G.val a
    norm_num [qK,ZMod.card] at C
    convert C using 1
    congr 1
    ext L
    simp [S]
  rw [←cardS]
  symm
  refine Finset.card_bij (fun L _ => pack G L) ?_ ?_ ?_
  · intro L hl
    refine mem_filter.mpr ⟨mem_univ _,Prod.ext ?_ ?_⟩
    · change AdjoinRoot.mk W (G.val+L.val)=r
      rw [←ha, residue_eq_iff hm,add_comm G.val]
      exact (mem_filter.mp hl).2
    · exact (pack_top W wn G L).trans (seed_top W wn t)
  · intro L _ Q _ e
    apply Subtype.ext
    exact add_left_cancel (congrArg Subtype.val e)
  · intro F hf
    have H := (mem_filter.mp hf).2
    have topF : (absoluteBox W wn F).2=(absoluteBox W wn G).2 :=
      (congrArg Prod.snd H).trans (seed_top W wn t).symm
    let L : degreeLT B (n-w) := ⟨F.val-G.val,short_difference_of_top W wn topF⟩
    have E : G.val+L.val=F.val := by dsimp [L]; abel
    refine ⟨L,mem_filter.mpr ⟨mem_univ _,?_⟩,Subtype.ext E⟩
    change (L.val+G.val)%ₘ W=a%ₘ W
    rw [add_comm L.val,E,←residue_eq_iff hm,ha]
    exact congrArg Prod.fst H

/-- Exact pullback count of any finite set of actual residue/digit labels. -/
theorem absolute_box_pullback_card {n w : ℕ} {W : B[X]} (hm : W.Monic)
    (size : W.natDegree+w≤n) (wn : w≤n) (S : Finset (AdjoinRoot W × Digits w)) :
    (univ.filter (fun F : MonicDegK B n => absoluteBox W wn F ∈ S)).card =
      S.card*2^(n-w-W.natDegree) := by
  let T := univ.filter (fun F : MonicDegK B n => absoluteBox W wn F ∈ S)
  change T.card=_
  have E : (∑ F ∈ T,(1:ℕ)) =
      ∑ b ∈ S, ∑ F ∈ T.filter (fun F => absoluteBox W wn F=b),(1:ℕ) :=
    (sum_fiberwise_of_maps_to (fun _ h => (mem_filter.mp h).2) (fun _ => (1:ℕ))).symm
  simp [sum_const] at E
  rw [E]
  have H (b : AdjoinRoot W × Digits w) (hb : b∈S) :
      (T.filter (fun F => absoluteBox W wn F=b)).card = 2^(n-w-W.natDegree) := by
    have EQ : T.filter (fun F => absoluteBox W wn F=b) =
        univ.filter (fun F => absoluteBox W wn F=b) := by
      ext F
      simp only [T,mem_filter,mem_univ,true_and]
      exact ⟨fun x => x.2,fun x => ⟨x ▸ hb,x⟩⟩
    rw [EQ]
    exact absolute_box_card hm size wn b.1 b.2
  rw [sum_congr rfl H]
  exact sum_const_nat (fun _ _ => rfl)

/-- Count monic polynomials passing the true pair of unit tests by
multiplying the admitted box count by the common box fibre size. -/
theorem absolute_unit_pair_pullback {n w : ℕ} {W : B[X]} (hm : W.Monic)
    (size : W.natDegree+w≤n) (wn : w≤n) (h : AdjoinRoot W)
    [Fintype (AdjoinRoot W)] :
    (univ.filter (fun F : MonicDegK B n => IsUnit (AdjoinRoot.mk W F.val) ∧
      IsUnit (AdjoinRoot.mk W F.val+h))).card =
      (univ.filter (fun b : AdjoinRoot W × Digits w => IsUnit b.1 ∧ IsUnit (b.1+h))).card *
        2^(n-w-W.natDegree) := by
  simpa only [absoluteBox,mem_filter,mem_univ,true_and] using
    absolute_box_pullback_card hm size wn
      (univ.filter (fun b : AdjoinRoot W × Digits w => IsUnit b.1 ∧ IsUnit (b.1+h)))

end
end SuperPolyChar2.Part53ArithmeticBoxCount
#print axioms SuperPolyChar2.Part53ArithmeticBoxCount.absolute_box_card
#print axioms SuperPolyChar2.Part53ArithmeticBoxCount.absolute_unit_pair_pullback

