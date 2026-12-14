import SuperPolyChar2.Part63CompactAxisSquare
import SuperPolyChar2.Part34a1SquareDivisorReduction

/-!
# From the original long-axis box to the signed block sum

The square part of D is canonical. A repeated prime in s and Q is
allowed, and no gcd restriction on s and Q is inserted. Only after the
affine substitution and the W−1 estimate do we rearrange into blocks.
-/
namespace SuperPolyChar2.Part63
open Polynomial Finset Char2Chowla.Part27a1 Part34
open scoped Classical
noncomputable section
attribute [local instance] fintypeMonicDegK

variable {K : Type*} [Field K] [Fintype K] {D : K[X]} {d b l a J : ℕ}

theorem compact_axis_bad_square_iff (D : MonicDegK K d) (t : ℕ) :
    D ∈ compactAxisBadSquare K d t ↔ t < (sqPartK D.val).natDegree := by
  obtain ⟨hs,hQ,hf,he⟩ := sqPartK_props D.property.1
  constructor
  · intro hD
    obtain ⟨v,hv,ht,F,hF⟩ := (mem_filter.mp hD).2
    have hF' : F.Monic := Monic.of_mul_monic_left (hv.pow 2) (hF ▸ D.property.1)
    obtain ⟨hx,hy,hg,ha⟩ := sqPartK_props hF'
    have hb : D.val = (v*sqPartK F)^2*sqfCoreK F := by
      rw [mul_pow,mul_assoc,← ha,hF]
    have hh := (sq_mul_sqf_unique_K hs hQ hf he (hv.mul hx) hy hg hb).1
    rw [hh,hv.natDegree_mul hx]
    omega
  · intro ht
    exact mem_filter.mpr ⟨mem_univ _,_,hs,ht,_,he⟩

/-- The D values whose canonical square-root degrees lie in S. -/
def compactAxisKept (K : Type*) [Field K] [Fintype K] (d : ℕ) (S : Finset ℕ) :
    Finset (MonicDegK K d) :=
  univ.filter (fun D => (sqPartK D.val).natDegree ∈ S)

/-- Exact identification for the genuine paper cutoff. The lower bound
2t+l ≤ d is used here only to see that the l condition discards nothing. -/
theorem compact_axis_kept_eq (K : Type*) [Field K] [Fintype K]
    {d t l : ℕ} (ht : 2*t+l ≤ d) :
    compactAxisKept K d ((range (t+1)).filter fun b => 2*b+l ≤ d) =
      univ \ compactAxisBadSquare K d t := by
  ext D
  simp only [compactAxisKept,mem_filter,mem_univ,true_and,mem_range,mem_sdiff,
    compact_axis_bad_square_iff]
  omega

private theorem compact_axis_square_fiber {W : Type*} [AddCommMonoid W]
    (hb : 2*b ≤ d) (f : K[X] → K[X] → W) :
    (∑ D ∈ (univ : Finset (MonicDegK K d)).filter (fun D => (sqPartK D.val).natDegree = b),
      f (sqPartK D.val) (sqfCoreK D.val)) =
      ∑ s : MonicDegK K b, ∑ Q ∈ (univ : Finset (MonicDegK K (d-2*b))).filter
        (fun Q => Squarefree Q.val), f s.val Q.val := by
  let B := (univ : Finset (MonicDegK K b)) ×ˢ
    (univ : Finset (MonicDegK K (d-2*b))).filter (fun Q => Squarefree Q.val)
  let g : MonicDegK K b × MonicDegK K (d-2*b) → MonicDegK K d := fun x =>
    ⟨x.1.val^2*x.2.val,(x.1.property.1.pow 2).mul x.2.property.1,by
      rw [(x.1.property.1.pow 2).natDegree_mul x.2.property.1,
        natDegree_pow,x.1.property.2,x.2.property.2]
      omega⟩
  have he (x) (hx : x ∈ B) :
      sqPartK (g x).val = x.1.val ∧ sqfCoreK (g x).val = x.2.val := by
    obtain ⟨hs,hQ,hf,h⟩ := sqPartK_props (g x).property.1
    exact sq_mul_sqf_unique_K hs hQ hf h x.1.property.1 x.2.property.1
      (mem_filter.mp (mem_product.mp hx).2).2 rfl
  symm
  rw [← sum_product']
  refine sum_bij (fun x _ => g x) ?_ ?_ ?_ ?_
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _,by rw [(he x hx).1,x.1.property.2]⟩
  · intro x hx y hy hxy
    obtain ⟨hs,hq⟩ := he x hx
    rw [hxy,(he y hy).1] at hs
    rw [hxy,(he y hy).2] at hq
    exact Prod.ext (Subtype.ext hs.symm) (Subtype.ext hq.symm)
  · intro D hD
    have hdeg := (mem_filter.mp hD).2
    obtain ⟨hs,hQ,hf,h⟩ := sqPartK_props D.property.1
    have hq : (sqfCoreK D.val).natDegree = d-2*b := by
      have hnat := congrArg natDegree h
      rw [D.property.2,(hs.pow 2).natDegree_mul hQ,natDegree_pow,hdeg] at hnat
      omega
    exact ⟨(⟨_,hs,hdeg⟩,⟨_,hQ,hq⟩),mem_product.mpr
      ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,hf⟩⟩,Subtype.ext h.symm⟩
  · intro x hx
    rw [(he x hx).1,(he x hx).2]

/-- Exact change of outer variable from an arbitrary retained mask S. -/
theorem compact_axis_square_sum {W : Type*} [AddCommMonoid W]
    (S : Finset ℕ) (hS : ∀ b ∈ S, 2*b ≤ d) (f : K[X] → K[X] → W) :
    (∑ D ∈ compactAxisKept K d S, f (sqPartK D.val) (sqfCoreK D.val)) =
      ∑ b ∈ S, ∑ s : MonicDegK K b, ∑ Q ∈ (univ : Finset (MonicDegK K (d-2*b))).filter
        (fun Q => Squarefree Q.val), f s.val Q.val := by
  rw [← sum_fiberwise_of_maps_to (s := compactAxisKept K d S) (t := S) (g := fun D : MonicDegK K d =>
    (sqPartK D.val).natDegree) (fun _ hd => (mem_filter.mp hd).2)]
  refine sum_congr rfl fun b hb => ?_
  refine Eq.trans ?_ (compact_axis_square_fiber (hS b hb) f)
  refine sum_congr ?_ fun _ _ => rfl
  ext D
  simp only [mem_filter,compactAxisKept,mem_univ,true_and]
  exact ⟨And.right,fun h => ⟨h.symm ▸ hb,h⟩⟩

end
end SuperPolyChar2.Part63
