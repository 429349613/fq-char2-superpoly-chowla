import SuperPolyChar2.Part53TopParam

/-! # Exact joint residue / Hayes class cardinal on the monic layer -/
namespace SuperPolyChar2.Part53RayCount
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part53HayesUnits Part53TopParam
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K]

local instance monicFintype (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Fintype (MonicDegK F n) := fintypeMonicDegK F n
local instance boxFintype (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Fintype (degreeLT F n) := fintypeDegreeLTK F n

theorem class_count {M : K[X]} (hm : M.Monic) {n k : ℕ}
    (size : M.natDegree+k≤n) (U : K[X]) (Uk : U.natDegree≤k)
    (Uone : U.coeff 0=1) (a : K[X]) :
    ((univ : Finset (MonicDegK K n)).filter (fun P =>
      P.val%ₘ M=a%ₘ M ∧
      AdjoinRoot.mk (powerMod (K:=K) k) P.val.reverse =
        AdjoinRoot.mk (powerMod (K:=K) k) U)).card =
      qK K^(n-k-M.natDegree) := by
  let V := (univ : Finset (degreeLT K (n-k))).filter
    (fun H => (H.val+U.reflect n)%ₘ M=a%ₘ M)
  have count : V.card=qK K^(n-k-M.natDegree) :=
    Part53HayesClasses.affine_fibre hm (by omega) _ _
  rw [←count]
  symm
  have kn : k≤n := by omega
  let F (H : degreeLT K (n-k)) := U.reflect n+H.val
  have G (H : degreeLT K (n-k)) :=
    (top_equiv kn U Uk Uone (F H)).mpr
      ⟨H.val,(degree_lt_iff_coeff_zero H.val (n-k)).mp (mem_degreeLT.mp H.property),rfl⟩
  let P (H : degreeLT K (n-k)) : MonicDegK K n := ⟨F H,(G H).1,(G H).2.1⟩
  refine Finset.card_bij (fun H _ => P H) ?_ ?_ ?_
  · intro H hh
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_,(G H).2.2⟩
    change (U.reflect n+H.val)%ₘ M=a%ₘ M
    rw [add_comm]
    exact (mem_filter.mp hh).2
  · intro x _ y _ E
    apply Subtype.ext
    exact add_left_cancel (congrArg Subtype.val E)
  · intro Q hQ
    obtain ⟨H,Hc,HE⟩ := (top_equiv kn U Uk Uone Q.val).mp
      ⟨Q.property.1,Q.property.2,(mem_filter.mp hQ).2.2⟩
    let h : degreeLT K (n-k) :=
      ⟨H,mem_degreeLT.mpr ((degree_lt_iff_coeff_zero _ _).mpr Hc)⟩
    refine ⟨h,mem_filter.mpr ⟨mem_univ _,?_⟩,Subtype.ext HE.symm⟩
    change (H+U.reflect n)%ₘ M=a%ₘ M
    rw [add_comm,←HE]
    exact (mem_filter.mp hQ).2.1

end
end SuperPolyChar2.Part53RayCount
#print axioms SuperPolyChar2.Part53RayCount.class_count

