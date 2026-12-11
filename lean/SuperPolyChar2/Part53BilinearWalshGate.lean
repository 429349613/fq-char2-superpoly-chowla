import SuperPolyChar2.Part53BoxParseval
import Mathlib.LinearAlgebra.Dimension.Finrank

/-! # The real weighted additive bilinear L² gate, with an actual kernel factor -/
namespace SuperPolyChar2.Part53BilinearWalshGate
open Finset Part53HayesBinary Part53BoxParseval
open scoped Classical
noncomputable section

/-- Every affine fiber has at most the cardinality of the exact
additive kernel. Empty fibers need no surjectivity hypothesis. -/
theorem affine_fibre_card {A B : ℕ} (L : Digits A→+Digits B) (c b : Digits B) :
    ((univ : Finset (Digits A)).filter (fun x=>L x+c=b)).card ≤ Fintype.card L.ker := by
  let S := (univ : Finset (Digits A)).filter (fun x=>L x+c=b)
  change S.card ≤ _
  by_cases empty : S.Nonempty
  · obtain ⟨u,hu⟩ := empty
    have up := (mem_filter.mp hu).2
    let f : {x // x∈S} → L.ker := fun x => ⟨x.val-u,by
      change L (x.val-u)=0
      rw [map_sub,add_right_cancel ((mem_filter.mp x.property).2.trans up.symm),sub_self]⟩
    have inj : Function.Injective f := by
      intro x y e
      have h : x.val-u=y.val-u := congrArg Subtype.val e
      exact Subtype.ext (by simpa only [sub_add_cancel] using congrArg (fun y=>y+u) h)
    rw [←Fintype.card_coe S]
    exact Fintype.card_le_of_injective _ inj
  · rw [not_nonempty_iff_eq_empty.mp empty,card_empty]
    omega

/-- Exact normalized Walsh transforms on the long side and the
short-side L² norm. The kernel multiplier is the only rank loss. -/
theorem weighted_affine_walsh {A B : ℕ} (L : Digits A→+Digits B) (c : Digits B)
    (f : Digits A→ℝ) (g : Digits B→ℝ) :
    (∑ x,f x*transform g (L x+c))^2 ≤
      (∑ x,(f x)^2) * ((Fintype.card L.ker:ℝ) *
        ((∑ y,(g y)^2)/(Fintype.card (Digits B):ℝ))) := by
  apply (sum_mul_sq_le_sq_mul_sq univ f (fun x=>transform g (L x+c))).trans
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun _ _=>sq_nonneg _)
  rw [←parseval]
  have count (b : Digits B) :
      (((univ : Finset (Digits A)).filter (fun x=>L x+c=b)).card:ℝ)≤Fintype.card L.ker :=
    by exact_mod_cast affine_fibre_card L c b
  have regroup :
      (∑ x,(transform g (L x+c))^2) =
        ∑ b : Digits B, (((univ : Finset (Digits A)).filter (fun x=>L x+c=b)).card:ℝ)*
          (transform g b)^2 := by
    rw [←sum_fiberwise_of_maps_to (s:=univ) (t:=univ) (g:=fun x=>L x+c) (fun _ _=>mem_univ _)]
    apply sum_congr rfl
    intro b _
    rw [←nsmul_eq_mul,←sum_const]
    apply sum_congr rfl
    intro a ha
    rw [(mem_filter.mp ha).2]
  rw [regroup,mul_sum]
  exact sum_le_sum (fun b _=>mul_le_mul_of_nonneg_right (count b) (sq_nonneg _))

/-- Rank-nullity specializes the actual additive kernel factor to
2^(A-rank). No full-rank assumption is required. -/
theorem linear_walsh_rank {A B : ℕ} (L : Digits A→ₗ[ZMod 2]Digits B) (c : Digits B)
    (f : Digits A→ℝ) (g : Digits B→ℝ) :
    (∑ x,f x*transform g (L x+c))^2 ≤
      (∑ x,(f x)^2) * ((2:ℝ)^(A-Module.finrank (ZMod 2) L.range) *
        ((∑ y,(g y)^2)/(Fintype.card (Digits B):ℝ))) := by
  have H := weighted_affine_walsh L.toAddMonoidHom c f g
  have deg := LinearMap.finrank_range_add_finrank_ker L
  rw [Module.finrank_pi, Fintype.card_fin] at deg
  have eq : Fintype.card L.toAddMonoidHom.ker=2^(A-Module.finrank (ZMod 2) L.range) := by
    let e : L.toAddMonoidHom.ker ≃ L.ker :=
      ⟨fun x=>⟨x.val,x.property⟩,fun x=>⟨x.val,x.property⟩,fun _=>rfl,fun _=>rfl⟩
    rw [Fintype.card_congr e,Module.card_eq_pow_finrank (K:=ZMod 2)]
    simp only [ZMod.card]
    congr 1
    omega
  rw [eq,Nat.cast_pow,Nat.cast_ofNat] at H
  exact H

end
end SuperPolyChar2.Part53BilinearWalshGate
#print axioms SuperPolyChar2.Part53BilinearWalshGate.affine_fibre_card
#print axioms SuperPolyChar2.Part53BilinearWalshGate.weighted_affine_walsh
#print axioms SuperPolyChar2.Part53BilinearWalshGate.linear_walsh_rank

