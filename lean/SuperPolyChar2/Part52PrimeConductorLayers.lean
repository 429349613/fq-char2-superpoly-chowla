import SuperPolyChar2.Part52PrimeLargeSieve
import SuperPolyChar2.Part52RootGapArithmetic
import SuperPolyChar2.Part48eTotientCofactors
import SuperPolyChar2.Part48f2ElementaryFourier

/-!
# Prime sums for the primitive squarefree conductor layers

The proper powers are removed after summing the Euler traces. A bound
on the reciprocal totient mass follows by counting all characters.
-/

namespace SuperPolyChar2.Part52PrimeConductorLayers

open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part47e Part48b Part52PrimeLargeSieve
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK

theorem primitive_weight_cap (D : ℕ) :
    (∑ i : SquarefreeRows K D, (residueUnitCount (squarefreeRow i).1:ℝ)⁻¹) ≤
      (qK K:ℝ)^D := by
  classical
  rw [Fintype.sum_sigma]
  have row (m : SquarefreeModuli K D) :
      (∑ _χ : PrimitiveCharacters m, (residueUnitCount m.1.1:ℝ)⁻¹) ≤ 1 := by
    have p := Part48e.totient_pos m.1.2.1
    have card : (Fintype.card (MulChar (AdjoinRoot m.1.1) ℂ):ℝ) =
        (residueUnitCount m.1.1:ℝ) := by
      rw [Part46l5.residue_unit_count_eq_card_units m.1.2.1]
      exact_mod_cast (show (Fintype.card (MulChar (AdjoinRoot m.1.1) ℂ):ℂ) =
        (Nat.card (AdjoinRoot m.1.1)ˣ:ℂ) by simpa using Part48f2.orthogonal (1 : AdjoinRoot m.1.1))
    have le : Fintype.card (PrimitiveCharacters m) ≤ Fintype.card (MulChar (AdjoinRoot m.1.1) ℂ) :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    rw [sum_const,card_univ,nsmul_eq_mul,←div_eq_mul_inv]
    apply (div_le_one p).mpr
    exact (by exact_mod_cast le : (Fintype.card (PrimitiveCharacters m):ℝ) ≤
      (Fintype.card (MulChar (AdjoinRoot m.1.1) ℂ):ℝ)).trans_eq card
  have hcard : Fintype.card (SquarefreeModuli K D) ≤ Fintype.card (MonicDegK K D) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  calc
    _ ≤ ∑ _m : SquarefreeModuli K D, (1:ℝ) := sum_le_sum fun m _ => row m
    _ ≤ _ := by simpa only [sum_const,card_univ,nsmul_eq_mul,mul_one,
      ←Nat.cast_pow,card_monicDegK] using (by exact_mod_cast hcard :
        (Fintype.card (SquarefreeModuli K D):ℝ) ≤ (Fintype.card (MonicDegK K D):ℝ))


/-- On the actual degree-n prime layer, the concrete average over
primitive squarefree moduli gains a conductor factor, with only a
separate proper-prime-power error. -/
theorem squarefree_conductors_prime_sum {D n : ℕ} (dp : 0<D) (room : 6*D≤n) :
    (∑ i : SquarefreeRows K D,
      (residueUnitCount (squarefreeRow i).1:ℝ)⁻¹ *
      ((n:ℝ)*‖∑ P ∈ monicIrredFinsetK K n, (squarefreeRow i).2.value P‖)) ≤
      ((n:ℝ)+1)^4*(qK K:ℝ)^(n-D) +
        (qK K:ℝ)^D*((n:ℝ)*(Real.sqrt (qK K))^n) := by
  classical
  let R (i : SquarefreeRows K D) : ℝ := (residueUnitCount (squarefreeRow i).1:ℝ)⁻¹
  let E : ℝ := (n:ℝ)*(Real.sqrt (qK K))^n
  have point (i : SquarefreeRows K D) :
      (n:ℝ)*‖∑ P ∈ monicIrredFinsetK K n, (squarefreeRow i).2.value P‖ ≤
        ‖(squarefreeRow i).2.eulerTrace n‖ + E := by
    let χ := (squarefreeRow i).2
    let T := ∑ P ∈ monicIrredFinsetK K n, χ.value P
    change (n:ℝ)*‖T‖ ≤ ‖χ.eulerTrace n‖ + E
    calc
      _ = ‖(n:ℂ)*T‖ := by rw [norm_mul,Complex.norm_natCast]
      _ = ‖χ.eulerTrace n-(χ.eulerTrace n-(n:ℂ)*T)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖χ.eulerTrace n‖ + ‖χ.eulerTrace n-(n:ℂ)*T‖ := norm_sub_le _ _
      _ ≤ _ := by
        have hn : 0<n := by omega
        have Herr : ‖χ.eulerTrace n-(n:ℂ)*T‖ ≤ E :=
          Part52RootGapArithmetic.prime_power_error χ (n:=n) hn
        exact add_le_add le_rfl Herr
  change (∑ i, R i * _) ≤ _
  calc
    _ ≤ ∑ i, R i * (‖(squarefreeRow i).2.eulerTrace n‖+E) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (point i) (by positivity)
    _ = (∑ i, R i*‖(squarefreeRow i).2.eulerTrace n‖) + (∑ i, R i)*E := by
      simp only [mul_add,sum_add_distrib,Finset.sum_mul]
    _ ≤ _ := add_le_add (squarefree_conductors_trace dp room)
      (mul_le_mul_of_nonneg_right (primitive_weight_cap (K:=K) D) (by positivity))

end SuperPolyChar2.Part52PrimeConductorLayers

#print axioms SuperPolyChar2.Part52PrimeConductorLayers.primitive_weight_cap
#print axioms SuperPolyChar2.Part52PrimeConductorLayers.squarefree_conductors_prime_sum
