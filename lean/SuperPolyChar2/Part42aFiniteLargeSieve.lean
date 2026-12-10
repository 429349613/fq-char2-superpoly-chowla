import SuperPolyChar2.Part39aWitnessVariance
import SuperPolyChar2.Part32aAxisFrobeniusAndXC

/-! # Finite orthogonal large sieve on a pair of Frobenius axes

The multiplicity is counted once per independent coordinate. Restriction to
the joint image of two axes costs only its index in the enclosing product.
-/

namespace SuperPolyChar2.Part42a

open Finset Polynomial
open SuperPolyChar2.Part39a SuperPolyChar2.Part32a
open Char2Chowla.Part27a1
open scoped Classical

private theorem av_sum {X I : Type*} [Fintype X] (s : Finset I) (f : I → X → ℝ) :
    wAvg (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, wAvg (f i) := by
  unfold wAvg
  rw [Finset.sum_comm,Finset.sum_div]

private theorem av_mul {X : Type*} [Fintype X] (r : ℝ) (f : X → ℝ) :
    wAvg (fun x => r*f x)=r*wAvg f := by simp only [wAvg,←Finset.mul_sum,mul_div_assoc]

/-- Restricted Fourier frequencies are allowed to coincide. The square-sum
bound depends on the largest number with the same restriction. -/
theorem large_sieve {X I Y : Type*} [Fintype X] [Fintype I] [Fintype Y] [DecidableEq Y]
    (χ : Y→X→ℝ) (orth : ∀ y z, wAvg (fun x => χ y x*χ z x) = if y=z then 1 else 0)
    (key : I→Y) (M : ℕ) (hm : ∀ y, (univ.filter (fun i => key i=y)).card≤M)
    (a : I→ℝ) : wAvg (fun x => (∑ i, a i*χ (key i) x)^2) ≤ (M:ℝ)*∑ i, (a i)^2 := by
  classical
  let s (y:Y) := univ.filter (fun i => key i=y)
  let c (y:Y) := ∑ i ∈ s y, a i
  have hex (x:X) : (∑ i, a i*χ (key i) x) = ∑ y, c y*χ y x := by
    rw [← Finset.sum_fiberwise_of_maps_to (t:=univ) (g:=key) (fun _ _ => mem_univ _) (fun i => a i*χ (key i) x)]
    apply sum_congr rfl
    intro y _
    change _ = (∑ i ∈ s y, a i)*χ y x
    rw [Finset.sum_mul]
    exact sum_congr rfl fun _ hi => by rw [(mem_filter.mp hi).2]
  have hparseval : wAvg (fun x => (∑ i, a i*χ (key i) x)^2) = ∑ y, (c y)^2 := by
    simp_rw [hex]
    have he (x:X) : (∑ y, c y*χ y x)^2 = ∑ y, ∑ z, (c y*c z)*(χ y x*χ z x) := by
      simp only [sq,Finset.sum_mul,Finset.mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    simp_rw [he,av_sum,av_mul,orth]
    simp [sq]
  rw [hparseval,Finset.mul_sum,←Finset.sum_fiberwise_of_maps_to (t:=univ) (g:=key)
    (fun _ _ => mem_univ _) (fun i => (M:ℝ)*(a i)^2)]
  apply sum_le_sum
  intro y _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s y) (fun _ => (1:ℝ)) a
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hcs
  change (∑ i ∈ s y,a i)^2 ≤ ∑ i ∈ s y, (M:ℝ)*(a i)^2
  rw [←Finset.mul_sum]
  exact hcs.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hm y) (sum_nonneg fun _ _ => sq_nonneg _))

/-- The restriction of a nonnegative second moment to an injectively
parameterized set costs at most the ratio of cardinalities. -/
theorem restrict_second_moment {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    (f : X→Y) (hinj : Function.Injective f) (W : Y→ℝ) :
    wAvg (fun x => (W (f x))^2) ≤ (Fintype.card Y:ℝ)/(Fintype.card X:ℝ)*wAvg (fun y => (W y)^2) := by
  classical
  have hY : (0:ℝ)<Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have hs : (∑ x : X,(W (f x))^2) ≤ ∑ y : Y,(W y)^2 := by
    have hh : (∑ y ∈ univ.image f, (W y)^2) = ∑ x : X,(W (f x))^2 := Finset.sum_image (fun _ _ _ _ h => hinj h)
    rw [←hh]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  unfold wAvg
  refine (div_le_div_of_nonneg_right hs (Nat.cast_nonneg _)).trans_eq ?_
  field_simp [hY.ne']

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- The joint image of different prime axes has the full cardinality of
the input, without requiring a maximal determinant degree. -/
theorem axis_pair_injective {π τ : K[X]} (hm : π.Monic) (hn : τ.Monic)
    (hi : Irreducible π) (hj : Irreducible τ) (hne : π≠τ) :
    Function.Injective (fun a => (axisD π a,axisD τ a)) := by
  intro x y he
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  simp only [axisD_eq] at h₁ h₂
  have hd := axisDet_ne_zero_of_monic_irred_ne hm hi hn hj hne
  have e₀ : axisDet π τ * split0K x = axisDet π τ * split0K y := by
    unfold axisDet
    linear_combination split0K τ*h₁ + split0K π*h₂ -
      (split0K τ*split0K π*(split1K x-split1K y))*two_eq_zero_polyK (K:=K)
  have e₁ : axisDet π τ * split1K x = axisDet π τ * split1K y := by
    unfold axisDet
    linear_combination split1K τ*h₁ + split1K π*h₂ -
      (split1K τ*split1K π*(split0K x-split0K y))*two_eq_zero_polyK (K:=K)
  calc x = (split0K x)^2 + X*(split1K x)^2 := frobenius_split_exists_K x
       _ = (split0K y)^2 + X*(split1K y)^2 := by rw [mul_left_cancel₀ hd e₀,mul_left_cancel₀ hd e₁]
       _ = y := (frobenius_split_exists_K y).symm

end SuperPolyChar2.Part42a
namespace SuperPolyChar2.Part42a

open Finset SuperPolyChar2.Part39a
open scoped Classical

/-- Tensoring the two one-dimensional estimates on the enclosing independent
boxes. No independence is asserted on the original two-axis image. -/
theorem tensor_large_sieve {X Y I J U V : Type*} [Fintype X] [Fintype Y] [Fintype I]
    [Fintype J] [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (χ : U→X→ℝ) (ψ : V→Y→ℝ)
    (hx : ∀ u v, wAvg (fun x => χ u x*χ v x) = if u=v then 1 else 0)
    (hy : ∀ u v, wAvg (fun y => ψ u y*ψ v y) = if u=v then 1 else 0)
    (p : I→U) (s : J→V) (M N : ℕ)
    (hM : ∀ y, (univ.filter (fun i => p i=y)).card≤M)
    (hN : ∀ y, (univ.filter (fun j => s j=y)).card≤N) (a : I→J→ℝ) :
    wAvg (fun y => wAvg (fun x => (∑ i, (∑ j, a i j*ψ (s j) y)*χ (p i) x)^2)) ≤
      ((M:ℝ)*N)*∑ i, ∑ j, (a i j)^2 := by
  have h₁ (y:Y) := large_sieve χ hx p M hM (fun i => ∑ j, a i j*ψ (s j) y)
  have h₂ (i:I) := large_sieve ψ hy s N hN (a i)
  have hav : ∀ {f g:Y→ℝ}, (∀ y, f y ≤ g y) → wAvg f ≤ wAvg g :=
    fun hh => div_le_div_of_nonneg_right (sum_le_sum fun i _ => hh i) (Nat.cast_nonneg _)
  refine (hav h₁).trans ?_
  rw [av_mul,av_sum,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [Finset.mul_sum]
  exact sum_le_sum fun i _ => h₂ i

end SuperPolyChar2.Part42a
