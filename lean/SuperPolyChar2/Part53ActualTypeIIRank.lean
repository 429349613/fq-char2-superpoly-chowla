import SuperPolyChar2.Part53BilinearWalshGate
import SuperPolyChar2.Part53HankelCore
import SuperPolyChar2.Part53ArithmeticBoxes

/-! # Actual Type-II additive phase and its Hankel rank loss -/
namespace SuperPolyChar2.Part53ActualTypeIIRank
open Polynomial Finset Char2Chowla.Part1
open Part53HayesBinary Part53ArithmeticBoxes
open scoped Classical
noncomputable section
abbrev F := ZMod 2

def digitFunctional {n : ℕ} (a : Digits n) : F[X]→+F where
  toFun P := ∑ i : Fin n,a i * P.coeff i.val
  map_zero' := by simp
  map_add' P Q := by simp only [coeff_add,mul_add,sum_add_distrib]

def asSign (z : F) : ℝ := (signZ2 z:ℤ)

private theorem sign_add (y z : F) : asSign (y+z)=asSign y*asSign z := by
  simp only [asSign,signZ2_add,Int.cast_mul]

private theorem sign_sq (z : F) : (asSign z)^2=1 := by
  rcases (by decide : ∀ x : F,x=0 ∨ x=1) z with rfl|rfl <;>
    simp [asSign,signZ2_zero,signZ2_one]

private theorem mono_scale (z : F[X]→+F) (j : ℕ) (c : F) :
    z (monomial j c)=c*z (monomial j 1) := by
  rcases (by decide : ∀ x : F,x=0 ∨ x=1) c with rfl|rfl <;> simp

def distributionMatrix (z : F[X]→+F) (A B : ℕ) : Matrix (Fin A) (Fin B) F :=
  Part53HankelCore.hankel (fun i=>z (monomial i 1)) A B

def shortShift {A B : ℕ} (z : F[X]→+F) (x : Digits A) : ℝ :=
  asSign (z ((X^A+tail x)*X^B))

def longShift {B : ℕ} (z : F[X]→+F) (A : ℕ) : Digits B :=
  fun j=>z (monomial (A+j.val) 1)

private theorem long_linear {A B : ℕ} (z : F[X]→+F) (y : Digits B) :
    z ((X^A)*tail y)=pairing (longShift z A) y := by
  change z ((X^A: F[X])*(∑ j : Fin B,monomial j.val (y j)))=_
  rw [mul_sum,map_sum]
  unfold pairing longShift
  apply sum_congr rfl
  intro j _
  rw [←monomial_one_right_eq_X_pow,monomial_mul_monomial,one_mul,mono_scale,mul_comm]

private theorem bilinear_pairing {A B : ℕ} (z : F[X]→+F) (x : Digits A) (y : Digits B) :
    z (tail x*tail y)=pairing ((distributionMatrix z A B).vecMulLinear x) y := by
  change z ((∑ i : Fin A,monomial i.val (x i))*(∑ j : Fin B,monomial j.val (y j)))=_
  simp only [sum_mul,mul_sum,map_sum,monomial_mul_monomial]
  unfold pairing
  apply sum_congr rfl
  intro j _
  rw [Matrix.vecMulLinear_apply,Matrix.vecMul, dotProduct, sum_mul]
  apply sum_congr rfl
  intro i _
  change z (monomial (i.val+j.val) (x i*y j))=
    (x i*z (monomial (i.val+j.val) 1))*y j
  rw [mono_scale z _ (x i*y j)]
  ring

/-- Exact separation of the affine terms from the binary Hankel
bilinear form of the product of actual monic inputs. -/
theorem actual_phase {A B : ℕ} (z : F[X]→+F) (x : Digits A) (y : Digits B) :
    asSign (z ((monicOf x).val*(monicOf y).val)) =
      shortShift (B:=B) z x *
        walsh ((distributionMatrix z A B).vecMulLinear x+longShift z A) y := by
  change asSign (z ((X^A+tail x)*(X^B+tail y)))=_
  have E : (X^A+tail x)*(X^B+tail y) =
      (X^A+tail x)*X^B+((X^A: F[X])*tail y+tail x*tail y) := by ring
  rw [E,map_add,map_add,long_linear,bilinear_pairing]
  change asSign (z ((X^A+tail x)*X^B) +
    (pairing (longShift z A) y+pairing ((distributionMatrix z A B).vecMulLinear x) y)) = _
  rw [sign_add,sign_add,show
      asSign (pairing (longShift z A) y)=walsh (longShift z A) y from rfl,
    show asSign (pairing ((distributionMatrix z A B).vecMulLinear x) y)=
      walsh ((distributionMatrix z A B).vecMulLinear x) y from rfl,
    left_add,mul_comm (walsh (longShift z A) y)]
  rfl

/-- The complete normalized long side of the actual additive Type-II
phase is bounded by the short and long L² masses and the Hankel
rank-nullity factor. No assumptions on the signs of the weights. -/
theorem actual_typeII_rank_bound {A B : ℕ} (z : F[X]→+F)
    (f : Digits A→ℝ) (g : Digits B→ℝ) :
    (∑ x,f x*((∑ y, g y*asSign (z ((monicOf x).val*(monicOf y).val)))/
      (Fintype.card (Digits B):ℝ)))^2 ≤
      (∑ x,(f x)^2)*((2:ℝ)^(A-(distributionMatrix z A B).rank)*
        ((∑ y,(g y)^2)/(Fintype.card (Digits B):ℝ))) := by
  let M := distributionMatrix z A B
  let F' (x : Digits A) := f x*shortShift (B:=B) z x
  have eq (x : Digits A) :
      f x*((∑ y,g y*asSign (z ((monicOf x).val*(monicOf y).val)))/
        (Fintype.card (Digits B):ℝ)) =
      F' x*Part53BoxParseval.transform g (M.vecMulLinear x+longShift z A) := by
    simp_rw [actual_phase]
    unfold F' Part53BoxParseval.transform
    have E :
        (∑ y,g y*(shortShift (B:=B) z x*walsh (M.vecMulLinear x+longShift z A) y)) =
          shortShift (B:=B) z x*(∑ y,g y*walsh (M.vecMulLinear x+longShift z A) y) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro y _
      ring
    change f x*((∑ y,g y*(shortShift (B:=B) z x*walsh (M.vecMulLinear x+longShift z A) y))/
        (Fintype.card (Digits B):ℝ)) =
      (f x*shortShift (B:=B) z x)*((∑ y,g y*walsh (M.vecMulLinear x+longShift z A) y)/
        (Fintype.card (Digits B):ℝ))
    rw [E]
    ring
  simp_rw [eq]
  have L2 (x : Digits A) : (F' x)^2=(f x)^2 := by
    rw [show F' x=f x*shortShift (B:=B) z x from rfl,mul_pow]
    simp only [shortShift,sign_sq,mul_one]
  have rank : Module.finrank F (LinearMap.range M.vecMulLinear) = M.rank := by
    rw [←Matrix.mulVecLin_transpose,←Matrix.rank,Matrix.rank_transpose]
  simpa only [L2,rank] using
    Part53BilinearWalshGate.linear_walsh_rank M.vecMulLinear (longShift z A) F' g

end
end SuperPolyChar2.Part53ActualTypeIIRank
#print axioms SuperPolyChar2.Part53ActualTypeIIRank.actual_phase
#print axioms SuperPolyChar2.Part53ActualTypeIIRank.actual_typeII_rank_bound

