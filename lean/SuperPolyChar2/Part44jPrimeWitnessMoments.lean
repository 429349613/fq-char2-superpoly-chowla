import SuperPolyChar2.Part44jMixedWitnessBound
import SuperPolyChar2.Part44jSingleWitnessBound
import SuperPolyChar2.Part44vFieldWitness

/-! # Mean square for uncentered pairs of prime witnesses over a fixed field -/
namespace SuperPolyChar2.Part44j
open Finset Polynomial Char2Chowla.Part27a1
open Part39a Part32a Part42g Part44i Part44v
open scoped Classical
variable {F : Type*} [Field F] [Fintype F] [CharP F 2]
noncomputable local instance fieldMomentMonics (A : ℕ) : Fintype (MonicDegK F A) := fintypeMonicDegK F A

theorem primeWitness_center (t : ℕ) (π b h x : F[X]) :
    primeWitness t π b h x=centered t π b h x+primeDensity F t := by
  classical
  simp [primeWitness,centered,primeDensity,Iq,Finset.sum_sub_distrib,nsmul_eq_mul,div_eq_mul_inv]

theorem primePairError_expand {B : ℕ} (t : ℕ) (c : MonicDegK F B→ℝ) (π τ h a : F[X]) :
    primePairError t c π τ h a = primeDensity F t*singleError t c π h a +
      primeDensity F t*singleError t c τ h a + mixedError t Subtype.val c π τ h a := by
  have hcard : (Fintype.card (MonicDegK F B):ℝ)=(qK F:ℝ)^B := by
    rw [card_monicDegK,Nat.cast_pow]
  simp only [primePairError,wAvg,primeWitness_center,singleError,mixedError,hcard]
  have he (i : MonicDegK F B) :
      c i*((centered t π i.1 h (axisD π a)+primeDensity F t)*(centered t τ i.1 h (axisD τ a)+primeDensity F t)-
        primeDensity F t^2)=primeDensity F t*(c i*centered t π i.1 h (axisD π a))+
        primeDensity F t*(c i*centered t τ i.1 h (axisD τ a))+
        (c i*centered t π i.1 h (axisD π a))*centered t τ i.1 h (axisD τ a) := by ring
  simp_rw [he,Finset.sum_add_distrib,←Finset.mul_sum]
  ring

theorem primeDensity_le_one (F : Type*) [Field F] [Fintype F] [CharP F 2] {t : ℕ} (ht : 0<t) : primeDensity F t ≤1 := by
  have hp := Iq_upper_bound (K:=F) (d:=t) ht
  have h := (Nat.le_mul_of_pos_left (Iq F t) ht).trans hp
  have hqpos : 0<(qK F:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=F))
  exact (div_le_one (by positivity)).mpr (by exact_mod_cast h)

/-- A mean-square estimate of the actual centered, averaged two-axis
prime witness needed in the outer variance expansion. -/
theorem primePairError_second_moment_of_bounds {A B t : ℕ} (ht : 0<t) (c : MonicDegK F B→ℝ)
    (π τ h : F[X]) {V : ℝ}
    (hπ : wAvg (fun a : MonicDegK F A => (singleError t c π h a.1)^2)≤V)
    (hτ : wAvg (fun a : MonicDegK F A => (singleError t c τ h a.1)^2)≤V)
    (hm : wAvg (fun a : MonicDegK F A => (mixedError t Subtype.val c π τ h a.1)^2)≤V) :
    wAvg (fun a : MonicDegK F A => (primePairError t c π τ h a.1)^2) ≤ 9*V := by
  let u := primeDensity F t
  have hu : 0≤u := by dsimp [u,primeDensity];positivity
  have hu1 : u≤1 := primeDensity_le_one F ht
  have hsq : u^2≤1 := by nlinarith only [mul_le_mul hu1 hu1 hu (by norm_num : (0:ℝ)≤1)]
  have pt (x y z:ℝ) : (u*x+u*y+z)^2 ≤ 3*(x^2+y^2+z^2) := by
    nlinarith only [sq_nonneg (u*x-u*y),sq_nonneg (u*x-z),sq_nonneg (u*y-z),
      mul_le_mul_of_nonneg_right hsq (sq_nonneg x),mul_le_mul_of_nonneg_right hsq (sq_nonneg y)]
  have pp (a:MonicDegK F A) : (primePairError t c π τ h a.1)^2 ≤ 3*((singleError t c π h a.1)^2+
      (singleError t c τ h a.1)^2+(mixedError t Subtype.val c π τ h a.1)^2) := by
    rw [primePairError_expand];exact pt _ _ _
  have hh := div_le_div_of_nonneg_right (sum_le_sum (s:=univ) (fun (a : MonicDegK F A) _ => pp a))
    (Nat.cast_nonneg (Fintype.card (MonicDegK F A)) : 0≤(Fintype.card (MonicDegK F A):ℝ))
  rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,mul_div_assoc,add_div,add_div] at hh
  unfold wAvg at hπ hτ hm ⊢
  linarith only [hπ,hτ,hm,hh]

end SuperPolyChar2.Part44j
