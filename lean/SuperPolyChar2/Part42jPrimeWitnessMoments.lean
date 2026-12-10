import SuperPolyChar2.Part42jMixedWitnessBound
import SuperPolyChar2.Part42jSingleWitnessBound
import SuperPolyChar2.Part42iWitnessGeometry

/-! # From prime-character bounds to the first absolute moment of the two-axis witnesses -/
namespace SuperPolyChar2.Part42j
open Finset Polynomial Char2Chowla.Part27a1
open Part39a Part32a Part42g Part42i
open scoped Classical
noncomputable local instance momentMonicFintype (A : ℕ) : Fintype (MonicDegK F A) := fintypeMonicDegK F A

noncomputable def primeWitness (t : ℕ) (π b h x : F[X]) : ℝ := by
  classical
  exact ∑ p : ↥(monicIrredFinsetK F t), if p.1 ∣ b*x+axisD π (b*h) then 1 else 0

noncomputable def primeDensity (t : ℕ) : ℝ := Iq F t/(2:ℝ)^t

theorem primeWitness_center (t : ℕ) (π b h x : F[X]) :
    primeWitness t π b h x=centered t π b h x+primeDensity t := by
  classical
  simp [primeWitness,centered,primeDensity,Iq,Finset.sum_sub_distrib,nsmul_eq_mul,div_eq_mul_inv]

/-- The average over slopes uses arbitrary real weights; values zero on
discarded slopes implement the truncation without changing the denominator. -/
noncomputable def primePairError {B : ℕ} (t : ℕ) (c : MonicDegK F B→ℝ) (π τ h a : F[X]) : ℝ :=
  wAvg (fun i : MonicDegK F B => c i * (primeWitness t π i.1 h (axisD π a) *
    primeWitness t τ i.1 h (axisD τ a)-(primeDensity t)^2))

theorem primePairError_expand {B : ℕ} (t : ℕ) (c : MonicDegK F B→ℝ) (π τ h a : F[X]) :
    primePairError t c π τ h a = primeDensity t*singleError t c π h a +
      primeDensity t*singleError t c τ h a + mixedError t Subtype.val c π τ h a := by
  have hcard : (Fintype.card (MonicDegK F B):ℝ)=(2:ℝ)^B := by
    rw [card_monicDegK,show qK F=2 by decide,Nat.cast_pow,Nat.cast_ofNat]
  simp only [primePairError,wAvg,primeWitness_center,singleError,mixedError,hcard]
  have he (i : MonicDegK F B) :
      c i*((centered t π i.1 h (axisD π a)+primeDensity t)*(centered t τ i.1 h (axisD τ a)+primeDensity t)-
        primeDensity t^2)=primeDensity t*(c i*centered t π i.1 h (axisD π a))+
        primeDensity t*(c i*centered t τ i.1 h (axisD τ a))+
        (c i*centered t π i.1 h (axisD π a))*centered t τ i.1 h (axisD τ a) := by ring
  simp_rw [he,Finset.sum_add_distrib,←Finset.mul_sum]
  ring

theorem avg_abs_le_of_second_moment {X : Type*} [Fintype X] [Nonempty X] {K : ℝ} (f : X→ℝ)
    (h : wAvg (fun x => (f x)^2) ≤ K) : wAvg (fun x => |f x|) ≤ Real.sqrt K := by
  have hp : (0:ℝ)<Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset X) (fun x => |f x|) (fun _ => (1:ℝ))
  simp only [mul_one,sq_abs,one_pow,Finset.sum_const,card_univ,nsmul_eq_mul] at hs
  rw [wAvg] at h ⊢
  have hh := (div_le_iff₀ hp).mp h
  have hK : 0≤K := (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) hp.le).trans h
  rw [div_le_iff₀ hp]
  nlinarith only [hs,mul_le_mul_of_nonneg_right hh hp.le,Real.sq_sqrt hK,
    sq_nonneg ((∑ x : X,|f x|)-Real.sqrt K*(Fintype.card X:ℝ)),
    mul_nonneg (Real.sqrt_nonneg K) hp.le,
    show (Real.sqrt K*(Fintype.card X:ℝ))^2=K*(Fintype.card X:ℝ)^2 by rw [mul_pow,Real.sq_sqrt hK]]

/-- Convert both single-axis errors and the mixed Fourier error to a bound
for the actual weighted pair of prime-divisibility sums. -/
theorem primePairError_first_moment_of_bounds {A B t : ℕ} (c : MonicDegK F B→ℝ)
    (π τ h : F[X]) {V₁ V₂ V₁₂ : ℝ}
    (hπ : wAvg (fun a : MonicDegK F A => (singleError t c π h a.1)^2)≤V₁)
    (hτ : wAvg (fun a : MonicDegK F A => (singleError t c τ h a.1)^2)≤V₂)
    (hm : wAvg (fun a : MonicDegK F A => (mixedError t Subtype.val c π τ h a.1)^2)≤V₁₂) :
    wAvg (fun a : MonicDegK F A => |primePairError t c π τ h a.1|) ≤
      primeDensity t*(Real.sqrt V₁+Real.sqrt V₂)+Real.sqrt V₁₂ := by
  classical
  let X := MonicDegK F A
  let _ : Nonempty X := ⟨⟨Polynomial.X^A,monic_X_pow _,natDegree_X_pow _⟩⟩
  let u := primeDensity t
  have hu : 0≤u := by dsimp [u,primeDensity];positivity
  have triangle (x y z : ℝ) : |u*x+u*y+z| ≤ u*|x|+u*|y|+|z| := by
    have h := (abs_add_le (u*x+u*y) z).trans (add_le_add_left (abs_add_le (u*x) (u*y)) |z|)
    simpa only [abs_mul,abs_of_nonneg hu] using h
  have he (a : X) : |primePairError t c π τ h a.1|≤
      u*|singleError t c π h a.1|+u*|singleError t c τ h a.1|+
        |mixedError t Subtype.val c π τ h a.1| := by
    rw [primePairError_expand]
    exact triangle _ _ _
  have h := div_le_div_of_nonneg_right (sum_le_sum (s:=univ) (fun (a : X) _ => he a))
    (Nat.cast_nonneg (Fintype.card X) : 0≤(Fintype.card X:ℝ))
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,
    add_div,add_div,mul_div_assoc,mul_div_assoc] at h
  rw [mul_add]
  exact h.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (avg_abs_le_of_second_moment _ hπ) hu)
    (mul_le_mul_of_nonneg_left (avg_abs_le_of_second_moment _ hτ) hu)) (avg_abs_le_of_second_moment _ hm))

theorem primeDensity_le_one {t : ℕ} (ht : 0<t) : primeDensity t ≤1 := by
  have hp := Iq_upper_bound (K:=F) (d:=t) ht
  have h := (Nat.le_mul_of_pos_left (Iq F t) ht).trans hp
  rw [show qK F=2 by decide] at h
  exact (div_le_one (by positivity)).mpr (by exact_mod_cast h)

/-- A mean-square estimate of the actual centered, averaged two-axis
prime witness needed in the outer variance expansion. -/
theorem primePairError_second_moment_of_bounds {A B t : ℕ} (ht : 0<t) (c : MonicDegK F B→ℝ)
    (π τ h : F[X]) {V : ℝ}
    (hπ : wAvg (fun a : MonicDegK F A => (singleError t c π h a.1)^2)≤V)
    (hτ : wAvg (fun a : MonicDegK F A => (singleError t c τ h a.1)^2)≤V)
    (hm : wAvg (fun a : MonicDegK F A => (mixedError t Subtype.val c π τ h a.1)^2)≤V) :
    wAvg (fun a : MonicDegK F A => (primePairError t c π τ h a.1)^2) ≤ 9*V := by
  let u := primeDensity t
  have hu : 0≤u := by dsimp [u,primeDensity];positivity
  have hu1 : u≤1 := primeDensity_le_one ht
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

end SuperPolyChar2.Part42j
