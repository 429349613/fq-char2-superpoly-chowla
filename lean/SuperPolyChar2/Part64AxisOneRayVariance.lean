import SuperPolyChar2.Part64AxisOneGeometry
import SuperPolyChar2.Part63RayBucketVariance

/-!
# Orientation 1: the actual matched-label nonprincipal variance

The arithmetic collision lemma is the one from Part63RayLabelRecovery.
The depth at infinity is `σ = r - deg Δ`, not `r - 1 - deg Δ`.
Consequently `q^r`, not `q^(r-1)`, occurs both in the aggregate
bucket bound and in the original denominator. Their cancellation is
proved with the full ratio multiplicity and the actual monic gcd.
-/
namespace SuperPolyChar2.Part64
open Polynomial Finset Char2Chowla.Part27a1 Part63
open scoped Classical
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK

variable {K : Type*} [Field K] [Fintype K]

private theorem variance_q_pos (K : Type*) [Field K] [Fintype K] :
    0 < (qK K : ℝ) := by
  exact_mod_cast (show 0 < qK K from Fintype.card_pos)

/-- Algebra of the original, unshortened denominator.  In particular the
determinant count and the number of cosets are *different* powers of q. -/
theorem axisOne_bucket_scale {q C p N Y : ℝ} (d b l r m ν : ℕ)
    (hq : 0 < q) (hN : 0 < N) (hp : 0 < p)
    (hY : Y ≤ q^r *
        (C * q^(ν + d + r) / q^(b+m) * ((b+r : ℕ) : ℝ))) :
    Y / (N^2 * q^r * q^l * p^2) ≤
      ((q^r / N)^2 * ((b+r : ℕ) : ℝ) * C / p^2) * (q^(d+ν) / q^(b+l+r+m)) := by
  refine (div_le_div_of_nonneg_right hY (by positivity : 0 ≤ N^2 * q^r * q^l * p^2)).trans_eq ?_
  simp only [pow_add]
  field_simp

/-- The ratio loss ν is the positive part, not an unrestricted power q^r.
The right hand side is twice the desired saving in the exponent. -/
theorem axisOne_bucket_exponent_aux {d b l r m n s D : ℕ}
    (hD : D + 2*b = d) (hm : 2*m + d + l + r + 1 = n)
    (hsmall : 2*b ≤ s) (hmLower : s ≤ m) (hgap : 3*d+s+1≤l+n+r) :
    d + (r+l-D) + s/2 ≤ b+l+r+m := by
  exact axisOne_bucket_exponent (n:=n) hD (by omega) hsmall hmLower hgap

variable [CharP K 2]

/-- A certificate for the entries in ONE bucket.  It specifies the actual
affine conductors, joint ray labels and Fourier coefficients, not any
presupposed collision estimate or variance bound. -/
structure AxisOneRayBucket (s Q h Δ g : K[X]) (r k m l t : ℕ) (Γ : Type*)
    (S : Finset (RayLabel Δ r Γ)) (E : RayLabel Δ r Γ → ℂ) (C₀ : ℝ) where
  R : K[X]
  c : K
  δ : ℕ
  w : ℕ
  hR : R.Monic
  hg : g.Monic
  hδ : Δ.natDegree + δ = r
  hmod : g * R = s * Q * Δ * C c
  hlen : t+w = R.natDegree + m + δ
  row : RayAxis Δ r → (Γ × degreeLT K m ≃ MonicDegK K k)
  hrow : ∀ b i z, (row b (i,z)).val = (row b (i,0)).val + Δ * z.val
  a : K[X] → K[X]
  e : K[X] → K[X]
  label : RayLabel Δ r Γ → ResidualRay R δ
  hm : ∀ i ∈ S, IsMonicOfDegree i.2.1 l
  hc : ∀ i ∈ S, IsCoprime i.1.val.1 i.2.1
  hπ : ∀ i ∈ S, IsCoprime Q i.1.val.1
  hlift : ∀ i ∈ S, i.2.1 * e i.2.1 = s^2 * Q * a i.2.1 + h
  hlabel : ∀ i ∈ S, ∃ P : MonicDegK K (t+w),
    longConductor i.1.val.1 s Q (e i.2.1) (row i.1 (i.2.2,0)).val = g * P.val ∧
    axisRayData R δ P = ((label i).1.val,(label i).2)
  I : Finset (RayChar (ResidualRay R δ))
  A : RayChar (ResidualRay R δ) → ℂ
  U : ℝ
  hn : ∀ χ ∈ I, χ ≠ 1
  hA : ∀ χ ∈ I, ‖A χ‖ ≤ U
  hU : U^2 ≤ C₀ * (qK K : ℝ)^t
  hE : ∀ i ∈ S, E i =
    (∑ χ ∈ I, (A χ * residualSum w χ) * star (charVal χ (label i))) /
      ((qK K : ℂ)^m * Nat.card (ResidualRay R δ))

namespace AxisOneRayBucket
variable {s Q h Δ g : K[X]} {r k m l t d b : ℕ} {Γ : Type*}
  {S : Finset (RayLabel Δ r Γ)} {E : RayLabel Δ r Γ → ℂ} {C₀ : ℝ}

/-- The conductor is a unit modulo Q, hence g divides sΔ.  This holds
without requiring s and Q, or Δ and Q, to be coprime. -/
theorem gcd_dvd (B : AxisOneRayBucket s Q h Δ g r k m l t Γ S E C₀)
    (hsq : Squarefree Q) (hh : IsCoprime Q h) (hne : S.Nonempty) :
    g ∣ s * Δ := by
  obtain ⟨i,hi⟩ := hne
  obtain ⟨P,hP,_⟩ := B.hlabel i hi
  have hcop := longConductor_coprime (B.row i.1 (i.2.2,0)).val
    (B.hlift i hi) hsq (B.hπ i hi) hh
  rw [hP] at hcop
  have hu : IsUnit (C B.c) := by
    have hne' : s * Q * Δ * C B.c ≠ 0 := by
      rw [← B.hmod]
      exact (B.hg.mul B.hR).ne_zero
    have hc : B.c ≠ 0 := fun e => hne' (by rw [e, map_zero, mul_zero])
    exact (isUnit_iff_ne_zero.mpr hc).map C
  have hd : g ∣ s * Q * Δ * C B.c := ⟨B.R, B.hmod.symm⟩
  rw [hu.dvd_mul_right, mul_right_comm] at hd
  exact hcop.of_mul_right_left.symm.dvd_of_dvd_mul_right hd

/-- The exact b₁ loss follows from the modulus product. -/
theorem degree_budget (B : AxisOneRayBucket s Q h Δ g r k m l t Γ S E C₀)
    (hb : s.natDegree = b) (hD : Q.natDegree + 2*b = d) :
    t+B.w + g.natDegree + b = d + r + m := by
  have hne : s * Q * Δ * C B.c ≠ 0 := by
    rw [← B.hmod]
    exact (B.hg.mul B.hR).ne_zero
  obtain ⟨h₀,hc⟩ := mul_ne_zero_iff.mp hne
  obtain ⟨h₁,hΔ⟩ := mul_ne_zero_iff.mp h₀
  obtain ⟨hs,hQ⟩ := mul_ne_zero_iff.mp h₁
  have he := congrArg Polynomial.natDegree B.hmod
  rw [natDegree_mul B.hg.ne_zero B.hR.ne_zero, natDegree_mul h₀ hc,
    natDegree_mul h₁ hΔ, natDegree_mul hs hQ, natDegree_C] at he
  have hδ := B.hδ
  have hl := B.hlen
  omega

/-- Joint Bessel with the actual residual, the conjugate and the full
normalizer.  No unconditional square-root bound for A is asserted. -/
theorem variance (B : AxisOneRayBucket s Q h Δ g r k m l t Γ S E C₀)
    (hs : s*Q ≠ 0) (hsq : Squarefree Q) (hh : IsCoprime Q h)
    (hb : s.natDegree = b) (hD : Q.natDegree + 2*b = d) :
    (∑ i ∈ S, ‖E i‖^2) ≤
      C₀ * (qK K : ℝ)^((r+l-Q.natDegree) + d + r) / (qK K : ℝ)^(b+m)
        * (1 / (qK K : ℝ)^g.natDegree) := by
  let := residualRayFintype B.hR B.δ
  have hsize (y : ResidualRay B.R B.δ) :
      (S.filter (fun i => B.label i = y)).card ≤ Fintype.card K ^ (r+l-Q.natDegree) := by
    let T := S.filter (fun i => B.label i = y)
    have hmemb (i : ↥T) := (mem_filter.mp i.property)
    choose Y hY using fun i : ↥T => B.hlabel i.val (hmemb i).1
    refine rayLabel_bucket_card_le B.row B.hrow B.a B.e T Y (y.1.val, y.2)
      hs B.hR.ne_zero B.hlen B.hmod hsq hh (fun i => B.hm i.val (hmemb i).1)
      (fun i => B.hc i.val (hmemb i).1) (fun i => B.hlift i.val (hmemb i).1)
      (fun i => (hY i).1) ?_
    intro i
    rw [(hY i).2, (hmemb i).2]
  have h1 := residual_bucket_normalized B.hR B.w m S B.label B.I B.hn B.A _ B.U hsize B.hA
  have hq := variance_q_pos K
  refine (le_of_eq ?_).trans (h1.trans ?_)
  · apply sum_congr rfl
    intro i hi
    rw [B.hE i hi, Nat.card_eq_fintype_card]
  rw [Nat.cast_pow]
  change ((qK K : ℝ)^(r+l-Q.natDegree) * _ * _) / _ ≤ _
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left B.hU (pow_pos hq _).le) (pow_pos hq B.w).le)
    (sq_nonneg _)).trans_eq ?_
  rw [div_mul_div_comm, mul_one]
  have hdeg := B.degree_budget hb hD
  generalize (r+l-Q.natDegree) = ν
  rw [div_eq_div_iff (by positivity) (by positivity)]
  have he : ν+t+B.w+(b+m)+g.natDegree=ν+d+r+m+m := by omega
  calc
    _ = C₀ * (qK K : ℝ)^(ν+t+B.w+(b+m)+g.natDegree) := by simp only [pow_add]; ring
    _ = _ := by rw [he]; simp only [pow_add]; ring

end AxisOneRayBucket

section Joint
variable {s Q h : K[X]} {r k m l t d b : ℕ} {Γ : Type*} {C₀ p : ℝ}

/-- Nonprincipal contribution, with the denominator *before* pruning.
Here q^r/Iq(K,r) and 1/p are explicit; neither is silently set to 1. -/
theorem axisOne_joint_ray_bucket_variance
    (S : ∀ Δ : degreeLT K r, Finset (RayLabel Δ.val r Γ))
    (g : ∀ Δ : degreeLT K r, RayLabel Δ.val r Γ → K[X])
    (E : ∀ Δ : degreeLT K r, RayLabel Δ.val r Γ → ℂ)
    (data : ∀ Δ, ∀ a ∈ (S Δ).image (g Δ),
      AxisOneRayBucket s Q h Δ.val a r k m l t Γ
        ((S Δ).filter fun i => g Δ i = a) (E Δ) C₀)
    (hs : s*Q ≠ 0) (hsq : Squarefree Q) (hh : IsCoprime Q h)
    (hb : s.natDegree = b) (hD : Q.natDegree + 2*b = d)
    (hC : 0 ≤ C₀) (hI : 0 < Iq K r) (hp : 0 < p) :
    (∑ Δ, ∑ i ∈ S Δ, ‖E Δ i‖^2) /
        ((Iq K r : ℝ)^2 * (qK K : ℝ)^r * (qK K : ℝ)^l * p^2) ≤
      (((qK K : ℝ)^r / Iq K r)^2 * ((b+r : ℕ) : ℝ) * C₀ / p^2) *
        ((qK K : ℝ)^(d+(r+l-Q.natDegree)) / (qK K : ℝ)^(b+l+r+m)) := by
  have hq := variance_q_pos K
  have hI' : 0 < (Iq K r : ℝ) := by exact_mod_cast hI
  refine axisOne_bucket_scale (C := C₀) d b l r m (r+l-Q.natDegree) hq hI' hp ?_
  refine joint_bucket_sum_le (b := b) S g E _ (by positivity) ?_ ?_
  · intro Δ i hi
    let B := data Δ (g Δ i) (mem_image_of_mem _ hi)
    have hd := B.gcd_dvd hsq hh ⟨i, mem_filter.mpr ⟨hi,rfl⟩⟩
    have hne : s * Q * Δ.val * C B.c ≠ 0 := by
      rw [← B.hmod]
      exact (B.hg.mul B.hR).ne_zero
    have hz := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hne).1).2
    have hs' := (mul_ne_zero_iff.mp hs).1
    have hle := natDegree_le_of_dvd hd (mul_ne_zero hs' hz)
    rw [natDegree_mul hs' hz, hb] at hle
    exact ⟨B.hg, hle.trans_lt (Nat.add_lt_add_left
      (natDegree_lt_of_mem_degreeLTK Δ.property hz) _)⟩
  · exact fun Δ a ha => (data Δ a ha).variance hs hsq hh hb hD

/-- Same joint variance with the strict saving deduced from the established
doubled budget; no fractional powers or subtraction of naturals in the
signed exponent. -/
theorem axisOne_joint_ray_bucket_variance_saving
    (S : ∀ Δ : degreeLT K r, Finset (RayLabel Δ.val r Γ))
    (g : ∀ Δ : degreeLT K r, RayLabel Δ.val r Γ → K[X])
    (E : ∀ Δ : degreeLT K r, RayLabel Δ.val r Γ → ℂ)
    (data : ∀ Δ, ∀ a ∈ (S Δ).image (g Δ),
      AxisOneRayBucket s Q h Δ.val a r k m l t Γ
        ((S Δ).filter fun i => g Δ i = a) (E Δ) C₀)
    (hs : s*Q ≠ 0) (hsq : Squarefree Q) (hh : IsCoprime Q h)
    (hb : s.natDegree = b) (hD : Q.natDegree + 2*b = d)
    (hC : 0 ≤ C₀) (hI : 0 < Iq K r) (hp : 0 < p)
    (n z : ℕ) (hm : 2*m + d + l + r + 1 = n)
    (hsmall : 2*b ≤ z) (hmLower : z ≤ m) (hgap : 3*d+z+1≤l+n+r) :
    (∑ Δ, ∑ i ∈ S Δ, ‖E Δ i‖^2) /
        ((Iq K r : ℝ)^2 * (qK K : ℝ)^r * (qK K : ℝ)^l * p^2) ≤
      (((qK K : ℝ)^r / Iq K r)^2 * ((b+r : ℕ) : ℝ) * C₀ / p^2) / (qK K : ℝ)^(z/2) := by
  refine (axisOne_joint_ray_bucket_variance S g E data hs hsq hh hb hD hC hI hp).trans ?_
  rw [div_eq_mul_one_div _ ((qK K : ℝ)^(z/2))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hq := variance_q_pos K
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  have hq1 : 1 ≤ (qK K : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  exact pow_le_pow_right₀ hq1 (axisOne_bucket_exponent_aux hD hm hsmall hmLower hgap)

end Joint

end SuperPolyChar2.Part64
