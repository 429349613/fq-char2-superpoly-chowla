import SuperPolyChar2.Part45fUltrametricBall
import SuperPolyChar2.Part45gWitnessGram

/-! # Energy of the squarefree-slope prime counts on a monic layer -/

namespace SuperPolyChar2.Part45k

open Finset Polynomial Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part32a Part33a Part39a Part44b Part44i Part44v Part45e Part45g
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {I : Type*} [Fintype I]
noncomputable local instance monicLayer (n : ℕ) : Fintype (MonicDegK K n) := fintypeMonicDegK K n

/-- Columns are any injectively indexed subset of the admissible monic
squarefree cores after extraction of one fixed square part. -/
structure SlopeFamily (q : I → K[X]) (π h s : K[X]) (t : ℕ) : Prop where
  injective : Function.Injective q
  root_ne : s ≠ 0
  monic : ∀ i, (q i).Monic
  squarefree : ∀ i, Squarefree (q i)
  axis_unit : ∀ i, IsCoprime (q i) π
  shift_unit : ∀ i, IsCoprime (q i) h
  slope_degree : ∀ i, (s*q i).natDegree < t
  collision_degree : ∀ i j, i ≠ j →
    (s*(q j*axisD π (q i*h) + q i*axisD π (q j*h))).natDegree < 2*t
  size : t * Fintype.card I ≤ qK K ^ t

/-- Prime count for the affine row, before centering. -/
noncomputable def affineCount (t : ℕ) (b v U : K[X]) : ℝ :=
  ∑ p : ↥(monicIrredFinsetK K t), if p.1 ∣ b*U+v then 1 else 0

private theorem affine_centered {t : ℕ} (ht : 0<t) {b : K[X]}
    (hb : b≠0) (db : b.natDegree<t) (v U : K[X]) :
    affineCount t b v U - primeDensity K t =
      ((qK K:ℝ)^t)⁻¹ * ∑ z : ↥(fractions (F:=K) t),
        primeSign z.1.1 z.1.2 U * witnessPhase b v z.1 := by
  classical
  have H := centered_witness_fourier ht hb db v U
  have nq := (pow_pos (qK_cast_pos (K:=K)) t).ne'
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_coe, nsmul_eq_mul] at H
  rw [show ∑ z : ↥(fractions (F:=K) t), primeSign z.1.1 z.1.2 U * witnessPhase b v z.1 =
      ∑ z : ↥(fractions (F:=K) t), witnessPhase b v z.1 * primeSign z.1.1 z.1.2 U
      by apply Finset.sum_congr rfl; intro z _; ring, ←H, ←mul_assoc, inv_mul_cancel₀ nq, one_mul]
  simp only [affineCount, primeDensity, div_eq_mul_inv, Iq]

private theorem actual_frequency_transpose {d t : ℕ} (hd : 0<d) (hdt : d≤2*t) :
    TransposeEnergyBound (fun (U : MonicDegK K d) (z : ↥(fractions (F:=K) t)) =>
      primeSign z.1.1 z.1.2 U.1) ((qK K:ℝ)^(2*t)) := by
  apply transpose_energy_dual _ (by positivity)
  intro a
  have H := Part45f.monic_frequency_l2 hd hdt (fun z => (a z:ℂ))
  simpa only [mul_comm, ←Complex.ofReal_mul, ←Complex.ofReal_sum, Complex.norm_real,
    Real.norm_eq_abs, sq_abs] using H

/-- The squared transpose norm of the actual centered incidence matrix.
The two Fourier factors and their normalizations cancel exactly. -/
theorem centered_slope_energy {t d : ℕ} (ht : 0<t) (hd : 0<d) (hdt : d≤2*t)
    {q : I → K[X]} {π h s : K[X]} (H : SlopeFamily q π h s t) :
    TransposeEnergyBound (fun (U : MonicDegK K d) i =>
      affineCount t (s*q i) (axisD π (q i*h)) U.1 - primeDensity K t)
      (2*(qK K:ℝ)^(2*t)/t) := by
  have hL := witness_gram_energy ht q H.injective π h s H.root_ne H.monic H.squarefree
    H.axis_unit H.shift_unit H.slope_degree H.collision_degree H.size
  have G := factored_transpose_energy
    (fun (U : MonicDegK K d) (z : ↥(fractions (F:=K) t)) => primeSign z.1.1 z.1.2 U.1)
    (fun z i => witnessPhase (s*q i) (axisD π (q i*h)) z.1)
    (scale:=((qK K:ℝ)^t)⁻¹) (actual_frequency_transpose hd hdt) hL (by positivity)
  have hn := (pow_pos (qK_cast_pos (K:=K)) t).ne'
  have hp : (qK K:ℝ)^(2*t) = ((qK K:ℝ)^t)^2 := by rw [mul_comm 2 t, pow_mul]
  have e : (((qK K:ℝ)^t)⁻¹)^2 * (2*(qK K:ℝ)^(2*t)/t) * (qK K:ℝ)^(2*t) =
      2*(qK K:ℝ)^(2*t)/t := by rw [hp]; field_simp
  rw [e] at G
  simpa only [affine_centered ht (mul_ne_zero H.root_ne (H.monic _).ne_zero) (H.slope_degree _)] using G

private theorem affine_sum {t d : ℕ} (htd : t≤d) {b : K[X]} (hb : b≠0)
    (db : b.natDegree<t) (v : K[X]) :
    ∑ U : MonicDegK K d, affineCount t b v U.1 = Fintype.card (MonicDegK K d) * primeDensity K t := by
  classical
  simp only [affineCount]
  rw [Finset.sum_comm]
  have hit (p : ↥(monicIrredFinsetK K t)) :
      (∑ U : MonicDegK K d, if p.1 ∣ b*U.1+v then (1:ℝ) else 0) = (qK K:ℝ)^(d-t) := by
    obtain ⟨hm,hi,dt⟩ := mem_monicIrredFinsetK_iff.mp p.2
    have unit : ¬p.1 ∣ b := fun h => db.not_ge (dt ▸ natDegree_le_of_dvd h hb)
    simp only [Finset.sum_boole]
    have hpd : p.1.natDegree ≤ d := dt.trans_le htd
    rw [card_monicDegK_ap_dvd hm (hi.coprime_iff_not_dvd.mpr unit).symm hpd, dt, Nat.cast_pow]
  simp only [hit, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
    card_monicDegK, Nat.cast_pow, primeDensity, Iq]
  rw [show (qK K:ℝ)^d = (qK K:ℝ)^(d-t)*(qK K:ℝ)^t by rw [←pow_add, Nat.sub_add_cancel htd]]
  field_simp [(pow_pos (qK_cast_pos (K:=K)) t).ne']

/-- For every row mask of absolute value at most one the actual pair Gram
energy retains the linear prime density. Each polynomial is nonzero and of
degree below three marker degrees, so it has at most two markers. -/
theorem masked_slope_gram {t d : ℕ} (ht : 0<t) (htd : t≤d) (hdt : d≤2*t)
    {q : I → K[X]} {π h s : K[X]} (H : SlopeFamily q π h s t)
    (hrows : ∀ (U : MonicDegK K d) i, s*q i*U.1+axisD π (q i*h) ≠ 0 ∧
      (s*q i*U.1+axisD π (q i*h)).natDegree < 3*t)
    (w : MonicDegK K d → ℝ) (hw : ∀ U, |w U|≤1) :
    let f (U : MonicDegK K d) (i : I) := affineCount t (s*q i) (axisD π (q i*h)) U.1
    let p := primeDensity K t
    ∑ b, ∑ c, (∑ U, (f U c-p)*(w U*(f U b-p)))^2 ≤
      (2*(qK K:ℝ)^(2*t)/t) * ((Fintype.card I:ℝ) * ((qK K:ℝ)^d*p*(2-p))) := by
  classical
  intro f p
  have hlo (U : MonicDegK K d) (i : I) : 0≤f U i := by
    dsimp only [f, affineCount]; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hhi (U : MonicDegK K d) (i : I) : f U i ≤ 2 := by
    dsimp only [f, affineCount]
    rw [Finset.sum_coe_sort (monicIrredFinsetK K t) (fun p =>
      if p ∣ s*q i*U.1 + axisD π (q i*h) then (1:ℝ) else 0), Finset.sum_boole]
    have hbound := card_irred_dvd_le (hrows U i).1 ht
    have cap : (s*q i*U.1+axisD π (q i*h)).natDegree / t ≤ 2 := by
      rw [Nat.le_iff_lt_add_one, Nat.div_lt_iff_lt_mul ht]; exact (hrows U i).2
    exact_mod_cast hbound.trans cap
  simpa only [card_monicDegK, Nat.cast_pow] using sparse_masked_gram_energy f w (by positivity)
    (centered_slope_energy ht (ht.trans_le htd) hdt H) hw hlo hhi
    (fun i => affine_sum htd (mul_ne_zero H.root_ne (H.monic i).ne_zero) (H.slope_degree i) _)

private theorem normalize_energy {E Q N D T p : ℝ} (hQ : 0 < Q) (hN : 0 < N) (hD : 0 < D)
    (hT : 0 < T) (hp : 0 < p) (hlow : 1 ≤ 2*T*p)
    (hE : E ≤ (2*Q/T)*(N*(D*p*(2-p)))) :
    E / (N^2*D^2*p^4) ≤ 32*T^2*Q/(D*N) := by
  have hc : 1 ≤ (2*T*p)^3 := one_le_pow₀ hlow
  have hconst : 2*(2-p) ≤ 32*T^3*p^3 := by nlinarith only [hp,hc]
  have hraw : (2*Q/T)*(N*(D*p*(2-p))) ≤ 32*T^2*Q*N*D*p^4 := by
    field_simp
    linarith only [hconst]
  apply (div_le_iff₀ (by positivity)).mpr
  apply (hE.trans hraw).trans_eq
  field_simp

/-- Energy normalized by the squared sizes of both averaging spaces and
by the fourth power of the prime density. -/
theorem normalized_masked_slope_gram [Nonempty I] {t d : ℕ} (ht : 0<t) (htd : t≤d) (hdt : d≤2*t)
    {q : I → K[X]} {π h s : K[X]} (H : SlopeFamily q π h s t)
    (hrows : ∀ (U : MonicDegK K d) i, s*q i*U.1+axisD π (q i*h) ≠ 0 ∧
      (s*q i*U.1+axisD π (q i*h)).natDegree < 3*t)
    (w : MonicDegK K d → ℝ) (hw : ∀ U, |w U|≤1) :
    let f (U : MonicDegK K d) (i : I) := affineCount t (s*q i) (axisD π (q i*h)) U.1
    let p := primeDensity K t
    (∑ b, ∑ c, (∑ U, (f U c-p)*(w U*(f U b-p)))^2) /
      ((Fintype.card I:ℝ)^2*((qK K:ℝ)^d)^2*p^4) ≤
      32*(t:ℝ)^2*(qK K:ℝ)^(2*t)/((qK K:ℝ)^d*(Fintype.card I:ℝ)) := by
  intro f p
  have hq := qK_cast_pos (K:=K)
  have hT : 0 < (t:ℝ) := by exact_mod_cast ht
  have hI : 0 < (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
  have hprime : (qK K:ℝ)^t ≤ 2*((t:ℝ)*(Iq K t:ℝ)) := by exact_mod_cast Iq_lower_bound (K:=K) ht
  have hlow : 1 ≤ 2*(t:ℝ)*p := by
    dsimp only [p, primeDensity]
    rw [←mul_div_assoc, le_div_iff₀ (pow_pos hq t), one_mul]
    linarith only [hprime]
  have hp : 0 < p := by
    by_contra! hn
    linarith only [hlow, mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*(t:ℝ) by positivity) hn]
  exact normalize_energy (pow_pos hq _) hI (pow_pos hq _) hT hp hlow
    (masked_slope_gram ht htd hdt H hrows w hw)

end SuperPolyChar2.Part45k
