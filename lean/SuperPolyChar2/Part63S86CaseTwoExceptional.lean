import SuperPolyChar2.Part63S86CaseTwoRankin
import SuperPolyChar2.Part63S86CollarL2Core
import SuperPolyChar2.Part36b1bRarePairsAndDivisors

/-! The actual square-thick exceptional set, uniformly in moving h.
Every repeated rough prime is already covered by this set. A uniform
divisor cap makes its contribution exponentially small without needing
a fourth-moment comparison between the two translates. -/

namespace SuperPolyChar2.Part63.S86CaseTwo
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open SuperPolyChar2.Part36b1b SuperPolyChar2.Part46f SuperPolyChar2.Part46h1
open scoped Classical
noncomputable section

variable {K : Type*} [Field K]

theorem repeated_prime_sqfull_bound {F P : K[X]} (f0 : F ≠ 0)
    (pm : P.Monic) (hp : Prime P) (hd : P^2∣F) :
    2*P.natDegree ≤ (sqfullPartK F).natDegree := by
  have hm : 2 ≤ multK F P := (pow_dvd_iff_multK_le pm hp f0 2).mp hd
  have mem : P∈irredSuppK F :=
    (mem_irredSuppK_iff f0).mpr ⟨pm,hp.irreducible,(dvd_pow_self P (by decide)).trans hd⟩
  have hD : P^2 ∣ sqfullPartK F := by
    refine (pow_dvd_pow P hm).trans ?_
    exact dvd_prod_of_mem (fun Q => Q ^ multK F Q) (mem_filter.mpr ⟨mem,hm⟩)
  have h := natDegree_le_of_dvd hD (sqfullPartK_monic F).ne_zero
  simpa only [pm.natDegree_pow] using h

theorem rough_repeat_exceptional {F P : K[X]} (f0 : F ≠ 0) (pm : P.Monic)
    (hp : Prime P) (hd : P^2∣F) {y : ℝ} (hy : 0 < y) (hdeg : y ≤ P.natDegree) :
    y < ((sqfullPartK F).natDegree:ℝ) := by
  have H : (2:ℝ)*P.natDegree ≤ ((sqfullPartK F).natDegree:ℝ) := by
    exact_mod_cast repeated_prime_sqfull_bound f0 pm hp hd
  linarith only [H,hy,hdeg]

variable [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK

def sqfullExceptional (δ : ℝ) (n : ℕ) : Finset (MonicDegK K n) :=
  univ.filter (fun F => δ*n < ((sqfullPartK F.val).natDegree:ℝ))

theorem exceptional_card {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) :
    ((sqfullExceptional (K:=K) δ n).card:ℝ)/(qK K:ℝ)^n ≤
      (1-(qK K:ℝ)^(-(1/2:ℝ)))⁻¹^2 * (qK K:ℝ) ^ (1/2 - δ*n/2 : ℝ) := by
  have he : sqfullExceptional (K:=K) δ n = univ.filter (fun F : MonicDegK K n =>
      ⌊δ*(n:ℝ)⌋₊ < (sqfullPartK F.val).natDegree) := by
    ext F
    simp only [sqfullExceptional,mem_filter,mem_univ,true_and]
    exact (Nat.floor_lt (by positivity)).symm
  rw [he]
  apply (sqfull_monicDegK_tail n ⌊δ*(n:ℝ)⌋₊).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le
  · have hq := two_le_qK (K:=K)
    exact_mod_cast (show 1 ≤ qK K by omega)
  · have H := Nat.lt_floor_add_one (δ*(n:ℝ))
    linarith only [H]

/-- Uniform in all moving shifts of degree < n, including primorial
shifts, on the actual monic layer. We get q^{-δ n/4} rather than the
weaker q^{-0.2δ n} in the paper's fourth-moment derivation. -/
theorem actual_exceptional_divisor_pair {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (h : K[X]), h.degree < n →
      (∑ F ∈ sqfullExceptional δ n,
        (monicDivisorsK F.val).card*(monicDivisorsK (F.val+h)).card : ℝ) / (qK K:ℝ)^n
      ≤ C*(qK K:ℝ) ^ (-δ*n/4 : ℝ) := by
  obtain ⟨B,hB,Bcap⟩ := tauK_le_const_mul_rpow (K:=K) (ε:=δ/8) (by positivity)
  let q : ℝ := qK K
  have hq : 0 < q := by dsimp [q]; exact_mod_cast qK_pos (K:=K)
  have q1 : 1 < q := by
    dsimp [q]; exact_mod_cast (lt_of_lt_of_le (by decide : 1<2) (two_le_qK (K:=K)))
  let V := (1-q^(-(1/2:ℝ)))⁻¹ ^2
  have hv : 0 < V := by
    unfold V
    have hlt : q^(-(1/2:ℝ)) < 1 := by
      rw [Real.rpow_neg hq.le]
      exact (inv_lt_one_of_one_lt₀ (Real.one_lt_rpow q1 (by norm_num)))
    exact sq_pos_of_pos (inv_pos.mpr (sub_pos.mpr hlt))
  refine ⟨B^2*V*q^(1/2:ℝ),by positivity,?_⟩
  intro n h hh
  let E := sqfullExceptional (K:=K) δ n
  let W : ℝ := B*q^((δ/8)*n)
  have bound (F : MonicDegK K n) :
      ((monicDivisorsK F.val).card:ℝ)*(monicDivisorsK (F.val+h)).card ≤ W^2 := by
    have M := Part63.MovingPrimePower.shift_mem hh (mem_monic_layer.mpr F.prop)
    have H1 := Bcap F.val F.prop.1
    have H2 := Bcap (F.val+h) (mem_monic_layer.mp M).1
    rw [F.prop.2] at H1
    rw [(mem_monic_layer.mp M).2] at H2
    rw [pow_two]
    exact mul_le_mul H1 H2 (by positivity) (by dsimp [W]; positivity)
  change (∑ F ∈ E, (monicDivisorsK F.val).card*(monicDivisorsK (F.val+h)).card : ℝ) /
      q^n ≤ (B^2*V*q^(1/2:ℝ))*q^(-δ*n/4:ℝ)
  have big (F : MonicDegK K n) :
      ((monicDivisorsK F.val).card:ℝ)*(monicDivisorsK (F.val+h)).card ≤ W^2 := bound F
  calc
    _ ≤ (∑ _F ∈ E, W^2)/q^n :=
      div_le_div_of_nonneg_right (sum_le_sum fun F _ => big F) (by positivity)
    _ = ((E.card:ℝ)/q^n)*W^2 := by rw [sum_const,nsmul_eq_mul]; ring
    _ ≤ (V*q^(1/2-δ*n/2:ℝ))*W^2 := mul_le_mul_of_nonneg_right (exceptional_card hδ.le n) (by positivity)
    _ = _ := by
      unfold W
      rw [mul_pow,←Real.rpow_mul_natCast hq.le]
      norm_num only [Nat.cast_ofNat]
      rw [show V*q^(1/2-δ*n/2:ℝ)*(B^2*q^(((δ/8)*n)*2:ℝ)) =
        B^2*V*(q^(1/2-δ*n/2:ℝ)*q^(((δ/8)*n)*2:ℝ)) by ring,
        ← Real.rpow_add hq,
        show (1:ℝ)/2-δ*n/2+δ/8*n*2 = 1/2+(-δ*n/4) by ring, Real.rpow_add hq]
      ring

end
end SuperPolyChar2.Part63.S86CaseTwo

#print axioms SuperPolyChar2.Part63.S86CaseTwo.rough_repeat_exceptional
#print axioms SuperPolyChar2.Part63.S86CaseTwo.exceptional_card
#print axioms SuperPolyChar2.Part63.S86CaseTwo.actual_exceptional_divisor_pair
