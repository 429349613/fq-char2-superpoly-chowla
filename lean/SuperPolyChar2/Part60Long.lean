import SuperPolyChar2.Part59Long
import SuperPolyChar2.Part60Exponent
import SuperPolyChar2.Part60CRT
import SuperPolyChar2.Part60Dual
import SuperPolyChar2.Part60Switch

/-!
# The two estimates after changing the outer summation

The same marked degree pair can be written with either D or its
complement Q fixed. The progression estimate needs a squarefree D.
The joint sign profile is used only after fixing Q in the other range.
-/

namespace SuperPolyChar2.Part60

open Finset Polynomial Part46f Part59 Char2Chowla.Part27a1
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]

theorem MarkedDegrees.deep_length {n j d : ℕ} (m : MarkedDegrees n j d)
    (deep : 14*j < 15*d) :
    53*n ≤ 150*(j+d-n) ∧ (n-d)+(n-j)+(j+d-n)=n ∧ j+d=n+(j+d-n) := by
  rcases m with ⟨_, _, _, _, _⟩
  omega

private theorem count_ap {q A : ℝ} {n j d : ℕ} (hq : 8192 ≤ q) (hA : 0 ≤ A)
    (m : MarkedDegrees n j d) (cut : 15*d ≤ 14*j) :
    q^(n-j) * (q^d * (A * q^(j-(d+2)) * (81:ℝ)^(j-(d+2)) *
        q^(-((j-(d+2):ℕ):ℝ)/2))) ≤ A * q^n * (q^(-(3:ℝ)/10000))^n := by
  have hp : 0 < q := by linarith
  have hl := m.ap_range cut
  have hj := m.lower
  have hj' := m.upper
  have hn := m.size
  let t := j-(d+2)
  have ht : 3*n ≤ 100*t := by unfold t; omega
  have he : n-j+d+t ≤ n := by unfold t; omega
  calc
    _ = A * q^(n-j+d+t) * ((81:ℝ)^t * q^(-(t:ℝ)/2)) := by
      unfold t
      rw [pow_add,pow_add]
      ring
    _ ≤ _ := mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) he) hA)
      (ap_saving hq ht) (by positivity) (by positivity)

/-- The entire marked-modulus range has a uniform bound, including d > n/2. -/
theorem marked_ap {h : K[X]} (hm : h.Monic) (hs : Squarefree h)
    (hd : h.natDegree = 2) (hq : 8192 ≤ qK K) (hap : MobiusProgressions K) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ ⦃n j d : ℕ⦄, MarkedDegrees n j d → 15*d ≤ 14*j →
      |markedBlock h n j d| ≤ A * (qK K:ℝ)^n * ((qK K:ℝ)^(-(3:ℝ)/10000))^n := by
  obtain ⟨A,hA,H⟩ := marked_row_ap hm hs hd hap
  refine ⟨A,hA,?_⟩
  intro n j d m cut
  let U := A * (qK K:ℝ)^(j-(d+2)) * (81:ℝ)^(j-(d+2)) *
        (qK K:ℝ)^(-((j-(d+2):ℕ):ℝ)/2)
  calc
    _ ≤ ∑ _B ∈ monics K (n-j), ∑ _D ∈ monics K d, U := by
      unfold markedBlock
      apply (abs_sum_le_sum_abs ..).trans
      apply sum_le_sum
      intro B hB
      exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun _ hD => H m cut hB hD)
    _ ≤ _ := by
      rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, monics_size, monics_size,
        Nat.cast_pow, Nat.cast_pow]
      exact count_ap (by exact_mod_cast hq) hA m cut

variable [CharP K 2]

theorem marked_deep {h : K[X]} {n j d : ℕ} (m : MarkedDegrees n j d)
    (deep : 14*j < 15*d) (hh : h.natDegree ≤ 2)
    (hq : 8192 ≤ qK K) (hg : DeepProfiles h) :
    |(j:ℝ)*d*markedBlock h n j d| ≤
       4 * ((n:ℝ)+1)^4 * (qK K:ℝ)^((n:ℝ)+1-3*(n:ℝ)/10000) := by
  obtain ⟨hl, he, hr⟩ := m.deep_length deep
  have hn := m.size
  have hU : (j:ℝ)*d ≤ 2*(n:ℝ)^2 := by
    calc
      _ ≤ (n:ℝ)*n := mul_le_mul (by exact_mod_cast m.upper)
        (by exact_mod_cast m.le) (by positivity) (by positivity)
      _ ≤ _ := by rw [sq]; exact le_mul_of_one_le_left (by positivity) (by norm_num)
  rw [dual_block (by omega) m.upper m.le]
  simp only [mul_sum]
  apply sum_multiplier_rows he (fun Q B => (j:ℝ)*d*dualRow h j d Q B)
  · intro Q hQ B hB
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (j:ℝ)*d)]
    exact mul_le_mul hU (dualRow_trivial m deep hh hQ hB) (abs_nonneg _) (by positivity)
  · intro Q hQ B hB hb
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (j:ℝ)*d)]
    have hq' : (8192:ℝ) ≤ qK K := by exact_mod_cast hq
    apply mul_le_mul hU _ (abs_nonneg _) (by positivity)
    exact (dualRow_profile m deep hh hg hQ hB hb).trans
      (deep_budget hq' (by omega) hl hr.le hb)

private theorem uniform_block {n j d : ℕ} {A q x : ℝ} (m : MarkedDegrees n j d)
    (hq : 8192 ≤ q) (hA : 0 ≤ A)
    (low : 15*d ≤ 14*j → |x| ≤ A * q^n * (q^(-(3:ℝ)/10000))^n)
    (high : 14*j < 15*d → |(j:ℝ)*d*x| ≤
      4 * ((n:ℝ)+1)^4 * q^((n:ℝ)+1-3*(n:ℝ)/10000)) :
    |(j:ℝ)*d*x| ≤ (A+64*q) * (n:ℝ)^4 * q^n * (q^(-(3:ℝ)/10000))^n := by
  have hp : 0 < q := by linarith
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by have := m.size; omega)
  rcases le_or_gt (15*d) (14*j) with cut | deep
  · rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (j:ℝ)*d)]
    have hd : (j:ℝ)*d ≤ (n:ℝ)^4 := by
      apply le_trans _ (pow_le_pow_right₀ hn (show 2 ≤ 4 by decide))
      rw [sq]
      exact mul_le_mul (by exact_mod_cast m.upper) (by exact_mod_cast m.le)
        (by positivity) (by positivity)
    calc
      _ ≤ (n:ℝ)^4 * (A * q^n * (q^(-(3:ℝ)/10000))^n) :=
        mul_le_mul hd (low cut) (abs_nonneg _) (by positivity)
      _ = A * (n:ℝ)^4 * q^n * (q^(-(3:ℝ)/10000))^n := by ring
      _ ≤ _ := by gcongr; linarith
  · apply (high deep).trans
    have he : q^((n:ℝ)+1-3*(n:ℝ)/10000) = q*q^n*(q^(-(3:ℝ)/10000))^n := by
      rw [show (n:ℝ)+1-3*(n:ℝ)/10000 = 1+(n:ℝ) + (-(3:ℝ)/10000)*n by ring,
        Real.rpow_add hp, Real.rpow_add hp, Real.rpow_one, Real.rpow_natCast,
        Real.rpow_mul_natCast hp.le]
    rw [he]
    calc
      _ ≤ 4 * (2*(n:ℝ))^4 * (q*q^n*(q^(-(3:ℝ)/10000))^n) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 4)
            (by norm_num)) (by positivity)
      _ = 64*q * (n:ℝ)^4 * q^n * (q^(-(3:ℝ)/10000))^n := by ring
      _ ≤ _ := by gcongr; linarith

/-- Summation costs only a polynomial, with constants uniform in n. -/
theorem marked_long_error {h : K[X]} (hm : h.Monic) (hs : Squarefree h)
    (hd : h.natDegree = 2) (hq : 8192 ≤ qK K)
    (hap : MobiusProgressions K) (hg : DeepProfiles h) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, 2000 ≤ n →
      |markedLong h n / (qK K:ℝ)^n| ≤ A * ((n:ℝ)^6 * ((qK K:ℝ)^(-(3:ℝ)/10000))^n) := by
  obtain ⟨A,hA,ha⟩ := marked_ap hm hs hd hq hap
  let q := (qK K:ℝ)
  have hq' : 8192 ≤ q := by unfold q; exact_mod_cast hq
  have h0 : 0 < q := by linarith
  refine ⟨A+64*q, by positivity, ?_⟩
  intro n hn
  let V := (A+64*q) * (n:ℝ)^4 * q^n * (q^(-(3:ℝ)/10000))^n
  have hv : 0 ≤ V := by unfold V; positivity
  rw [abs_div, abs_of_pos (pow_pos h0 n), div_le_iff₀ (pow_pos h0 n)]
  unfold markedLong
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _j ∈ Ioc (7*n/10) n, ∑ _d ∈ Icc 1 n, V := by
      apply sum_le_sum
      intro j hj
      apply (abs_sum_le_sum_abs ..).trans
      apply sum_le_sum
      intro d hD
      obtain ⟨jl,ju⟩ := mem_Ioc.mp hj
      obtain ⟨dl,du⟩ := mem_Icc.mp hD
      have m : MarkedDegrees n j d := ⟨hn,jl,ju,dl,du⟩
      exact uniform_block m hq' hA (ha m) (fun e => marked_deep m e hd.le hq hg)
    _ ≤ (n:ℝ)*((n:ℝ)*V) := by
      rw [sum_const, sum_const, Nat.card_Ioc, Nat.card_Icc, nsmul_eq_mul, nsmul_eq_mul]
      exact mul_le_mul (by exact_mod_cast Nat.sub_le n (7*n/10))
        (mul_le_mul_of_nonneg_right (by exact_mod_cast (show n+1-1 ≤ n by omega)) hv)
        (by positivity) (by positivity)
    _ = _ := by unfold V q; ring

end
end SuperPolyChar2.Part60
