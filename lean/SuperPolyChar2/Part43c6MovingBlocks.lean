import SuperPolyChar2.Part43c5MarkedBilinear
import SuperPolyChar2.Part34c1LiouvilleChowlaClosure

/-! # Uniform Type II bounds for the exact marked blocks -/

namespace SuperPolyChar2.Part43c

open Polynomial Finset Filter
open Char2Chowla.Part27a1 SuperPolyChar2.Part34 SuperPolyChar2.Part37h
open SuperPolyChar2.Part39d SuperPolyChar2.Part40f
open scoped Classical Topology

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

def windowLow (n : ℕ) := 4*(Nat.log 2 n+1)
def windowDivisor (K : Type*) [Fintype K] (s : ℕ) :=
  (s+1)*(80000*(effectiveRows K 2+1)+1)

theorem windowLow_pos (n : ℕ) : 1≤windowLow n := by unfold windowLow; omega

theorem windowLow_log {n : ℕ} (hn : 4≤n) : (windowLow n:ℝ) ≤ 12*Real.log n := by
  have hl : 1≤Real.log (n:ℝ) := (Real.le_log_iff_exp_le (by exact_mod_cast (by omega : 0<n))).mpr
    (by
      have : (4:ℝ)≤n := by exact_mod_cast hn
      linarith [Real.exp_one_lt_d9])
  have h := nat_log2_le_real_log_34 (n:=n) (by omega)
  have h' : Real.log (n:ℝ)/Real.log 2 ≤ 2*Real.log n := by
    rw [div_le_iff₀ (Real.log_pos (by norm_num))]
    nlinarith only [mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9] : (1/2:ℝ)≤Real.log 2)
      (show 0≤2*Real.log n by linarith only [hl])]
  unfold windowLow
  push_cast
  linarith only [h,h',hl]

theorem windowLow_eventually (C : ℕ) : ∀ᶠ n : ℕ in atTop, C*windowLow n<n := by
  obtain ⟨N,_,hN⟩ := log_pow_le_rpow_of_ge_34 (C:=12*((C:ℝ)+1)) (α:=1) (M:=1)
    (by positivity) one_pos
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 4] with n hn hn4
  have hp := hN n hn
  rw [pow_one,Real.rpow_one] at hp
  have hl := Real.log_pos (by exact_mod_cast (show 1<n by omega) : 1<(n:ℝ))
  exact_mod_cast (show (C:ℝ)*(windowLow n:ℝ) < n by
    nlinarith only [hp,mul_le_mul_of_nonneg_left (windowLow_log hn4) (Nat.cast_nonneg (α:=ℝ) C),hl])

private theorem window_power {n B : ℕ} (hB : windowLow n≤B) :
    (n:ℝ)^4 ≤ (qK K:ℝ)^B := by
  have hn := le_of_lt (Nat.lt_pow_succ_log_self (b:=2) (by decide) n)
  have h4 : n^4 ≤ 2^(windowLow n) := by
    simpa only [windowLow,Nat.mul_comm 4 (Nat.log 2 n+1),pow_mul] using Nat.pow_le_pow_left hn 4
  exact_mod_cast (h4.trans (Nat.pow_le_pow_right (by decide) hB)).trans (Nat.pow_le_pow_left (two_le_qK (K:=K)) _)

omit [Field K] [CharP K 2] in
private theorem block_budget (s n B j : ℕ) (hB : B ≤ n/windowDivisor K s) (hj : j ≤ s) :
    j*B ≤ (n-j*B)/(80000*(effectiveRows K 2+1)) ∧ j*B ≤ n ∧ n≤2*(n-j*B) := by
  let T := 80000*(effectiveRows K 2+1)
  have ht : 1 ≤ T := by dsimp [T]; omega
  have hn : B*((s+1)*(T+1)) ≤ n := (Nat.le_div_iff_mul_le (by positivity)).mp hB
  have he : (j*B)*(T+1) ≤ n := calc
    _ = B*(j*(T+1)) := by ring
    _ ≤ B*((s+1)*(T+1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    _ ≤ _ := hn
  have hm : j*B ≤ (j*B)*T := by simpa using Nat.mul_le_mul_left (j*B) ht
  rw [Nat.mul_add,Nat.mul_one] at he
  change j*B ≤ (n-j*B)/T ∧ j*B ≤ n ∧ n ≤ 2*(n-j*B)
  clear hn hB hj ht
  obtain ⟨h₁,h₂,h₃⟩ : (j*B)*T ≤ n-j*B ∧ j*B ≤ n ∧ n ≤ 2*(n-j*B) := by omega
  exact ⟨(Nat.le_div_iff_mul_le (show 0<T by dsimp [T]; omega)).mpr h₁,h₂,h₃⟩

/-- Every marked block saves two powers of the total degree. The long and
short weights are bounded intrinsically, without prime-density factors. -/
theorem marked_blocks_eventually (s : ℕ) (f : K[X]→ℤ) (hf : FullRealShiftTypeII f) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop,
      let hi := n/windowDivisor K s
      ∀ j ∈ Icc 1 s, ∀ B ∈ Icc (windowLow n) hi, ∀ h : K[X], h≠0 → h.natDegree≤n+1 →
      |markedBlock (primeRange K (Icc (windowLow n) hi)) s n B j (fun F => (f (F+h):ℝ))| ≤
        C*(qK K:ℝ)^n/(n:ℝ)^2 := by
  classical
  obtain ⟨C,hC,c,hc,hbil⟩ := hf
  obtain ⟨N,hN⟩ := eventually_atTop.mp hbil
  obtain ⟨M,hM⟩ := eventually_atTop.mp (absorb_polynomial (P:=2) hc)
  refine ⟨5*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2*(N+M+1))] with n hn
  intro hi j hj B hB h hh hd
  let m := j*B
  let A := n-m
  let S := primeRange K (Icc (windowLow n) hi)
  have hj0 := (mem_Icc.mp hj).1
  obtain ⟨hfit,hmn,hAn⟩ := block_budget (K:=K) s n B j (mem_Icc.mp hB).2 (mem_Icc.mp hj).2
  have hnA : A+m=n := by dsimp [A,m]; omega
  have hA2 : n≤2*A := hAn
  have hnpos : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have hq := qK_cast_pos (K:=K)
  have hA : N≤A := by omega
  have hN' := hN A hA m hfit h hh (by rw [hnA]; exact hd) (longWeight S s j)
    (shortWeight K B j) (longWeight_bounded S s hj0) (shortWeight_bounded B j)
  have hpow := window_power (K:=K) ((mem_Icc.mp hB).1.trans (Nat.le_mul_of_pos_left B hj0))
  have hsqrt : (n:ℝ)^2 ≤ Real.sqrt ((qK K:ℝ)^m) := Real.le_sqrt_of_sq_le (by
    rw [←pow_mul]; exact hpow)
  have hinv := one_div_le_one_div_of_le (by positivity : 0<(n:ℝ)^2) hsqrt
  have ht := hM A (by omega)
  have ht' := ht.trans (Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg hc.le (Real.sqrt_nonneg A)]))
  have hnsq : (n:ℝ)^2 ≤ 4*(A:ℝ)^2 := by
    have he : (n:ℝ) ≤ 2*(A:ℝ) := by exact_mod_cast hAn
    nlinarith only [pow_le_pow_left₀ hnpos.le he 2]
  have he : Real.exp (-c*Real.sqrt A) ≤ 4/(n:ℝ)^2 := by
    apply (le_div_iff₀ (pow_pos hnpos 2)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hnsq (Real.exp_pos (-c*Real.sqrt A)).le,ht']
  have hbound := hN'.trans (mul_le_mul_of_nonneg_left (add_le_add hinv he) hC.le)
  change |markedBlock S s n B j (fun F => (f (F+h):ℝ)) / ((qK K:ℝ)^A*(qK K:ℝ)^m)| ≤ _ at hbound
  rw [←pow_add,hnA,abs_div,abs_of_pos (pow_pos hq n),div_le_iff₀ (pow_pos hq n)] at hbound
  exact hbound.trans_eq (by ring)

end SuperPolyChar2.Part43c
