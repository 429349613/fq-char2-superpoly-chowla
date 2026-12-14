
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SuperPolyChar2.Part63

private theorem compactLow_scale_real {n : ℕ} (hn : 31 ≤ n) : 32 ≤ (n:ℝ)+1 := by
  exact_mod_cast (Nat.succ_le_succ hn)

theorem compactLow_axis_regular_power {q : ℝ} (hq : 0 < q) {n r B : ℕ}
    (hn : 31 ≤ n) (hr : r ≤ n) (hQr : ((n:ℝ)+1)^(9+(B+2)*2) ≤ q^r) :
    √(65536*((n:ℝ)+1)^8*((r:ℝ)+1)/q^r)*(n:ℝ)^B ≤ 1/4 := by
  let N : ℝ := (n:ℝ)+1
  have hN : 32 ≤ N := compactLow_scale_real hn
  have hN0 : 0 < N := by positivity
  have hNp (l : ℕ) : 0 < N^l := pow_pos hN0 _
  have hnB : (n:ℝ)^B ≤ N^B := pow_le_pow_left₀ (by positivity) (by unfold N; linarith) _
  have hRN : (r:ℝ)+1 ≤ N := by unfold N; exact_mod_cast Nat.succ_le_succ hr
  have hv : 65536*N^8*((r:ℝ)+1)/q^r ≤ (256/N^(B+2))^2 := by
    calc
      _ ≤ (65536*N^8*N)/q^r :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hRN (by positivity)) (by positivity)
      _ ≤ (65536*N^8*N)/N^(9+(B+2)*2) :=
        div_le_div_of_nonneg_left (by positivity) (hNp _) hQr
      _ = _ := by rw [pow_add,pow_mul,show 65536*N^8*N=65536*N^9 by ring]; field_simp; norm_num
  have hz := (Real.sqrt_le_left (show 0 ≤ 256/N^(B+2) by positivity)).2 hv
  calc
    _ ≤ (256/N^(B+2))*N^B := mul_le_mul hz hnB (by positivity) (by positivity)
    _ = 256/N^2 := by rw [pow_add]; field_simp
    _ ≤ _ := by
      apply (div_le_iff₀ (hNp 2)).2
      have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤32) hN 2
      linarith

theorem compactLow_square_regular_power {q : ℝ} (hq : 0 < q) {n i j b B : ℕ}
    (hn : 31 ≤ n) (hi : i ≤ n) (hj : j ≤ n)
    (hQb : ((n:ℝ)+1)^(B+2) ≤ q^(b+1)) :
    (((i+1:ℕ):ℝ)/q^(b+1)+((j+1:ℕ):ℝ)/q^(b+1))*(n:ℝ)^B ≤ 1/4 := by
  let N : ℝ := (n:ℝ)+1
  have hN : 32 ≤ N := compactLow_scale_real hn
  have hN0 : 0 < N := by positivity
  have hNp (l : ℕ) : 0 < N^l := pow_pos hN0 _
  have hnB : (n:ℝ)^B ≤ N^B := pow_le_pow_left₀ (by positivity) (by unfold N; linarith) _
  have hii : ((i+1:ℕ):ℝ) ≤ N := by unfold N; exact_mod_cast Nat.succ_le_succ hi
  have hjj : ((j+1:ℕ):ℝ) ≤ N := by unfold N; exact_mod_cast Nat.succ_le_succ hj
  have hs : ((i+1:ℕ):ℝ)+((j+1:ℕ):ℝ) ≤ 2*N := by linarith
  rw [← add_div]
  calc
    _ ≤ (2*N/N^(B+2))*N^B := by
      apply mul_le_mul _ hnB (by positivity) (by positivity)
      exact (div_le_div_of_nonneg_right hs (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (hNp _) hQb)
    _ = 2/N := by rw [pow_add]; field_simp
    _ ≤ _ := by apply (div_le_iff₀ hN0).2; linarith

end SuperPolyChar2.Part63
