
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Explicit scalar simplification of the certified low-diagonal error.
No arithmetic cutoff or distribution statement is assumed here. -/
namespace SuperPolyChar2.Part63

theorem compactLow_scalar_variance {N B C A Q r : ℝ}
    (hN : 1 ≤ N) (hB : 0 ≤ B) (hB' : B ≤ 4*N^2)
    (hC : 0 < C) (hC' : C ≤ 1) (hCI : 1/C ≤ 16*N^2)
    (hA : 0 < A) (hQ : 0 < Q) (hr : 0 ≤ r)
    (hAI : 1/A ≤ 4*r/Q) :
    2*(B+C)^2/(A*C^2)+4*B^2/(C^2*Q) ≤ 65536*N^8*(r+1)/Q := by
  have hN₂ : 1 ≤ N^2 := (one_pow 2).symm.le.trans (pow_le_pow_left₀ zero_le_one hN _)
  have hBC : B+C ≤ 5*N^2 := by linarith
  have hVa : 2*(B+C)^2/(A*C^2) ≤ 51200*N^8*r/Q := by
    calc
      _ = 2*(B+C)^2 * (1/A) * (1/C)^2 := by field_simp
      _ ≤ 2*(5*N^2)^2 * (4*r/Q) * (16*N^2)^2 := by gcongr
      _ = _ := by ring
  have hVb : 4*B^2/(C^2*Q) ≤ 16384*N^8/Q := by
    calc
      _ = 4*B^2 * (1/C)^2 * (1/Q) := by field_simp
      _ ≤ 4*(4*N^2)^2 * (16*N^2)^2 * (1/Q) := by gcongr
      _ = _ := by ring
  refine (add_le_add hVa hVb).trans ?_
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ hQ.le
  have ht : 0 ≤ N^8 := by positivity
  have hr' : 0 ≤ N^8*r := mul_nonneg ht hr
  linarith only [ht,hr']

theorem compactLow_scalar_gate {N B C : ℝ} (_hB : 0 ≤ B) (hB' : B ≤ 4*N^2)
    (hC : 0 < C) (hCI : 1/C ≤ 16*N^2) :
    B/C ≤ 64*N^4 := by
  calc
    _ = B*(1/C) := by ring
    _ ≤ (4*N^2)*(16*N^2) := by gcongr
    _ = _ := by ring

theorem compactLow_scalar_main {N B B₁ C T R E₀ E₁ T₀ T₁ : ℝ}
    (hN : 0 ≤ N) (_hB : 0 ≤ B) (hB' : B ≤ 4*N^2)
    (_hB₁ : 0 ≤ B₁) (hB₁' : B₁ ≤ 2*N)
    (hC : 0 < C) (hCI : 1/C ≤ 16*N^2) (hT : 0 ≤ T)
    (hR : 0 ≤ R) (hE₀ : 0 ≤ E₀) (hE₁ : 0 ≤ E₁)
    (hT₀ : 0 ≤ T₀) (hT₁ : 0 ≤ T₁) (hT' : T₀ ≤ 2*N*T₁) :
    T*(B*(R+(E₀+E₁))+B₁*T₀)/C ≤ T*(64*N^4)*(R+E₀+E₁+T₁) := by
  calc
    _ = T*(B*(R+(E₀+E₁))+B₁*T₀)*(1/C) := by ring
    _ ≤ T*((4*N^2)*(R+(E₀+E₁))+(2*N)*(2*N*T₁))*(16*N^2) := by gcongr
    _ = _ := by ring

end SuperPolyChar2.Part63
