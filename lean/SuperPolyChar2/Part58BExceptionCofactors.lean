import SuperPolyChar2.Part58CRT
import SuperPolyChar2.Part58WallDefs
import SuperPolyChar2.Part58BExceptionDivisors

/-! # The powerful complementary-factor screens in the strict wall -/
namespace SuperPolyChar2.Part58BExceptions
open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27a3A Char2Chowla.Part27b1A Char2Chowla.Part27b2A
open Part36b1b Part46f Part58
open scoped Classical
noncomputable section
noncomputable local instance (priority := 10000) monicF (k : ℕ) : Fintype (MonicDegK (ZMod 2) k) :=
  fintypeMonicDegK (ZMod 2) k
set_option maxHeartbeats 800000

def cofactorCount (n : ℕ) (b d : R) : ℕ :=
  ((monics (ZMod 2) n).filter (fun f => b ∣ f ∧ d ∣ f+h)).card

private theorem cofactorCount_le_aux {K : Type*} [Field K] [Fintype K]
    {n i j : ℕ} {b d H : K[X]} (room : i+j ≤ n)
    (bm : b.Monic) (dm : d.Monic) (bd : b.natDegree = i) (dd : d.natDegree = j)
    (H0 : H ≠ 0) (H2 : H.natDegree ≤ 2) :
    ((monics K n).filter (fun f => b ∣ f ∧ d ∣ f+H)).card ≤ qK K ^ (n-i-j+2) := by
  rw [Part58CRT.card_pair bm dm H (by omega : b.natDegree+d.natDegree ≤ n)]
  split
  · rename_i compat
    have gn := ne_zero_of_dvd_ne_zero bm.ne_zero (gcd_dvd_left b d)
    have ln := ne_zero_of_dvd_ne_zero (bm.mul dm).ne_zero (lcm_dvd_mul b d)
    have D : (gcd b d).natDegree + (lcm b d).natDegree = i+j := by
      rw [←natDegree_mul gn ln]
      calc
        _ = (b*d).natDegree := le_antisymm
          (natDegree_le_of_dvd (gcd_mul_lcm b d).dvd (bm.mul dm).ne_zero)
          (natDegree_le_of_dvd (gcd_mul_lcm b d).symm.dvd (mul_ne_zero gn ln))
        _ = i+j := by rw [natDegree_mul bm.ne_zero dm.ne_zero,bd,dd]
    have hd : (gcd b d).natDegree ≤ 2 := (natDegree_le_of_dvd compat H0).trans H2
    exact Nat.pow_le_pow_right Fintype.card_pos (by omega)
  · exact Nat.zero_le _

theorem cofactorCount_le {n i j : ℕ} (room : i+j ≤ n)
    (b : MonicDegK (ZMod 2) i) (d : MonicDegK (ZMod 2) j) :
    cofactorCount n b.1 d.1 ≤ 4 * 2^(n-i-j) := by
  have H := cofactorCount_le_aux (H:=h) room b.2.1 d.2.1 b.2.2 d.2.2
    Part54CStripBinaryBox.shift_monic.ne_zero (by simp only [h,Part54CStripBinaryBox.shift_natDegree,le_refl])
  change cofactorCount n b.1 d.1 ≤ _
  exact H.trans_eq (by rw [show qK (ZMod 2)=2 by simp only [qK,ZMod.card],pow_add]; ring)
def leftPowerCount (n i j r : ℕ) : ℕ :=
  ∑ b ∈ (univ : Finset (MonicDegK (ZMod 2) i)).filter
          (fun b => r ≤ (sqfullPartK b.val).natDegree),
    ∑ d : MonicDegK (ZMod 2) j, cofactorCount n b.1 d.1

def rightPowerCount (n i j r : ℕ) : ℕ :=
  ∑ d ∈ (univ : Finset (MonicDegK (ZMod 2) j)).filter
          (fun d => r ≤ (sqfullPartK d.val).natDegree),
    ∑ b : MonicDegK (ZMod 2) i, cofactorCount n b.1 d.1

/-- The exact finite weighted bound for a large powerful part in b. The
count includes all (b,d) with gcd dividing the shift, with no sign assumption. -/
theorem left_powerful_screen {n i j : ℕ} (room : i+j ≤ n) (r : ℕ) :
    leftPowerCount n i j r * 2^((r+1)/2) ≤ 32*2^n := by
  let Z := (univ : Finset (MonicDegK (ZMod 2) i)).filter
          (fun b => r ≤ (sqfullPartK b.val).natDegree)
  let C := 4*2^(n-i-j)
  have hC : leftPowerCount n i j r ≤ Z.card * (2^j*C) := by
    unfold leftPowerCount
    calc
      _ ≤ ∑ _b ∈ Z, ∑ _d : MonicDegK (ZMod 2) j, C :=
        sum_le_sum (fun b _ => sum_le_sum fun d _ => cofactorCount_le room b d)
      _ = _ := by
        simp only [sum_const,nsmul_eq_mul,card_univ]
        change Z.card * (Fintype.card (MonicDegK (ZMod 2) j) * C) = Z.card * (2^j * C)
        rw [show Fintype.card (MonicDegK (ZMod 2) j) = 2^j from card_monicDegK (K:=ZMod 2) j]
  have H := Part58BExceptionDivisors.powerful_tail_monic i r
  calc
    _ ≤ (Z.card*2^((r+1)/2))*(2^j*C) := by
      simpa only [mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul_right (2^((r+1)/2)) hC
    _ ≤ (8*2^i)*(2^j*C) := Nat.mul_le_mul_right _ H
    _ = _ := by
      unfold C
      calc
        _ = 32 * (2^i*2^j*2^(n-i-j)) := by ring
        _ = _ := by rw [←pow_add,←pow_add,show i+j+(n-i-j)=n by omega]

theorem right_powerful_screen {n i j : ℕ} (room : i+j ≤ n) (r : ℕ) :
    rightPowerCount n i j r * 2^((r+1)/2) ≤ 32*2^n := by
  let Z := (univ : Finset (MonicDegK (ZMod 2) j)).filter
          (fun d => r ≤ (sqfullPartK d.val).natDegree)
  let C := 4*2^(n-i-j)
  have hC : rightPowerCount n i j r ≤ Z.card * (2^i*C) := by
    unfold rightPowerCount
    calc
      _ ≤ ∑ _d ∈ Z, ∑ _b : MonicDegK (ZMod 2) i, C :=
        sum_le_sum (fun d _ => sum_le_sum fun b _ => cofactorCount_le room b d)
      _ = _ := by
        simp only [sum_const,nsmul_eq_mul,card_univ]
        change Z.card * (Fintype.card (MonicDegK (ZMod 2) i) * C) = Z.card * (2^i * C)
        rw [show Fintype.card (MonicDegK (ZMod 2) i) = 2^i from card_monicDegK (K:=ZMod 2) i]
  have H := Part58BExceptionDivisors.powerful_tail_monic j r
  calc
    _ ≤ (Z.card*2^((r+1)/2))*(2^i*C) := by
      simpa only [mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul_right (2^((r+1)/2)) hC
    _ ≤ (8*2^j)*(2^i*C) := Nat.mul_le_mul_right _ H
    _ = _ := by
      unfold C
      calc
        _ = 32 * (2^i*2^j*2^(n-i-j)) := by ring
        _ = _ := by rw [←pow_add,←pow_add,show i+j+(n-i-j)=n by omega]

end
end SuperPolyChar2.Part58BExceptions
#print axioms SuperPolyChar2.Part58BExceptions.left_powerful_screen
#print axioms SuperPolyChar2.Part58BExceptions.right_powerful_screen
