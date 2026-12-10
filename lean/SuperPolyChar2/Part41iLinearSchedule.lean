import SuperPolyChar2.Part41dMarkedBins

/-! # Simultaneous linear degrees for every fixed correlation order -/
namespace SuperPolyChar2.Part41i

/-- The integer unit of the linear schedule. -/
def unitWidth (k n : ℕ) := n / (1000*(k+1)^2)
def radius (k n : ℕ) := 2*unitWidth k n+(n+1)%2
def marker (k n : ℕ) := 10*(k+1)*unitWidth k n

/-- All inequalities hold with integer rounding, for any cutoff in the
allowed squarefull budget. In particular the target has a full residue-field
coordinate after conditioning on its residue. -/
theorem linear_budget (k n R : ℕ) (h : 1 ≤ unitWidth k n)
    (hR : R ≤ 2+2*k*unitWidth k n) :
    let r := radius k n
    let T := marker k n
    let d := (n+r)/2
    let m := n-d
    let w := unitWidth k n
    n+r=2*d+1 ∧ d+m=n ∧ r+2*m=n+1 ∧
      r < T ∧ w < T ∧ k*T ≤ d ∧ k*T ≤ m ∧
      2*T ≤ m-R ∧ d-T+w ≤ m-R ∧ w ≤ T ∧ r ≤ d := by
  dsimp only
  let w := unitWidth k n
  have he : 1000*(k+1)^2*w ≤ n := Nat.mul_div_le _ _
  have hw : 1 ≤ w := h
  have hp := Nat.mod_lt (n+1) (by decide : 0<2)
  have hpar : n+radius k n=2*((n+radius k n)/2)+1 := by unfold radius; omega
  have hr : radius k n ≤ 2*w+1 := by dsimp [radius,w]; omega
  have hT : marker k n = 10*(k+1)*w := rfl
  have hR' : R ≤ 2+2*k*w := hR
  have hn : 100*(k+1)^2*w + 20 ≤ n := by
    have hlarge : 1 ≤ (k+1)^2*w := Nat.one_le_of_lt (Nat.mul_pos (by positivity) (by omega))
    nlinarith
  have hbase : 2*(k*marker k n+2*marker k n+R+radius k n+w+2) ≤ n := by
    rw [hT]
    nlinarith [Nat.zero_le (k^2*w), Nat.zero_le (k*w)]
  have hmarg : radius k n+R+w+1 ≤ marker k n := by rw [hT]; nlinarith [Nat.zero_le (k*w)]
  have hk : k*marker k n ≤ (n+radius k n)/2 := by omega
  have hTpos : 1 ≤ marker k n := by rw [hT]; nlinarith [Nat.zero_le (k*w)]
  omega

theorem width_linear (k n : ℕ) (hn : 1000*(k+1)^2 ≤ n) :
    n ≤ (2000*(k+1)^2)*unitWidth k n := by
  let C := 1000*(k+1)^2
  have hc : 0<C := by dsimp [C]; positivity
  have hw : 1 ≤ unitWidth k n := by exact (Nat.le_div_iff_mul_le hc).mpr (by simpa [C] using hn)
  have he := Nat.mod_add_div n C
  have hrem := Nat.mod_lt n hc
  change n ≤ _ * (n/C)
  change 1 ≤ n/C at hw
  have hle : C ≤ C*(n/C) := by simpa using Nat.mul_le_mul_left C hw
  have htwo : 2000*(k+1)^2=2*C := by dsimp [C]; ring
  rw [htwo,Nat.mul_assoc]
  omega

end SuperPolyChar2.Part41i
