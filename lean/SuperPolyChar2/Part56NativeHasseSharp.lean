import SuperPolyChar2.Part56NativeHasse

/-! # Sharp native degree bound over every finite characteristic-two field -/
namespace SuperPolyChar2.Part56NativeHasse
open Part56KloostermanCurve
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

theorem sharp {a b : K} (ha : a≠0) (hb : b≠0) :
    |(kloosterman a b:ℝ)|≤2*Real.sqrt (Fintype.card K:ℝ) := by
  obtain ⟨n,_,hn⟩ := FiniteField.card K 2
  have h : ((n:ℕ)-1)+1=(n:ℕ) := Nat.sub_add_cancel n.pos
  exact sharp_nonzero ((n:ℕ)-1) (by rw [h]; exact hn) ha hb

end SuperPolyChar2.Part56NativeHasse
#print axioms SuperPolyChar2.Part56NativeHasse.sharp
