import SuperPolyChar2.Part55OrdinaryRINormalized

/-! # High Rosser transition domination independent of any later suffix -/
namespace SuperPolyChar2.Part55OrdinaryRIWeightDomination
open Part55OrdinaryRosserMass Part55OrdinaryRINormalized
open scoped Classical
noncomputable section

variable {α : Type*}

theorem euler_append (g : α → ℝ) (A B : List α) :
    euler g (A++B) = euler g A*euler g B := by
  simp [euler]

theorem euler_mono {A : List α} {g₀ g₁ : α → ℝ}
    (H : ∀ p ∈ A, g₀ p≤g₁ p ∧ g₁ p<1) :
    euler g₁ A ≤ euler g₀ A := by
  induction A with
  | nil => simp [euler]
  | cons p A ih =>
    have Hp := H p List.mem_cons_self
    have Ha a (ha : a∈A) := H a (List.mem_cons_of_mem p ha)
    change (1-g₁ p)*euler g₁ A ≤ (1-g₀ p)*euler g₀ A
    exact mul_le_mul (sub_le_sub_left Hp.1 _) (ih Ha)
      (euler_pos_of_lt_one g₁ (fun a ha=>(Ha a ha).2)).le (by linarith [Hp.1,Hp.2])

/-- The normalized transition depends only on the removed prefix,
including the selected label. Later low-degree primes cancel exactly. -/
theorem weight_prefix (g : α → ℝ) (H T : List α) (p : α)
    (HT : ∀ q ∈ T, g q<1) :
    g p*(euler g T/euler g (H++p::T)) = g p/euler g (H++[p]) := by
  have e := euler_pos_of_lt_one g HT
  rw [show H++p::T=(H++[p])++T by simp,euler_append]
  rw [mul_comm (euler g (H++[p])) (euler g T),div_mul_eq_div_div,div_self e.ne',one_div]
  exact (div_eq_mul_inv _ _).symm

/-- Inserting or dropping later labels does not affect high-step domination.
The removed prefix must contain the same labels, in the same order. -/
theorem selected_weight_mono (g₀ g₁ : α → ℝ) (H T₀ T₁ : List α) (p : α)
    (Hcompare : ∀ q ∈ H++[p], g₀ q≤g₁ q ∧ g₁ q<1)
    (p0 : 0≤g₀ p)
    (T0 : ∀ q ∈ T₀, g₀ q<1) (T1 : ∀ q ∈ T₁, g₁ q<1) :
    g₀ p*(euler g₀ T₀/euler g₀ (H++p::T₀)) ≤
      g₁ p*(euler g₁ T₁/euler g₁ (H++p::T₁)) := by
  rw [weight_prefix g₀ H T₀ p T0,weight_prefix g₁ H T₁ p T1]
  have E := euler_pos_of_lt_one g₁ (fun q hq=>(Hcompare q hq).2)
  have Le := euler_mono Hcompare
  have pp : p ∈ H++[p] := by simp
  exact (div_le_div_of_nonneg_left p0 E Le).trans
    (div_le_div_of_nonneg_right (Hcompare p pp).1 E.le)

end
end SuperPolyChar2.Part55OrdinaryRIWeightDomination

#print axioms SuperPolyChar2.Part55OrdinaryRIWeightDomination.selected_weight_mono
