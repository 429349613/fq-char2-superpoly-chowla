import SuperPolyChar2.Part55OrdinaryRIFirstChoice

/-! # Exact telescoping of the terminal failure source -/
namespace SuperPolyChar2.Part55OrdinaryRIFailureTelescope
open Part55OrdinaryRosserMass Part55OrdinaryRINormalized Part55OrdinaryRIFirstChoice
open scoped Classical
noncomputable section

variable {α : Type*}

theorem failure_numerator (g : α → ℝ) (pred : α → Prop) (H T : List α)
    (yes : ∀ p∈H, pred p) (no : ∀ p∈T, ¬pred p) :
    suffixSum (fun p Q => if pred p then g p*euler g Q else 0) (H++T) =
      euler g T-euler g (H++T) := by
  have tail_zero : suffixSum (fun p Q => if pred p then g p*euler g Q else 0) T=0 := by
    induction T with
    | nil => rfl
    | cons p T ih =>
      rw [suffixSum,ite_eq_right (no p List.mem_cons_self),
        ih (fun q hq=>no q (List.mem_cons_of_mem p hq)),zero_add]
  induction H with
  | nil => simpa only [List.nil_append,sub_self] using tail_zero
  | cons p H ih =>
    rw [List.cons_append,suffixSum,ite_eq_left (yes p List.mem_cons_self),
      ih (fun q hq=>yes q (List.mem_cons_of_mem p hq))]
    change g p*euler g (H++T)+(euler g T-euler g (H++T)) =
      euler g T-(1-g p)*euler g (H++T)
    ring

theorem failure_weighted (g : α → ℝ) (pred : α → Prop) (H T : List α)
    (yes : ∀ p∈H, pred p) (no : ∀ p∈T, ¬pred p)
    (hg : ∀ p∈H++T, g p<1) :
    suffixSum (fun p Q => if pred p then g p*euler g Q else 0) (H++T) /
      euler g (H++T) = euler g T/euler g (H++T)-1 := by
  rw [failure_numerator g pred H T yes no,sub_div,
    div_self (euler_pos_of_lt_one g hg).ne']

end
end SuperPolyChar2.Part55OrdinaryRIFailureTelescope

#print axioms SuperPolyChar2.Part55OrdinaryRIFailureTelescope.failure_weighted
