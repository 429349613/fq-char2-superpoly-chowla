import SuperPolyChar2.Part52TypeIICharacter
import SuperPolyChar2.Part52DyadicBrackets
import SuperPolyChar2.Part45ahThirdEndpoints

/-! # A finite dyadic output sieve on a complex-weight Type II sum -/
namespace SuperPolyChar2.Part52DyadicTypeII

open Polynomial Finset Part39s Part52LocalDensity
open Part52DyadicCoefficients Part52DyadicBrackets
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK

noncomputable def activeSubsets (h : K[X]) (z k : ℕ) : Finset (Finset K[X]) :=
  (densityPrimes h z).powerset.filter (fun s => coeff h z (deep k) s ≠ 0)

noncomputable def upperBilinear (f : K[X]→ℤ) (h : K[X])
    (A B z k : ℕ) (α β : K[X]→ℂ) : ℂ :=
  complexAvg (fun a : MonicDegK K A => α a.1 * complexAvg (fun b : MonicDegK K B =>
    β b.1 * ((f (b.1*a.1+h) : ℝ):ℂ) * (actual h z (deep k) (b.1*a.1+h):ℂ)))

private theorem avg_mul {ι : Type*} [Fintype ι] (a : ℂ) (f : ι→ℂ) :
    complexAvg (fun i => a * f i) = a * complexAvg f := by
  simp only [complexAvg, ←mul_sum, mul_div_assoc]

private theorem avg_finsum {ι J : Type*} [Fintype ι] (s : Finset J) (f : J→ι→ℂ) :
    complexAvg (fun i => ∑ j∈s, f j i) = ∑ j∈s, complexAvg (f j) := by
  unfold complexAvg
  rw [sum_comm, sum_div]

omit [CharP K 2] in
/-- The Type II cost is the cardinality of the nonzero sieve support.
Character orthogonality introduces no additional factor. -/
theorem upperBilinear_le (f : K[X]→ℤ) (h : K[X])
    (A B z k : ℕ) (α β : K[X]→ℂ) (ha : ∀ P, ‖α P‖≤1) (hb : ∀ P, ‖β P‖≤1)
    {t : ℝ}
    (bound : ∀ α' β' : K[X]→ℂ, (∀ P, ‖α' P‖≤1) → (∀ P, ‖β' P‖≤1) →
      ‖Part40d.weightedShift f h A B α' β'‖≤t) :
    ‖upperBilinear f h A B z k α β‖ ≤ ((activeSubsets h z k).card:ℝ)*t := by
  let S := activeSubsets h z k
  let m (s : Finset K[X]) := ∏ P∈s,P
  let c (s : Finset K[X]) := coeff h z (deep k) s
  have expansion (G : K[X]) : (actual h z (deep k) G:ℂ) =
      ∑ s∈S, (c s:ℂ)*(if m s∣G then 1 else 0) := by
    dsimp only [S,activeSubsets]
    rw [actual_expansion,Complex.ofReal_sum,sum_filter]
    apply sum_congr rfl
    intro s _
    change ((if m s∣G then c s else 0 : ℝ):ℂ) =
      if c s ≠ 0 then (c s:ℂ)*(if m s∣G then 1 else 0) else 0
    by_cases hn : c s = 0 <;> by_cases hd : m s∣G <;> simp [hn,hd]
  let U (s : Finset K[X]) := Part52TypeIICharacter.restrictedShift (m:=m s) f h A B α β
  have eq : upperBilinear f h A B z k α β = ∑ s∈S,(c s:ℂ)*U s := by
    unfold upperBilinear U Part52TypeIICharacter.restrictedShift
    simp_rw [←avg_mul, ←avg_finsum]
    apply congrArg complexAvg
    funext a
    apply congrArg complexAvg
    funext b
    rw [expansion,mul_sum,mul_sum]
    apply sum_congr rfl
    intro s _
    ring
  rw [eq]
  calc
    _ ≤ ∑ s∈S, ‖(c s:ℂ)*U s‖ := norm_sum_le _ _
    _ ≤ ∑ _s∈S, t := by
      apply sum_le_sum
      intro s hs
      obtain ⟨hsub,hne⟩ := mem_filter.mp hs
      have hm := supported_modulus (mem_powerset.mp hsub) (fun _ _ => le_rfl)
        (show c s ≠ 0 from hne)
      let := Part46l4.residueFintype hm.1
      let := Fintype.ofFinite (MulChar (AdjoinRoot (m s)) ℂ)
      have cop : IsCoprime (-h) (m s) := by
        obtain ⟨a,b,hb⟩ := hm.2.2.1
        exact ⟨-a,b,by simpa only [neg_mul_neg] using hb⟩
      have u : ‖U s‖ ≤ t := Part52TypeIICharacter.restrictedShift_le f cop A B α β ha hb bound
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      calc
        _ ≤ 1*t := mul_le_mul (coeff_le_one h z _ _) u (norm_nonneg _) zero_le_one
        _ = t := one_mul t
    _ = _ := by simp [nsmul_eq_mul,S]

omit [CharP K 2] in
/-- At most one coefficient occurs per squarefree monic modulus. -/
theorem support_card_le (h : K[X]) (z k R : ℕ) (support : 4*(k+2)*z≤R) :
    (activeSubsets h z k).card ≤ (R+1)*(qK K)^R := by
  let S := activeSubsets h z k
  let m (s : S) : K[X] := ∏ P∈s.val,P
  have sub (s : S) : s.val ⊆ densityPrimes h z :=
    mem_powerset.mp (mem_filter.mp s.property).1
  have props (s : S) : (m s).Monic ∧ (m s).natDegree≤R := by
    have H := supported_modulus (sub s) (fun _ _ => le_rfl)
      (mem_filter.mp s.property).2
    exact ⟨H.1,H.2.2.2.trans support⟩
  let F (s : S) : Σ d : Fin (R+1), MonicDegK K d.val :=
    ⟨⟨(m s).natDegree, Nat.lt_succ_of_le (props s).2⟩,
      ⟨m s,(props s).1,rfl⟩⟩
  have inj : Function.Injective F := by
    intro a b e
    apply Subtype.ext
    apply modulus_injective_on_density h z (mem_powerset.mpr (sub a)) (mem_powerset.mpr (sub b))
    exact congrArg (fun x : Σ d : Fin (R+1), MonicDegK K d.val => x.2.val) e
  have H := Fintype.card_le_of_injective F inj
  rw [Fintype.card_coe,Fintype.card_sigma] at H
  apply H.trans
  simp_rw [card_monicDegK]
  calc
    _ ≤ ∑ _i : Fin (R+1), (qK K)^R := by
      apply sum_le_sum
      intro i _
      exact Nat.pow_le_pow_right (Fintype.card_pos (α:=K)) (Nat.le_of_lt_succ i.isLt)
    _ = _ := by simp

open Filter
open scoped Topology

omit [CharP K 2] in
/-- The complete dyadic modulus expansion fits the existing gapped
one-third Type II window, with only the size of the modulus support
as a multiplicative cost. -/
theorem upperBilinear_gapThird {f : K[X]→ℤ} (hf : Part45ah.GapThird f) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ A B g : ℕ, A+B=n → 1≤B → 3*B+g=n →
    n.sqrt≤g → ∀ h : K[X], ((h≠0 ∧ h.natDegree<n) ∨ h.natDegree=n+1) →
    ∀ z k R : ℕ, 4*(k+2)*z≤R →
    ∀ α β : K[X]→ℂ, (∀ P, ‖α P‖≤1) → (∀ P, ‖β P‖≤1) →
    ‖upperBilinear f h A B z k α β‖ ≤ ((R+1)*(qK K)^R:ℕ) *
      ((qK K:ℝ)^(-(B:ℝ)/2)+(qK K:ℝ)^(-c*g)) := by
  obtain ⟨c,cp,ev⟩ := hf
  refine ⟨c,cp,?_⟩
  filter_upwards [ev] with n H
  intro A B g hAB hB hgap hsqrt h hh z k R hr α β ha hb
  have J := upperBilinear_le f h A B z k α β ha hb
    (H A B g hAB hB hgap hsqrt h hh)
  have card : ((activeSubsets h z k).card:ℝ) ≤ ((R+1)*(qK K)^R:ℕ) := by
    exact_mod_cast support_card_le h z k R hr
  have qp : 0≤(qK K:ℝ) := Nat.cast_nonneg _
  exact J.trans (mul_le_mul_of_nonneg_right card
    (add_nonneg (Real.rpow_nonneg qp _) (Real.rpow_nonneg qp _)))

end SuperPolyChar2.Part52DyadicTypeII
#print axioms SuperPolyChar2.Part52DyadicTypeII.upperBilinear_le

#print axioms SuperPolyChar2.Part52DyadicTypeII.support_card_le

#print axioms SuperPolyChar2.Part52DyadicTypeII.upperBilinear_gapThird

