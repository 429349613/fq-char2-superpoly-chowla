import SuperPolyChar2.Part44v5FieldLocalPair
import SuperPolyChar2.Part44v6FieldCleanup

/-! # Exponential signed moments of retained slopes over every finite even field -/
namespace SuperPolyChar2.Part44v
open Finset Filter Polynomial Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part32a Part37k Part39a Part39j Part42m Part42k Part42y Part42v
open scoped Classical Topology
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance scheduledEvenMonics (n : ℕ) : Fintype (MonicDegK K n) := fintypeMonicDegK K n

private theorem retained_by_cells (f : K[X]→ℤ) (S : ℕ) (hS : 40000≤S) {C u : ℝ}
    (hC : 0<C) (hu : 0<u)
    (localBound : ∀ᶠ n : ℕ in atTop, ∀ A B r d m t : ℕ, A+B≤n → n≤A+B+1 →
      4*B+1000*r≤n → 20000*r≤n → n≤2*S*r → A+r≤2*d+1 → WideGeometry A B r d m t →
      ∀ h : K[X], h.natDegree≤n →
      ((A+r=2*d+1 ∧ h.natDegree<A+B) ∨ (A+r=2*d ∧ h.Monic ∧ h.natDegree=A+B+1)) →
      ∀ (b c : MonicDegK K B), RetainedPair h ![b,c] r → ∀ i : Axis K r, ¬i.1∣b.1*c.1 →
      c.1*axisD i.1 (b.1*h)+b.1*axisD i.1 (c.1*h)≠0 →
      markedPair (A:=A) t f h i b c ≤ C*(n:ℝ)^3*(qK K:ℝ)^(-u*n)) : RetainedWide f S := by
  refine ⟨C,u,hC,hu,3,?_⟩
  filter_upwards [localBound,eventually_ge_atTop (2*S)] with n H hn A B _hB hlo hhi hgap hw h hh p r t b c _hbc hb hc i hunit hdet
  let d := (A+r)/2
  let m := A-d
  let bs : Fin 2→MonicDegK K B := ![b,c]
  obtain ⟨hr,hmod,hlin,hsmall,hspare⟩ := Part42f.radius_spec p hS hn hgap
  change 1≤r at hr
  change r%2=p%2 at hmod
  change n≤2*S*r at hlin
  change 20000*r≤n at hsmall
  change 4*B+1000*r≤n at hspare
  have Jle : n/(2*S)≤r := Nat.div_le_of_le_mul (by simpa only [Nat.mul_comm r (2*S)] using hlin)
  have hkeep (j : Fin 2) : ¬exceptSlope h (n/(2*S)) (bs j).1 := by
    fin_cases j
    · exact hb
    · exact hc
  obtain ⟨v⟩ := retained_at_radius h bs Jle hkeep
  have G : WideGeometry A B r d m t := wide_geometry_data hr hsmall hhi hlo hspare hw
  obtain ⟨_,dh,hpar⟩ := field_height_parity hh hmod
  have hcase : (A+r=2*d+1 ∧ h.natDegree<A+B) ∨ (A+r=2*d ∧ h.Monic ∧ h.natDegree=A+B+1) := by
    rcases hpar with ⟨hl,ho⟩|⟨hm,he,ho⟩
    · exact Or.inl ⟨by dsimp [d];omega,hl⟩
    · exact Or.inr ⟨by dsimp [d];omega,hm,he⟩
  exact H A B r d m t hlo hhi hspare hsmall hlin (by dsimp [d];omega) G h dh hcase b c v i hunit hdet

/-- The signed two-prime marked moment of the true Möbius rows is
exponentially small, uniformly over the retained original slopes. -/
theorem retained_wide_mobius (S : ℕ) (hS : 40000≤S) : RetainedWide (muK (K:=K)) S := by
  obtain ⟨a,ha,H⟩ := signed_error_eventually (K:=K) S hS
  apply retained_by_cells _ S hS (C:=100) (by norm_num) ha
  filter_upwards [H] with n H A B r d m t hlo hhi hg hsmall hlin hpar N h dh hc b c v i hu hd
  have hr := N.axisPos
  have hs := N.split
  have hT := N.squareFit
  have he := field_mobius_at_axis b c N v hc dh hu hd
  exact he.trans (H A B d r t (4*r) (r+3*B+n) hlo hhi (by omega) (by omega) (by omega)
    hpar hlin (by omega) (by omega) le_rfl)

/-- The same actual marked estimate holds for the true Liouville rows.
The square-divisor cutoff is linear in the prime-axis radius. -/
theorem retained_wide_liouville (S : ℕ) (hS : 40000≤S) : RetainedWide (lambdaK (K:=K)) S := by
  obtain ⟨a,ha,H⟩ := lambda_signed_error_eventually (K:=K) S hS
  apply retained_by_cells _ S hS (C:=500) (by norm_num) ha
  filter_upwards [H] with n H A B r d m t hlo hhi hg hsmall hlin hpar N h dh hc b c v i hu hd
  have hr := N.axisPos
  have hs := N.split
  have hT := N.squareFit
  obtain ⟨hm,hir,dπ⟩ := mem_monicIrredFinsetK_iff.mp i.2
  have he := Part44w.retained_lambda_moment (j:=r/100000) v N.geom hm hir dπ (by omega) (by omega) hs
    N.axisFit N.markFit N.squareFit hc dh hu hd (by omega)
  dsimp only at he
  simp only [← pair_weight,Matrix.cons_val_zero,Matrix.cons_val_one] at he
  have he' := H A B d r t (r+3*B+n) hlo hhi (by omega) (by omega) (by omega) hpar hlin
    (by omega) le_rfl (by omega)
  change |wAvg (fun x : MonicDegK K A => (primeWitness t i.1 b.1 h (axisD i.1 x.1)*
    primeWitness t i.1 c.1 h (axisD i.1 x.1))*((lambdaK (b.1*x.1+h):ℝ)*(lambdaK (c.1*x.1+h):ℝ)))| ≤ _
  apply he.trans
  simpa only [sq] using he'

end SuperPolyChar2.Part44v
