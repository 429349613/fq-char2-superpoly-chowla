import SuperPolyChar2.Part56StepanovBranchVanishing
import SuperPolyChar2.Part56StepanovAuxEvaluation

/-! # Actual auxiliary norm divisibility on both specialized branches -/
namespace SuperPolyChar2.Part56StepanovLocalAssembly

open Polynomial Part56StepanovRows Part56StepanovLinearSystem
open Part56StepanovBranchVanishing Part56StepanovAuxClearing Part56StepanovAuxEvaluation
open Part56StepanovNorm Char2Chowla.Part56StepanovASJet
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable def taylor (u : K) : K[X] →+* PowerSeries K :=
  Polynomial.coeToPowerSeries.ringHom.comp (Polynomial.algEquivAevalXAddC u).toRingHom

omit [Fintype K] [CharP K 2] in
@[simp] theorem taylor_C (u b : K) : taylor u (C b)=PowerSeries.C b := by
  simp [taylor,Polynomial.algEquivAevalXAddC_apply]

omit [Fintype K] [CharP K 2] in
@[simp] theorem taylor_X (u : K) : taylor u (X:K[X])=PowerSeries.C u+PowerSeries.X := by
  simp [taylor,Polynomial.algEquivAevalXAddC_apply,add_comm]

/-- Exact root-divisibility of the cleared norm for the same λ used
in the global degree/nonvanishing theorem. The only local phase
inputs are its Taylor normalization and its cleared series relation. -/
theorem norm_taylor_dvd (a b c e u z : K) (f : PowerSeries K) (A B D r : ℕ)
    (w : UnknownIndex A B→K)
    (hq : Fintype.card K=2^(r+1)) (hD : D≤2^(r+1))
    (hu : (denominator K).eval u≠0)
    (h0 : (clearedPhase a b c e).eval u=(denominator K).eval u*PowerSeries.coeff 0 f)
    (hz : z^2+z=PowerSeries.coeff 0 f)
    (hj : ∀ v : ℕ, 0<v →
      (denominator K).eval u ^ (2*v) * PowerSeries.coeff v f =
        (clearedF a b c v).eval u)
    (hphase : taylor u (denominator K)*f=taylor u (clearedPhase a b c e))
    (rows : ∀ (m : Fin D) (tag : Fin 2),
      (∑ t : UnknownIndex A B, C (w t) *
        clearedRow a b c e m.val t.1.val t.2.1.val t.2.2.1 t.2.2.2 tag)=0) :
    let U := clearedPhase a b c e
    let W := rawAux U (denominator K) r w
    PowerSeries.X^(2*D) ∣ taylor u (clearedNorm U (denominator K) W.1 W.2) := by
  let _ : CharP (PowerSeries K) 2 := charP_of_injective_ringHom (f:=PowerSeries.C) PowerSeries.C_injective 2
  let U := clearedPhase a b c e
  let φ := taylor u
  let y := lift f z
  let W := rawAux U (denominator K) r w
  change PowerSeries.X^(2*D) ∣ φ (clearedNorm U (denominator K) W.1 W.2)
  have hy : φ (denominator K)*(y^2+y)=φ U := by
    rw [show y^2+y=f from lift_sq_add f z hz]
    exact hphase
  have fix (v : K) : (φ (C v))^(2^(r+1))=φ (C v) := by
    rw [←map_pow φ,←map_pow C,←hq,FiniteField.pow_card]
  have branch (v : K) : branchSum φ (lift f v) r w =
      branch_auxiliary A B w (PowerSeries.C u+PowerSeries.X) (lift f v) (2^(r+1)) := by
    unfold branchSum branch_auxiliary
    simp only [φ,taylor_C,taylor_X,mul_assoc]
  have zero_order (v : K) (hv : v^2+v=PowerSeries.coeff 0 f) :
      PowerSeries.X^D ∣ branchSum φ (lift f v) r w := by
    rw [branch,PowerSeries.X_pow_dvd_iff]
    intro m hm
    exact branch_auxiliary_coeff_zero a b c e u v f A B D (r+1) w hq hu h0 hv hj
      rows ⟨m,hm⟩ (lt_of_lt_of_le hm hD)
  apply eval_aux_norm_dvd_of_branches φ U _ y PowerSeries.X D r hy w fix
  · exact zero_order z hz
  · have hz' : (z+1)^2+(z+1)=PowerSeries.coeff 0 f := by
      linear_combination hz+(CharP.cast_eq_zero K 2)*(z+1)
    rw [show y+1=lift f (z+1) from (lift_branch_conjugate f z).symm]
    exact zero_order _ hz'

end SuperPolyChar2.Part56StepanovLocalAssembly
#print axioms SuperPolyChar2.Part56StepanovLocalAssembly.norm_taylor_dvd