import SuperPolyChar2.Part64Trace
import SuperPolyChar2.Part63HayesWildDictionary
import SuperPolyChar2.Part53RaySeries

/-! Native depth-one Hayes labels are precisely the additive next
coefficient. The finite quotient coordinate is unchanged. -/
namespace SuperPolyChar2.Part64
open Polynomial Char2Chowla.Part27a1 Part53HayesUnits Part53RaySeries Part63
open scoped Classical
noncomputable section
variable {K : Type*} [Field K]

/-- The depth-one 1-unit with nonconstant coordinate a. -/
def traceUnit (a : K) : oneUnits (K := K) 1 :=
  (wildTopEquiv K 1).symm (fun _ => a)

private theorem traceUnit_bijective :
    Function.Bijective (traceUnit (K:=K)) := by
  constructor
  · intro a b h
    have e := congrArg (fun u => wildTopEquiv K 1 u 0) h
    simpa [traceUnit] using e
  · intro u
    refine ⟨wildTopEquiv K 1 u 0, ?_⟩
    apply (wildTopEquiv K 1).injective
    ext i
    rw [traceUnit, Equiv.apply_symm_apply, Subsingleton.elim i 0]

theorem reverse_coeff_one_eq_trace (F : K[X]) : F.reverse.coeff 1 = coeffTrace F := by
  rw [coeff_reverse]
  by_cases hp : 0 < F.natDegree
  · rw [revAt_le hp, coeffTrace_eq_coeff hp]
  · have hz : F.natDegree=0 := by omega
    rw [revAt_eq_self_of_lt (by omega : F.natDegree<1),
      coeff_eq_zero_of_natDegree_lt (by omega : F.natDegree<1)]
    simp [coeffTrace, nextCoeff, hz]

theorem reverseUnit_one_eq_traceUnit {F : K[X]} (hf : F.Monic) :
    reverseUnit 1 hf = traceUnit (coeffTrace F) := by
  apply (wildTopEquiv K 1).injective
  funext i
  rw [traceUnit, Equiv.apply_symm_apply]
  change wildDigits (((reverseUnit 1 hf).val : (Trunc K 1)ˣ) : Trunc K 1) i.succ = _
  rw [reverseUnit_coe, wildDigits_mk]
  have hi : i.succ.val=1 := by have := i.isLt; simp only [Fin.val_succ]; omega
  rw [hi, reverse_coeff_one_eq_trace]

@[simp] theorem traceUnit_add (a b : K) :
    traceUnit (a+b) = traceUnit a * traceUnit b := by
  have ma : (X+C a).Monic := monic_X_add_C a
  have mb : (X+C b).Monic := monic_X_add_C b
  have ha : coeffTrace (X+C a) = a := nextCoeff_X_add_C a
  have hb : coeffTrace (X+C b) = b := nextCoeff_X_add_C b
  have e := reverseUnit_mul 1 ma mb
  simpa only [reverseUnit_one_eq_traceUnit, coeffTrace_mul ma mb, ha, hb] using e

@[simp] theorem traceUnit_zero : traceUnit (0:K) = 1 := by
  have e : traceUnit (0:K)*traceUnit (0:K) = traceUnit (0:K)*1 := by
    rw [← traceUnit_add, zero_add, mul_one]
  exact mul_left_cancel e

/-- Every character at depth one is an ordinary additive character
after transport across this multiplicative presentation of (K,+). -/
def traceUnitEquiv (K : Type*) [Field K] : Multiplicative K ≃* oneUnits (K:=K) 1 where
  toEquiv := Equiv.ofBijective (fun a : Multiplicative K => traceUnit (K:=K) (Multiplicative.toAdd a))
    (traceUnit_bijective (K:=K))
  map_mul' a b := traceUnit_add (K:=K) (Multiplicative.toAdd a) (Multiplicative.toAdd b)

@[simp] theorem traceUnitEquiv_apply (a : K) :
    traceUnitEquiv K (Multiplicative.ofAdd a) = traceUnit a := rfl

@[simp] theorem traceUnitEquiv_symm_apply (a : K) :
    (traceUnitEquiv K).symm (traceUnit a) = Multiplicative.ofAdd a :=
  (traceUnitEquiv K).symm_apply_apply _

/-- Product of a finite character (on the actual residue units) and
an additive depth-one character. -/
def jointTraceChar {M : K[X]} (χ : (AdjoinRoot M)ˣ →* ℂ)
    (ψ : Multiplicative K →* ℂ) : Ray M 1 →* ℂ :=
  χ.comp (MonoidHom.fst _ _) *
    (ψ.comp (traceUnitEquiv K).symm.toMonoidHom).comp (MonoidHom.snd _ _)

theorem jointTraceChar_apply {M : K[X]} (χ : (AdjoinRoot M)ˣ →* ℂ)
    (ψ : Multiplicative K →* ℂ) (u : (AdjoinRoot M)ˣ) (a : K) :
    jointTraceChar χ ψ (u,traceUnit a) = χ u * ψ (Multiplicative.ofAdd a) := by
  simp [jointTraceChar]

theorem jointTraceChar_split {M : K[X]} (θ : Ray M 1 →* ℂ) :
    ∃ χ : (AdjoinRoot M)ˣ →* ℂ, ∃ ψ : Multiplicative K →* ℂ,
      θ = jointTraceChar χ ψ := by
  refine ⟨θ.comp (MonoidHom.inl _ _),
    (θ.comp (MonoidHom.inr _ _)).comp (traceUnitEquiv K).toMonoidHom, ?_⟩
  ext x
  obtain ⟨a,ha⟩ := traceUnit_bijective.surjective x.2
  obtain ⟨u,v⟩ := x
  dsimp at ha
  subst v
  rw [jointTraceChar_apply]
  change θ (u, traceUnit a) = θ (u,1)*θ (1,traceUnit a)
  rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul]

/-- Exact physical cylinder predicate, for a genuine reduced residue. -/
theorem trace_ray_point_iff [Fintype K] {M A : K[X]} (ha : IsCoprime A M)
    {n : ℕ} (P : MonicDegK K n) (a : K) :
    point M 1 n P = some (((Part46l4.unit_mk_iff M A).mpr ha).unit,traceUnit a) ↔
      M ∣ P.val-A ∧ coeffTrace P.val=a := by
  let hA := (Part46l4.unit_mk_iff M A).mpr ha
  by_cases hx : IsUnit (AdjoinRoot.mk M P.val)
  · have hu : hx.unit = hA.unit ↔ M ∣ P.val-A := by
      constructor
      · intro e
        exact AdjoinRoot.mk_eq_mk.mp (by rw [← hx.unit_spec, ← hA.unit_spec, e])
      · intro e
        exact Units.ext (by rw [hx.unit_spec,hA.unit_spec]; exact AdjoinRoot.mk_eq_mk.mpr e)
    simp only [point, dite_eq_left hx, Option.some.injEq, Prod.mk.injEq,
      reverseUnit_one_eq_traceUnit]
    exact and_congr hu traceUnit_bijective.injective.eq_iff
  · simp only [point, dite_eq_right hx, reduceCtorEq, false_iff]
    exact fun he => hx ((AdjoinRoot.mk_eq_mk.mpr he.1).symm ▸ hA)

end
end SuperPolyChar2.Part64

#print axioms SuperPolyChar2.Part64.reverse_coeff_one_eq_trace
#print axioms SuperPolyChar2.Part64.reverseUnit_one_eq_traceUnit
#print axioms SuperPolyChar2.Part64.traceUnitEquiv
#print axioms SuperPolyChar2.Part64.jointTraceChar_apply
#print axioms SuperPolyChar2.Part64.jointTraceChar_split
#print axioms SuperPolyChar2.Part64.trace_ray_point_iff
