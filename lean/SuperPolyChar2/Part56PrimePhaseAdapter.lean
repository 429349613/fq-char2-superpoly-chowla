import SuperPolyChar2.Part56KloostermanCRT
import SuperPolyChar2.Part56KloostermanCurve

/-! # Laurent phase on a prime residue field is a trace character -/
namespace SuperPolyChar2.Part56PrimePhaseAdapter
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part25d1 Char2Chowla.Part1
open Part53FiniteGaussBinary (phase phase_mk phase_add phase_detect)
open scoped Classical
noncomputable section
set_option maxHeartbeats 850000

private theorem binary (x : ZMod 2) : x=0 ∨ x=1 := by decide +revert

private theorem walsh_inj : Function.Injective walshSign := by
  intro a b h
  rcases binary a with rfl|rfl <;> rcases binary b with rfl|rfl
  · rfl
  · norm_num [walshSign] at h
  · norm_num [walshSign] at h
  · rfl

private theorem walsh_eq_sign (x : ZMod 2) : walshSign x = (signZ2 x:ℝ) := by
  rcases binary x with rfl|rfl <;> norm_num [walshSign,signZ2_zero,signZ2_one]

section Trace
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

private def traceTimes (c : K) : K →+ ZMod 2 where
  toFun x := trK (c*x)
  map_zero' := by rw [mul_zero,map_zero]
  map_add' x y := by rw [mul_add,map_add]

private theorem traceTimes_injective : Function.Injective (traceTimes (K:=K)) := by
  intro c d h
  by_contra ne
  obtain ⟨u,hu⟩ := trK_ne_zero (K:=K)
  let v := u/(c-d)
  have he (x : K) : trK (c*x)=trK (d*x) := congrArg (fun f : K →+ ZMod 2 => f x) h
  have hv : (c-d)*v=u := mul_div_cancel₀ _ (sub_ne_zero.mpr ne)
  apply hu
  rw [←hv,sub_mul,map_sub,he,sub_self]

/-- Every additive binary functional on the finite field is multiplication
by a uniquely determined trace coefficient. -/
theorem trace_representation (f : K →+ ZMod 2) :
    ∃ c : K, ∀ x, f x=trK (c*x) := by
  let _ : Algebra (ZMod 2) K := ZMod.algebra K 2
  let b := Module.finBasis (ZMod 2) K
  let a (c : K) (i : Fin (Module.finrank (ZMod 2) K)) := (traceTimes c) (b i)
  have inj : Function.Injective a := by
    intro c d e
    have E : (traceTimes c).toZModLinearMap 2 = (traceTimes d).toZModLinearMap 2 :=
      b.ext (congrFun e)
    apply traceTimes_injective
    ext x
    exact congrArg (fun f : K →ₗ[ZMod 2] ZMod 2 => f x) E
  have sur : Function.Surjective a :=
    ((Fintype.bijective_iff_injective_and_card a).mpr
      ⟨inj,Fintype.card_congr b.equivFun.toEquiv⟩).2
  obtain ⟨c,e⟩ := sur (fun i => f (b i))
  have E : (traceTimes c).toZModLinearMap 2=f.toZModLinearMap 2 := b.ext (congrFun e)
  exact ⟨c,fun x => (congrArg (fun g : K →ₗ[ZMod 2] ZMod 2 => g x) E).symm⟩

/-- Complete sums over field units and over nonzero field elements are
the same, after scaling both linear and inverse coefficients. -/
theorem complete_trace (c a b : K) [Fintype Kˣ] :
    Part56KloostermanCRT.complete (fun x => (signZ2 (trK (c*x)):ℝ)) a b =
      (Part56KloostermanCurve.kloosterman (c*a) (c*b):ℝ) := by
  let e : Kˣ ≃ {x : K // x≠0} :=
    ⟨fun u => ⟨u.val,Units.ne_zero u⟩,fun x => Units.mk0 x.val x.property,
      fun _ => Units.ext rfl,fun _ => rfl⟩
  unfold Part56KloostermanCRT.complete Part56KloostermanCurve.kloosterman
  rw [Int.cast_sum]
  apply Fintype.sum_equiv e
  intro u
  change (signZ2 (trK (c*(a*(u:K)+b*(↑u⁻¹:K)))):ℝ) =
    (signZ2 (trK ((c*a)*(u:K)+(c*b)/(u:K))):ℝ)
  have H : c*(a*(u:K)+b*(↑u⁻¹:K)) = (c*a)*(u:K)+(c*b)/(u:K) := by
    rw [Units.val_inv_eq_inv_val,div_eq_mul_inv]
    ring
  rw [H]

end Trace

abbrev F := ZMod 2

private theorem phase_is_walsh {P : F[X]} (pm : P.Monic) (x : AdjoinRoot P) :
    ∃ b : F, walshSign b=phase x := by
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective x
  rw [phase_mk pm]
  unfold Part42c.primeSign
  exact ⟨_,rfl⟩

private def phaseBit {P : F[X]} (pm : P.Monic) : AdjoinRoot P →+ F where
  toFun x := Classical.choose (phase_is_walsh pm x)
  map_zero' := walsh_inj ((Classical.choose_spec (phase_is_walsh pm 0)).trans
    ((Part53FiniteGaussBinary.phase_zero pm).trans walshSign_zero.symm))
  map_add' x y := by
    apply walsh_inj
    rw [Classical.choose_spec (phase_is_walsh pm (x+y)),walshSign_add,
      Classical.choose_spec (phase_is_walsh pm x),Classical.choose_spec (phase_is_walsh pm y),
      phase_add pm]

/-- The actual Laurent phase on a prime quotient is a nontrivial
trace character; the scale is nonzero, not a normalization assumption. -/
theorem prime_phase_trace {P : F[X]} (pm : P.Monic) (pos : 0<P.natDegree)
    [Fact (Irreducible P)] [Fintype (AdjoinRoot P)] [CharP (AdjoinRoot P) 2] :
    ∃ c : AdjoinRoot P, c≠0 ∧ ∀ x, phase x=(signZ2 (trK (c*x)):ℝ) := by
  obtain ⟨c,e⟩ := trace_representation (phaseBit pm)
  have Eq (x : AdjoinRoot P) : phase x=(signZ2 (trK (c*x)):ℝ) := by
    rw [←e x,←walsh_eq_sign]
    exact (Classical.choose_spec (phase_is_walsh pm x)).symm
  refine ⟨c,?_,Eq⟩
  intro cz
  obtain ⟨z,hz⟩ := phase_detect pm pos (1:AdjoinRoot P) one_ne_zero
  have h := Eq (z*1)
  rw [hz,cz,zero_mul,map_zero,signZ2_zero] at h
  norm_num at h

/-- Concrete local CRT factor: the scale c is independent of a and b.
This is a change of phase and index; it makes no square-root claim. -/
theorem prime_complete_as_kloosterman {P : F[X]} (pm : P.Monic) (pos : 0<P.natDegree)
    [Fact (Irreducible P)] [Fintype (AdjoinRoot P)] [CharP (AdjoinRoot P) 2]
    [Fintype (AdjoinRoot P)ˣ] :
    ∃ c : AdjoinRoot P, c≠0 ∧ ∀ a b,
      Part56KloostermanCRT.complete (phase (m:=P)) a b =
        (Part56KloostermanCurve.kloosterman (c*a) (c*b):ℝ) := by
  obtain ⟨c,cn,E⟩ := prime_phase_trace pm pos
  refine ⟨c,cn,fun a b => ?_⟩
  rw [show phase (m:=P) = (fun x => (signZ2 (trK (c*x)):ℝ)) from funext E]
  exact complete_trace c a b

/-- A finite-field bound, when available independently, applies to the
actual Laurent complete sum at a prime modulus. No imported Hasse theorem
or extra axiom is used here. -/
theorem prime_complete_bound_of_field_bound {P : F[X]} (pm : P.Monic) (pos : 0<P.natDegree)
    [Fact (Irreducible P)] [Fintype (AdjoinRoot P)] [CharP (AdjoinRoot P) 2]
    [Fintype (AdjoinRoot P)ˣ]
    (bound : ∀ a b : AdjoinRoot P, a≠0 → b≠0 →
      |(Part56KloostermanCurve.kloosterman a b:ℝ)|≤2*Real.sqrt (Fintype.card (AdjoinRoot P):ℝ))
    {a b : AdjoinRoot P} (ha : a≠0) (hb : b≠0) :
    |Part56KloostermanCRT.complete (phase (m:=P)) a b|≤
      2*Real.sqrt (Fintype.card (AdjoinRoot P):ℝ) := by
  obtain ⟨c,cn,E⟩ := prime_complete_as_kloosterman pm pos
  rw [E]
  exact bound _ _ (mul_ne_zero cn ha) (mul_ne_zero cn hb)

end
end SuperPolyChar2.Part56PrimePhaseAdapter
#print axioms SuperPolyChar2.Part56PrimePhaseAdapter.trace_representation
#print axioms SuperPolyChar2.Part56PrimePhaseAdapter.prime_phase_trace
#print axioms SuperPolyChar2.Part56PrimePhaseAdapter.prime_complete_as_kloosterman

#print axioms SuperPolyChar2.Part56PrimePhaseAdapter.prime_complete_bound_of_field_bound
