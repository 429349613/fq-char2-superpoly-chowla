import SuperPolyChar2.Part54CStripFourier
import SuperPolyChar2.Part56KloostermanCRT

/-! # Laurent phase instantiation of the finite completion identity -/
namespace SuperPolyChar2.Part54CBinaryFourier
open Finset Polynomial Part53FiniteGaussBinary
open scoped Classical BigOperators

noncomputable def phaseR {m : F[X]} (x : AdjoinRoot m) : ℝ := (phase x : ℝ)

theorem phaseR_add {m : F[X]} (hm : m.Monic) (x y : AdjoinRoot m) :
    phaseR (x+y) = phaseR x * phaseR y := by
  unfold phaseR
  exact_mod_cast phase_add hm x y

theorem phaseR_orth {m : F[X]} [Fintype (AdjoinRoot m)] (hm : m.Monic)
    (hp : 0 < m.natDegree) (x : AdjoinRoot m) :
    (∑ k : AdjoinRoot m, phaseR (k*x)) =
      if x=0 then (Fintype.card (AdjoinRoot m) : ℝ) else 0 := by
  by_cases hx : x=0
  · subst x
    simp [phaseR,phase_zero hm]
  · obtain ⟨v,hv⟩ := phase_detect hm hp x hx
    have Hv : phaseR (v*x) = -1 := by
      unfold phaseR
      exact_mod_cast hv
    have E := Equiv.sum_comp (Equiv.addRight v) (fun k : AdjoinRoot m => phaseR (k*x))
    change (∑ k : AdjoinRoot m, phaseR ((k+v)*x)) = _ at E
    simp_rw [add_mul,phaseR_add hm,Hv,mul_neg_one,Finset.sum_neg_distrib] at E
    rw [ite_eq_right hx]
    linarith

theorem complete_eq {m : F[X]} [Fintype (AdjoinRoot m)ˣ] (u : (AdjoinRoot m)ˣ)
    (k l : AdjoinRoot m) :
    Part54CStripFourier.complete phaseR u k l =
      (Part56KloostermanCRT.complete phase k (l*(u:AdjoinRoot m)) : ℝ) := by
  unfold Part54CStripFourier.complete Part56KloostermanCRT.complete
  push_cast
  apply sum_congr rfl
  intro v _
  simp only [phaseR,mul_assoc]

theorem actual_completion {m : F[X]} [Fintype (AdjoinRoot m)]
    [Fintype (AdjoinRoot m)ˣ] (hm : m.Monic) (hp : 0 < m.natDegree)
    (c : (AdjoinRoot m)ˣ) (f g : AdjoinRoot m → ℝ) :
    (∑ u : (AdjoinRoot m)ˣ, f (u:AdjoinRoot m)*g (↑(c*u⁻¹):AdjoinRoot m)) =
      (∑ k : AdjoinRoot m, ∑ l : AdjoinRoot m,
        Part54CStripFourier.transform phaseR f k * Part54CStripFourier.transform phaseR g l *
          (Part56KloostermanCRT.complete phase k (l*(c:AdjoinRoot m)) : ℝ)) /
        (Fintype.card (AdjoinRoot m):ℝ)^2 := by
  have two : (2 : AdjoinRoot m)=0 := by
    have E := congrArg (algebraMap F (AdjoinRoot m)) (show (2:F)=0 by decide)
    simpa only [map_ofNat,map_zero] using E
  simpa only [complete_eq] using
    Part54CStripFourier.completion phaseR f g c two (phaseR_add hm) (phaseR_orth hm hp)

end SuperPolyChar2.Part54CBinaryFourier
#print axioms SuperPolyChar2.Part54CBinaryFourier.phaseR_orth
#print axioms SuperPolyChar2.Part54CBinaryFourier.actual_completion
