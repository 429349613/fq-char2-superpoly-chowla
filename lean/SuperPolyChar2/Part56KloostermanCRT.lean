import SuperPolyChar2.Part53GaussShell

/-! # CRT for the squarefree-modulus Kloosterman route (no ramified analysis) -/
namespace SuperPolyChar2.Part56KloostermanCRT
open Finset Polynomial Part53GaussShell
open Part53FiniteGaussBinary (phase)
open scoped Classical
noncomputable section

/-- Complete sum over invertible residues. The phase takes values in
an arbitrary commutative semiring. -/
def complete {R V : Type*} [CommRing R] [CommSemiring V] [Fintype Rˣ]
    (phase : R→V) (a b : R) : V :=
  ∑ u : Rˣ, phase (a*(u:R)+b*(↑u⁻¹:R))

private def pairUnits {S T : Type*} [CommRing S] [CommRing T] :
    (S×T)ˣ ≃ Sˣ×Tˣ where
  toFun u := (Units.map (MonoidHom.fst S T) u,Units.map (MonoidHom.snd S T) u)
  invFun u := ⟨(u.1,u.2),(↑u.1⁻¹,↑u.2⁻¹),by simp,by simp⟩
  left_inv u := Units.ext rfl
  right_inv _ := Prod.ext (Units.ext rfl) (Units.ext rfl)

theorem complete_crt {R S T V : Type*} [CommRing R] [CommRing S] [CommRing T]
    [CommSemiring V] [Fintype Rˣ] [Fintype Sˣ] [Fintype Tˣ] (e : R≃+* S×T)
    (p : S→V) (q : T→V) (a b : R) :
    complete (fun x=>(p (e x).1)*(q (e x).2)) a b =
      complete p (e a).1 (e b).1 * complete q (e a).2 (e b).2 := by
  let E := (Units.mapEquiv e.toMulEquiv).toEquiv.trans (pairUnits (S:=S) (T:=T))
  let F (x : Sˣ×Tˣ) : V :=
    p ((e a).1*(x.1:S)+(e b).1*(↑x.1⁻¹:S)) *
      q ((e a).2*(x.2:T)+(e b).2*(↑x.2⁻¹:T))
  unfold complete
  rw [sum_mul]
  simp_rw [mul_sum]
  change _ = ∑ x : Sˣ, ∑ y : Tˣ, F (x,y)
  rw [←Fintype.sum_prod_type F]
  apply Fintype.sum_equiv E
  intro u
  simp only [map_add,map_mul,Prod.fst_add,Prod.snd_add,Prod.fst_mul,Prod.snd_mul]
  rfl

/-- The genuine binary polynomial Laurent phase factors with the
inverse-complement CRT scalings at both coprime factors. -/
theorem binary_complete_crt {A B : F[X]} [Fintype (AdjoinRoot (A*B))ˣ]
    [Fintype (AdjoinRoot A)ˣ] [Fintype (AdjoinRoot B)ˣ]
    (ha : A.Monic) (hb : B.Monic) (cop : IsCoprime A B) {s t : F[X]}
    (bez : s*A+t*B=1) (a b : AdjoinRoot (A*B)) :
    complete (phase (m:=A*B)) a b =
      complete (phase (m:=A)) (AdjoinRoot.mk A t*(crt cop a).1) (AdjoinRoot.mk A t*(crt cop b).1) *
      complete (phase (m:=B)) (AdjoinRoot.mk B s*(crt cop a).2) (AdjoinRoot.mk B s*(crt cop b).2) := by
  calc
    _ = complete (fun x => phase (AdjoinRoot.mk A t*(crt cop x).1) *
        phase (AdjoinRoot.mk B s*(crt cop x).2)) a b := by
      unfold complete
      apply sum_congr rfl
      intro u _
      exact crt_phase ha hb cop bez _
    _ = _ := by
      rw [complete_crt (crt cop) (fun x=>phase (AdjoinRoot.mk A t*x))
        (fun x=>phase (AdjoinRoot.mk B s*x))]
      unfold complete
      simp only [mul_add,mul_assoc]

end
end SuperPolyChar2.Part56KloostermanCRT
#print axioms SuperPolyChar2.Part56KloostermanCRT.complete_crt
#print axioms SuperPolyChar2.Part56KloostermanCRT.binary_complete_crt

