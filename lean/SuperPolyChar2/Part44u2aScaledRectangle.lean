import SuperPolyChar2.Part44t2bMovingRectangles

/-! # A rectangle whose diagonal and off-diagonal bounds have a common layer density -/
namespace SuperPolyChar2.Part44u
open Finset Polynomial Part39a Part44t
open scoped Classical
variable {I J H K : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] [Fintype H] [Field K]

private theorem avg_div {G : Type*} [Fintype G] (f:G→ℝ) (c:ℝ) : wAvg (fun g=>f g/c)=wAvg f/c := by
  unfold wAvg;rw [←Finset.sum_div,div_div,div_div,mul_comm c]

/-- Scale the collision estimate by the actual mass of a common output
layer. Arbitrary four-tuples use one density factor, including repeated
products. -/
theorem scaled_rectangle_bound (p:I→K[X]) (q:J→K[X]) (hp:Function.Injective p) (hq:Function.Injective q)
    (hpn:∀ i,p i≠0) (hqn:∀ j,q j≠0) (g:H→K[X]→ℝ) {M E : ℝ} (hM:0<M) (hE:0≤E)
    (htriv:∀ i k j l,wAvg (fun h=>∏s,g h (corners (p i) (p k) (q j) (q l) s))≤M)
    (hreg:∀ i k j l,Function.Injective (corners (p i) (p k) (q j) (q l)) →
      wAvg (fun h=>∏s,g h (corners (p i) (p k) (q j) (q l) s))≤M*E) :
    wAvg (fun h=>rectangle (fun i j=>g h (p i*q j))) ≤ M*(E+3/(Fintype.card I:ℝ)+1/(Fintype.card J:ℝ)) := by
  let zz (h:H) (i k:I) (j l:J) := ∏s,g h (corners (p i) (p k) (q j) (q l) s)
  let raw (i k:I) (j l:J) := wAvg (fun h=>zz h i k j l)
  have he (h:H) : rectangle (fun i j=>g h (p i*q j)) =
      wAvg (fun i=>wAvg (fun k=>wAvg (fun j=>wAvg (zz h i k j)))) := by
    simp [rectangle,zz,Fin.prod_univ_four,corners,mul_assoc]
  simp_rw [he]
  rw [avg_move zz]
  change wAvg (fun i=>wAvg (fun k=>wAvg (fun j=>wAvg (raw i k j))))≤_
  have hv:=four_corner_bound p q hp hq hpn hqn (fun i k j l=>raw i k j l/M) hE
    (fun i k j l=>(div_le_one hM).mpr (htriv i k j l))
    (fun i k j l hr=>(div_le_iff₀ hM).mpr ((hreg i k j l hr).trans_eq (mul_comm ..)))
  simp_rw [avg_div] at hv
  exact ((div_le_iff₀ hM).mp hv).trans_eq (mul_comm ..)

end SuperPolyChar2.Part44u
