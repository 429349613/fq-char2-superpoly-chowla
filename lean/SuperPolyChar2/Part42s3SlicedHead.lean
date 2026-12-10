import SuperPolyChar2.Part42s2SlicedRows
import SuperPolyChar2.Part41g3AxisLift
import SuperPolyChar2.Part37fAffineHeadCRT

/-! # A square-divisor tuple of the Liouville head on a marked physical fibre -/
namespace SuperPolyChar2.Part42s
open Polynomial Finset Char2Chowla.Part27a1
open Part32a Part39a Part42k
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance headBox (m : ℕ) : Fintype (degreeLT K m) := fintypeDegreeLTK K m

omit [Fintype K] [CharP K 2] in
private theorem remove_squarefree {s v : K[X]} (hs : Squarefree s) (hc : IsCoprime s v) :
    muK v = muK s*muK (s*v) := by
  have hab : |muK s|=1 := by simp [muK,hs]
  rw [muK_mul_coprime hc,←mul_assoc,←sq,←sq_abs,hab,one_pow,one_mul]

set_option maxHeartbeats 1000000 in
theorem tuple_sliced_mean (w : WideRows K) (F : Fin 2 → K[X]→K[X]) (weight : Fin 2→K[X])
    (factor : ∀i x,weight i*F i x=(w.U i+w.c i*x)^2+X*(w.D i)^2)
    (hweight : ∀i,Squarefree (weight i)) (hcop : ∀i x,IsCoprime (weight i) (F i x))
    (height : ∀ i (x : degreeLT K (w.α+w.β)),(w.U i+w.c i*x.1).natDegree≤(w.D i).natDegree)
    {j : ℕ} (hj : 0<j)
    (d : Fin 2→K[X]) (hd : ∀i,(d i).Monic)
    (large : ∀i,(d 0*d 1).natDegree<(w.P i).natDegree)
    (slack : (d 0*d 1).natDegree+j ≤ w.J)
    (invariant : ∀ (i : Fin 2) (x y : K[X]), ((d i)^2∣F i (x+d 0*d 1*y)) ↔ (d i)^2∣F i x) :
    |wAvg (fun x : degreeLT K (w.α+w.β) => if ∀i,(d i)^2∣F i x.1 then
      ∏ i,(muK (F i x.1/ₘ(d i)^2):ℝ) else 0)| ≤
      2*Real.exp (-(Real.log (qK K:ℝ))*(j:ℝ)/2048) := by
  classical
  let L := d 0*d 1
  let m := w.α+w.β
  let E := 2*Real.exp (-(Real.log (qK K:ℝ))*(j:ℝ)/2048)
  have hL : L.Monic := (hd 0).mul (hd 1)
  have fit : L.natDegree ≤ m := by have := w.freezeGap;dsimp only [L,m];omega
  let f (x : K[X]) : ℝ := if ∀i,(d i)^2∣F i x then ∏i,(muK (F i x/ₘ(d i)^2):ℝ) else 0
  change |wAvg (fun x : degreeLT K m => f x.1)|≤E
  rw [wAvg,card_degreeLTK,Nat.cast_pow]
  apply Part41f.abs_box_mean_le_of_residue hL fit f E
  intro x
  have hclass (y : K[X]) : (∀i,(d i)^2∣F i (x.1+L*y)) ↔ ∀i,(d i)^2∣F i x.1 :=
    forall_congr' (fun i => invariant i x.1 y)
  by_cases hits : ∀i,(d i)^2∣F i x.1
  · have full (i) : (d i)^2∣(w.U i+w.c i*x.1)^2+X*(w.D i)^2 :=
      factor i x.1 ▸ dvd_mul_of_dvd_right (hits i) _
    have divided (i) := (square_dvd_coordinates (d i) _ _).mp (full i)
    choose D hD using fun i => (divided i).2
    choose U hU using fun i => (divided i).1
    have hasS (i : Fin 2) : d i ∣ L := by fin_cases i <;> dsimp only [L] <;> first | apply dvd_mul_left | apply dvd_mul_right
    choose s hs using hasS
    have offsets (i) (y : K[X]) : w.U i+w.c i*(x.1+L*y)=d i*(U i+w.c i*s i*y) := by
      linear_combination hU i + (w.c i*y)*(hs i)
    have hdeg (i) (y : degreeLT K (m-L.natDegree)) : (U i+(w.c i*s i)*y.1).natDegree≤(D i).natDegree := by
      by_cases hz : U i+(w.c i*s i)*y.1=0
      · simp [hz]
      have hm : x.1+L*y.1 ∈ degreeLT K m := by
        apply add_mem
        · rw [Polynomial.mem_degreeLT]
          exact (Polynomial.mem_degreeLT.mp x.2).trans_le (WithBot.coe_le_coe.mpr fit)
        · by_cases hy : y.1=0
          · simp [hy]
          apply mem_degreeLTK_of_natDegree_lt
          rw [natDegree_mul hL.ne_zero hy]
          have := natDegree_lt_of_mem_degreeLTK y.2 hy
          omega
      have hov := height i ⟨_,hm⟩
      change (w.U i+w.c i*(x.1+L*y.1)).natDegree≤(w.D i).natDegree at hov
      have hD0 : D i≠0 := fun hz => (w.monicD i).ne_zero (by rw [hD i,hz,mul_zero])
      rw [offsets,hD i,natDegree_mul (hd i).ne_zero hz,natDegree_mul (hd i).ne_zero hD0] at hov
      omega
    have bound := sliced_terminal w hL hj slack d s D U hd hD hs large hdeg
    let σ : ℝ := ∏ i,(muK (weight i):ℝ)
    have hσ : |σ|=1 := by
      rw [show σ=∏ i,(muK (weight i):ℝ) by rfl,Finset.abs_prod]
      exact Finset.prod_eq_one fun i _ => by rw [← Int.cast_abs];simp [muK,hweight i]
    let f' (y : K[X]) := ∏ i,(muK ((U i+w.c i*s i*y)^2+X*(D i)^2):ℝ)
    have he (y : K[X]) : f (x.1+L*y) = σ*f' y := by
      have hY := (hclass y).mpr hits
      dsimp only [f,f',σ]
      rw [ite_eq_left hY,←Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      let v := F i (x.1+L*y)/ₘ(d i)^2
      have hv : F i (x.1+L*y)=(d i)^2*v := by
        have eq := modByMonic_add_div (F i (x.1+L*y)) ((d i)^2)
        rw [(modByMonic_eq_zero_iff_dvd ((hd i).pow 2)).mpr (hY i),zero_add] at eq
        exact eq.symm
      have hvc : IsCoprime (weight i) v := (hcop i (x.1+L*y)).of_isCoprime_of_dvd_right
        (hv ▸ dvd_mul_left v _)
      have eq := factor i (x.1+L*y)
      rw [hv,offsets,hD i] at eq
      have e' : weight i*v=(U i+w.c i*s i*y)^2+X*(D i)^2 := by
        apply mul_left_cancel₀ (pow_ne_zero 2 (hd i).ne_zero)
        linear_combination eq
      change (muK v:ℝ)=_
      exact_mod_cast (remove_squarefree (hweight i) hvc).trans (congrArg (fun t => muK (weight i)*muK t) e')
    simp_rw [he]
    rw [←Finset.mul_sum,mul_div_assoc,abs_mul,hσ,one_mul]
    simpa only [wAvg,card_degreeLTK,Nat.cast_pow,f',E,m] using bound
  · have hz (y : K[X]) : f (x.1+L*y)=0 := ite_eq_right (fun h => hits ((hclass y).mp h))
    simp only [hz,sum_const_zero,zero_div,abs_zero]
    dsimp only [E];positivity

end SuperPolyChar2.Part42s
