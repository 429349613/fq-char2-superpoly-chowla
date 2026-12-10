import SuperPolyChar2.Part45vMarkedMobius
import SuperPolyChar2.Part45rLiouvilleHeads
import SuperPolyChar2.Part45yAxisAverage

/-! # Signed marked moments on the full pair of monic core layers -/

namespace SuperPolyChar2.Part45aa

open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part39a Part39s Part42l
open scoped Classical
attribute [local instance] fintypeMonicDegK fintypeDegreeLTK

private theorem avg_const {X : Type*} [Fintype X] [Nonempty X] (c : ℝ) :
    wAvg (fun _ : X => c)=c := by
  have h : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [wAvg,nsmul_eq_mul,h]

private theorem avg_add {X : Type*} [Fintype X] (f g : X → ℝ) :
    wAvg (fun x => f x + g x)=wAvg f + wAvg g := by simp [wAvg,sum_add_distrib,add_div]

private theorem avg_scale {X : Type*} [Fintype X] (c : ℝ) (f : X → ℝ) :
    wAvg (fun x => c*f x)=c*wAvg f := by simp only [wAvg,←mul_sum]; ring

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

private theorem dvd_density {D r : ℕ} {π : K[X]} (hp : π.Monic) (hr : π.natDegree=r) :
    wAvg (fun x : MonicDegK K D => if π∣x.1 then (1:ℝ) else 0) ≤ ((qK K:ℝ)^r)⁻¹ := by
  classical
  rw [wAvg, Finset.sum_boole, card_monicDegK]
  change ((dvdFinsetK K D π).card:ℝ) / (qK K ^ D : ℕ) ≤ _
  rw [card_monicDegK_dvd D hp,hr]
  by_cases hd : r≤D
  · rw [ite_eq_left hd]
    have hq := qK_cast_pos (K:=K)
    push_cast
    rw [show (qK K:ℝ)^D = (qK K:ℝ)^(D-r)*(qK K:ℝ)^r by rw [←pow_add,Nat.sub_add_cancel hd]]
    apply le_of_eq
    field_simp
  · simp [hd]

/-- A uniformly bounded pair moment can be restricted to distinct cores
coprime to the axis. The cost is measured relative to all monic cores,
including those of degree below the axis. -/
theorem full_pair_bound {D r : ℕ} {π : K[X]} (hp : π.Monic) (hr : π.natDegree=r)
    (F : MonicDegK K D × MonicDegK K D → ℝ) {E : ℝ} (hE : 0≤E)
    (hcap : ∀ b, F b≤4)
    (hs : ∀ b, b.1≠b.2 → ¬π∣b.1.1 → ¬π∣b.2.1 → F b≤E) :
    wAvg F ≤ E+4*(((qK K:ℝ)^D)⁻¹+2*((qK K:ℝ)^r)⁻¹) := by
  classical
  let Y := MonicDegK K D
  let _ : Nonempty Y := ⟨(degreeLTEquivMonicDegK K D) 0⟩
  let a (b : Y×Y) : ℝ := if b.1=b.2 then 1 else 0
  let b (u : Y) : ℝ := if π∣u.1 then 1 else 0
  have bound (u : Y×Y) : F u ≤ E+4*(a u+b u.1+b u.2) := by
    dsimp only [a,b]
    by_cases eq : u.1=u.2 <;> by_cases h₁ : π∣u.1.1 <;> by_cases h₂ : π∣u.2.1 <;>
      simp only [eq,h₁,h₂,ite_false,ite_true] <;> first | linarith [hcap u] | linarith [hs u eq h₁ h₂]
  have ha : wAvg a = ((qK K:ℝ)^D)⁻¹ := by
    rw [avg_product (fun x y : Y => a (x,y))]
    have root (x : Y) : wAvg (fun y : Y => a (x,y)) = ((qK K:ℝ)^D)⁻¹ := by
      simp [wAvg,a,Y,card_monicDegK]
    simp_rw [root,avg_const]
  have hleft : wAvg (fun u : Y×Y => b u.1) = wAvg b := by
    rw [avg_product (fun x y : Y => b (x,y).1)]
    simp only [avg_const]
  have hright : wAvg (fun u : Y×Y => b u.2) = wAvg b := by
    rw [avg_product (fun x y : Y => b (x,y).2)]
    change wAvg (fun _ : Y => wAvg b) = wAvg b
    exact avg_const (X:=Y) (wAvg b)
  apply (Part41a.mean_mono bound).trans
  rw [avg_add,avg_const,avg_scale,avg_add,avg_add,ha,hleft,hright]
  have h := dvd_density (D:=D) hp hr
  change wAvg b ≤ _ at h
  linarith

open Part32a Part45s Part45y Part45v

/-- The signed input to the complex replacement estimate uses the actual
masked arithmetic function and every core of degree D. A per-pair estimate
is needed only when both cores and the prime axis are admissible. -/
theorem primitive_all_pairs {A B n g r t d D : ℕ} (S : ReplacementSchedule A B n g r t d)
    (hr : 0<r) (hD : 0<D) {s h : K[X]} (hs : s ≠ 0)
    (ds : s.natDegree+D≤B) (dh : h.natDegree≤A+B+1) (size : t*qK K^D ≤ qK K^t)
    (f : K[X]→ℤ) (hf : ∀ z, |f z|≤1) {E : ℝ} (hE : 0≤E)
    (regular : ∀ π ∈ monicIrredFinsetK K r, ∀ Q : Fin 2 → MonicDegK K D,
      (∀ i, Squarefree (Q i).1) → (∀ i, IsCoprime (Q i).1 h) →
      (∀ i, ¬π ∣ (Q i).1) → Q 0 ≠ Q 1 →
      |wAvg (fun a : MonicDegK K A =>
        pairCount t π s h (fun i => (Q i).1) a.1 *
        ∏ i, (f ((s^2*(Q i).1)*a.1+h):ℝ))| ≤ E) :
    wAvg (fun π : ↥(monicIrredFinsetK K r) => wAvg
      (fun bc : MonicDegK K D × MonicDegK K D => |wAvg (fun a : MonicDegK K A =>
        (blockWitness t π.1 h s a.1 bc.1.1 * blockWitness t π.1 h s a.1 bc.2.1) *
        (blockKernel f h s a.1 bc.1.1 * blockKernel f h s a.1 bc.2.1))|)) ≤
      E+4*(((qK K:ℝ)^D)⁻¹+2*((qK K:ℝ)^r)⁻¹) := by
  classical
  have cnt := Iq_lower_bound (K:=K) hr
  have qpos : 0<qK K^r := pow_pos Fintype.card_pos _
  have hc : 0<Iq K r := by by_contra! e; rw [show Iq K r=0 by omega] at cnt; omega
  let _ : Nonempty ↥(monicIrredFinsetK K r) := Fintype.card_pos_iff.mp
    (by simpa only [Fintype.card_coe,Iq] using hc)
  let _ : Nonempty (MonicDegK K A) := ⟨(degreeLTEquivMonicDegK K A) 0⟩
  have H : ReplacementSlopes B t (fun i : MonicDegK K D => i.1) s :=
    ⟨Subtype.val_injective,hs,fun i => i.2.1,fun i => by rw [i.2.2]; exact hD,
      fun i => by rw [natDegree_mul hs i.2.1.ne_zero,i.2.2]; exact ds,
      by rwa [card_monicDegK]⟩
  refine (Part41a.mean_mono (g:=fun _ : ↥(monicIrredFinsetK K r) =>
    E+4*(((qK K:ℝ)^D)⁻¹+2*((qK K:ℝ)^r)⁻¹)) ?_).trans_eq (avg_const _)
  intro π
  obtain ⟨hp,dr,hi⟩ := mem_monicIrredFinsetK.mp π.2
  apply full_pair_bound hp dr _ hE
  · intro bc
    let Z (a : MonicDegK K A) (b : MonicDegK K D) := blockWitness t π.1 h s a.1 b.1
    let M (a : MonicDegK K A) (b : MonicDegK K D) := blockKernel f h s a.1 b.1
    have hz (a b) : |Z a b|≤2 := by
      have z := scheduled_axis_bounds S H π.2 dh a b
      exact (abs_of_nonneg z.1).le.trans z.2
    have hm (a b) : |M a b|≤1 := by
      unfold M blockKernel
      split
      · exact_mod_cast hf _
      · norm_num
    have bound (a : MonicDegK K A) :
        |Z a bc.1 * Z a bc.2 * (M a bc.1*M a bc.2)|≤4 := by
      simp only [abs_mul]
      have z := mul_le_mul (hz a bc.1) (hz a bc.2) (abs_nonneg _) (by norm_num)
      have m := mul_le_mul (hm a bc.1) (hm a bc.2) (abs_nonneg _) (by norm_num)
      exact (mul_le_mul z m (by positivity) (by norm_num)).trans_eq (by norm_num)
    change |wAvg (fun a : MonicDegK K A => Z a bc.1 * Z a bc.2 * (M a bc.1*M a bc.2))|≤4
    rw [wAvg, abs_div, abs_of_nonneg (Nat.cast_nonneg (Fintype.card (MonicDegK K A)) : (0:ℝ)≤_)]
    apply (div_le_iff₀ (by exact_mod_cast Fintype.card_pos)).mpr
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun a _ => bound a).trans_eq
      (by simp [nsmul_eq_mul, mul_comm]))
  · rintro ⟨b,c⟩ hne hb hc'
    dsimp only
    let Q : Fin 2 → MonicDegK K D := ![b,c]
    by_cases bg : Squarefree b.1 ∧ IsCoprime b.1 h
    · by_cases cg : Squarefree c.1 ∧ IsCoprime c.1 h
      · have G₀ : goodCore π.1 h b.1 := ⟨bg.1,(hi.coprime_iff_not_dvd.mpr hb).symm,bg.2⟩
        have G₁ : goodCore π.1 h c.1 := ⟨cg.1,(hi.coprime_iff_not_dvd.mpr hc').symm,cg.2⟩
        have H' := regular π.1 π.2 Q (fun i => by fin_cases i <;> first | exact bg.1 | exact cg.1)
          (fun i => by fin_cases i <;> first | exact bg.2 | exact cg.2)
          (fun i => by fin_cases i <;> first | exact hb | exact hc') hne
        simpa only [Q,Fin.prod_univ_two,pairCount,Matrix.cons_val_zero,Matrix.cons_val_one,
          blockWitness,paddedWitness,G₀,G₁,ite_true,blockKernel,bg,cg,and_self,
          mul_comm (s^2*b.1),mul_comm (s^2*c.1)] using H'
      · simpa [blockKernel,cg,wAvg] using hE
    · simpa [blockKernel,bg,wAvg] using hE

/-- Signed Möbius input obtained from the single-axis marked estimate,
including all repeated cores and cores divisible by the axis. -/
theorem mobius_all_pairs {A B n g r t d D : ℕ} (S : ReplacementSchedule A B n g r t d)
    (hD : 0<D) {s h : K[X]} (hs : s.Monic) (deg : 2*s.natDegree+D=B)
    (size : t*qK K^D≤qK K^t)
    (hcase : (A+r=2*d+1 ∧ h.natDegree<A+B) ∨ (A+r=2*d ∧ h.Monic ∧ h.natDegree=A+B+1))
    (hr : r=g/20 ∨ r=g/20+1) (hroot : s.natDegree≤g/400) :
    wAvg (fun π : ↥(monicIrredFinsetK K r) => wAvg
      (fun bc : MonicDegK K D × MonicDegK K D => |wAvg (fun a : MonicDegK K A =>
        (blockWitness t π.1 h s a.1 bc.1.1 * blockWitness t π.1 h s a.1 bc.2.1) *
        (blockKernel muK h s a.1 bc.1.1 * blockKernel muK h s a.1 bc.2.1))|)) ≤
      markedRate K B g+4*(((qK K:ℝ)^D)⁻¹+2*((qK K:ℝ)^r)⁻¹) := by
  have hh : h.natDegree≤A+B+1 := by rcases hcase with _|_ <;> omega
  apply primitive_all_pairs S (by have := S.gap; omega) hD hs.ne_zero (by omega) hh size
      muK abs_muK_le_one (by unfold markedRate; positivity)
  intro π hp Q hq hc haxis hne
  obtain ⟨hm,dr,hi⟩ := mem_monicIrredFinsetK.mp hp
  rw [S.marker]
  apply marked_mobius_uniform (d:=d) (fun i => (Q i).1) hm hi hs (fun i => (Q i).2.1)
    hq hc haxis (fun eq => hne (Subtype.ext eq))
    (fun i => by rw [natDegree_mul (hs.pow 2).ne_zero (Q i).2.1.ne_zero,
                       natDegree_pow,(Q i).2.2]; omega)
    (dr ▸ hcase) (S.total.trans S.third.symm) (S.total ▸ S.wide) S.gap
    (dr ▸ hr) hroot

/-- Signed Liouville input obtained from the single-axis marked estimate,
including all repeated cores and cores divisible by the axis. -/
theorem liouville_all_pairs {A B n g r t d D : ℕ} (S : ReplacementSchedule A B n g r t d)
    (hD : 0<D) {s h : K[X]} (hs : s.Monic) (deg : 2*s.natDegree+D=B)
    (size : t*qK K^D≤qK K^t)
    (hcase : (A+r=2*d+1 ∧ h.natDegree<A+B) ∨ (A+r=2*d ∧ h.Monic ∧ h.natDegree=A+B+1))
    (hr : r=g/20 ∨ r=g/20+1) (hroot : s.natDegree≤g/400)
    (hsh : IsCoprime s h) (hgap : 33554432≤g) :
    wAvg (fun π : ↥(monicIrredFinsetK K r) => wAvg
      (fun bc : MonicDegK K D × MonicDegK K D => |wAvg (fun a : MonicDegK K A =>
        (blockWitness t π.1 h s a.1 bc.1.1 * blockWitness t π.1 h s a.1 bc.2.1) *
        (blockKernel lambdaK h s a.1 bc.1.1 * blockKernel lambdaK h s a.1 bc.2.1))|)) ≤
      Part45r.markedLambdaRate K B g+4*(((qK K:ℝ)^D)⁻¹+2*((qK K:ℝ)^r)⁻¹) := by
  have hh : h.natDegree≤A+B+1 := by rcases hcase with _|_ <;> omega
  apply primitive_all_pairs S (by have := S.gap; omega) hD hs.ne_zero (by omega) hh size
      lambdaK Part34.abs_lamK_le_one (by unfold Part45r.markedLambdaRate; positivity)
  intro π hp Q hq hc haxis hne
  obtain ⟨hm,dr,hi⟩ := mem_monicIrredFinsetK.mp hp
  rw [S.marker]
  apply Part45r.marked_liouville_uniform (d:=d) (fun i => (Q i).1) hm hi hs (fun i => (Q i).2.1)
    hq hc hsh haxis (fun eq => hne (Subtype.ext eq))
    (fun i => by rw [natDegree_mul (hs.pow 2).ne_zero (Q i).2.1.ne_zero,
                       natDegree_pow,(Q i).2.2]; omega)
    (dr ▸ hcase) (S.total.trans S.third.symm) (S.total ▸ S.wide) hgap
    (dr ▸ hr) hroot

end SuperPolyChar2.Part45aa
