import SuperPolyChar2.Part41aInvariant

/-! # Collisions among four multiplicative rectangle corners -/
namespace SuperPolyChar2.Part44t
open Finset Polynomial SuperPolyChar2.Part39a
open scoped Classical

theorem avg_swap {U V : Type*} [Fintype U] [Fintype V] (f : U→V→ℝ) :
    wAvg (fun u=>wAvg (f u))=wAvg (fun v=>wAvg (fun u=> f u v)) := by
  simp only [wAvg,←Finset.sum_div,div_div];rw [Finset.sum_comm,mul_comm (Fintype.card V:ℝ)]

theorem avg_prod {U V : Type*} [Fintype U] [Fintype V] (f : U→V→ℝ) :
    wAvg (fun p:U×V => f p.1 p.2)=wAvg (fun u=>wAvg (f u)) := by
  simp only [wAvg,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,←Finset.sum_div,div_div]
  rw [mul_comm (Fintype.card V:ℝ)]

private theorem avg_const {U : Type*} [Fintype U] [Nonempty U] (x : ℝ) : wAvg (fun _ : U=>x)=x := by
  have h : (Fintype.card U:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  simp [wAvg,nsmul_eq_mul,h]

private theorem avg_add {U : Type*} [Fintype U] (f g : U→ℝ) :
    wAvg (fun u=>f u+g u)=wAvg f+wAvg g := by simp [wAvg,Finset.sum_add_distrib,add_div]

private theorem fibre_le {U V : Type*} [Fintype U] (f:U→V) (hi:Function.Injective f) (v:V) [DecidableEq V] :
    wAvg (fun u => if v=f u then (1:ℝ) else 0)≤1/(Fintype.card U:ℝ) := by
  classical
  have hc : (univ.filter (fun u => v=f u)).card≤1 := Finset.card_le_one_iff.mpr (fun hx hy =>
    hi ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2))
  unfold wAvg
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg _)

variable {I J K : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] [Field K]

noncomputable def corners (a c b d : K[X]) : Fin 4→K[X] := ![a*b,c*b,a*d,c*d]

private theorem corners_inj {a c b d : K[X]} (h1 : a≠c) (h2 : b≠d) (h3 : a*b≠c*d) (h4 : a*d≠c*b)
    (ha : a≠0) (hc : c≠0) (hb : b≠0) (hd : d≠0) : Function.Injective (corners a c b d) := by
  have e₁ : a*b≠c*b := fun e => h1 (mul_right_cancel₀ hb e)
  have e₂ : a*d≠c*d := fun e => h1 (mul_right_cancel₀ hd e)
  have e₃ : a*b≠a*d := fun e => h2 (mul_left_cancel₀ ha e)
  have e₄ : c*b≠c*d := fun e => h2 (mul_left_cancel₀ hc e)
  intro i j eq
  fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (e₁ eq) | exact False.elim (e₂ eq) | exact False.elim (e₃ eq) | exact False.elim (e₄ eq) | exact False.elim (h3 eq) | exact False.elim (h4 eq) | exact False.elim (e₁ eq.symm) | exact False.elim (e₂ eq.symm) | exact False.elim (e₃ eq.symm) | exact False.elim (e₄ eq.symm) | exact False.elim (h3 eq.symm) | exact False.elim (h4 eq.symm)

/-- The two opposite-corner equations each prescribe at most one long input.
The two ordinary diagonals are charged separately. -/
theorem four_corner_bound (u:I→K[X]) (v:J→K[X]) (hu:Function.Injective u) (hv:Function.Injective v)
    (hn:∀ i,u i≠0) (hm:∀ i,v i≠0) (f:I→I→J→J→ℝ) {E:ℝ} (hE:0≤E)
    (hf:∀ i k j l,f i k j l≤1)
    (good:∀ i k j l, Function.Injective (corners (u i) (u k) (v j) (v l))→f i k j l≤E) :
    wAvg (fun i=>wAvg (fun k=>wAvg (fun j=>wAvg (f i k j))))≤
      E+3/(Fintype.card I:ℝ)+1/(Fintype.card J:ℝ) := by
  classical
  let val (p: I×I) (q:J×J) := f p.1 p.2 q.1 q.2
  have hi (i k:I) (j l:J) :
      f i k j l ≤ E+(if j=l then 1 else 0)+(if i=k then 1 else 0)+
        (if u i*v j=u k*v l then 1 else 0)+(if u i*v l=u k*v j then 1 else 0) := by
    have nonneg (P : Prop) [Decidable P] : 0≤(if P then (1:ℝ) else 0) := by split <;> norm_num
    have hxy := nonneg (u i*v j=u k*v l)
    have hyx := nonneg (u i*v l=u k*v j)
    by_cases h0 : j=l
    · rw [ite_eq_left h0];linarith [hf i k j l,nonneg (i=k)]
    rw [ite_eq_right h0,add_zero]
    by_cases h1 : i=k
    · rw [ite_eq_left h1];linarith [hf i k j l]
    rw [ite_eq_right h1,add_zero]
    by_cases h2 : u i*v j=u k*v l
    · rw [ite_eq_left h2];linarith [hf i k j l]
    rw [ite_eq_right h2,add_zero]
    by_cases h3 : u i*v l=u k*v j
    · rw [ite_eq_left h3];linarith [hf i k j l]
    rw [ite_eq_right h3,add_zero]
    exact good i k j l (corners_inj (fun e=>h1 (hu e)) (fun e=>h0 (hv e)) h2 h3 (hn i) (hn k) (hm j) (hm l))
  have row (i:I) (j l:J) : wAvg (fun k=>f i k j l)≤
      E+(if j=l then 1 else 0)+3/(Fintype.card I:ℝ) := by
    apply (Part41a.mean_mono (fun k=>hi i k j l)).trans
    rw [avg_add,avg_add,avg_add,avg_const]
    have h₁ := fibre_le (fun k:I=>k) (fun _ _ e=>e) i
    have lin (x:J) : Function.Injective (fun k=>u k*v x) := fun _ _ e=>hu (mul_right_cancel₀ (hm x) e)
    have h₂ := fibre_le _ (lin l) (u i*v j)
    have h₃ := fibre_le _ (lin j) (u i*v l)
    simp only [div_eq_mul_inv,one_mul] at h₁ h₂ h₃ ⊢
    linarith only [h₁,h₂,h₃]
  have slice (j l:J) : wAvg (fun p:I×I => val p (j,l))≤E+(if j=l then 1 else 0)+3/(Fintype.card I:ℝ) := by
    rw [avg_prod (fun i k=>f i k j l)]
    exact (Part41a.mean_mono (fun i=>row i j l)).trans_eq (avg_const _)
  have r (j:J) : wAvg (fun l=>wAvg (fun p:I×I=>val p (j,l)))≤E+3/(Fintype.card I:ℝ)+1/(Fintype.card J:ℝ) := by
    apply (Part41a.mean_mono (slice j)).trans
    rw [avg_add,avg_add,avg_const,avg_const]
    have h := fibre_le (fun l:J=>l) (fun _ _ e=>e) j
    linarith
  have eq (p:I×I) : wAvg (fun j=>wAvg (fun l=>val p (j,l)))=wAvg (val p) := (avg_prod _).symm
  rw [←avg_prod (fun i k=>wAvg (fun j=>wAvg (f i k j)))]
  change wAvg (fun p:I×I=>wAvg (fun j=>wAvg (fun l=>val p (j,l))))≤_
  simp_rw [eq]
  rw [avg_swap val,avg_prod (fun j l=>wAvg (fun p=>val p (j,l)))]
  exact (Part41a.mean_mono r).trans_eq (avg_const _)

end SuperPolyChar2.Part44t
