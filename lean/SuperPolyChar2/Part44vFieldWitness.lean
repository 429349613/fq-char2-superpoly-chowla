import SuperPolyChar2.Part42yFieldWitness
import SuperPolyChar2.Part39mLinearWitnessClosure
import SuperPolyChar2.Part42u2FieldSchedule

/-! # Single-axis prime counts and their normalization over an even field -/
namespace SuperPolyChar2.Part44v
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part32a Part32d Part33a Part34 Part39a Part39f Part39j Part39m Part42m
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance singleBox (w : ℕ) : Fintype (degreeLT K w) := fintypeDegreeLTK K w
noncomputable local instance singleMonics (n : ℕ) : Fintype (MonicDegK K n) := fintypeMonicDegK K n

noncomputable def primeWitness (t : ℕ) (π b h x : K[X]) : ℝ := by
  classical
  exact ∑ p : ↥(monicIrredFinsetK K t), if p.1 ∣ b*x+axisD π (b*h) then 1 else 0

noncomputable def primeDensity (K : Type*) [Field K] [Fintype K] (t : ℕ) : ℝ :=
  (Iq K t:ℝ)/(qK K:ℝ)^t

noncomputable def primePairError {B : ℕ} (t : ℕ) (c : MonicDegK K B→ℝ) (π τ h a : K[X]) : ℝ :=
  wAvg (fun i : MonicDegK K B => c i * (primeWitness t π i.1 h (axisD π a) *
    primeWitness t τ i.1 h (axisD τ a)-(primeDensity K t)^2))

theorem witness_card (t : ℕ) (π b h a : K[X]) :
    primeWitness t π b h (axisD π a) =
    (((monicIrredFinsetK K t).filter (·∣axisD π (b^2*a+b*h))).card:ℝ) := by
  classical
  rw [primeWitness,Finset.sum_coe_sort (monicIrredFinsetK K t)
    (fun p => if p∣b*axisD π a+axisD π (b*h) then (1:ℝ) else 0),Finset.sum_boole,axisD_dil]

theorem pair_weight (T : Fin 2→ℕ) (π : K[X]) (b h : Fin 2 → K[X]) (a : K[X]) :
    primeWitness (T 0) π (b 0) (h 0) (axisD π a)*primeWitness (T 1) π (b 1) (h 1) (axisD π a) =
      Part42y.fieldWeight T π b h a := by
  rw [Part42y.fieldWeight,conductorWeight_eq_card,Fintype.card_piFinset,Fin.prod_univ_two,
    Nat.cast_mul,witness_card,witness_card]
  rfl

theorem actual_witness_le_four {A B r t : ℕ} {π h : K[X]}
    (hm : π.Monic) (hr : π.natDegree=r) (ht : 0<t) (hA : A≤4*t) (hB : B≤t)
    (hrt : r≤t) (a : MonicDegK K A) (b : MonicDegK K B)
    (hh : (h.natDegree<A+B ∧ (A+r)%2=1) ∨ (h.Monic ∧ h.natDegree=A+B+1 ∧ (A+r)%2=0)) :
    0≤primeWitness t π b.1 h (axisD π a.1) ∧ primeWitness t π b.1 h (axisD π a.1)≤4 := by
  let d := (A+r)/2
  have hp : (A+r=2*d+1 ∧ h.natDegree<A+B) ∨ (A+r=2*d ∧ h.Monic ∧ h.natDegree=A+B+1) := by
    dsimp [d]
    rcases hh with ⟨hl,ho⟩|⟨hmon,htop,he⟩
    · exact Or.inl ⟨by omega,hl⟩
    · exact Or.inr ⟨by omega,hmon,htop⟩
  have sh := raw_row_degree hm hr b.2.1 b.2.2 hp a
  rw [witness_card,axisD_dil]
  refine ⟨Nat.cast_nonneg _,?_⟩
  have hh' := card_irred_dvd_le sh.1.ne_zero ht
  rw [sh.2] at hh'
  have hx : (d+B)/t ≤ 4 := by rw [Nat.le_iff_lt_add_one,Nat.div_lt_iff_lt_mul ht];dsimp [d];omega
  exact_mod_cast hh'.trans hx
set_option maxHeartbeats 700000 in
/-- Each single slope, before averaging over slopes or imposing a mask,
has the exact prime-witness mean by a one-row CRT in an auxiliary axis. -/
theorem actual_witness_mean {A B r t : ℕ} {π τ h : K[X]} (hπ : π∈monicIrredFinsetK K r)
    (hτ : τ∈monicIrredFinsetK K r) (hne : π≠τ) (hsep : 2*r<t) (hB : B<t)
    (hroom : r+2*t≤A+1) (b : MonicDegK K B) :
    wAvg (fun a : MonicDegK K A => primeWitness t π b.1 h (axisD π a.1)) = primeDensity K t := by
  classical
  let ns (_ : Fin 1) := t
  let cs (_ : Fin 1) := b.1
  let shifts (_ : Fin 1) := b.1*h
  have hrow (a:K[X]) : conductorWeight ns (rows π cs shifts a)=primeWitness t π b.1 h (axisD π a) := by
    rw [conductorWeight_eq_card,witness_card]
    rw [Fintype.card_piFinset,Fin.prod_univ_one]
    congr 2
  have hcop : ∀ p∈primeTuples K ns,∀i,IsCoprime (p i) (cs i) := by
    intro p hp i
    obtain ⟨_,hi,hd⟩ := primeTuple_spec hp i
    apply hi.coprime_iff_not_dvd.mpr
    intro h
    have hh := natDegree_le_of_dvd h b.2.1.ne_zero
    change (p i).natDegree=t at hd
    rw [hd,b.2.2] at hh
    omega
  have hc := dilated_weight_mean (n:=A) (m:=t) ns π τ cs shifts
    (fun i j _ => Subsingleton.elim i j) hcop
    (fun _ hp i => primeTuple_axis_unit (fun _ => hsep) hp hπ hτ hne i)
    (by simp [ns]) (by simpa only [(mem_monicIrredFinsetK_iff.mp hτ).2.2] using hroom)
  simp only [hrow] at hc
  let e := monicOfDegLT (K:=K) A
  have he := e.sum_comp (fun a : MonicDegK K A => primeWitness t π b.1 h (axisD π a.1))
  unfold wAvg
  rw [←he,←Fintype.card_congr e]
  have hcount : (primeTuples K ns).card=Iq K t := by
    rw [primeTuples,Fintype.card_piFinset,Fin.prod_univ_one];rfl
  have hsum : (∑ i,ns i)=t := by rw [Fin.sum_univ_one]
  rw [hcount,hsum] at hc
  exact hc

/-- The same identity after averaging over all slopes; the lower bound
on the number of axes merely provides a different auxiliary axis. -/
theorem actual_witness_joint_mean {A B r t : ℕ} {π h : K[X]} (hπ : π∈monicIrredFinsetK K r)
    (hmany : 1<Iq K r) (hsep : 2*r<t) (hB : B<t) (hroom : r+2*t≤A+1) :
    wAvg (fun a : MonicDegK K A => wAvg (fun b : MonicDegK K B =>
      primeWitness t π b.1 h (axisD π a.1))) = primeDensity K t := by
  classical
  obtain ⟨p,hp,q,hq,hne⟩ := Finset.one_lt_card.mp hmany
  have aux : ∃ τ∈monicIrredFinsetK K r, π≠τ := by
    by_cases hh : π=p
    · exact ⟨q,hq,hh ▸ hne⟩
    · exact ⟨p,hp,hh⟩
  obtain ⟨τ,hτ,hne⟩ := aux
  let f (a : MonicDegK K A) (b : MonicDegK K B) := primeWitness t π b.1 h (axisD π a.1)
  have hav (b : MonicDegK K B) : wAvg (fun a => f a b)=primeDensity K t :=
    actual_witness_mean hπ hτ hne hsep hB hroom b
  have comm : wAvg (fun a => wAvg (fun b => f a b)) = wAvg (fun b => wAvg (fun a => f a b)) := by
    unfold wAvg
    rw [←Finset.sum_div,←Finset.sum_div,Finset.sum_comm,div_div,div_div,mul_comm]
  change wAvg (fun a => wAvg (fun b => f a b))=_
  rw [comm]
  rw [show (fun b => wAvg (fun a => f a b)) = fun _ : MonicDegK K B => primeDensity K t from funext hav]
  simp only [wAvg,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hc : (Fintype.card (MonicDegK K B):ℝ)≠0 := by
    rw [card_monicDegK,Nat.cast_pow];exact (pow_pos (qK_cast_pos (K:=K)) B).ne'
  field_simp

end SuperPolyChar2.Part44v
