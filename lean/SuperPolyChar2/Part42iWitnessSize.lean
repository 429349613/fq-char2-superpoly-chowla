import SuperPolyChar2.Part42jPrimeWitnessMoments
import SuperPolyChar2.Part39mLinearWitnessClosure

/-! # Pointwise size and exact first moment on the genuine slope rows -/
namespace SuperPolyChar2.Part42i
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part32a Part32d Part33a Part39a Part39f Part39j Part39m Part42j
open scoped Classical
noncomputable local instance sizeLowFintype (n : ℕ) : Fintype (V n) := fintypeDegreeLTK F n
noncomputable local instance sizeMonicFintype (n : ℕ) : Fintype (MonicDegK F n) := fintypeMonicDegK F n

theorem witness_card (t : ℕ) (π b h a : F[X]) :
    primeWitness t π b h (axisD π a) =
    (((monicIrredFinsetK F t).filter (·∣axisD π (b^2*a+b*h))).card:ℝ) := by
  classical
  rw [primeWitness,Finset.sum_coe_sort (monicIrredFinsetK F t)
    (fun p => if p∣b*axisD π a+axisD π (b*h) then (1:ℝ) else 0),Finset.sum_boole,axisD_add,Part34.axisD_mul_sq]

private theorem binary_monic {p : F[X]} (hp : p≠0) : p.Monic := by
  have hx : ∀ v:F,v=0 ∨ v=1 := by decide
  exact (hx p.leadingCoeff).resolve_left (leadingCoeff_ne_zero.mpr hp)

/-- In both height regimes the selected parity gives a nonzero conductor
of controlled degree, so divisibility by every prime at once cannot occur. -/
theorem actual_witness_le_four {A B r t : ℕ} {π h : F[X]}
    (hm : π.Monic) (hr : π.natDegree=r) (ht : 0<t) (hA : A≤4*t) (hB : B≤t)
    (hrt : r≤t) (hbpos : 1≤B) (a : MonicDegK F A) (b : MonicDegK F B)
    (hh : (h.natDegree<A+B ∧ (A+r)%2=1) ∨ (h.natDegree=A+B+1 ∧ (A+r)%2=0)) :
    0≤primeWitness t π b.1 h (axisD π a.1) ∧ primeWitness t π b.1 h (axisD π a.1)≤4 := by
  rw [witness_card]
  refine ⟨Nat.cast_nonneg _,?_⟩
  let S := b.1*(b.1*a.1+h)
  have hw : b.1^2*a.1+b.1*h=S := by dsimp [S];ring
  have hba : (b.1*a.1).natDegree=A+B := by rw [natDegree_mul b.2.1.ne_zero a.2.1.ne_zero,b.2.2,a.2.2];omega
  have hsplit : ((b.1*a.1+h).natDegree=A+B ∧ (A+r)%2=1) ∨
      ((b.1*a.1+h).natDegree=A+B+1 ∧ (A+r)%2=0) := by
    rcases hh with ⟨hd,hp⟩|⟨hd,hp⟩
    · exact Or.inl ⟨(natDegree_add_eq_left_of_natDegree_lt (hd.trans_eq hba.symm)).trans hba,hp⟩
    · exact Or.inr ⟨(natDegree_add_eq_right_of_natDegree_lt (by omega)).trans hd,hp⟩
  have hnon : b.1*a.1+h≠0 := by rintro he;rw [he,natDegree_zero] at hsplit;omega
  have hs : S≠0 := mul_ne_zero b.2.1.ne_zero hnon
  have deg := natDegree_mul hm.ne_zero hs
  rw [hr,show S.natDegree=B+(b.1*a.1+h).natDegree by dsimp only [S];rw [natDegree_mul b.2.1.ne_zero hnon,b.2.2]] at deg
  let k := (π*S).natDegree/2
  have hk : (π*S).natDegree=2*k+1 := by dsimp [k];omega
  obtain ⟨hmon,hk',_⟩ := axisD_monic_and_deg_of_odd_prod hm (binary_monic hs) hk
  rw [hw]
  have hc := card_irred_dvd_le hmon.ne_zero ht
  rw [hk'] at hc
  have hk4 : k/t≤4 := by dsimp [k];rw [Nat.le_iff_lt_add_one,Nat.div_lt_iff_lt_mul ht];omega
  exact_mod_cast hc.trans hk4

set_option maxHeartbeats 700000 in
/-- Each single slope, before averaging over slopes or imposing a mask,
has the exact prime-witness mean by a one-row CRT in an auxiliary axis. -/
theorem actual_witness_mean {A B r t : ℕ} {π τ h : F[X]} (hπ : π∈monicIrredFinsetK F r)
    (hτ : τ∈monicIrredFinsetK F r) (hne : π≠τ) (hsep : 2*r<t) (hB : B<t)
    (hroom : r+2*t≤A+1) (b : MonicDegK F B) :
    wAvg (fun a : MonicDegK F A => primeWitness t π b.1 h (axisD π a.1)) = primeDensity t := by
  classical
  let ns (_ : Fin 1) := t
  let cs (_ : Fin 1) := b.1
  let shifts (_ : Fin 1) := b.1*h
  have hrow (a:F[X]) : conductorWeight ns (rows π cs shifts a)=primeWitness t π b.1 h (axisD π a) := by
    rw [conductorWeight_eq_card,witness_card]
    rw [Fintype.card_piFinset,Fin.prod_univ_one]
    congr 2
  have hcop : ∀ p∈primeTuples F ns,∀i,IsCoprime (p i) (cs i) := by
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
  let e := monicOfDegLT (K:=F) A
  have he := e.sum_comp (fun a : MonicDegK F A => primeWitness t π b.1 h (axisD π a.1))
  unfold wAvg
  rw [←he,←Fintype.card_congr e]
  have hcount : (primeTuples F ns).card=Iq F t := by
    rw [primeTuples,Fintype.card_piFinset,Fin.prod_univ_one];rfl
  have hsum : (∑ i,ns i)=t := by rw [Fin.sum_univ_one]
  rw [hcount,hsum,show qK F=2 by decide,Nat.cast_ofNat] at hc
  exact hc

/-- The same identity after averaging over all slopes; the lower bound
on the number of axes merely provides a different auxiliary axis. -/
theorem actual_witness_joint_mean {A B r t : ℕ} {π h : F[X]} (hπ : π∈monicIrredFinsetK F r)
    (hmany : 1<Iq F r) (hsep : 2*r<t) (hB : B<t) (hroom : r+2*t≤A+1) :
    wAvg (fun a : MonicDegK F A => wAvg (fun b : MonicDegK F B =>
      primeWitness t π b.1 h (axisD π a.1))) = primeDensity t := by
  classical
  obtain ⟨p,hp,q,hq,hne⟩ := Finset.one_lt_card.mp hmany
  have aux : ∃ τ∈monicIrredFinsetK F r, π≠τ := by
    by_cases hh : π=p
    · exact ⟨q,hq,hh ▸ hne⟩
    · exact ⟨p,hp,hh⟩
  obtain ⟨τ,hτ,hne⟩ := aux
  let f (a : MonicDegK F A) (b : MonicDegK F B) := primeWitness t π b.1 h (axisD π a.1)
  have hav (b : MonicDegK F B) : wAvg (fun a => f a b)=primeDensity t :=
    actual_witness_mean hπ hτ hne hsep hB hroom b
  have comm : wAvg (fun a => wAvg (fun b => f a b)) = wAvg (fun b => wAvg (fun a => f a b)) := by
    unfold wAvg
    rw [←Finset.sum_div,←Finset.sum_div,Finset.sum_comm,div_div,div_div,mul_comm]
  change wAvg (fun a => wAvg (fun b => f a b))=_
  rw [comm]
  rw [show (fun b => wAvg (fun a => f a b)) = fun _ : MonicDegK F B => primeDensity t from funext hav]
  simp only [wAvg,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hc : (Fintype.card (MonicDegK F B):ℝ)≠0 := by
    rw [card_monicDegK,show qK F=2 by decide,Nat.cast_pow,Nat.cast_ofNat];positivity
  field_simp

end SuperPolyChar2.Part42i
