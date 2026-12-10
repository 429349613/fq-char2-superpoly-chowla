import SuperPolyChar2.Part42s5LambdaMarkedTransfer
import SuperPolyChar2.Part42iWitnessSize

/-! # Actual two-axis Liouville moment on retained slopes -/

namespace SuperPolyChar2.Part42s
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b1A Char2Chowla.Part27b2A
open Part32a Part34 Part33a Part36b2b Part39a Part39j Part42i Part42j Part42k Part42k1 Part42m
open scoped Classical
noncomputable local instance (n : ℕ) : Fintype (MonicDegK F n) := fintypeMonicDegK F n
noncomputable local instance (n : ℕ) : Fintype (degreeLT F n) := fintypeDegreeLTK F n

private theorem mean_le_const {X : Type*} [Fintype X] [Nonempty X] (f:X→ℝ) {M:ℝ}
    (hf:∀ x, f x≤M) : wAvg f≤M := by
  have h : (0:ℝ)< Fintype.card X := by exact_mod_cast Fintype.card_pos
  rw [wAvg,div_le_iff₀ h]
  exact (Finset.sum_le_sum (fun x _ => hf x)).trans_eq (by simp [mul_comm])

/-- Integrate the same witnesses and the same exceptional set as in the
two-axis sieve. Each good head is evaluated on the original marked axis. -/
theorem retained_lambda_moment {A B d m r j : ℕ} {h π : F[X]} {b : Fin 2→MonicDegK F B}
    (v : RetainedPair h b r) (t : Fin 2→ℕ) (N : Geometry m (4*r) d B r r (5*r) t)
    (hmarks : ∀ i, 5*r<t i) (hπ : π.Monic) (hi : Irreducible π) (hr : π.natDegree=r)
    (hA : 4≤A) (hB : 2*B+2≤A) (hsp : d+m=A) (hrfit : r≤d) (hfit : t 0≤d) (hBd : B≤d)
    (hcase : (A+r=2*d+1 ∧ h.natDegree<A+B) ∨ (A+r=2*d ∧ h.Monic ∧ h.natDegree=A+B+1))
    (hΔ : (b 1).1*axisD π ((b 0).1*h)+(b 0).1*axisD π ((b 1).1*h)≠0)
    (hπb : ¬π∣(b 0).1*(b 1).1)
    {η : ℝ} (hη : 0≤η)
    (hc : ∀ (a : MonicDegK F A) (p : Fin 2→F[X]), (∀ i, p i∈monicIrredFinsetK F (t i)) →
      AxisCertificate m (4*r) π a.1 v.Z p →
      |wAvg (fun x : degreeLT F m => ∏ i,(lambdaHeadK F j
        ((v.Z.core i*(v.Z.root i)^2)*(a.1+π*x.1^2)+v.Z.reduced i):ℝ))|≤η) :
    let Y (a : F[X]) := primeWitness (t 0) π (b 0).1 h (axisD π a)*
      primeWitness (t 1) π (b 1).1 h (axisD π a)
    let M := (((d+B)/t 0:ℕ):ℝ)*(((d+B)/t 1:ℕ):ℝ)
    let V := ((((b 1).1*axisD π ((b 0).1*h)+(b 0).1*axisD π ((b 1).1*h)).natDegree/t 0:ℕ):ℝ)*
      ((2:ℝ)^(t 0))⁻¹+2*(squarefullError F d B r+((2:ℝ)^r)⁻¹)
    |wAvg (fun a : MonicDegK F A => Y a.1* ∏ i,(lambdaK ((b i).1*a.1+h):ℝ))| ≤
      4*M*(2*((2:ℝ)^j)⁻¹+2*(2:ℝ)^(((A+B+1)/2:ℕ):ℝ)/(2:ℝ)^A)+η*M+M*V := by
  classical
  intro Y M V
  let _ : Nonempty (MonicDegK F A) := ⟨⟨X^A,monic_X_pow _,natDegree_X_pow _⟩⟩
  let c := fun i => v.Z.core i*v.Z.root i
  let z := fun i => v.Z.core i*v.Z.reduced i
  let bad (a : MonicDegK F A) := badRows π h (fun i => (b i).1) c z (t 0) (5*r) a.1
  have pt (a : MonicDegK F A) (i : Fin 2) : |primeWitness (t i) π (b i).1 h (axisD π a.1)| ≤
      (((d+B)/t i:ℕ):ℝ) := by
    have f := raw_row_degree hπ hr (b i).2.1 (b i).2.2 hcase a
    rw [primeWitness,Finset.sum_coe_sort _ (fun p => if p∣(b i).1*axisD π a.1+axisD π ((b i).1*h) then (1:ℝ) else 0),
      ←Finset.sum_filter]
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Nat.abs_cast]
    have H := card_irred_dvd_le f.1.ne_zero (show 1≤t i by have := hmarks i;omega)
    rw [f.2] at H
    exact_mod_cast H
  have hpt (a : MonicDegK F A) : |Y a.1|≤M := by
    dsimp [Y,M];rw [abs_mul]
    exact mul_le_mul (pt a 0) (pt a 1) (abs_nonneg _) (by positivity)
  have nonneg (a) : 0≤Y a := by
    have hp (i : Fin 2) : 0≤primeWitness (t i) π (b i).1 h (axisD π a) := by
      unfold primeWitness;apply Finset.sum_nonneg;intro p _;split <;>norm_num
    exact mul_nonneg (hp 0) (hp 1)
  have localhead (a : MonicDegK F A) (hgood : ¬bad a) (hpos : 0<Y a.1) :
      |wAvg (fun x : degreeLT F m => ∏ i,(lambdaHeadK F j ((v.Z.core i*(v.Z.root i)^2)*
        (a.1+π*x.1^2)+v.Z.reduced i):ℝ))|≤η := by
    have hex (i : Fin 2) : ∃ p ∈ monicIrredFinsetK F (t i),p∣(b i).1*axisD π a.1+axisD π ((b i).1*h) := by
      by_contra! hp
      have hn : primeWitness (t i) π (b i).1 h (axisD π a.1)=0 := by
        unfold primeWitness
        apply Finset.sum_eq_zero
        intro p _
        exact ite_eq_right (hp _ p.2)
      apply hpos.ne'
      fin_cases i
      · exact mul_eq_zero_of_left hn _
      · exact mul_eq_zero_of_right _ hn
    choose p hp hits using hex
    obtain ⟨C⟩ := v.axisCertificate t N hmarks hπ hr (by omega) hsp hcase a hgood p hp hits
    exact hc a p hp C
  have ht : ∀ i,1≤t i := fun i => by have := hmarks i;omega
  have hbt : B<t 0 := by have := N.primeLarge 0;omega
  have hn : r+2*m≤A+1 ∧ h.natDegree≤A+B+1 := by
    rcases hcase with ⟨ho,hl⟩|⟨he,_,hd⟩ <;> omega
  have he := marked_lambda_of_good_heads (j:=j) v hA hB hn.2 (π:=π) (hr ▸ hn.1) Y
    (by dsimp [M];positivity) hη nonneg (fun a u => by simp only [Y,axisD_add_pi_mul_sq]) hpt bad localhead
  have ha (i : Fin 2) : ¬π∣c i := by
    intro hv
    have hdiv : c i∣(b i).1 := ⟨v.Z.g i*v.Z.root i,by rw [←v.b_eq i,v.Z.b_eq i];dsimp [c];ring⟩
    have hp := hv.trans hdiv
    fin_cases i
    · exact hπb (dvd_mul_of_dvd_left hp _)
    · exact hπb (dvd_mul_of_dvd_right hp _)
  have hbad := weighted_badRows (cut:=5*r) t ht π h (fun i => (b i).1) c z hπ hi hr hsp
    (by omega) hrfit hfit (fun i => (b i).2.1) (fun i => (b i).2.2) hbt hcase hΔ ha
    (v.squarefull hπ hi hr hsp (by omega) (by have := N.gapPos;omega) hBd hcase)
  have cond (a : MonicDegK F A) : (if bad a then Y a.1 else 0)=Y a.1*(if bad a then 1 else 0) := by
    split <;> simp
  have hk : wAvg (fun a => if bad a then Y a.1 else 0)≤M*V := by
    simp_rw [cond];exact hbad
  rw [show qK F=2 by decide,Nat.cast_ofNat] at he
  exact he.trans (add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left
    (mean_le_const _ (fun a => (le_abs_self _).trans (hpt a))) hη) _) hk)

end SuperPolyChar2.Part42s
