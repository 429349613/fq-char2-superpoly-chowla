import SuperPolyChar2.Part42k0AxisCertificate
import SuperPolyChar2.Part42sSquareClassWitness
import SuperPolyChar2.Part37aCofactorBounds

/-! # Transport of marked terminal rows through a short square-divisor class -/
namespace SuperPolyChar2.Part42s
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27a3A
open Char2Chowla.Part27b2A Part34 Part32a Part39a Part42k
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance slicedBox (m : ℕ) : Fintype (degreeLT K m) := fintypeDegreeLTK K m

omit [Fintype K] [CharP K 2] in
theorem squarefull_dvd_product {d D : K[X]} (hd : d≠0) (hD : D≠0) :
    sqfullPartK D ∣ sqfullPartK (d*D) := by
  classical
  unfold sqfullPartK
  apply Finset.prod_dvd_of_coprime
  · intro P hp Q hq hne
    have hP := (Finset.mem_filter.mp hp).1
    have hQ := (Finset.mem_filter.mp hq).1
    have p := prime_of_mem_irredSuppK hP
    have q := prime_of_mem_irredSuppK hQ
    exact (p.irreducible.coprime_iff_not_dvd.mpr (fun h =>
      hne (monic_prime_dvd_prime_eq (monic_of_mem_irredSuppK hP) (monic_of_mem_irredSuppK hQ) p q h))).pow_left.pow_right
  · intro P hp
    obtain ⟨hP,hv⟩ := Finset.mem_filter.mp hp
    obtain ⟨hm,hi,hdiv⟩ := (mem_irredSuppK_iff hD).mp hP
    have hm' : P ∈ irredSuppK (d*D) := (mem_irredSuppK_iff (mul_ne_zero hd hD)).mpr
      ⟨hm,hi,dvd_mul_of_dvd_right hdiv _⟩
    have eq := multK_mul (P:=P) hd hD
    have h2 : 2 ≤ multK (d*D) P := by omega
    exact (pow_dvd_pow P (show multK D P ≤ multK (d*D) P by omega)).trans
      (Finset.dvd_prod_of_mem (f:=fun Q => Q^(multK (d*D) Q)) (Finset.mem_filter.mpr ⟨hm',h2⟩))

set_option maxHeartbeats 1200000 in
/-- Shrinking the physical box by the class modulus and dividing the two
conductors changes only the available margins. The same primes and frozen
modulus remain valid. -/
private theorem exists_slicedRows (w : WideRows K) {L : K[X]} (hL : L.Monic) {j : ℕ}
    (hj : 0<j) (hgap : L.natDegree+j≤w.J)
    (d s D U : Fin 2 → K[X]) (hd : ∀ i,(d i).Monic)
    (hdiv : ∀ i,w.D i=d i*D i) (hs : ∀ i,L=d i*s i)
    (hlarge : ∀ i,L.natDegree<(w.P i).natDegree)
    : ∃ v : WideRows K, v.α+v.β=w.α+w.β-L.natDegree ∧ v.J=j ∧ v.D=D ∧ v.U=U ∧ v.c=(fun i => w.c i*s i) := by
  let m := w.α+w.β-L.natDegree
  let α := (m+1)/2
  let β := m/2
  have hadd : α+β=m := by dsimp [α,β];omega
  have hD (i) : (D i).Monic := Monic.of_mul_monic_left (hd i) (hdiv i ▸ w.monicD i)
  have hsmall (i) : (d i).natDegree<(w.P i).natDegree :=
    (natDegree_le_of_dvd ⟨s i,hs i⟩ hL.ne_zero).trans_lt (hlarge i)
  have hdP (i) : ¬w.P i∣d i := fun h => (not_le_of_gt (hsmall i)) (natDegree_le_of_dvd h (hd i).ne_zero)
  have hPM (i) : w.P i ∈ irredSuppK (sqfreePartK (D i)) := by
    obtain ⟨_,h1⟩ := mem_irredSuppK_sqfreePartK.mp (w.mark i)
    rw [hdiv,multK_mul (hd i).ne_zero (hD i).ne_zero] at h1
    have v : multK (d i) (w.P i)=0 := by
      by_contra he
      exact hdP i ((dvd_iff_multK_pos (w.monicP i) (w.primeP i).prime (hd i).ne_zero).mpr (by omega))
    have v' : multK (D i) (w.P i)=1 := by omega
    apply mem_irredSuppK_sqfreePartK.mpr
    exact ⟨(mem_irredSuppK_iff (hD i).ne_zero).mpr ⟨w.monicP i,w.primeP i,
      (dvd_iff_multK_pos (w.monicP i) (w.primeP i).prime (hD i).ne_zero).mpr (by omega)⟩,v'⟩
  have hF := w.freezeGap
  have hT := w.targetGap
  have hM := w.otherGap
  have hx := w.targetA
  have hy := w.targetB
  have hbal := w.hbal
  let v : WideRows K := {
    α:=α, β:=β, J:=j, hbal:=by dsimp [α,β];omega
    R:=w.R,D:=D,P:=w.P,c:=fun i => w.c i*s i,U:=U,monicR:=w.monicR
    monicD:=hD,monicP:=w.monicP,primeP:=w.primeP,mark:=hPM,distinct:=w.distinct
    targetUnique:=fun h => w.targetUnique (hdiv 1 ▸ dvd_mul_of_dvd_right h _)
    targetUnit:= by
      intro h
      rcases (w.primeP 0).prime.dvd_mul.mp h with h|h
      · exact w.targetUnit h
      · exact (not_le_of_gt (hlarge 0)) (natDegree_le_of_dvd (hs 0 ▸ dvd_mul_of_dvd_right h _) hL.ne_zero)
    coprimeR:=w.coprimeR
    squarefull:=fun i => (squarefull_dvd_product (hd i).ne_zero (hD i).ne_zero).trans (hdiv i ▸ w.squarefull i)
    freezeGap:=by rw [hadd];dsimp [m];omega
    freezeA:=by dsimp [α,m];omega
    freezeB:=by dsimp [β,m];omega
    targetA:=by dsimp [α,m];omega
    targetB:=by dsimp [β,m];omega
    targetGap:=by rw [hadd];dsimp [m];omega
    primeGap:=by have := w.primeGap;omega
    gapPos:=hj
    rowGap:=by
      intro i
      have h := w.rowGap i
      have hdg := natDegree_le_of_dvd (hdiv i ▸ dvd_mul_left (D i) (d i)) (w.monicD i).ne_zero
      rw [hadd];dsimp [m];omega
    otherGap:=by rw [hadd];dsimp [m];omega }
  exact ⟨v,hadd,rfl,rfl,rfl,rfl⟩

private theorem physical_terminal (v : WideRows K) (height : ∀ (x : degreeLT K (v.α+v.β)) i,
    (v.U i+v.c i*x.1).natDegree≤(v.D i).natDegree) :
    |wAvg (fun x : degreeLT K (v.α+v.β) =>
      ∏ i,(muK ((v.U i+v.c i*x.1)^2+X*(v.D i)^2):ℝ))| ≤
      2*Real.exp (-(Real.log (qK K:ℝ))*(v.J:ℝ)/2048) := by
  let f (x : degreeLT K (v.α+v.β)) := ∏ i,(muK ((v.U i+v.c i*x.1)^2+X*(v.D i)^2):ℝ)
  have hh := v.mobius_box_power (fun i x => height (physicalBox v.hbal x) i)
  change |wAvg (fun x => f (physicalBox v.hbal x))|^2048≤_ at hh
  rw [physical_mean] at hh
  have hh' := (Real.le_rpow_inv_iff_of_pos (abs_nonneg (wAvg f)) (by positivity) (by norm_num : (0:ℝ)<2048)).mpr
    (show |wAvg f|^(2048:ℝ)≤5122*(qK K:ℝ)^(-(v.J:ℤ)) by
      simpa only [show (2048:ℝ)=((2048:ℕ):ℝ) by norm_num,Real.rpow_natCast] using hh)
  exact hh'.trans (terminal_exp (qK_cast_pos (K:=K)) v.J)

set_option maxHeartbeats 1200000 in
/-- Shrinking the physical box by the class modulus and dividing the two
conductors changes only the available margins. The same primes and frozen
modulus remain valid. -/
theorem sliced_terminal (w : WideRows K) {L : K[X]} (hL : L.Monic) {j : ℕ}
    (hj : 0<j) (hgap : L.natDegree+j≤w.J)
    (d s D U : Fin 2 → K[X]) (hd : ∀ i,(d i).Monic)
    (hdiv : ∀ i,w.D i=d i*D i) (hs : ∀ i,L=d i*s i)
    (hlarge : ∀ i,L.natDegree<(w.P i).natDegree)
    (hdeg : ∀ i (x : degreeLT K (w.α+w.β-L.natDegree)),
      (U i+(w.c i*s i)*x.1).natDegree≤(D i).natDegree) :
    |wAvg (fun x : degreeLT K (w.α+w.β-L.natDegree) =>
      ∏ i,(muK ((U i+(w.c i*s i)*x.1)^2+X*(D i)^2):ℝ))| ≤
        2*Real.exp (-(Real.log (qK K:ℝ))*(j:ℝ)/2048) := by
  obtain ⟨v,hvm,hjv,hD,hU,hc⟩ := exists_slicedRows w hL hj hgap d s D U hd hdiv hs hlarge
  let height (k : ℕ) := ∀ i (x : degreeLT K k), (U i+(w.c i*s i)*x.1).natDegree≤(D i).natDegree
  have transfer : height (v.α+v.β) := Eq.mpr (congrArg height hvm) hdeg
  have hv (x : degreeLT K (v.α+v.β)) (i : Fin 2) : (v.U i+v.c i*x.1).natDegree≤(v.D i).natDegree := by
    rw [hU,hc,hD];exact transfer i x
  have ans := physical_terminal v hv
  rw [hU,hc,hD,hjv] at ans
  let val (k : ℕ) := |wAvg (fun x : degreeLT K k => ∏ i, (muK ((U i+(w.c i*s i)*x.1)^2+X*(D i)^2):ℝ))|
  exact (congrArg val hvm).symm.le.trans ans

end SuperPolyChar2.Part42s
