import SuperPolyChar2.Part42k0AxisCertificate
import SuperPolyChar2.Part42nNarrowPairMoments
import SuperPolyChar2.Part42dBandwidthBudgets
import SuperPolyChar2.Part41eFrozenRows

/-! # Construct the actual two-row certificate from retained prime hits -/

namespace SuperPolyChar2.Part42k1
open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27a3A Char2Chowla.Part27b2A
open SuperPolyChar2.Part32a SuperPolyChar2.Part34 SuperPolyChar2.Part41e SuperPolyChar2.Part42k
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

def freezeCap (G H : ℕ) := 2+2*G+4*H

/-- These are purely numerical parameters. The conductor bound d+B covers
both the fixed and moving shift geometries. -/
structure Geometry (m J d B r G H : ℕ) (t : Fin 2→ℕ) : Prop where
  primeLarge : ∀ i,B+r<t i
  Rsmall : freezeCap G H<t 0
  frozen : J+2*freezeCap G H≤ m
  frozenB : freezeCap G H≤ m/2
  targetA : (m+1)/2≤ t 0
  targetGap : J+t 0≤ m
  primeGap : J<t 0
  gapPos : 0<J
  rowGap : ∀ i,d+B+J≤ m+t i
  otherGap : t 1+J≤ m

noncomputable def actualF (Z : RetainedInput K) (a : K[X]) (i : Fin 2) :=
  (Z.core i*Z.root i)^2*a+Z.core i*Z.reduced i

theorem clear_original_hit (Z : RetainedInput K) (π a : K[X]) (i : Fin 2) :
    Z.b i*axisD π a+axisD π (Z.b i*Z.h i) =
      Z.g i*Z.root i*axisD π (actualF Z a i) := by
  rw [Z.b_eq i,Z.h_eq i,show Z.g i*(Z.core i*Z.root i^2)*(Z.g i*Z.reduced i)=
    (Z.g i*Z.root i)^2*(Z.core i*Z.reduced i) by ring,axisD_mul_sq]
  unfold actualF
  rw [axisD_add,axisD_mul_sq]
  ring

omit [Fintype K] [CharP K 2] in
/-- The small freeze polynomial contains every exceptional gcd and every
repeated row factor. Its degree bound is independent of the chosen hits. -/
private theorem freeze_spec (g D : Fin 2 → K[X]) {G H : ℕ}
    (hg : ∀ i,(g i).Monic) (dg : ∀ i,(g i).natDegree≤G)
    (dh : ∀ i,(sqfullPartK (D i)).natDegree≤H) :
    let R := freezeMod D*(g 0*g 1)
    R.Monic ∧ R.natDegree≤freezeCap G H ∧ (∀ i,g i∣R) ∧ ∀ i,sqfullPartK (D i)∣R := by
  intro R
  have hf : (freezeMod D).Monic := (monic_X_pow 2).mul
    (Polynomial.monic_prod_of_monic _ _ (fun i _ => (sqfullPartK_monic (D i)).pow 2))
  have hfdeg := freeze_degree D dh
  have deg : R.natDegree≤freezeCap G H := by
    have d₁ := natDegree_mul_le (p:=freezeMod D) (q:=g 0*g 1)
    have d₂ := natDegree_mul_le (p:=g 0) (q:=g 1)
    dsimp only [R,freezeCap]
    have h₀ := dg 0
    have h₁ := dg 1
    omega
  refine ⟨hf.mul ((hg 0).mul (hg 1)),deg,?_,?_⟩
  · intro i
    apply dvd_mul_of_dvd_right
    fin_cases i
    · exact dvd_mul_right _ _
    · exact dvd_mul_left _ _
  · intro i
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_right
    exact (dvd_pow_self _ (by decide : 2≠0)).trans
      (Finset.dvd_prod_of_mem (fun j => (sqfullPartK (D j))^2) (mem_univ i))

/-- A regular monic base point and two genuine prime hits give every field
of the certificate for the signed Möbius mean. Target uniqueness alone
also forces the two markers to be distinct, including equal-degree choices. -/
theorem certificate {m J d B r G H : ℕ} {t : Fin 2→ℕ} (N : Geometry m J d B r G H t)
    {π a : K[X]} (hπm : π.Monic) (dπ : π.natDegree=r)
    (Z : RetainedInput K) (p : Fin 2→K[X]) (hp : ∀ i,p i∈monicIrredFinsetK K (t i))
    (hits : ∀ i,p i ∣ Z.b i*axisD π a+axisD π (Z.b i*Z.h i))
    (hg : ∀ i,(Z.g i).Monic) (dg : ∀ i,(Z.g i).natDegree≤G)
    (hb : ∀ i,Z.b i≠0) (db : ∀ i,(Z.b i).natDegree≤B)
    (ds : ∀ i,(Z.core i*Z.root i).natDegree≤B)
    (hm : ∀ i,(actualF Z a i).Monic)
    (hdeg : ∀ i,(π*actualF Z a i).natDegree=2*(d+(Z.core i*Z.root i).natDegree)+1)
    (height : r+(m-1)≤d)
    (axisU : ∀ i,¬π∣axisD π (actualF Z a i))
    (hsf : ∀ i,(sqfullPartK (axisD π (actualF Z a i))).natDegree≤H)
    (ho : ¬p 0∣axisD π (actualF Z a 1)) (hHt : ∀ i,H<t i) :
    Nonempty (AxisCertificate m J π a Z p) := by
  let D (i:Fin 2) := axisD π (actualF Z a i)
  let U (i:Fin 2) := axisE π (actualF Z a i)
  let c (i:Fin 2) := π*(Z.core i*Z.root i)
  let R := freezeMod D*(Z.g 0*Z.g 1)
  have box : (m+1)/2+m/2=m := by omega
  have facts (i:Fin 2) := axisD_monic_and_deg_of_odd_prod hπm (hm i) (hdeg i)
  have prime (i) := mem_monicIrredFinsetK_iff.mp (hp i)
  have degreeP (i) : (p i).natDegree=t i := (prime i).2.2
  have large (i) := N.primeLarge i
  have divD (i) : p i ∣ D i := by
    have h := hits i
    rw [clear_original_hit] at h
    apply ((prime i).2.1.prime.dvd_mul.mp h).resolve_left
    intro he
    have hbi : p i∣Z.b i := he.trans ⟨Z.core i*Z.root i,by rw [Z.b_eq i];ring⟩
    have ht := natDegree_le_of_dvd hbi (hb i)
    have := db i
    rw [degreeP] at ht
    have := large i
    omega
  have marked (i) : p i∈irredSuppK (sqfreePartK (D i)) := by
    have hfull : ¬p i∣sqfullPartK (D i) := by
      intro h
      have he := natDegree_le_of_dvd h (sqfullPartK_monic _).ne_zero
      rw [degreeP] at he
      exact (not_le_of_gt (hHt i)) (he.trans (hsf i))
    have dv := divD i
    rw [monic_eq_sqfreePartK_mul_sqfullPartK (show (D i).Monic from (facts i).1)] at dv
    exact (mem_irredSuppK_iff (sqfreePartK_monic _).ne_zero).mpr
      ⟨(prime i).1,(prime i).2.1,((prime i).2.1.prime.dvd_mul.mp dv).resolve_right hfull⟩
  have hdist : Function.Injective p := by
    intro i j he
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (ho (he ▸ divD 1))
    · exact False.elim (ho (he.symm ▸ divD 1))
    · rfl
  obtain ⟨Rmon,Rdeg,Rg,Rsf⟩ := freeze_spec Z.g D hg dg hsf
  have cdeg (i) : (c i).natDegree ≤ r+(Z.core i*Z.root i).natDegree :=
    dπ ▸ natDegree_mul_le
  have c0 (i) : c i≠0 := by
    apply mul_ne_zero hπm.ne_zero
    intro eq
    apply hb i
    have he : Z.b i=Z.g i*((Z.core i*Z.root i)*Z.root i) := by rw [Z.b_eq i];ring
    rw [he,eq,zero_mul,mul_zero]
  let w : WideRows K := {
    α := (m+1)/2, β := m/2, J := J, hbal := by omega, R := R, D := D, P := p, c := c, U := U,
    monicR := Rmon, monicD := fun i => (facts i).1, monicP := fun i => (prime i).1, primeP := fun i => (prime i).2.1,
    mark := marked, distinct := hdist, targetUnique := ho,
    targetUnit := by
      intro h
      have hle := (natDegree_le_of_dvd h (c0 0)).trans (cdeg 0)
      rw [degreeP] at hle
      have := large 0
      have := ds 0
      omega
    coprimeR := by
      apply IsCoprime.symm
      apply (prime 0).2.1.coprime_iff_not_dvd.mpr
      intro he
      have hle := (natDegree_le_of_dvd he Rmon.ne_zero).trans Rdeg
      rw [degreeP] at hle
      exact (not_le_of_gt N.Rsmall) hle
    squarefull := Rsf
    freezeGap := by rw [box];exact (Nat.add_le_add_left (Nat.mul_le_mul_left 2 Rdeg) J).trans N.frozen
    freezeA := Rdeg.trans (N.frozenB.trans (by omega))
    freezeB := Rdeg.trans N.frozenB
    targetA := (degreeP 0) ▸ N.targetA
    targetB := (degreeP 0) ▸ (le_trans (by omega : m/2≤(m+1)/2) N.targetA)
    targetGap := by rw [box,degreeP];simpa [Nat.add_comm] using N.targetGap
    primeGap := (degreeP 0) ▸ N.primeGap
    gapPos := N.gapPos
    rowGap := by
      intro i
      rw [box,degreeP,show (D i).natDegree=d+(Z.core i*Z.root i).natDegree from (facts i).2.1]
      have := ds i
      have := N.rowGap i
      omega
    otherGap := by rw [box,degreeP];exact N.otherGap }
  exact ⟨⟨w,box,rfl,rfl,Rg,fun _ => rfl,fun _ => rfl,fun _ => rfl,axisU,fun i =>
    ⟨(facts i).2.2.trans (facts i).2.1.symm.le,(by
      change (c i).natDegree+(m-1) ≤ (D i).natDegree
      rw [(facts i).2.1]
      have := cdeg i
      omega)⟩⟩⟩

/-- The narrow-band exact-moment witnesses meet the concrete two-row
certificate inequalities without changing the Walsh terminal. -/
theorem narrow_geometry {A B r d m G H : ℕ} (N : Part42n.Budget A B r d m (freezeCap G H))
    (hr : 0<r) : Geometry m (4*r) d B r G H (Part42n.markers m) where
  primeLarge i := by have := N.large i;omega
  Rsmall := by have := N.large 0;omega
  frozen := by have := N.frozen;omega
  frozenB := N.frozenB
  targetA := N.targetA
  targetGap := by have := N.targetGap;omega
  primeGap := N.primeGap
  gapPos := by omega
  rowGap := N.rowGap
  otherGap := N.otherGap

/-- Common-degree markers on the wide band meet exactly the same physical
certificate, including the squarefull factor and both gcds. -/
theorem wide_geometry {A B n r d m G H : ℕ} (hr : 1≤r) (hs : 20000*r≤n)
    (hnlo : n≤A+B+1) (hnhi : A+B≤n) (hc : 4*B+1000*r≤n) (hB : n≤20*B)
    (hp : 2*d≤A+r ∧ A+r≤2*d+1) (hsp : d+m=A) (hcap : freezeCap G H≤100*r) :
    Geometry m (4*r) d B r G H (fun _ => max ((A+3)/4) (B+160*r)) := by
  let T := max ((A+3)/4) (B+160*r)
  have h := Part42d.wide_band_budget hr hs hnlo hnhi hc hB hp hsp (R:=0) (by omega)
  have e₁ : (m+1)/2≤T := h.1
  have e₂ : T+4*r≤ m := h.2.1
  have e₃ : d+B-T+4*r≤ m := h.2.2.1
  have e₄ : B+160*r≤T := Nat.le_max_right ..
  change Geometry m (4*r) d B r G H (fun _ => T)
  constructor <;> (try intro i) <;> omega

omit [Fintype K] [CharP K 2] in
/-- Either leading-degree arrangement supplies the physical row degree and
monicity used by the Möbius certificate. -/
theorem leading_shape {A r d : ℕ} {π a c z : K[X]} (hπm : π.Monic) (dπ : π.natDegree=r)
    (ha : a.Monic) (da : a.natDegree=A) (hc : c.Monic)
    (h : (A+r=2*d+1 ∧ z.natDegree<A+2*c.natDegree) ∨
      (A+r=2*d ∧ z.Monic ∧ z.natDegree=A+2*c.natDegree+1)) :
    (c^2*a+z).Monic ∧ (π*(c^2*a+z)).natDegree=2*(d+c.natDegree)+1 := by
  have hm := (hc.pow 2).mul ha
  have hd : (c^2*a).natDegree=A+2*c.natDegree := by
    rw [natDegree_mul (hc.pow 2).ne_zero ha.ne_zero,hc.natDegree_pow,da];omega
  rcases h with ⟨hp,hz⟩|⟨hp,hz,dz⟩
  · have lt : z.degree < (c^2*a).degree :=
      degree_le_natDegree.trans_lt (by rw [degree_eq_natDegree hm.ne_zero,hd];exact_mod_cast hz)
    have hm' := hm.add_of_left lt
    refine ⟨hm',?_⟩
    rw [natDegree_mul hπm.ne_zero hm'.ne_zero,dπ,natDegree_add_eq_left_of_degree_lt lt,hd]
    omega
  · have lt : (c^2*a).degree < z.degree := by
      rw [degree_eq_natDegree hm.ne_zero,degree_eq_natDegree hz.ne_zero,hd,dz]
      exact_mod_cast Nat.lt_succ_self _
    have hm' : (c^2*a+z).Monic := by rw [add_comm];exact hz.add_of_left lt
    refine ⟨hm',?_⟩
    rw [natDegree_mul hπm.ne_zero hm'.ne_zero,dπ,natDegree_add_eq_right_of_degree_lt lt,dz]
    omega

end SuperPolyChar2.Part42k1
