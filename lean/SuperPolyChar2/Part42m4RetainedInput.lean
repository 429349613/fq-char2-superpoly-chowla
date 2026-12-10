import SuperPolyChar2.Part42k1AxisCertificate
import SuperPolyChar2.Part42m3SharedTargets

/-! # Constructing the signed marked-fibre input from two retained raw slopes -/
namespace SuperPolyChar2.Part42m
open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27a3A Char2Chowla.Part27b1A Char2Chowla.Part27b2A
open SuperPolyChar2.Part32a SuperPolyChar2.Part34 SuperPolyChar2.Part37k
open SuperPolyChar2.Part39j SuperPolyChar2.Part42k
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- Actual retained data for the two unaltered short-factor samples. -/
structure RetainedPair {B : ℕ} (h : K[X]) (b : Fin 2 → MonicDegK K B) (r : ℕ) where
  Z : RetainedInput K
  b_eq : ∀ i, Z.b i = (b i).1
  h_eq : ∀ i, Z.h i = h
  gm : ∀ i, (Z.g i).Monic
  corem : ∀ i, (Z.core i).Monic
  rootm : ∀ i, (Z.root i).Monic
  gdeg : ∀ i, (Z.g i).natDegree ≤ r
  rootdeg : ∀ i, (Z.root i).natDegree ≤ r
  slope_degree : ∀ i, (Z.core i*Z.root i).natDegree ≤ B

omit [Fintype K] [CharP K 2] in
theorem exists_retained_pair {B : ℕ} (h : K[X]) (b : Fin 2 → MonicDegK K B) (r : ℕ)
    (hkeep : ∀ i, ¬ exceptSlope h r (b i).1) : Nonempty (RetainedPair h b r) := by
  classical
  choose g e N S R hgm hem hbe hN hcop hSm hSf hRm he hR using fun i =>
    Part39p.fixed_shift_class_factors (b i).2.1 r (no_large_square_of_retained (hkeep i))
  let Z : RetainedInput K :=
    { b := fun i => (b i).1, h := fun _ => h, g := g, core := S, root := R, reduced := N
      b_eq := fun i => (hbe i).trans (by rw [he i])
      h_eq := hN, sqfree := hSf, coprime := fun i => (he i) ▸ hcop i }
  refine ⟨⟨Z,fun _ => rfl, fun _ => rfl,hgm,hSm,hRm,fun i => ?_,hR,fun i => ?_⟩⟩
  · exact common_divisor_degree_le_of_retained (b i).2.1.ne_zero (hkeep i) ⟨e i,hbe i⟩ ⟨N i,hN i⟩
  · have hdiv : S i*R i ∣ (b i).1 := ⟨g i*R i,by rw [hbe i,he i];ring⟩
    exact (Polynomial.natDegree_le_of_dvd hdiv (b i).2.1.ne_zero).trans_eq (b i).2.2

namespace RetainedPair
variable {B r : ℕ} {h : K[X]} {b : Fin 2 → MonicDegK K B}

omit [Fintype K] [CharP K 2] in
private theorem degrees (p : RetainedPair h b r) {A : ℕ} (i : Fin 2)
    (hA : 0<A) :
    let c := p.Z.core i*p.Z.root i
    let z := p.Z.core i*p.Z.reduced i
    (h.natDegree<A+B → z.natDegree<A+2*c.natDegree) ∧
    (h.Monic → h.natDegree=A+B+1 → z.Monic ∧ z.natDegree=A+2*c.natDegree+1) := by
  dsimp only
  have hb' : (b i).1=p.Z.g i*(p.Z.core i*(p.Z.root i)^2) := (p.b_eq i).symm.trans (p.Z.b_eq i)
  have hh' : h=p.Z.g i*p.Z.reduced i := (p.h_eq i).symm.trans (p.Z.h_eq i)
  have hbdeg := congrArg natDegree hb'
  rw [(b i).2.2,natDegree_mul (p.gm i).ne_zero ((p.corem i).mul ((p.rootm i).pow 2)).ne_zero,
    natDegree_mul (p.corem i).ne_zero ((p.rootm i).pow 2).ne_zero,(p.rootm i).natDegree_pow] at hbdeg
  rw [natDegree_mul (p.corem i).ne_zero (p.rootm i).ne_zero]
  constructor
  · intro hlow
    by_cases hn : p.Z.reduced i=0
    · rw [hn,mul_zero,natDegree_zero]
      omega
    · rw [natDegree_mul (p.corem i).ne_zero hn]
      have hd := congrArg natDegree hh'
      rw [natDegree_mul (p.gm i).ne_zero hn] at hd
      omega
  · intro hmon htop
    have hz : (p.Z.reduced i).Monic := Monic.of_mul_monic_left (p.gm i) (hh' ▸ hmon)
    refine ⟨(p.corem i).mul hz,?_⟩
    rw [natDegree_mul (p.corem i).ne_zero hz.ne_zero]
    have hd := congrArg natDegree hh'
    rw [natDegree_mul (p.gm i).ne_zero hz.ne_zero] at hd
    omega

omit [Fintype K] [CharP K 2] in
/-- The two genuine reduced polynomial rows are monic with the required parity. -/
theorem shape (p : RetainedPair h b r) {A d : ℕ} {π : K[X]} (hπ : π.Monic) (hr : π.natDegree=r)
    (hn : 0<A) (hcase : (A+r=2*d+1 ∧ h.natDegree<A+B) ∨
      (A+r=2*d ∧ h.Monic ∧ h.natDegree=A+B+1)) (a : MonicDegK K A) (i : Fin 2) :
    let c := p.Z.core i*p.Z.root i
    let z := p.Z.core i*p.Z.reduced i
    (c^2*a.1+z).Monic ∧ (π*(c^2*a.1+z)).natDegree=2*(d+c.natDegree)+1 := by
  intro c z
  apply Part42k1.leading_shape hπ hr a.2.1 a.2.2 ((p.corem i).mul (p.rootm i))
  rcases hcase with ⟨ho,hl⟩ | ⟨he,hm,hh⟩
  · exact Or.inl ⟨ho,(p.degrees i hn).1 hl⟩
  · exact Or.inr ⟨he,(p.degrees i hn).2 hm hh⟩

theorem squarefull (p : RetainedPair h b r) {A d m : ℕ} {π : K[X]} (hπ : π.Monic)
    (hπi : Irreducible π) (hr : π.natDegree=r) (hs : d+m=A) (hn : 0<A) (hd : 0<d) (hbfit : B ≤ d)
    (hcase : (A+r=2*d+1 ∧ h.natDegree<A+B) ∨ (A+r=2*d ∧ h.Monic ∧ h.natDegree=A+B+1)) (i : Fin 2) :
    probMonicDegK K A (fun a => 5*r < (sqfullPartK
      (axisD π ((p.Z.core i*p.Z.root i)^2*a+p.Z.core i*p.Z.reduced i))).natDegree) ≤
      squarefullError K d B r := by
  have hc : IsCoprime (p.Z.core i) (p.Z.reduced i) := (p.Z.coprime i).of_mul_left_left
  have hsh := p.degrees i hn
  rw [show 5*r=r+2*(r+r) by omega]
  rcases hcase with ⟨ho,hl⟩ | ⟨he,hmon,hh⟩
  · exact odd_conductor_squarefull hπ hπi hr ho hs hn hd (p.corem i) (p.rootm i) (p.Z.sqfree i)
      hc (p.slope_degree i) hbfit (p.rootdeg i) (hsh.1 hl)
  · obtain ⟨hzm,hzd⟩ := hsh.2 hmon hh
    exact moving_conductor_squarefull hπ hπi hr he hs hd (p.corem i) (p.rootm i) (p.Z.sqfree i)
      hc (p.slope_degree i) hbfit (p.rootdeg i) hzm hzd

/-- The three local exceptional conditions required by the marked cell certificate,
for the same unaltered witness as in the large-sieve variance. -/
theorem axis_fields_of_not_badRows (p : RetainedPair h b r) (π a P : K[X]) {t cut : ℕ}
    (hPm : P ∈ monicIrredFinsetK K t) (hBT : B<t)
    (hit : P ∣ (b 0).1*axisD π a+axisD π ((b 0).1*h))
    (hgood : ¬ badRows π h (fun i => (b i).1) (fun i => p.Z.core i*p.Z.root i)
      (fun i => p.Z.core i*p.Z.reduced i) t cut a) :
    let D := fun i => axisD π ((p.Z.core i*p.Z.root i)^2*a+p.Z.core i*p.Z.reduced i)
    (∀ i, ¬π∣D i) ∧ (∀ i,(sqfullPartK (D i)).natDegree≤cut) ∧ ¬P∣D 1 := by
  intro D
  refine ⟨fun i hz => hgood (Or.inr ⟨i,Or.inr hz⟩),
    fun i => le_of_not_gt (fun e => hgood (Or.inr ⟨i,Or.inl e⟩)),?_⟩
  intro hD
  obtain ⟨_,hPi,hPt⟩ := mem_monicIrredFinsetK_iff.mp hPm
  have hd : P ∣ (p.Z.core 1*p.Z.root 1)*axisD π a+axisD π (p.Z.core 1*p.Z.reduced 1) := by
    simpa only [D,axisD_dil] using hD
  have he := retained_witness_iff ((p.b_eq 1).symm.trans (p.Z.b_eq 1))
    ((p.h_eq 1).symm.trans (p.Z.h_eq 1)) (p.gm 1) (p.corem 1) (p.rootm 1) π (axisD π a)
    hPi (show (b 1).1.natDegree<P.natDegree by rw [(b 1).2.2,hPt];exact hBT)
  exact hgood (Or.inl ⟨P,hPm,hit,he.mpr hd⟩)

end RetainedPair
end SuperPolyChar2.Part42m
