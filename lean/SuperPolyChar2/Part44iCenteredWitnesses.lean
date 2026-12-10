import SuperPolyChar2.Part44bTraceSieve
import SuperPolyChar2.Part42gPrimePairCount

/-! # Fourier expansion of the centered prime witnesses on genuine slopes -/
namespace SuperPolyChar2.Part44i
open Finset Polynomial Char2Chowla.Part27a1 Char2Chowla.Part27b2A Char2Chowla.Part25d1
open Part39a Part32a Part42b Part44b Part42g
open scoped Classical
variable {F : Type*} [Field F] [Fintype F] [CharP F 2]
noncomputable abbrev V (F : Type*) [Field F] := degreeLT F
noncomputable local instance centeredTraceBox (t : ℕ) : Fintype (V F t) := fintypeDegreeLTK F t

noncomputable def fractions (t : ℕ) : Finset (F[X] × F[X]) :=
  monicIrredFinsetK F t ×ˢ ((univ : Finset (V F t)).erase 0).image Subtype.val

omit [CharP F 2] in
theorem mem_fractions {t : ℕ} {z : F[X] × F[X]} (hz : z∈fractions (F:=F) t) :
    z.1.Monic ∧ Irreducible z.1 ∧ z.1.natDegree=t ∧ z.2≠0 ∧ z.2.natDegree<t := by
  obtain ⟨hp,hu⟩ := Finset.mem_product.mp hz
  obtain ⟨v,hv,he⟩ := Finset.mem_image.mp hu
  have hn : v.1≠0 := fun hh => (mem_erase.mp hv).1 (Subtype.ext hh)
  exact ⟨(mem_monicIrredFinsetK_iff.mp hp).1,(mem_monicIrredFinsetK_iff.mp hp).2.1,
    (mem_monicIrredFinsetK_iff.mp hp).2.2,he ▸ hn,he ▸ natDegree_lt_of_mem_degreeLTK v.2 hn⟩

omit [CharP F 2] in
theorem sum_fractions (t : ℕ) (f : F[X]→F[X]→ℝ) :
    (∑ z : ↥(fractions (F:=F) t), f z.1.1 z.1.2) =
      ∑ p : ↥(monicIrredFinsetK F t), ∑ u ∈ (univ : Finset (V F t)).erase 0, f p.1 u.1 := by
  classical
  rw [Finset.sum_coe_sort (fractions (F:=F) t) (fun z => f z.1 z.2),fractions,Finset.sum_product,
    Finset.sum_coe_sort (monicIrredFinsetK F t) (fun p => ∑ u ∈ (univ : Finset (V F t)).erase 0, f p u.1)]
  exact sum_congr rfl fun p _ => sum_image (f := f p) Subtype.val_injective.injOn

omit [Fintype F] in
theorem primeSign_zero_num (p x : F[X]) : primeSign p 0 x=1 := by
  simp [primeSign,frequencyWord,walshSign_zero]

omit [Fintype F] in
theorem primeSign_sq (p u x : F[X]) : (primeSign p u x)^2=1 := by
  rw [sq,←primeSign_add,CharTwo.add_self_eq_zero]
  simp [primeSign,frequencyWord,walshSign_zero]

omit [Fintype F] [CharP F 2] in
private theorem shifted_mod {p b : F[X]} (hp : Irreducible p) (hb : ¬p∣b) (u x : F[X]) :
    p∣b*x+u ↔ p∣x+residue p b u := by
  have hc := denominator_cleared hp hb u
  have hm : p∣b*(x+residue p b u) ↔ p∣b*x+u := by
    have he : b*(x+residue p b u) = (b*x+u)+(b*residue p b u-u) := by ring
    rw [he,dvd_add_left hc]
  exact hm.symm.trans ⟨fun h => (hp.prime.dvd_mul.mp h).resolve_left hb,fun h => dvd_mul_of_dvd_right h _⟩

/-- Sum over actual divisibility conditions, centered prime by prime. -/
noncomputable def centered (t : ℕ) (a b h x : F[X]) : ℝ := by
  classical
  exact ∑ p : ↥(monicIrredFinsetK F t),
    ((if p.1 ∣ b*x+axisD a (b*h) then 1 else 0) - ((qK F:ℝ)^t)⁻¹)

noncomputable def phase (a b h : F[X]) (z : F[X] × F[X]) : ℝ :=
  primeSign z.1 z.2 (residue z.1 b (axisD a (b*h)))

theorem centered_fourier {t : ℕ} (ht : 0<t) (a b h x : F[X]) (hb : b≠0)
    (db : b.natDegree<t) :
    (qK F:ℝ)^t * centered t a b h x =
      ∑ z : ↥(fractions (F:=F) t), phase a b h z.1 * primeSign z.1.1 z.1.2 x := by
  classical
  rw [sum_fractions (F:=F) t (fun p u => phase a b h (p,u)*primeSign p u x),centered,Finset.mul_sum]
  apply sum_congr rfl
  intro p _
  obtain ⟨hp,hi,hd⟩ := mem_monicIrredFinsetK_iff.mp p.2
  have hb' : ¬p.1∣b := fun hv => (not_le_of_gt db) (hd ▸ natDegree_le_of_dvd hv hb)
  let r := residue p.1 b (axisD a (b*h))
  have hqpos : 0<(qK F:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=F))
  have hor := residue_orthogonality hp hd ht (x+r)
  rw [wAvg,card_degreeLTK,Nat.cast_pow,div_eq_iff (by positivity)] at hor
  have hs := (univ : Finset (V F t)).sum_erase_add (fun u => primeSign p.1 u.1 (x+r)) (mem_univ 0)
  simp only [Submodule.coe_zero,primeSign_zero_num] at hs
  rw [shifted_mod hi hb',show residue p.1 b (axisD a (b*h))=r by rfl]
  have hx (u : V F t) : phase a b h (p.1,u.1)*primeSign p.1 u.1 x=primeSign p.1 u.1 (x+r) := by
    rw [primeSign_add,mul_comm];rfl
  simp only [hx]
  have hpow : (qK F:ℝ)^t≠0 := by positivity
  rw [mul_sub,mul_inv_cancel₀ hpow]
  linarith

noncomputable def pairedCoefficient {I : Type*} [Fintype I] (b : I→F[X]) (c : I→ℝ)
    (π τ h : F[X]) (z w : F[X] × F[X]) : ℝ :=
  ∑ i, (c i*phase τ (b i) h w)*phase π (b i) h z

theorem centered_pair_fourier {t : ℕ} (ht : 0<t) {I : Type*} [Fintype I] (b : I→F[X])
    (nb : ∀i,b i≠0) (db : ∀i,(b i).natDegree<t) (c : I→ℝ) (π τ h x y : F[X]) :
    ((qK F:ℝ)^t)^2 * (∑ i,(c i*centered t π (b i) h x)*centered t τ (b i) h y) =
    ∑ z : ↥(fractions (F:=F) t), (∑ w : ↥(fractions (F:=F) t),
      pairedCoefficient b c π τ h z.1 w.1 *primeSign w.1.1 w.1.2 y)*primeSign z.1.1 z.1.2 x := by
  rw [Finset.mul_sum]
  have hf (i:I) : ((qK F:ℝ)^t)^2*(c i*centered t π (b i) h x*centered t τ (b i) h y) =
      (∑ z : ↥(fractions (F:=F) t), ∑ w : ↥(fractions (F:=F) t),
          ((c i*phase τ (b i) h w.1)*phase π (b i) h z.1 *primeSign w.1.1 w.1.2 y)*
            primeSign z.1.1 z.1.2 x) := by
    rw [show ((qK F:ℝ)^t)^2*(c i*centered t π (b i) h x*centered t τ (b i) h y) =
      ((qK F:ℝ)^t*centered t π (b i) h x)*(c i*((qK F:ℝ)^t*centered t τ (b i) h y)) by ring,
      centered_fourier ht _ _ _ _ (nb i) (db i),centered_fourier ht _ _ _ _ (nb i) (db i),
      Finset.sum_mul,Finset.mul_sum]
    apply sum_congr rfl;intro z _
    rw [Finset.mul_sum]
    exact sum_congr rfl fun w _ => by ring
  simp_rw [hf]
  rw [Finset.sum_comm]
  apply sum_congr rfl;intro z _
  rw [Finset.sum_comm,Finset.sum_mul]
  apply sum_congr rfl;intro w _
  simp [pairedCoefficient,Finset.sum_mul]

end SuperPolyChar2.Part44i
