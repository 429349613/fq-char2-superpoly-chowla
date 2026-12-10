import SuperPolyChar2.Part42m3SharedTargets
import SuperPolyChar2.Part42k2aMarkedFubini

/-! # Actual two-row conductor weights over a finite field of characteristic two -/
namespace SuperPolyChar2.Part42y
open Finset Polynomial
open Char2Chowla.Part27a1 Char2Chowla.Part27a3A Char2Chowla.Part27b1A Char2Chowla.Part27b2A
open Part32a Part34 Part39a Part39f Part39j Part42k Part42m
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance fieldWitnessMonic (A : ℕ) : Fintype (MonicDegK K A) := fintypeMonicDegK K A
noncomputable local instance fieldWitnessBox (A : ℕ) : Fintype (degreeLT K A) := fintypeDegreeLTK K A

/-- Count both prime markers on the original two affine slopes. -/
noncomputable def fieldWeight (t : Fin 2→ℕ) (π : K[X]) (b h : Fin 2→K[X]) (a : K[X]) : ℝ :=
  conductorWeight t (rows π b (fun i => b i*h i) a)

theorem fieldWeight_nonneg (t : Fin 2→ℕ) (π : K[X]) (b h : Fin 2→K[X]) (a : K[X]) :
    0≤fieldWeight t π b h a := by
  rw [fieldWeight,conductorWeight_eq_card]
  positivity

theorem fieldWeight_invariant (t : Fin 2→ℕ) (π : K[X]) (b h : Fin 2→K[X]) (a u : K[X]) :
    fieldWeight t π b h (a+π*u^2)=fieldWeight t π b h a := by
  apply congrArg (conductorWeight t)
  funext i
  simp only [rows,axisD_dil,axisD_add_pi_mul_sq]

theorem fieldWeight_hits {t : Fin 2→ℕ} {π a : K[X]} {b h : Fin 2→K[X]}
    (hy : 0<fieldWeight t π b h a) :
    ∃ p : Fin 2→K[X], (∀i,p i∈monicIrredFinsetK K (t i)) ∧
      ∀ i,p i ∣ b i*axisD π a+axisD π (b i*h i) := by
  choose p mon irr hits deg using fun i : Fin 2 =>
    conductorWeight_has_marker (show conductorWeight t (rows π b (fun i => b i*h i) a)≠0 from hy.ne') i
  exact ⟨p,fun i => mem_monicIrredFinsetK_iff.mpr ⟨mon i,irr i,deg i⟩,
    fun i => by simpa only [rows,axisD_dil] using hits i⟩

/-- The large value of the raw witness is bounded directly by the number
of distinct prime divisors of the two original conductors. -/
theorem fieldWeight_bound {A B r d : ℕ} (t : Fin 2→ℕ) {π h : K[X]} (b : Fin 2→K[X])
    (hm : π.Monic) (hπ : π.natDegree=r) (hb : ∀i,(b i).Monic) (hbd : ∀i,(b i).natDegree=B)
    (hc : (A+r=2*d+1 ∧ h.natDegree<A+B) ∨ (A+r=2*d ∧ h.Monic ∧ h.natDegree=A+B+1))
    (a : MonicDegK K A) : |fieldWeight t π b (fun _ => h) a.1|≤((d+B:ℕ):ℝ)^2 := by
  have sh (i) := raw_row_degree hm hπ (hb i) (hbd i) hc a
  apply abs_conductorWeight_le (d:=d+B)
  · intro i
    simpa only [rows,axisD_dil] using (sh i).1
  · intro i
    simpa only [rows,axisD_dil] using (sh i).2.le

/-- The true signed local pair is bounded by its certified fibre estimate
and the original marker mass on exceptional fibres. -/
theorem field_signed_pair {A m J : ℕ} (π : K[X]) (hi : Irreducible π) (hbox : π.natDegree+2*m≤A+1)
    (Z : RetainedInput K) (t : Fin 2→ℕ) (Bad : MonicDegK K A→Prop) [DecidablePred Bad]
    (hc : ∀ a : MonicDegK K A, ¬Bad a → ∀p : Fin 2→K[X], (∀i,p i∈monicIrredFinsetK K (t i)) →
      (∀i,p i∣ Z.b i*axisD π a.1+axisD π (Z.b i*Z.h i)) → Nonempty (AxisCertificate m J π a.1 Z p)) :
    let Y := fieldWeight t π Z.b Z.h
    |wAvg (fun a : MonicDegK K A => Y a.1*∏ i,(muK (Z.b i*a.1+Z.h i):ℝ))| ≤
      (5122*(qK K:ℝ)^(-(J:ℤ)))^((2048:ℝ)⁻¹)*wAvg (fun a : MonicDegK K A => Y a.1)+
        wAvg (fun a : MonicDegK K A => if Bad a then Y a.1 else 0) := by
  intro Y
  let f (a:K[X]) := ∏ i,(muK (Z.b i*a+Z.h i):ℝ)
  let ε := (5122*(qK K:ℝ)^(-(J:ℤ)))^((2048:ℝ)⁻¹)
  have hf (a) : |f a|≤1 := by
    unfold f
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => by exact_mod_cast abs_muK_le_one _)
  have H (a : MonicDegK K A) (ha : ¬Bad a) (hy : 0<Y a.1) :
      |@wAvg (degreeLT K m) (fintypeDegreeLTK K m) (fun u => f (a.1+π*u.1^2))|≤ε := by
    obtain ⟨p,hp,hits⟩ := fieldWeight_hits hy
    obtain ⟨C⟩ := hc a ha p hp hits
    exact C.mean_le hi
  exact marked_fubini π hbox Y f (fieldWeight_nonneg t π Z.b Z.h) (fieldWeight_invariant t π Z.b Z.h)
    hf Bad (ε:=ε) (by dsimp only [ε];positivity) H

end SuperPolyChar2.Part42y
