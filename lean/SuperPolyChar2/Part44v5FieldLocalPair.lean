import SuperPolyChar2.Part44v3FieldRetention
import SuperPolyChar2.Part44v4FieldSignedRates
import SuperPolyChar2.Part44wFieldLambdaMoment

/-! # Signed local moments at the scheduled parameters over an even field -/
namespace SuperPolyChar2.Part44v
open Finset Filter Polynomial Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part32a Part37k Part39a Part39j Part42m Part42k Part42y Part42v
open scoped Classical Topology
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance fieldLocalMonics (n : ℕ) : Fintype (MonicDegK K n) := fintypeMonicDegK K n

private theorem mean_le_sixteen {A : ℕ} (f : MonicDegK K A→ℝ) (hf : ∀a,f a≤16) :
    wAvg f≤16 := by
  have hc : (Fintype.card (MonicDegK K A):ℝ)≠0 := by rw [card_monicDegK,Nat.cast_pow];exact (pow_pos (qK_cast_pos (K:=K)) A).ne'
  exact (Part41a.mean_mono hf).trans_eq (by simp [wAvg,nsmul_eq_mul,hc])

set_option maxHeartbeats 750000 in
theorem field_mobius_at_axis {n A B r m d t : ℕ} {h : K[X]} {π : Axis K r}
    (b c : MonicDegK K B) (N : WideGeometry A B r d m t) (v : RetainedPair h ![b,c] r)
    (hc : (A+r=2*d+1 ∧ h.natDegree<A+B) ∨ (A+r=2*d ∧ h.Monic ∧ h.natDegree=A+B+1))
    (dh : h.natDegree≤n) (hu : ¬π.1∣b.1*c.1) (hd : c.1*axisD π.1 (b.1*h)+b.1*axisD π.1 (c.1*h)≠0) :
    markedPair (A:=A) t muK h π b c ≤
      16*(5122*(qK K:ℝ)^(-((4*r:ℕ):ℤ)))^((2048:ℝ)⁻¹)+((d+B:ℕ):ℝ)^2*
        ((((r+3*B+n:ℕ):ℝ))*((qK K:ℝ)^t)⁻¹+2*(squarefullError K d B r+((qK K:ℝ)^r)⁻¹)) := by
  classical
  let bs : Fin 2→MonicDegK K B := ![b,c]
  obtain ⟨hm,hir,dπ⟩ := mem_monicIrredFinsetK_iff.mp π.2
  have hb := funext v.b_eq
  have he := field_mu_axis_bound (cut:=5*r) v.Z (fun _ => t) v.h_eq hm hir dπ N.split N.longPos
    N.axisFit N.markPos N.markFit N.shortMark (fun i => v.b_eq i ▸ (bs i).2.1)
    (fun i => by rw [v.b_eq i];exact (bs i).2.2) hc dh
    (by rw [v.b_eq,v.b_eq];exact hu) (by rw [v.b_eq,v.b_eq];exact hd)
    (fun i => v.squarefull hm hir dπ N.split N.longPos N.projPos N.shortFit hc i)
    (fun a ha p hp hits => v.axisCertificate (fun _ => t) N.geom (fun _ => N.squareFit)
      hm dπ N.longPos N.split hc a (by simpa only [hb] using ha) p hp
      (fun i => by simpa only [v.b_eq,v.h_eq] using hits i))
  dsimp only at he
  simp only [hb,←pair_weight,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at he
  have hpar : (h.natDegree<A+B ∧ (A+r)%2=1) ∨ (h.Monic ∧ h.natDegree=A+B+1 ∧ (A+r)%2=0) := by
    rcases hc with ⟨ho,hl⟩|⟨hp,hM,heq⟩
    · exact Or.inl ⟨hl,by omega⟩
    · exact Or.inr ⟨hM,heq,by omega⟩
  have estimates (a : MonicDegK K A) (x : MonicDegK K B) := actual_witness_le_four hm dπ N.markPos
    N.boxSize N.shortMark.le (by have := N.squareFit;omega) a x hpar
  have mean := mean_le_sixteen (fun a : MonicDegK K A =>
    primeWitness t π.1 b.1 h (axisD π.1 a.1)*primeWitness t π.1 c.1 h (axisD π.1 a.1))
    (fun a => (mul_le_mul (estimates a b).2 (estimates a c).2 (estimates a c).1 (by norm_num)).trans_eq (by norm_num))
  have ep : 0≤(5122*(qK K:ℝ)^(-((4*r:ℕ):ℤ)))^((2048:ℝ)⁻¹) :=
    Real.rpow_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤5122) (zpow_nonneg (Nat.cast_nonneg (qK K)) _)) _
  have hprod := (mul_le_mul_of_nonneg_left mean ep).trans_eq (mul_comm _ 16)
  exact he.trans (add_le_add hprod le_rfl)

end SuperPolyChar2.Part44v
