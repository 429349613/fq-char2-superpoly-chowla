import SuperPolyChar2.Part42u3FieldLocal
import SuperPolyChar2.Part42z2TruncationTransfer
import SuperPolyChar2.Part42k2aMarkedFubini
import SuperPolyChar2.Part42m4RetainedInput

/-! # The signed Liouville pair on both narrow-band height branches -/
namespace SuperPolyChar2.Part42aa
open Finset Polynomial Char2Chowla.Part27a1 Char2Chowla.Part27b1A Char2Chowla.Part27b2A
open Part32a Part32c Part32d Part34 Part37k Part39a Part39j Part42j Part42k Part42n Part42m
open Part42u Part42y Part42z
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance (n : ℕ) : Fintype (degreeLT K n) := fintypeDegreeLTK K n
noncomputable local instance (n : ℕ) : Fintype (MonicDegK K n) := fintypeMonicDegK K n

/-- The moment and exceptional-set factors of the two prime markers apply
to the bounded truncated head. The final two tails refer to the unmarked input. -/
theorem narrow_lambda_of_fibres {A B r d m R n j : ℕ} (H : Budget A B r d m R)
    {bs : Fin 2 → MonicDegK K B} {h : K[X]} (v : RetainedPair h bs r)
    (h₀ : h≠0) (hne : bs 0≠bs 1)
    (hcase : (A+r=2*d+1 ∧ h.natDegree<A+B) ∨ (A+r=2*d ∧ h.Monic ∧ h.natDegree=A+B+1))
    (hsp : d+m=A) (hA : 4≤A) (hd : 0<d) (hBA : 2*B+2≤A) (hBd : B≤d)
    (hr : 1≤r) (hrd : r≤d) (dh : h.natDegree≤n)
    (hmarks : ∀ i, 1 ≤ markers m i ∧ markers m i≤A) (hfit : markers m 0≤d)
    (hax : 1<Iq K r-(2*B/r+1)) {η : ℝ} (hη : 0≤η)
    (hl : ∀ π ∈ narrowAxes r v.Z.b h, ∀ a : MonicDegK K A,
      ¬badRows π h v.Z.b (fun i => v.Z.core i*v.Z.root i) (fun i => v.Z.core i*v.Z.reduced i)
        (markers m 0) (5*r) a.1 →
      0 < fieldWeight (markers m) π v.Z.b (fun _ => h) a.1 →
      |wAvg (fun u : degreeLT K m => headProduct v.Z j (a.1+π*u.1^2))| ≤ η) :
    |wAvg (fun a : MonicDegK K A => ∏ i, (lambdaK ((bs i).1*a.1+h):ℝ))| ≤
      η + (2*(A:ℝ))^2*((d+B:ℕ):ℝ)^2*
      ((((r+3*B+n:ℕ):ℝ)*((qK K:ℝ)^(markers m 0))⁻¹+2*(squarefullError K d B r+((qK K:ℝ)^r)⁻¹))+
      1/Real.sqrt ((Iq K r-(2*B/r+1):ℕ):ℝ)) +
      4*(2*((qK K:ℝ)^j)⁻¹+2*(qK K:ℝ)^(((A+B+1)/2:ℕ):ℝ)/(qK K:ℝ)^A) := by
  classical
  have hbs (i) : (v.Z.b i).Monic := v.b_eq i ▸ (bs i).2.1
  have hdb (i) : (v.Z.b i).natDegree=B := v.b_eq i ▸ (bs i).2.2
  have hhead := field_signed_of_local (cut:=5*r) H v.Z h h₀
    (by rw [v.b_eq,v.b_eq]; exact fun he => hne (Subtype.ext he)) hbs hdb hcase hsp
    (by omega) hr hrd dh hmarks hfit hax (e:=squarefullError K d B r)
    (by unfold squarefullError;positivity)
    (fun π hp i => by
      have hh := mem_monicIrredFinsetK_iff.mp (Finset.mem_filter.mp hp).1
      exact v.squarefull hh.1 hh.2.1 hh.2.2 hsp (by omega) hd hBd hcase i)
    (headProduct v.Z j) (headProduct_abs_le v.Z j) (ε:=η) (by
      intro π hp Y Bad
      have hh := mem_monicIrredFinsetK_iff.mp (Finset.mem_filter.mp hp).1
      have hm : π.natDegree+2*m≤A+1 := hh.2.2 ▸ H.axisCRT
      apply marked_fubini π hm Y (headProduct v.Z j) _ _ (headProduct_abs_le v.Z j) (fun a => Bad a.1) hη (hl π hp)
      · exact fieldWeight_nonneg _ _ _ _
      · exact fieldWeight_invariant _ _ _ _)
  have hdr : h.natDegree≤A+B+1 := by rcases hcase with ⟨_,hv⟩|⟨_,_,hv⟩ <;> omega
  have de (i : Fin 2) : (v.Z.core i*(v.Z.root i)^2).natDegree≤B :=
    ((natDegree_le_of_dvd ((v.b_eq i).symm.trans (v.Z.b_eq i) ▸ dvd_mul_left _ _) (bs i).2.1.ne_zero)).trans_eq (bs i).2.2
  have dz (i : Fin 2) : (v.Z.reduced i).natDegree≤A+B+1 := by
    have hdiv : v.Z.reduced i ∣ h := ⟨v.Z.g i,(v.h_eq i).symm.trans ((v.Z.h_eq i).trans (mul_comm ..))⟩
    exact (natDegree_le_of_dvd hdiv h₀).trans hdr
  have hv := liouville_pair_of_head (j:=j) v.Z hA hBA (fun i => (v.corem i).mul ((v.rootm i).pow 2)) de dz
  simp_rw [v.b_eq,v.h_eq] at hv
  exact hv.trans (add_le_add hhead le_rfl)

end SuperPolyChar2.Part42aa
