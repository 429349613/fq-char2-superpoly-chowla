import SuperPolyChar2.Part42u1FieldVariance
import SuperPolyChar2.Part42y2FieldAxisBound
import SuperPolyChar2.Part42k0AxisCertificate
import SuperPolyChar2.Part42m3SharedTargets

/-! # Retained signed two-point correlations on the narrow band -/
namespace SuperPolyChar2.Part42u
open Finset Polynomial Char2Chowla.Part27a1 Char2Chowla.Part27b1A Char2Chowla.Part27b2A
open SuperPolyChar2.Part32a SuperPolyChar2.Part32c SuperPolyChar2.Part32d SuperPolyChar2.Part34
open SuperPolyChar2.Part39a SuperPolyChar2.Part39f SuperPolyChar2.Part39j
open SuperPolyChar2.Part42j SuperPolyChar2.Part42n SuperPolyChar2.Part42m SuperPolyChar2.Part42k
open Part42y
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance (n : ℕ) : Fintype (degreeLT K n) := fintypeDegreeLTK K n
noncomputable local instance (n : ℕ) : Fintype (MonicDegK K n) := fintypeMonicDegK K n

noncomputable def narrowAxes (r : ℕ) (b : Fin 2 → K[X]) (h : K[X]) : Finset K[X] :=
  (monicIrredFinsetK K r).filter fun π => ¬ (π ∣ b 0*b 1 ∨
    b 1*axisD π (b 0*h)+b 0*axisD π (b 1*h)=0)

private theorem cardinal_complement {α : Type*} {s : Finset α} {P : α → Prop}
    {d₁ : DecidablePred P} {d₂ : DecidablePred (fun x => ¬P x)} {k : ℕ}
    (h : (@Finset.filter α P d₁ s).card≤k) :
    s.card-k≤(@Finset.filter α (fun x => ¬P x) d₂ s).card := by
  have hsum := @Finset.card_filter_add_card_filter_not α s P d₁ d₂
  have hh := Nat.eq_sub_of_add_eq ((Nat.add_comm _ _).trans hsum)
  exact (Nat.sub_le_sub_left h _).trans_eq hh.symm

theorem narrowAxes_card {r B : ℕ} (hr : 1≤r) (b : Fin 2 → K[X]) (h : K[X])
    (h0 : h≠0) (hb : ∀ i,b i≠0) (hd : ∀ i,(b i).natDegree=B) (hne : b 0≠b 1) :
    Iq K r-(2*B/r+1) ≤ (narrowAxes r b h).card := by
  have he := bad_raw_axes_card (hb 0) (hb 1) hne h0 hr
  rw [hd,hd,←two_mul] at he
  exact cardinal_complement he

set_option maxHeartbeats 1800000 in
/-- Exact CRT moments, the physical fibre and the three actual exceptional
conditions bound any real function with the stated signed fibre estimate. -/
theorem field_signed_of_local {A B r d m R cut n : ℕ} (H : Budget A B r d m R)
    (Z : RetainedInput K) (h : K[X])
    (h0 : h≠0) (hne : Z.b 0≠Z.b 1) (hb : ∀ i,(Z.b i).Monic) (hd : ∀ i,(Z.b i).natDegree=B)
    (hcase : (A+r=2*d+1 ∧ h.natDegree<A+B) ∨ (A+r=2*d ∧ h.Monic ∧ h.natDegree=A+B+1))
    (hsplit : d+m=A) (hpos : 0<A) (hr : 1≤r) (hrd : r ≤ d) (hh : h.natDegree≤n)
    (hmarks : ∀ i, 1 ≤ markers m i ∧ markers m i ≤ A) (hfit : markers m 0 ≤ d)
    (hax : 1<Iq K r-(2*B/r+1)) {e : ℝ} (he : 0≤e)
    (hSq : ∀ π ∈ narrowAxes r Z.b h, ∀ i, probMonicDegK K A
      (fun a => cut < (sqfullPartK (rows π (fun j => Z.core j*Z.root j)
        (fun j => Z.core j*Z.reduced j) a i)).natDegree) ≤ e)
    (f : K[X] → ℝ) (hf : ∀ a, |f a| ≤ 1) {ε : ℝ}
    (hsigned : ∀ π ∈ narrowAxes r Z.b h,
      let Y := fieldWeight (markers m) π Z.b (fun _ => h)
      let Bad := badRows π h Z.b (fun j => Z.core j*Z.root j) (fun j => Z.core j*Z.reduced j) (markers m 0) cut
      |wAvg (fun a : MonicDegK K A => Y a.1*f a.1)| ≤
        ε*wAvg (fun a : MonicDegK K A => Y a.1)+wAvg (fun a : MonicDegK K A => if Bad a.1 then Y a.1 else 0)) :
    |wAvg (fun a : MonicDegK K A => f a.1)| ≤
      ε + (2*(A:ℝ))^2*((d+B:ℕ):ℝ)^2 *
        ((((r+3*B+n:ℕ):ℝ)*((qK K:ℝ)^(markers m 0))⁻¹+2*(e+((qK K:ℝ)^r)⁻¹))+
          1/Real.sqrt ((Iq K r-(2*B/r+1):ℕ):ℝ)) := by
  classical
  let I := narrowAxes r Z.b h
  let t := markers m
  let c := fun i => Z.core i*Z.root i
  let z := fun i => Z.core i*Z.reduced i
  let p : ℝ := ((r+3*B+n:ℕ):ℝ)*((qK K:ℝ)^(t 0))⁻¹+2*(e+((qK K:ℝ)^r)⁻¹)
  let M : ℝ := ((d+B:ℕ):ℝ)^2
  have hI := narrowAxes_card hr Z.b h h0 (fun i => (hb i).ne_zero) hd hne
  have hI₂ : 1<I.card := hax.trans_le hI
  have hsub : I ⊆ monicIrredFinsetK K r := Finset.filter_subset _ _
  have hIprop (π) (hπ : π ∈ I) := mem_monicIrredFinsetK_iff.mp (hsub hπ)
  have hshape π (hv : π ∈ I) (a : MonicDegK K A) i :
      (rows π Z.b (fun i => Z.b i*h) a.1 i).Monic ∧
        (rows π Z.b (fun i => Z.b i*h) a.1 i).natDegree=d+B := by
    unfold rows
    rw [axisD_dil]
    exact raw_row_degree (hIprop _ hv).1 (hIprop _ hv).2.2 (hb _) (hd _) hcase a
  have hs (π) (hv : π ∈ I) :
      |wAvg (fun a : MonicDegK K A => fieldWeight t π Z.b (fun _ => h) a.1*f a.1)| ≤
        ε*(((primeTuples K t).card:ℝ)/(qK K:ℝ)^(∑ i,t i))+M*p := by
    let Bad := badRows π h Z.b c z (t 0) cut
    have hdt : π.natDegree=r := (hIprop _ hv).2.2
    have hbad := field_bad_cost Z t (hIprop _ hv).1 (hIprop _ hv).2.1 hdt hsplit hpos hrd
      (hmarks 0).1 hfit (by change B < markers m 0; have := H.large 0; omega) hb hd hcase hh
      (fun hz => (Finset.mem_filter.mp hv).2 (Or.inl hz))
      (fun hz => (Finset.mem_filter.mp hv).2 (Or.inr hz)) (hSq π hv)
    have hm' := (hsigned π hv).trans (add_le_add le_rfl hbad)
    obtain ⟨τ,hτ,hne⟩ := I.exists_mem_ne hI₂ π
    have hmoment := (raw_moments H (hsub hv) (hsub hτ) hne.symm Z.b (fun _ => h)
      (fun i => (hb i).ne_zero) (fun i => (hd i).le)).1
    exact hm'.trans_eq (by rw [show wAvg (fun a : MonicDegK K A => fieldWeight t π Z.b (fun _ => h) a.1)=_ from hmoment])
  have v := narrow_variance H Z.b (fun _ => h) (fun i => (hb i).ne_zero) (fun i => (hd i).le) I hsub hI₂
    hmarks (fun π hv a i => ⟨(hshape π hv a i).1,(hshape π hv a i).2.le⟩) (fun a => f a.1) (fun a => hf a.1) (ε:=ε) (P:=p)
    (by dsimp [p]; positivity) hs
  apply v.trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add le_rfl
  apply one_div_le_one_div_of_le (by exact Real.sqrt_pos.mpr (by exact_mod_cast Nat.zero_lt_of_lt hax))
  apply Real.sqrt_le_sqrt
  exact_mod_cast hI

end SuperPolyChar2.Part42u
