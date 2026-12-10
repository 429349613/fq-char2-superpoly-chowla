import SuperPolyChar2.Part42r5NarrowVariance
import SuperPolyChar2.Part42k0AxisCertificate
import SuperPolyChar2.Part42m3SharedTargets

/-! # Retained signed two-point correlations on the narrow band -/
namespace SuperPolyChar2.Part42r
open Finset Polynomial Char2Chowla.Part27a1 Char2Chowla.Part27b1A Char2Chowla.Part27b2A
open SuperPolyChar2.Part32a SuperPolyChar2.Part32c SuperPolyChar2.Part32d SuperPolyChar2.Part34
open SuperPolyChar2.Part39a SuperPolyChar2.Part39f SuperPolyChar2.Part39j
open SuperPolyChar2.Part42j SuperPolyChar2.Part42n SuperPolyChar2.Part42m SuperPolyChar2.Part42k
open scoped Classical
noncomputable local instance (n : ℕ) : Fintype (degreeLT F n) := fintypeDegreeLTK F n
noncomputable local instance (n : ℕ) : Fintype (MonicDegK F n) := fintypeMonicDegK F n

noncomputable def narrowAxes (r : ℕ) (b : Fin 2 → F[X]) (h : F[X]) : Finset F[X] :=
  (monicIrredFinsetK F r).filter fun π => ¬ (π ∣ b 0*b 1 ∨
    b 1*axisD π (b 0*h)+b 0*axisD π (b 1*h)=0)

private theorem cardinal_complement {α : Type*} {s : Finset α} {P : α → Prop}
    {d₁ : DecidablePred P} {d₂ : DecidablePred (fun x => ¬P x)} {k : ℕ}
    (h : (@Finset.filter α P d₁ s).card≤k) :
    s.card-k≤(@Finset.filter α (fun x => ¬P x) d₂ s).card := by
  have hsum := @Finset.card_filter_add_card_filter_not α s P d₁ d₂
  have hh := Nat.eq_sub_of_add_eq ((Nat.add_comm _ _).trans hsum)
  exact (Nat.sub_le_sub_left h _).trans_eq hh.symm

theorem narrowAxes_card {r B : ℕ} (hr : 1≤r) (b : Fin 2 → F[X]) (h : F[X])
    (h0 : h≠0) (hb : ∀ i,b i≠0) (hd : ∀ i,(b i).natDegree=B) (hne : b 0≠b 1) :
    Iq F r-(2*B/r+1) ≤ (narrowAxes r b h).card := by
  have he := bad_raw_axes_card (hb 0) (hb 1) hne h0 hr
  rw [hd,hd,←two_mul] at he
  exact cardinal_complement he

set_option maxHeartbeats 1800000 in
/-- Exact CRT moments, the physical fibre and the three actual exceptional
conditions bound any real function with the stated signed fibre estimate. -/
theorem narrow_signed_of_local {A B r d m R cut n : ℕ} (H : Budget A B r d m R)
    (Z : RetainedInput F) (h : F[X])
    (h0 : h≠0) (hne : Z.b 0≠Z.b 1) (hb : ∀ i,(Z.b i).Monic) (hd : ∀ i,(Z.b i).natDegree=B)
    (hcase : (A+r=2*d+1 ∧ h.natDegree<A+B) ∨ (A+r=2*d ∧ h.Monic ∧ h.natDegree=A+B+1))
    (hsplit : d+m=A) (hpos : 0<A) (hr : 1≤r) (hrd : r ≤ d) (hh : h.natDegree≤n)
    (hmarks : ∀ i, 1 ≤ markers m i ∧ markers m i ≤ A) (hfit : markers m 0 ≤ d)
    (hax : 1<Iq F r-(2*B/r+1)) {e : ℝ} (he : 0≤e)
    (hSq : ∀ π ∈ narrowAxes r Z.b h, ∀ i, probMonicDegK F A
      (fun a => cut < (sqfullPartK (rows π (fun j => Z.core j*Z.root j)
        (fun j => Z.core j*Z.reduced j) a i)).natDegree) ≤ e)
    (f : F[X] → ℝ) (hf : ∀ a, |f a| ≤ 1) {ε : ℝ}
    (hsigned : ∀ π ∈ narrowAxes r Z.b h,
      let Y := rawWeight (markers m) π Z.b (fun _ => h)
      let Bad := badRows π h Z.b (fun j => Z.core j*Z.root j) (fun j => Z.core j*Z.reduced j) (markers m 0) cut
      |wAvg (fun a : MonicDegK F A => Y a.1*f a.1)| ≤
        ε*wAvg (fun a : MonicDegK F A => Y a.1)+wAvg (fun a : MonicDegK F A => if Bad a.1 then Y a.1 else 0)) :
    |wAvg (fun a : MonicDegK F A => f a.1)| ≤
      ε + (2*(A:ℝ))^2*((d+B:ℕ):ℝ)^2 *
        ((((r+3*B+n:ℕ):ℝ)*((2:ℝ)^(markers m 0))⁻¹+2*(e+((2:ℝ)^r)⁻¹))+
          1/Real.sqrt ((Iq F r-(2*B/r+1):ℕ):ℝ)) := by
  classical
  let I := narrowAxes r Z.b h
  let t := markers m
  let c := fun i => Z.core i*Z.root i
  let z := fun i => Z.core i*Z.reduced i
  let p : ℝ := ((r+3*B+n:ℕ):ℝ)*((2:ℝ)^(t 0))⁻¹+2*(e+((2:ℝ)^r)⁻¹)
  let M : ℝ := ((d+B:ℕ):ℝ)^2
  have hI := narrowAxes_card hr Z.b h h0 (fun i => (hb i).ne_zero) hd hne
  have hI₂ : 1<I.card := hax.trans_le hI
  have hsub : I ⊆ monicIrredFinsetK F r := Finset.filter_subset _ _
  have hIprop (π) (hπ : π ∈ I) := mem_monicIrredFinsetK_iff.mp (hsub hπ)
  have hshape π (hv : π ∈ I) (a : MonicDegK F A) i :
      (rows π Z.b (fun i => Z.b i*h) a.1 i).Monic ∧
        (rows π Z.b (fun i => Z.b i*h) a.1 i).natDegree=d+B := by
    unfold rows
    rw [axisD_dil]
    exact raw_row_degree (hIprop _ hv).1 (hIprop _ hv).2.2 (hb _) (hd _) hcase a
  have hs (π) (hv : π ∈ I) :
      |wAvg (fun a : MonicDegK F A => rawWeight t π Z.b (fun _ => h) a.1*f a.1)| ≤
        ε*(((primeTuples F t).card:ℝ)/(qK F:ℝ)^(∑ i,t i))+M*p := by
    let Bad := badRows π h Z.b c z (t 0) cut
    have hdt : π.natDegree=r := (hIprop _ hv).2.2
    have hunit (i) : ¬π ∣ c i := by
      intro hh
      have hc : c i ∣ Z.b i := ⟨Z.g i*Z.root i,by rw [Z.b_eq i];dsimp [c];ring⟩
      have hh' := hh.trans hc
      apply (Finset.mem_filter.mp hv).2
      apply Or.inl
      fin_cases i
      · exact dvd_mul_of_dvd_left hh' _
      · exact dvd_mul_of_dvd_right hh' _
    have hdet : Z.b 1*axisD π (Z.b 0*h)+Z.b 0*axisD π (Z.b 1*h)≠0 :=
      fun heq => (Finset.mem_filter.mp hv).2 (Or.inr heq)
    have hbd (i) : (axisD π (Z.b i*h)).natDegree ≤ r+B+n :=
      (axisD_natDegree_le hdt.le (Polynomial.natDegree_mul_le (p:=Z.b i) (q:=h))).trans
        (by rw [hd];omega)
    have hdD : (Z.b 1*axisD π (Z.b 0*h)+Z.b 0*axisD π (Z.b 1*h)).natDegree ≤ r+3*B+n := by
      apply (Polynomial.natDegree_add_le ..).trans
      apply max_le <;> apply Polynomial.natDegree_mul_le.trans <;> rw [hd]
      · have := hbd 0;omega
      · have := hbd 1;omega
    have hdP : probMonicDegK F A Bad ≤ p := by
      have hpp := badRows_density Z.b c z (hIprop _ hv).1 (hIprop _ hv).2.1 hdt
        (hcase.imp And.left And.left) hsplit hpos hrd (hmarks 0).1 hfit
        (hb 0).ne_zero (by rw [hd];have := H.large 0;omega) hdet hunit (hSq π hv)
      rw [show qK F=2 by decide,Nat.cast_ofNat] at hpp
      exact hpp.trans (add_le_add (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (Nat.div_le_self _ _).trans hdD) (by positivity)) le_rfl)
    have hbad : wAvg (fun a : MonicDegK F A => if Bad a.1 then rawWeight t π Z.b (fun _ => h) a.1 else 0) ≤ M*p := by
      apply (le_abs_self _).trans
      have hh' := weighted_bad_le (fun a : MonicDegK F A => Bad a.1)
        (fun a => rawWeight t π Z.b (fun _ => h) a.1) (M:=M) (fun a _ => by
          rw [rawWeight_eq];exact abs_conductorWeight_le (d:=d+B) (fun i => (hshape π hv a i).1)
            (fun i => (hshape π hv a i).2.le))
      apply hh'.trans
      rw [card_monicDegK,Nat.cast_pow,mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hdP (sq_nonneg _)
    have hm' := (hsigned π hv).trans (add_le_add le_rfl hbad)
    obtain ⟨τ,hτ,hne⟩ := I.exists_mem_ne hI₂ π
    have hmoment := (raw_moments H (hsub hv) (hsub hτ) hne.symm Z.b (fun _ => h)
      (fun i => (hb i).ne_zero) (fun i => (hd i).le)).1
    exact hm'.trans_eq (by rw [show wAvg (fun a : MonicDegK F A => rawWeight t π Z.b (fun _ => h) a.1)=_ from hmoment])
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

end SuperPolyChar2.Part42r
