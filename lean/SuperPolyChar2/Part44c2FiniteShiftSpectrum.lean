import SuperPolyChar2.Part41pUniformity

/-! # Mean square of an arbitrary weighted family of translates on a binary group -/
namespace SuperPolyChar2.Part44c
open Finset Char2Chowla.Part25d1 SuperPolyChar2.Part39a
open scoped Classical

variable {G I : Type*} [AddCommGroup G] [Fintype G] [Fintype I]

private theorem shifted_sum (f : G→ℝ) (γ : G→+ZMod 2) (v : G) :
    ∑ x,walshSign (γ x)*f (x+v)=walshSign (γ v)*∑ x,walshSign (γ x)*f x := by
  have eq (x) : walshSign (γ x)*f (x+v)=
      walshSign (γ v)*(walshSign (γ (x+v))*f (x+v)) := by
    rw [map_add,walshSign_add]
    have hh := walshSign_sq (γ v)
    linear_combination -(walshSign (γ x)*f (x+v))*hh
  simp_rw [eq]
  rw [←Finset.mul_sum]
  congr 1
  exact Equiv.sum_comp (Equiv.addRight v) (fun x => walshSign (γ x)*f x)

/-- The repeated input shifts may have any prescribed finite multiplicity.
Weights may be chosen using the samples, and are fixed as the translating
variable ranges over the group. -/
theorem translated_mean_square (h2 : ∀ x : G,x+x=0) (f : G→ℝ) {H : ℝ}
    (hhat : ∀ γ : G→+ZMod 2, |walshHat f γ|≤H)
    (p : I→G) (w : I→ℝ) (hw : ∀ i,|w i|≤1) (M : ℕ)
    (hm : ∀ z, (univ.filter (fun i => p i=z)).card≤M) [Nonempty I] :
    wAvg (fun x : G => (wAvg (fun i => w i*f (x+p i)))^2) ≤
      H^2*((Fintype.card G:ℝ)*M/(Fintype.card I:ℝ)) := by
  classical
  let d (z:G) := ∑ i∈univ.filter (fun i => p i=z), w i
  let g (x:G) := wAvg (fun i => w i*f (x+p i))
  let N : ℝ := Fintype.card G
  let S : ℝ := Fintype.card I
  have hN : 0<N := by dsimp [N];exact_mod_cast (Fintype.card_pos : 0<Fintype.card G)
  have hS : 0<S := by dsimp [S];exact_mod_cast (Fintype.card_pos : 0<Fintype.card I)
  have hist (γ:G→+ZMod 2) : ∑ i,w i*walshSign (γ (p i))=N*walshHat d γ := by
    have hu := Finset.sum_fiberwise_of_maps_to (s:=univ) (t:=univ) (g:=p) (fun _ _ => Finset.mem_univ _) (fun i => w i*walshSign (γ (p i)))
    rw [walshHat,←mul_assoc,show N*(1/(Fintype.card G:ℝ))=1 by dsimp [N];field_simp,one_mul,←hu]
    apply Finset.sum_congr rfl
    intro z _
    dsimp [d]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2,mul_comm])
  have spectral (γ:G→+ZMod 2) : walshHat g γ=(N/S)*(walshHat f γ*walshHat d γ) := by
    have eq (x i) : walshSign (γ x)*(w i*f (x+p i)) = w i*(walshSign (γ x)*f (x+p i)) := by ring
    have sum := calc
      (∑ x, walshSign (γ x)*g x) = (∑ i, w i*(∑ x,walshSign (γ x)*f (x+p i)))/S := by
        simp only [g,wAvg,←mul_div_assoc,Finset.mul_sum,←Finset.sum_div,eq]
        rw [Finset.sum_comm]
      _ = (N*walshHat d γ)*(∑ x,walshSign (γ x)*f x)/S := by
        simp_rw [shifted_sum]
        rw [←hist,Finset.sum_mul]
        simp only [mul_assoc]
    change (1/N)*(∑ x,walshSign (γ x)*g x)=_
    rw [sum]
    unfold walshHat
    dsimp only [N,S]
    ring
  have energy : (∑ z,(d z)^2) ≤ M*S := by
    have he (z : G) : (d z)^2 ≤ ∑ i∈univ.filter (fun i => p i=z), (M:ℝ) := by
      let s := univ.filter (fun i => p i=z)
      have hs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) w
      simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at hs
      have hsq (i : I) : (w i)^2≤1 := by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hw i) 2
      calc _ ≤ (s.card:ℝ)*∑ i∈s,(w i)^2 := hs
           _ ≤ (M:ℝ)*∑ _i∈s,(1:ℝ) := mul_le_mul (by exact_mod_cast hm z) (sum_le_sum (fun i _ => hsq i))
             (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _)
           _ = _ := by simp [s,mul_comm]
    apply (Finset.sum_le_sum (fun z _ => he z)).trans_eq
    rw [Finset.sum_fiberwise_of_maps_to (g:=p) (t:=univ) (fun _ _ => mem_univ _)]
    simp [S,mul_comm]
  have pval (v : G→ℝ) : wAvg (fun x => (v x)^2) = ∑ γ : G→+ZMod 2,(walshHat v γ)^2 := by
    rw [parseval_l2 h2 v,wAvg,one_div_mul_eq_div]
  change wAvg (fun x => (g x)^2)≤_
  rw [pval]
  have phi (γ : G→+ZMod 2) : (walshHat g γ)^2 ≤ ((N/S)^2*H^2)*(walshHat d γ)^2 := by
    rw [spectral,mul_pow,mul_pow,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hhat γ) 2
  apply (Finset.sum_le_sum (fun γ _ => phi γ)).trans
  rw [←Finset.mul_sum,parseval_l2 h2 d]
  have hu := mul_le_mul_of_nonneg_left energy (show 0≤(N/S)^2*H^2*(1/N) by positivity)
  change (N/S)^2*H^2*(1/N*∑ z,d z^2)≤H^2*(N*M/S)
  apply (by rwa [←mul_assoc] : _≤(N/S)^2*H^2*(1/N)*(M*S)).trans_eq
  field_simp

end SuperPolyChar2.Part44c
