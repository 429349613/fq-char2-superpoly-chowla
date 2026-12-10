import SuperPolyChar2.Part44u1MaskedFourCorners
import SuperPolyChar2.Part44u2WeightedMasks
import SuperPolyChar2.Part44u2aScaledRectangle

/-! # The full shift box recovered from homogeneous output layers -/
namespace SuperPolyChar2.Part44u
open Polynomial Finset Char2Chowla.Part27a1 Part39a Part44t
open scoped Classical
variable {K X Y : Type*} [Field K] [Fintype K]
  [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
noncomputable local instance (n : ℕ) : Fintype (degreeLT K n) := fintypeDegreeLTK K n

/-- Assemble the actual shifted rectangle on one fixed nonzero leading
coefficient and degree. The four-point estimate is charged only on
distinct products. -/
theorem masked_rectangle_bound (f:K[X]→ℤ) (hf:∀ x,|f x|≤1)
    (a:X→K[X]) (b:Y→K[X]) (ha:Function.Injective a) (hb:Function.Injective b)
    (han:∀ i,a i≠0) (hbn:∀ j,b j≠0) {D l:ℕ} (hl:l<D) (c:Kˣ)
    (hbox:∀ i j,a i*b j∈degreeLT K D) {E:ℝ} (hE:0≤E)
    (H : ∀ z:Fin 4→K[X], Function.Injective z → z 0∈degreeLT K D →
      |maskedAverage D f z l (c:K)|≤((qK K:ℝ)^l/(qK K:ℝ)^D)*E) :
    wAvg (fun h:degreeLT K D=>rectangle (fun i j=>(masked f l (c:K) (a i*b j+h.1):ℝ)))≤
      ((qK K:ℝ)^l/(qK K:ℝ)^D)*(E+3/(Fintype.card X:ℝ)+1/(Fintype.card Y:ℝ)) := by
  have hq : 0<(qK K:ℝ) := by exact_mod_cast (Fintype.card_pos : 0<Fintype.card K)
  apply scaled_rectangle_bound a b ha hb han hbn (fun h : degreeLT K D => fun z=>(masked f l (c:K) (z+h.1):ℝ))
    (div_pos (pow_pos hq _) (pow_pos hq _)) hE
  · intro i k j s
    let z := corners (a i) (a k) (b j) (b s)
    have hh := masked_four_trivial c.ne_zero hl f hf z (hbox i j)
    apply (le_abs_self _).trans
    simpa only [maskedAverage,Int.cast_prod,add_comm] using hh
  · intro i k j s hz
    let z := corners (a i) (a k) (b j) (b s)
    have hh:=H z hz (hbox i j)
    apply (le_abs_self _).trans
    simpa only [maskedAverage,Int.cast_prod,add_comm] using hh

/-- Every nonzero term has one degree and one nonzero leading coefficient. -/
theorem sum_output_masks {D : ℕ} (f:K[X]→ℤ) (hf:f 0=0) (x:K[X]) (hx:x∈degreeLT K D) :
    (∑ s : Fin D × Kˣ, masked f s.1 (s.2:K) x)=f x := by
  classical
  by_cases h0 : x=0
  · subst x;simp [masked,hf]
  let i : Fin D := ⟨x.natDegree,natDegree_lt_of_mem_degreeLTK hx h0⟩
  let c : Kˣ := Units.mk0 x.leadingCoeff (leadingCoeff_ne_zero.mpr h0)
  rw [Finset.sum_eq_single (i,c)]
  · simp [masked,shell,i,c]
  · rintro ⟨j,b⟩ _ hne
    apply ite_eq_right
    rintro ⟨hj,hb⟩
    exact hne (Prod.ext (Fin.ext hj.symm) (Units.ext hb.symm))
  · simp

/-- Uniform layer bounds imply a full-box adaptive estimate for every
array of admissible polynomial shifts. This includes the degree-drop
output when the shift has the same degree as the base polynomial. -/
theorem adaptive_mask_bound (f:K[X]→ℤ) (hf:f 0=0) (z:X→Y→K[X]) {D:ℕ}
    (hz:∀ a b,z a b∈degreeLT K D) {E:ℝ} (hE:0≤E)
    (H : ∀ l:Fin D,∀ c:Kˣ,
      wAvg (fun h:degreeLT K D=>rectangle (fun a b=>(masked f l (c:K) (z a b+h.1):ℝ)))≤E)
    {t:ℝ} (ht:0<t) :
    wAvg (fun h:degreeLT K D=>if adaptiveBad (fun h a b=>(f (z a b+h.1):ℝ)) t h then (1:ℝ) else 0)≤
      ((qK K:ℝ)*D)^4*E/t^4 := by
  classical
  let M (s:Fin D×Kˣ) (h:degreeLT K D) (a:X) (b:Y) : ℝ := masked f s.1 (s.2:K) (z a b+h.1)
  have lsum (h : degreeLT K D) (a:X) (b:Y) : ∑ s,M s h a b=(f (z a b+h.1):ℝ) := by
    dsimp only [M]
    exact_mod_cast sum_output_masks f hf _ (add_mem (hz a b) h.2)
  have h := uniform_mask_exception M (fun s=>H s.1 s.2) ht
  simp only [lsum] at h
  apply h.trans
  apply div_le_div_of_nonneg_right _ (pow_nonneg ht.le _)
  apply mul_le_mul_of_nonneg_right _ hE
  apply pow_le_pow_left₀ (by positivity)
  have units : Fintype.card Kˣ≤qK K := Fintype.card_le_of_injective ((↑):Kˣ→K) Units.val_injective
  have he : Fintype.card (Fin D×Kˣ)≤qK K*D := by
    rw [Fintype.card_prod,Fintype.card_fin,Nat.mul_comm]
    exact Nat.mul_le_mul_right D units
  exact_mod_cast he

end SuperPolyChar2.Part44u
