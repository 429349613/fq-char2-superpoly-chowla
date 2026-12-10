import SuperPolyChar2.Part43aTwinSquarefree
import SuperPolyChar2.Part43aFixedOrbitBias
import SuperPolyChar2.Part43eBinaryReduction

/-! # The contribution of free translation orbits modulo eight -/

namespace SuperPolyChar2.Part43e

open Polynomial Finset Char2Chowla.Part27a1 SuperPolyChar2.Part43a
attribute [local instance] fintypeMonicDegK

/-- A commuting pair of involutions. The bit chooses one element from each
orbit of the first involution. Only the free four-element orbits contribute. -/
theorem sum_mod_eight_of_orbits {X : Type*} [Fintype X] (a b : X → X)
    (color : X → Bool) (w : X → ZMod 8)
    (haa : ∀ x, a (a x) = x) (hbb : ∀ x, b (b x) = x)
    (hab : ∀ x, b (a x) = a (b x)) (hflip : ∀ x, color (a x) = !(color x))
    (hwa : ∀ x, w (a x) = w x) (hwb : ∀ x, w (b x) = w x)
    (hfour : ∀ x, 4 * w x = 0)
    (hfixed : ∀ x, b x = x ∨ b x = a x → w x = 0) :
    ∑ x, w x = 0 := by
  classical
  let z := fun x => if color x then 2 * w x else 0
  have hd : ∑ x, (z x - w x) = 0 := by
    apply Finset.sum_ninvolution a
    · intro x
      dsimp [z]
      rw [hwa,hflip]
      cases color x <;> simp <;> ring
    · intro x _ h
      have hc := hflip x
      rw [h] at hc
      cases he : color x <;> simp [he] at hc
    · simp
    · exact haa
  let g := fun x => if color (b x) = color x then b x else a (b x)
  have hc (x) : color (g x) = color x := by
    dsimp [g]
    split_ifs with h
    · exact h
    · rw [hflip]
      cases h₁ : color (b x) <;> cases h₂ : color x <;> simp_all
  have hw (x) : w (g x) = w x := by dsimp [g]; split_ifs <;> simp only [hwa,hwb]
  have hg (x) : g (g x) = x := by
    by_cases h : color (b x) = color x
    · have hx : g x = b x := ite_eq_left h
      simp [hx,g,hbb,h.symm]
    · have hx : g x = a (b x) := ite_eq_right h
      have hne : color (a x) ≠ color x := by rw [hflip]; cases color x <;> decide
      have he : b (g x) = a x := by rw [hx,hab,hbb]
      change (if color (b (g x)) = color (g x) then b (g x) else a (b (g x))) = x
      rw [he, hc,ite_eq_right hne,haa]
  have hz : ∑ x, z x = 0 := by
    apply Finset.sum_ninvolution g
    · intro x
      dsimp only [z]
      rw [hc,hw]
      cases color x <;> simp
      linear_combination hfour x
    · intro x hnz h
      apply hnz
      have hf : b x = x ∨ b x = a x := by
        dsimp [g] at h
        split_ifs at h with he
        · exact Or.inl h
        · exact Or.inr ((haa (b x)).symm.trans (congrArg a h))
      simp [z,hfixed x hf]
    · simp
    · exact hg
  rw [Finset.sum_sub_distrib,hz] at hd
  simpa using hd

private noncomputable def addOne {n : ℕ} (hn : 0<n) (x : MonicDegK (ZMod 2) n) :
    MonicDegK (ZMod 2) n :=
  ⟨x.1+1, SuperPolyChar2.Part32d.monic_add_shift_of_lt x.2.1 x.2.2 (by simpa using hn)⟩

private noncomputable def shiftX {n : ℕ} (x : MonicDegK (ZMod 2) n) :
    MonicDegK (ZMod 2) n :=
  ⟨Polynomial.taylor 1 x.1, by simpa [Monic] using x.2⟩

private theorem shift_val {n : ℕ} (x : MonicDegK (ZMod 2) n) :
    (shiftX x).1 = translating x.1 := by simp [shiftX,translating,taylor_apply]

/-- On a degree layer the only arithmetic input needed beyond symmetry
is the sign on the fixed translated polynomials. -/
theorem correlation_mod_eight_of_fixed {n : ℕ} (hn : 0<n)
    (hfixed : ∀ x : MonicDegK (ZMod 2) n, translating x.1 = x.1 →
      muK x.1 * muK (x.1+1) ≠ -1) :
    (correlationSum n : ZMod 8) = (twinSquarefreeCount n : ZMod 8) := by
  classical
  let a := addOne hn
  let b := @shiftX n
  let col := fun x : MonicDegK (ZMod 2) n => decide (x.1.coeff 0 = 0)
  let v := fun x : MonicDegK (ZMod 2) n => muK x.1 * muK (x.1+1)
  let w := fun x : MonicDegK (ZMod 2) n => ((v x ^ 2 - v x : ℤ) : ZMod 8)
  have ha (x) : (a x).1 = x.1+1 := rfl
  have hb (x) : (b x).1 = translating x.1 := shift_val x
  have htr (f : F) : translating (f+1) = translating f + 1 := by simp [translating,add_comp]
  have hflip (x) : col (a x) = !(col x) := by
    simp only [col,ha,coeff_add,coeff_one,ite_true]
    have hbit : ∀ t : ZMod 2, decide (t+1=0) = !(decide (t=0)) := by decide
    exact hbit _
  have hv (x) : v x = -1 ∨ v x = 0 ∨ v x = 1 := by
    have h₁ := abs_muK_le_one x.1
    have h₂ := abs_muK_le_one (x.1+1)
    rw [abs_le] at h₁ h₂
    obtain ⟨_,_⟩ := h₁
    obtain ⟨_,_⟩ := h₂
    dsimp [v]
    interval_cases muK x.1 <;> interval_cases muK (x.1+1) <;> decide
  have hw0 (x) (h : v x ≠ -1) : w x = 0 := by
    rcases hv x with he | he | he
    · contradiction
    all_goals simp [w,he]
  have hs := sum_mod_eight_of_orbits a b col w
    (fun x => Subtype.ext (by simp only [ha,add_assoc,CharTwo.add_self_eq_zero,add_zero]))
    (fun x => Subtype.ext (by simp [hb,translating,comp_assoc,add_comp,add_assoc,CharTwo.add_self_eq_zero]))
    (fun x => Subtype.ext (by simp only [ha,hb,htr]))
    hflip
    (fun x => by simp only [w,v,ha,add_assoc,CharTwo.add_self_eq_zero,add_zero]; ring)
    (fun x => by simp only [w,v,hb,← htr,mu_translate])
    (fun x => by rcases hv x with he | he | he <;> norm_num [w,he]; decide)
    (fun x h => by
      rcases h with he | he
      · exact hw0 x (hfixed x ((hb x).symm.trans (congrArg Subtype.val he)))
      · apply hw0
        have eq := (hb x).symm.trans (congrArg Subtype.val he)
        rw [ha] at eq
        change muK x.1 * muK (x.1+1) ≠ -1
        rw [←eq,mu_translate]
        nlinarith [sq_nonneg (muK x.1)])
  apply sub_eq_zero.mp
  unfold correlationSum twinSquarefreeCount
  push_cast
  rw [← Finset.sum_sub_distrib]
  have he : (∑ x : MonicDegK (ZMod 2) n, ((muK x.1 : ZMod 8) * (muK (x.1+1) : ZMod 8) -
      (muK x.1 : ZMod 8)^2 * (muK (x.1+1) : ZMod 8)^2)) = -(∑ x, w x) := by
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro x _
    dsimp [w,v]
    push_cast
    ring
  rw [hs,neg_zero] at he
  convert he using 1; congr 2; apply Subsingleton.elim

/-- In odd degree the fixed family is empty. -/
theorem correlation_mod_eight_odd (m : ℕ) :
    (correlationSum (2*m+1) : ZMod 8) = (twinSquarefreeCount (2*m+1) : ZMod 8) := by
  apply correlation_mod_eight_of_fixed (by omega)
  intro x hx
  obtain ⟨G,hG⟩ := (translation_fixed_iff x.1).mp hx
  have hd := x.2.2
  rw [hG,natDegree_comp] at hd
  have hL : asCoordinate.natDegree=2 := by
    unfold asCoordinate
    rw [natDegree_add_eq_left_of_natDegree_lt (by simp),natDegree_pow,natDegree_X]
  rw [hL] at hd
  omega

/-- In every degree at least three the unnormalized integer correlation has
the same residue modulo eight as the simultaneous squarefree count. -/
theorem correlation_mod_eight {n : ℕ} (hn : 3 ≤ n) :
    (correlationSum n : ZMod 8) = (twinSquarefreeCount n : ZMod 8) := by
  apply correlation_mod_eight_of_fixed (by omega)
  intro x hx
  obtain ⟨G,he⟩ := (translation_fixed_iff x.1).mp hx
  have hd := x.2.2
  have hL : asCoordinate.natDegree = 2 := by
    unfold asCoordinate
    rw [natDegree_add_eq_left_of_natDegree_lt (by simp),natDegree_pow,natDegree_X]
  rw [he,natDegree_comp,hL] at hd
  rw [he,fixed_orbit_weight (by omega)]
  have hnon := mul_nonneg (sq_nonneg (muK G)) (sq_nonneg (muK (G+1)))
  omega

end SuperPolyChar2.Part43e
