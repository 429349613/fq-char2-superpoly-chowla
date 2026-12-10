import SuperPolyChar2.Part45uSlopeClasses
import SuperPolyChar2.Part45xClassWeights

/-! # Assembly of primitive-core estimates for the original weighted shift -/

namespace SuperPolyChar2.Part45z

open Polynomial Finset Char2Chowla.Part27a1 Part39s Part40d Part45u Part45x
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeMonicDegK fintypeDegreeLTK

/-- A primitive input bound is tested on complete monic core layers. The
short weight is zero outside the squarefree cores coprime to the reduced shift. -/
def PrimitiveBound (f : K[X] → ℤ) (h : K[X]) (A B G J : ℕ) (E : ℝ) : Prop :=
  ∀ (g R : K[X]) (D : ℕ), g.Monic → R.Monic → g ∣ h → IsCoprime R (h /ₘ g) →
    g.natDegree ≤ G → R.natDegree ≤ J → B=(g*R^2).natDegree+D →
    ∀ (α : K[X] → ℂ) (β : MonicDegK K D → ℂ),
      (∀ a, ‖α a‖ ≤ 1) → (∀ S, ‖β S‖ ≤ 1) →
      (∀ S, β S ≠ 0 → Squarefree S.1 ∧ IsCoprime S.1 (h /ₘ g)) →
      ‖complexAvg (fun S : MonicDegK K D => β S * complexAvg
        (fun a : MonicDegK K A => α a.1 * (f ((R^2*S.1)*a.1+h /ₘ g) : ℂ)))‖ ≤ E

private abbrev Raw (K : Type*) [Field K] := K[X] × K[X] × K[X]
private abbrev Box (K : Type*) [Field K] (G J : ℕ) :=
  Σ d : Fin (G+1), MonicDegK K d × (Σ j : Fin (J+1), MonicDegK K j × degreeLT K d)
private def raw {G J : ℕ} (i : Box K G J) : Raw K := (i.2.1.1,i.2.2.2.1.1,i.2.2.2.2.1)
private noncomputable def mass (l : Raw K) : ℝ := ((qK K:ℝ)^(l.1.natDegree+2*l.2.1.natDegree))⁻¹

omit [Fintype K] in
private theorem raw_injective {G J : ℕ} : Function.Injective (raw (K:=K) (G:=G) (J:=J)) := by
  rintro ⟨⟨d,hd⟩,⟨g,hg⟩,⟨j,hj⟩,⟨R,hR⟩,⟨v,hv⟩⟩
    ⟨⟨d',hd'⟩,⟨g',hg'⟩,⟨j',hj'⟩,⟨R',hR'⟩,⟨v',hv'⟩⟩ he
  change (g,R,v)=(g',R',v') at he
  obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj he |>.imp_right Prod.mk.inj
  have dd : d=d' := hg.2.symm.trans hg'.2
  have jj : j=j' := hR.2.symm.trans hR'.2
  subst d';subst j';rfl

private theorem retained_mass (L : Finset (Raw K)) (G J : ℕ)
    (hL : ∀ l ∈ L, l.1.Monic ∧ l.2.1.Monic ∧ l.1.natDegree ≤ G ∧
       l.2.1.natDegree ≤ J ∧ l.2.2 ∈ degreeLT K l.1.natDegree) :
    ∑ l ∈ L, mass l ≤ 4*(qK K:ℝ)^G := by
  classical
  let U := (univ : Finset (Box K G J)).image raw
  have hsub : L ⊆ U := by
    rintro ⟨g,R,v⟩ hl
    obtain ⟨hg,hR,hd,hj,hv⟩ := hL _ hl
    exact mem_image.mpr ⟨⟨⟨_,Nat.lt_succ_of_le hd⟩,⟨g,hg,rfl⟩,
      ⟨_,Nat.lt_succ_of_le hj⟩,⟨R,hR,rfl⟩,⟨v,hv⟩⟩,mem_univ _,rfl⟩
  apply (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by unfold mass; positivity)).trans
  rw [show U = (univ : Finset (Box K G J)).image raw from rfl, sum_image raw_injective.injOn]
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type]
  have hdegree {d j : ℕ} (g : MonicDegK K d) (R : MonicDegK K j) (v : K[X]) :
      mass (g.1,R.1,v) = ((qK K:ℝ)^(d+2*j))⁻¹ := by simp [mass,g.2.2,R.2.2]
  simp only [raw,hdegree]
  have hm := label_mass_le K G J
  simpa only [← Fin.sum_univ_eq_sum_range] using hm

private noncomputable abbrev key (h : K[X]) {B : ℕ} (b : MonicDegK K B) := slopeLabel h b.1 b.2.1

set_option maxHeartbeats 1600000 in
private theorem one_class [CharP K 2] (f : K[X] → ℤ) (hf : f=muK ∨ f=lambdaK)
    (h : K[X]) (A B G J : ℕ) (α β : K[X] → ℂ)
    (hα : ∀ a, ‖α a‖ ≤ 1) (hβ : ∀ b, ‖β b‖ ≤ 1)
    (keep : Finset (MonicDegK K B)) (g R v : K[X]) (lmem : (g,R,v) ∈ keep.image (key h))
    (dg : g.natDegree ≤ G) (dR : R.natDegree ≤ J) {E : ℝ}
    (bound : PrimitiveBound f h A B G J E) :
    ‖(∑ b ∈ keep with key h b = (g,R,v), complexAvg (fun a : MonicDegK K A =>
      α a.1 * (β b.1 * (f (b.1*a.1+h) : ℂ)))) / (qK K:ℂ)^B‖ ≤ mass (g,R,v)*E := by
  classical
  obtain ⟨b₀,_,hk₀⟩ := mem_image.mp lmem
  obtain ⟨_,hg,hr,_,hh,S₀,hm₀,_,_,hb₀,hecop,_,_⟩ := label_spec b₀.2.1 hk₀
  let c := g*R^2
  have hc : c.Monic := hg.mul (hr.pow 2)
  have hf₀ : b₀.1=c*S₀ := by rw [hb₀]; dsimp [c];ring
  have hsum : B=c.natDegree+S₀.natDegree := by
    rw [← hc.natDegree_mul hm₀,←hf₀,b₀.2.2]
  let D := S₀.natDegree
  have he : B = c.natDegree+D := hsum
  clear hsum
  subst B
  let L := keep.filter (fun b => key h b = (g,R,v))
  let pad (S : MonicDegK K D) := multiplySlope hc D S ∈ L
  let T (S : MonicDegK K D) : ℂ := if pad S then β (c*S.1) else 0
  have ht (S) : ‖T S‖ ≤ 1 := by
    dsimp only [T];split
    · exact hβ _
    · simp
  have hspec (S : MonicDegK K D) (hp : pad S) :
      Squarefree S.1 ∧ IsCoprime S.1 (h /ₘ g) ∧ (R^2*S.1) %ₘ g=v := by
    have hl := (mem_filter.mp hp).2
    obtain ⟨_,_,_,_,_,Q,_,hs,_,hb,_,hcop,hv⟩ := label_spec (multiplySlope hc D S).2.1 hl
    change c*S.1 = g*(Q*R^2) at hb
    have hQ : S.1=Q := mul_left_cancel₀ hc.ne_zero (hb.trans (by dsimp [c];ring))
    simpa [hQ,mul_comm] using And.intro hs (And.intro hcop hv)
  have support (S) (ht0 : T S ≠ 0) : Squarefree S.1 ∧ IsCoprime S.1 (h /ₘ g) := by
    by_cases hp : pad S
    · exact ⟨(hspec S hp).1,(hspec S hp).2.1⟩
    · simp [T,hp] at ht0
  let α' := if f=muK then mobiusClassWeight α g (h /ₘ g) v else liouvilleClassWeight α g
  have hα' (a) : ‖α' a‖ ≤ 1 := by
    have ha := class_weights_bounded α hα g (h /ₘ g) v a
    dsimp only [α'];split
    · exact ha.1
    · exact ha.2
  have kernel (S : MonicDegK K D) (hp : pad S) (a : K[X]) :
      α a * (f ((c*S.1)*a+h) : ℂ) = α' a * (f ((R^2*S.1)*a+h /ₘ g) : ℂ) := by
    have hb : c*S.1=g*(R^2*S.1) := by dsimp [c];ring
    by_cases hf' : f=muK
    · subst f
      simpa [α'] using mobius_class_kernel hb hh (hspec S hp).2.2 α a
    · have hf'' := hf.resolve_left hf'
      have hlong : α' = liouvilleClassWeight α g := ite_eq_right hf'
      rw [hlong,hf'']
      exact liouville_class_kernel hb hh α a
  have hdiv (b) (hb : b ∈ L) : c ∣ b.1 := by
    obtain ⟨_,_,_,_,_,S,_,_,_,hbs,_,_,_⟩ := label_spec b.2.1 (mem_filter.mp hb).2
    exact ⟨S,hbs.trans (by dsimp [c];ring)⟩
  have hRH : IsCoprime R (h /ₘ g) := hecop.of_isCoprime_of_dvd_left
    (show R ∣ S₀*R^2 from ⟨S₀*R, by ring⟩)
  have hblock := bound g R D hg hr ⟨_,hh⟩ hRH dg dR rfl α' T hα' ht support
  let row (b : MonicDegK K (c.natDegree+D)) := complexAvg (fun a : MonicDegK K A =>
    α a.1 * (β b.1 * (f (b.1*a.1+h) : ℂ)))
  have hnormal := normalized_class hc D L hdiv row
  have hterm (S : MonicDegK K D) :
      (if pad S then row (multiplySlope hc D S) else 0) =
        T S * complexAvg (fun a : MonicDegK K A => α' a.1 * (f ((R^2*S.1)*a.1+h /ₘ g) : ℂ)) := by
    by_cases hp : pad S
    · simp only [T,hp,ite_true,row,complexAvg,← mul_div_assoc,mul_sum]
      congr 1
      apply sum_congr rfl
      intro a _
      change α a.1 * (β (c*S.1) * _) = β (c*S.1) * _
      rw [←mul_assoc, mul_comm (α a.1), mul_assoc]
      exact congrArg (β (c*S.1) * ·) (kernel S hp a.1)
    · simp [T,hp]
  have hright :
      complexAvg (fun x => if multiplySlope hc D x ∈ L then row (multiplySlope hc D x) else 0) =
      complexAvg (fun S => T S * complexAvg (fun a : MonicDegK K A =>
        α' a.1 * (f ((R^2*S.1)*a.1+h /ₘ g) : ℂ))) :=
    congrArg complexAvg (funext hterm)
  rw [hright] at hnormal
  have hleft : complexAvg (fun b => if b ∈ L then row b else 0) =
      (∑ b ∈ L, row b) / (qK K:ℂ)^(c.natDegree+D) := by
    simp only [complexAvg,←sum_filter,filter_mem_eq_inter,univ_inter,card_monicDegK,
      Nat.cast_pow,Complex.ofReal_pow,Complex.ofReal_natCast]
  rw [hleft] at hnormal
  change ‖(∑ b ∈ L,row b)/(qK K:ℂ)^(c.natDegree+D)‖ ≤ _
  rw [hnormal, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  have hcd : c.natDegree=g.natDegree+2*R.natDegree := by
    rw [show c=g*R^2 from rfl,hg.natDegree_mul (hr.pow 2),hr.natDegree_pow]
  rw [hcd]
  exact mul_le_mul_of_nonneg_left hblock (by positivity)

/-- Retain exactly the slopes satisfying the two truncation bounds on their
actual gcd and square part. -/
noncomputable def retained (h : K[X]) (B G J : ℕ) : Finset (MonicDegK K B) :=
  univ.filter fun b => (key h b).1.natDegree ≤ G ∧ (key h b).2.1.natDegree ≤ J

/-- An end-to-end reduction for either original arithmetic function. The
discarded mass is measured in the original, complete short layer. The
primitive bound may be supplied by a separate calculation on the retained
squarefree, coprime cores. -/
theorem assemble_weighted_shift [CharP K 2] (f : K[X] → ℤ) (hf : f=muK ∨ f=lambdaK)
    (h : K[X]) (A B G J : ℕ) (α β : K[X] → ℂ)
    (hα : ∀ a, ‖α a‖ ≤ 1) (hβ : ∀ b, ‖β b‖ ≤ 1) {E : ℝ} (hE : 0 ≤ E)
    (bound : PrimitiveBound f h A B G J E) :
    ‖weightedShift f h A B α β‖ ≤
      ((univ \ retained h B G J).card : ℝ)/(qK K:ℝ)^B + 4*(qK K:ℝ)^G*E := by
  classical
  let L := (retained h B G J).image (key h)
  have spec (l : Raw K) (hl : l ∈ L) :
      l.1.Monic ∧ l.2.1.Monic ∧ l.1.natDegree ≤ G ∧ l.2.1.natDegree ≤ J ∧
        l.2.2 ∈ degreeLT K l.1.natDegree := by
    rcases l with ⟨g,R,v⟩
    obtain ⟨b,hb,hk⟩ := mem_image.mp hl
    have he := (mem_filter.mp hb).2
    change (key h b).1.natDegree ≤ G ∧ (key h b).2.1.natDegree ≤ J at he
    rw [hk] at he
    obtain ⟨_,hg,hr,hv,_⟩ := label_spec b.2.1 hk
    exact ⟨hg,hr,he.1,he.2,hv⟩
  have habs : ∀ a, |f a|≤1 := by
    rcases hf with rfl | rfl
    · exact abs_muK_le_one
    · exact Part34.abs_lamK_le_one
  apply (partition_bound f habs h A B α β hα hβ (retained h B G J) (key h)).trans
  apply add_le_add le_rfl
  apply (sum_le_sum (g := fun l => mass l * E) ?_).trans
  · rw [←sum_mul]
    exact mul_le_mul_of_nonneg_right (retained_mass L G J spec) hE
  · rintro ⟨g,R,v⟩ hl
    have hs := spec _ hl
    exact one_class f hf h A B G J α β hα hβ _ g R v hl hs.2.2.1 hs.2.2.2.1 bound

end SuperPolyChar2.Part45z
