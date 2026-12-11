import SuperPolyChar2.Part55SwitchSieveAssembly
import SuperPolyChar2.Part37jAlmostPrimes

/-! # Divisor-weighted switched BV for the actual square Selberg majorant -/
namespace SuperPolyChar2.Part55SwitchWeightedBV

open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A Char2Chowla.Part27b1A
open Part32a Part36b1a Part46l5 Part47e Part48b Part48e
open Part55SwitchArithmetic Part55SwitchSieveAssembly
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
set_option linter.unusedSectionVars false
attribute [local instance] fintypeMonicDegK fintypeDegreeLTK

/- The optimal-form proof is the finite-poset diagonalization of Part32c.
   Here the actual optimizer is retained to certify its coefficients. -/
theorem bounded_optimal_form (Pset : Finset K[X]) (Dsieve : ℕ) (ν : K[X] → ℝ)
    (hν : ∀ P ∈ Pset, 0 < ν P ∧ ν P < 1) :
    let U := Pset.powerset.filter (fun S => (∑ P ∈ S, P.natDegree) ≤ Dsieve)
    let g : Finset K[X] → ℝ := fun S => ∏ P ∈ S, ν P
    let h : Finset K[X] → ℝ := fun S => ∏ P ∈ S, ((ν P)⁻¹ - 1)
    let J := ∑ E ∈ U, (h E)⁻¹
    0 < J ∧ ∃ lam : Finset K[X] → ℝ, lam ∅ = 1 ∧ (∀ S ∈ U, |lam S| ≤ 1) ∧
      (∑ S₁ ∈ U, ∑ S₂ ∈ U, lam S₁ * lam S₂ * g (S₁ ∪ S₂)) = J⁻¹ := by
  intro U g h J
  have hEmpty : (∅ : Finset K[X]) ∈ U := by simp [U]
  have hgpos : ∀ S ∈ U, 0 < g S := fun S hS =>
    Finset.prod_pos (fun P hP => (hν P ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) hP)).1)
  have hhpos : ∀ E ∈ U, 0 < h E := fun E hE =>
    Finset.prod_pos (fun P hP => by
      have ⟨hp0, hp1⟩ := hν P ((Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1) hP)
      have h1 : 1 < (ν P)⁻¹ := (one_lt_inv₀ hp0).mpr hp1
      linarith)
  have hJpos : 0 < J := by
    have h1 := Finset.single_le_sum (fun E hE => inv_nonneg.mpr (hhpos E hE).le) hEmpty
    have h0 : (h ∅)⁻¹ = 1 := by simp [h]
    linarith
  have hgunion : ∀ S₁ ∈ U, ∀ S₂ ∈ U,
      g (S₁ ∪ S₂) = g S₁ * g S₂ * ∑ E ∈ (S₁ ∩ S₂).powerset, h E := by
    intro S₁ hS₁ S₂ _
    have h1 : g (S₁ ∪ S₂) * g (S₁ ∩ S₂) = g S₁ * g S₂ := Finset.prod_union_inter
    have hgi : 0 < g (S₁ ∩ S₂) := Finset.prod_pos (fun P hP =>
      (hν P ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1) (Finset.mem_of_mem_inter_left hP))).1)
    have hinv : (g (S₁ ∩ S₂))⁻¹ = ∑ E ∈ (S₁ ∩ S₂).powerset, h E := by
      dsimp only [g, h]
      rw [← Finset.prod_one_add (S₁ ∩ S₂), ← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl (fun P _ => by ring)
    rw [← hinv, ← h1, mul_inv_cancel_right₀ hgi.ne']
  let y : Finset K[X] → ℝ := fun E => (-1 : ℝ) ^ E.card / (h E * J)
  let lam : Finset K[X] → ℝ := fun S =>
    (g S)⁻¹ * ∑ E ∈ U.filter (fun E => S ⊆ E), (-1 : ℝ) ^ (E.card - S.card) * y E
  have hmob : ∀ E₀ ∈ U, (∑ S ∈ U.filter (fun S => E₀ ⊆ S), lam S * g S) = y E₀ := by
    intro E₀ hE₀
    have hrew : ∀ S ∈ U.filter (fun S => E₀ ⊆ S),
        lam S * g S = ∑ E ∈ U.filter (fun E => S ⊆ E), (-1 : ℝ) ^ (E.card - S.card) * y E := by
      intro S hS; dsimp only [lam]
      rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ (hgpos S (Finset.mem_filter.mp hS).1).ne', one_mul]
    rw [Finset.sum_congr rfl hrew]
    have hswap : (∑ S ∈ U.filter (fun S => E₀ ⊆ S), ∑ E ∈ U.filter (fun E => S ⊆ E), (-1 : ℝ) ^ (E.card - S.card) * y E) =
        ∑ E ∈ U.filter (fun E => E₀ ⊆ E),
          y E * ∑ S ∈ U.filter (fun S => E₀ ⊆ S ∧ S ⊆ E), (-1 : ℝ) ^ (E.card - S.card) := by
      calc _ = ∑ S ∈ U, if E₀ ⊆ S then ∑ E ∈ U, if S ⊆ E then (-1 : ℝ) ^ (E.card - S.card) * y E else 0 else 0 := by
            rw [Finset.sum_filter]; exact Finset.sum_congr rfl (fun S _ => by split_ifs <;> simp [Finset.sum_filter])
        _ = ∑ S ∈ U, ∑ E ∈ U, if E₀ ⊆ S ∧ S ⊆ E then (-1 : ℝ) ^ (E.card - S.card) * y E else 0 :=
            Finset.sum_congr rfl (fun S _ => by
              by_cases hE : E₀ ⊆ S
              · rw [ite_eq_left hE]; exact Finset.sum_congr rfl (fun E _ => by simp [hE])
              · rw [ite_eq_right hE]; symm; exact Finset.sum_eq_zero (fun E _ => by simp [hE]))
        _ = ∑ E ∈ U, ∑ S ∈ U, if E₀ ⊆ S ∧ S ⊆ E then (-1 : ℝ) ^ (E.card - S.card) * y E else 0 := Finset.sum_comm
        _ = _ := by
            conv_rhs => rw [Finset.sum_filter]
            refine Finset.sum_congr rfl (fun E _ => ?_)
            by_cases hE : E₀ ⊆ E
            · conv_rhs => rw [ite_eq_left hE, Finset.mul_sum, Finset.sum_filter]
              exact Finset.sum_congr rfl (fun S _ => by split_ifs <;> ring)
            · rw [ite_eq_right hE]
              exact Finset.sum_eq_zero (fun S _ => by rw [ite_eq_right (fun ⟨h1, h2⟩ => hE (h1.trans h2))])
    rw [hswap]
    have hinner : ∀ E ∈ U.filter (fun E => E₀ ⊆ E),
        (∑ S ∈ U.filter (fun S => E₀ ⊆ S ∧ S ⊆ E), (-1 : ℝ) ^ (E.card - S.card)) = if E = E₀ then 1 else 0 := by
      intro E hE; have hEU := (Finset.mem_filter.mp hE).1; have hE₀E := (Finset.mem_filter.mp hE).2
      have hdown : U.filter (fun S => E₀ ⊆ S ∧ S ⊆ E) = (E \ E₀).powerset.image (fun T => E₀ ∪ T) := by
        ext S; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_powerset]
        constructor
        · rintro ⟨_, h1, h2⟩; exact ⟨S \ E₀, Finset.sdiff_subset_sdiff h2 Subset.rfl, Finset.union_sdiff_of_subset h1⟩
        · rintro ⟨T, hT, rfl⟩
          have hsubE : E₀ ∪ T ⊆ E := Finset.union_subset hE₀E (hT.trans Finset.sdiff_subset)
          have hmE := Finset.mem_filter.mp hEU
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hsubE.trans (Finset.mem_powerset.mp hmE.1)),
            (Finset.sum_le_sum_of_subset_of_nonneg hsubE (fun _ _ _ => Nat.zero_le _)).trans hmE.2⟩,
            Finset.subset_union_left, hsubE⟩
      rw [hdown, Finset.sum_image]
      · have hcard_eq : ∀ T ∈ (E \ E₀).powerset, E.card - (E₀ ∪ T).card = (E \ E₀).card - T.card := fun T hT => by
          have hdisj : Disjoint E₀ T := Finset.disjoint_left.mpr (fun x hx1 hx2 =>
            (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hT hx2)).2 hx1)
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff, Finset.inter_eq_left.mpr hE₀E]
          have hle := Finset.card_le_card hE₀E; omega
        have hrew2 : (∑ T ∈ (E \ E₀).powerset, (-1 : ℝ) ^ (E.card - (E₀ ∪ T).card)) =
            ∏ _x ∈ E \ E₀, ((1 : ℝ) + (-1 : ℝ)) := by
          have h1 : (∑ T ∈ (E \ E₀).powerset, (-1 : ℝ) ^ (E.card - (E₀ ∪ T).card)) =
              ∑ T ∈ (E \ E₀).powerset, (-1 : ℝ) ^ T.card := by
            refine Finset.sum_bij (fun T _ => (E \ E₀) \ T) (fun _ _ => Finset.mem_powerset.mpr Finset.sdiff_subset)
              (fun T₁ hT₁ T₂ hT₂ heq => by
                rw [← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT₁),
                  ← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT₂), heq])
              (fun T hT => ⟨(E \ E₀) \ T, Finset.mem_powerset.mpr Finset.sdiff_subset,
                Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT)⟩)
              (fun T hT => by
                rw [hcard_eq T hT]; congr 1
                symm; rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hT)])
          rw [h1, Finset.prod_one_add (E \ E₀)]; exact Finset.sum_congr rfl (fun _ _ => by simp)
        rw [hrew2]; by_cases heq : E = E₀
        · subst heq; simp
        · rw [ite_eq_right heq]
          obtain ⟨x, hx⟩ := Finset.sdiff_nonempty.mpr (fun hsub => heq (Finset.Subset.antisymm hsub hE₀E))
          exact Finset.prod_eq_zero hx (by norm_num)
      · intro T₁ hT₁ T₂ hT₂ heq
        have hd1 : Disjoint E₀ T₁ := Finset.disjoint_left.mpr (fun x hx1 hx2 => (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hT₁ hx2)).2 hx1)
        have hd2 : Disjoint E₀ T₂ := Finset.disjoint_left.mpr (fun x hx1 hx2 => (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hT₂ hx2)).2 hx1)
        dsimp only at heq; rw [← Finset.union_sdiff_cancel_left hd1, ← Finset.union_sdiff_cancel_left hd2, heq]
    rw [Finset.sum_congr rfl (fun E hE => by rw [hinner E hE]), Finset.sum_eq_single E₀]
    · simp
    · intro _ _ hne; simp [hne]
    · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hE₀, Subset.rfl⟩) hnot
  refine ⟨hJpos, lam, ?_, ?_, ?_⟩
  · dsimp only [lam, y]
    rw [show g ∅ = 1 from rfl, inv_one, one_mul,
      show U.filter (fun E => ∅ ⊆ E) = U by ext E; simp]
    have hterm : ∀ E ∈ U, (-1 : ℝ) ^ (E.card - (∅ : Finset K[X]).card) *
        ((-1 : ℝ) ^ E.card / (h E * J)) = (h E)⁻¹ / J := fun E _ => by
      simp only [Finset.card_empty, Nat.sub_zero]
      have hsq : (-1 : ℝ) ^ E.card * (-1 : ℝ) ^ E.card = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc (-1 : ℝ) ^ E.card * ((-1 : ℝ) ^ E.card / (h E * J))
          = ((-1 : ℝ) ^ E.card * (-1 : ℝ) ^ E.card) / (h E * J) := by ring
        _ = (h E)⁻¹ / J := by rw [hsq]; field_simp
    rw [Finset.sum_congr rfl hterm]
    simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul, mul_inv_cancel₀ hJpos.ne']

  · intro S hS
    let Eset := U.filter (fun E => S ⊆ E)
    let Bset := Eset.image (fun E => E \ S)
    have ep {E : Finset K[X]} (he : E ∈ Eset) : E ∈ U ∧ S ⊆ E := mem_filter.mp he
    have hTb {T : Finset K[X]} (ht : T ∈ Bset) :
        Disjoint S T ∧ S ∪ T ∈ U := by
      obtain ⟨E,he,rfl⟩ := mem_image.mp ht
      exact ⟨disjoint_sdiff,by rw [union_sdiff_of_subset (ep he).2]; exact (ep he).1⟩
    have inj : (↑Eset : Set (Finset K[X])).InjOn (fun E => E \ S) := by
      intro E he F hf eq
      change E \ S = F \ S at eq
      rw [←union_sdiff_of_subset (ep he).2,←union_sdiff_of_subset (ep hf).2,eq]
    have Hmul {T : Finset K[X]} (ht : Disjoint S T) :
        h (S∪T) = h S*h T := prod_union ht
    have hJ :
        (∑ T ∈ Bset, (h T)⁻¹) * (∑ A ∈ S.powerset, (h A)⁻¹) ≤ J := by
      let f : Finset K[X] × Finset K[X] → Finset K[X] := fun x => x.1 ∪ x.2
      have hsx (x : Finset K[X] × Finset K[X]) (hx : x ∈ Bset ×ˢ S.powerset) :
          f x ∈ U := by
        have hb := hTb (mem_product.mp hx).1
        have ha := mem_powerset.mp (mem_product.mp hx).2
        have sub : f x ⊆ S ∪ x.1 := union_subset subset_union_right (ha.trans subset_union_left)
        have MU := mem_filter.mp hb.2
        exact mem_filter.mpr ⟨mem_powerset.mpr (sub.trans (mem_powerset.mp MU.1)),
          (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans MU.2⟩
      have ff (x : Finset K[X] × Finset K[X]) (hx : x ∈ Bset ×ˢ S.powerset) :
          f x ∩ S = x.2 ∧ f x \ S = x.1 := by
        have hb := (hTb (mem_product.mp hx).1).1
        have ha := mem_powerset.mp (mem_product.mp hx).2
        constructor <;> ext p <;> simp only [f,mem_inter,mem_union,mem_sdiff]
        · exact ⟨fun ⟨hv,hs⟩ => hv.resolve_left (fun ht => disjoint_left.mp hb hs ht),
            fun hp => ⟨Or.inr hp,ha hp⟩⟩
        · exact ⟨fun ⟨hv,hs⟩ => hv.resolve_right (fun hp => hs (ha hp)),
            fun ht => ⟨Or.inl ht,fun hs => disjoint_left.mp hb hs ht⟩⟩
      have fi : (↑(Bset ×ˢ S.powerset) : Set (Finset K[X] × Finset K[X])).InjOn f := by
        intro x hx y hy eq
        exact Prod.ext ((ff x hx).2.symm.trans ((congrArg (· \ S) eq).trans (ff y hy).2))
          ((ff x hx).1.symm.trans ((congrArg (· ∩ S) eq).trans (ff y hy).1))
      have term (x : Finset K[X] × Finset K[X]) (hx : x ∈ Bset ×ˢ S.powerset) :
          (h x.1)⁻¹*(h x.2)⁻¹ = (h (f x))⁻¹ := by
        have hb := (hTb (mem_product.mp hx).1).1
        have ha := mem_powerset.mp (mem_product.mp hx).2
        have dis : Disjoint x.1 x.2 := hb.symm.mono_right ha
        have eq : h (f x)=h x.1*h x.2 := prod_union dis
        rw [eq,mul_inv]
      calc _ = ∑ x ∈ Bset ×ˢ S.powerset, (h x.1)⁻¹*(h x.2)⁻¹ := by
              rw [sum_product,sum_mul]; simp_rw [mul_sum]
           _ = ∑ x ∈ Bset ×ˢ S.powerset, (h (f x))⁻¹ := sum_congr rfl term
           _ = ∑ F ∈ (Bset ×ˢ S.powerset).image f, (h F)⁻¹ := by rw [sum_image fi]
           _ ≤ J := sum_le_sum_of_subset_of_nonneg (by
             intro F hF; obtain ⟨x,hx,rfl⟩ := mem_image.mp hF; exact hsx x hx)
               (fun E hE _ => inv_nonneg.mpr (hhpos E hE).le)
    have hSpos := hgpos S hS
    have sprod : (∑ A ∈ S.powerset, (h A)⁻¹) = (h S)⁻¹*(g S)⁻¹ := by
      unfold h g
      calc (∑ A ∈ S.powerset, (∏ p ∈ A, ((ν p)⁻¹-1))⁻¹) =
           ∑ A ∈ S.powerset, ∏ p ∈ A, ((ν p)⁻¹-1)⁻¹ := by
             exact sum_congr rfl (fun A _ => by rw [Finset.prod_inv_distrib])
         _ = ∏ p ∈ S, (1+((ν p)⁻¹-1)⁻¹) := (Finset.prod_one_add S).symm
         _ = ∏ p ∈ S, (((ν p)⁻¹-1)⁻¹*(ν p)⁻¹) := by
           refine prod_congr rfl (fun p hp => ?_)
           have hs := (mem_powerset.mp (mem_filter.mp hS).1) hp
           have ⟨vl,vu⟩ := hν p hs
           have z : (ν p)⁻¹-1 ≠ 0 := by linarith [(one_lt_inv₀ vl).mpr vu]
           field_simp [z,vl.ne']
           ring
         _ = _ := by
           rw [Finset.prod_mul_distrib,←Finset.prod_inv_distrib,←Finset.prod_inv_distrib]
    have ef : (∑ E ∈ Eset,(h E)⁻¹) = (∑ T ∈ Bset,(h T)⁻¹)*(h S)⁻¹ := by
      rw [sum_mul,sum_image inj]
      refine sum_congr rfl (fun E he => ?_)
      have ds : Disjoint S (E \ S) := disjoint_sdiff
      have eq : h E = h S*h (E \ S) := by
        rw [←Hmul ds,union_sdiff_of_subset (ep he).2]
      rw [eq,mul_inv,mul_comm]
    have sq : (∑ E ∈ Eset,(h E)⁻¹)*(g S)⁻¹ ≤ J := by
      rw [ef,mul_assoc,←sprod]
      exact hJ
    have lam_bound : |lam S| ≤ (g S)⁻¹*((∑ E ∈ Eset,(h E)⁻¹)/J) := by
      dsimp only [lam]
      rw [abs_mul,abs_of_pos (inv_pos.mpr hSpos), Finset.sum_div]
      apply mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs ..).trans _) (by positivity)
      refine sum_le_sum (fun E he => ?_)
      have hp := hhpos E (ep he).1
      dsimp [y]
      rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_div,abs_pow,abs_neg,abs_one,
        one_pow,abs_of_pos (mul_pos hp hJpos),div_eq_mul_inv,mul_inv]
      simp only [one_mul,div_eq_mul_inv,le_refl]
    exact lam_bound.trans (by
      rw [←mul_div_assoc,div_le_one hJpos,mul_comm]
      exact sq)
  · have hdiag : (∑ S₁ ∈ U, ∑ S₂ ∈ U, lam S₁ * lam S₂ * g (S₁ ∪ S₂)) =
        ∑ E ∈ U, h E * (∑ S ∈ U.filter (fun S => E ⊆ S), lam S * g S) ^ 2 := by
      have hpt : ∀ S₁ ∈ U, ∀ S₂ ∈ U,
          lam S₁ * lam S₂ * g (S₁ ∪ S₂) =
          ∑ E ∈ U, if E ⊆ S₁ ∧ E ⊆ S₂ then h E * (lam S₁ * g S₁) * (lam S₂ * g S₂) else 0 := by
        intro S₁ hS₁ S₂ hS₂
        rw [hgunion S₁ hS₁ S₂ hS₂, ← mul_assoc, Finset.mul_sum, ← Finset.sum_filter]
        have hsub : (S₁ ∩ S₂).powerset ⊆ U := fun E hE => by
          have hm1 := Finset.mem_filter.mp hS₁
          have hES₁ : E ⊆ S₁ := (Finset.mem_powerset.mp hE).trans Finset.inter_subset_left
          exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hES₁.trans (Finset.mem_powerset.mp hm1.1)),
            (Finset.sum_le_sum_of_subset_of_nonneg hES₁ (fun _ _ _ => Nat.zero_le _)).trans hm1.2⟩
        have hfeq : U.filter (fun E => E ⊆ S₁ ∧ E ⊆ S₂) = (S₁ ∩ S₂).powerset := by
          ext E; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_inter_iff]
          exact ⟨fun ⟨_, h'⟩ => h', fun h' => ⟨hsub (Finset.mem_powerset.mpr (Finset.subset_inter h'.1 h'.2)), h'⟩⟩
        rw [hfeq]; exact Finset.sum_congr rfl (fun _ _ => by ring)
      calc _ = ∑ S₁ ∈ U, ∑ S₂ ∈ U, ∑ E ∈ U,
              if E ⊆ S₁ ∧ E ⊆ S₂ then h E * (lam S₁ * g S₁) * (lam S₂ * g S₂) else 0 :=
            Finset.sum_congr rfl (fun S₁ hS₁ => Finset.sum_congr rfl (fun S₂ hS₂ => hpt S₁ hS₁ S₂ hS₂))
        _ = ∑ E ∈ U, ∑ S₁ ∈ U, ∑ S₂ ∈ U,
              if E ⊆ S₁ ∧ E ⊆ S₂ then h E * (lam S₁ * g S₁) * (lam S₂ * g S₂) else 0 := by
            rw [Finset.sum_congr rfl (fun _ _ => Finset.sum_comm), Finset.sum_comm]
        _ = _ := Finset.sum_congr rfl (fun E _ => by
            conv_rhs => rw [sq, Finset.sum_mul, Finset.mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl (fun S₁ _ => ?_)
            by_cases h1 : E ⊆ S₁
            · conv_rhs => rw [ite_eq_left h1, Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
              exact Finset.sum_congr rfl (fun S₂ _ => by
                by_cases h2 : E ⊆ S₂
                · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h2]; ring
                · simp [h2])
            · simp [h1])
    rw [hdiag, Finset.sum_congr rfl (fun E hE => by rw [hmob E hE])]
    have hterm : ∀ E ∈ U, h E * y E ^ 2 = (h E)⁻¹ / J ^ 2 := fun E hE => by
      dsimp only [y]
      have hsq : ((-1 : ℝ) ^ E.card) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [div_pow, hsq, mul_pow]; field_simp [(hhpos E hE).ne', hJpos.ne']
    rw [Finset.sum_congr rfl hterm]
    simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul, sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ hJpos.ne', one_mul]

private abbrev ColourRows (K : Type*) [Field K] [Fintype K] (n j : ℕ) :=
  (m : SquarefreeModuli K n) × (↥(irredSuppK m.1.1) → Fin j)

private abbrev DegreeRows (n j : ℕ) :=
  {d : Fin j → Fin (n+1) // (∑ i, (d i).val) = n}

private abbrev FactorRows (K : Type*) [Field K] [Fintype K] (n j : ℕ) :=
  (d : DegreeRows n j) × ((i : Fin j) → MonicDegK K (d.1 i).val)

private noncomputable def colourFactor {n j : ℕ} (w : ColourRows K n j) (i : Fin j) : K[X] :=
  ∏ p : ↥(irredSuppK w.1.1.1), if w.2 p = i then p.1 else 1

private theorem colourFactor_monic {n j : ℕ} (w : ColourRows K n j) (i : Fin j) :
    (colourFactor w i).Monic := by
  apply monic_prod_of_monic
  intro p hp
  split_ifs
  · exact monic_of_mem_irredSuppK p.2
  · exact monic_one

private theorem colourFactor_prod {n j : ℕ} (w : ColourRows K n j) :
    (∏ i, colourFactor w i) = w.1.1.1 := by
  unfold colourFactor
  rw [prod_comm]
  have col (p : ↥(irredSuppK w.1.1.1)) :
      (∏ i : Fin j, if w.2 p = i then p.1 else 1) = p.1 := by
    rw [prod_eq_single (w.2 p)]
    · simp
    · intro i _ ni
      exact ite_eq_right (Ne.symm ni)
    · simp
  simp_rw [col]
  exact (Finset.prod_coe_sort (irredSuppK w.1.1.1) (fun p => p)).trans
    (eq_prod_irredSuppK_of_monic_sqf w.1.1.2.1 w.1.2).symm

private theorem colourFactor_dvd {n j : ℕ} (w : ColourRows K n j)
    (p : ↥(irredSuppK w.1.1.1)) (i : Fin j) :
    p.1 ∣ colourFactor w i ↔ w.2 p=i := by
  have pp := prime_of_mem_irredSuppK p.2
  unfold colourFactor
  constructor
  · intro dv
    have pv (f : ↥(irredSuppK w.1.1.1) → K[X]) (A : Finset ↥(irredSuppK w.1.1.1)) :
        p.1 ∣ ∏ x∈A,f x → ∃ x∈A,p.1 ∣ f x := by
      induction A using Finset.induction_on with
      | empty =>
        intro dd
        have dd' : p.1 ∣ 1 := by simpa using dd
        exact (pp.not_isUnit (isUnit_of_dvd_one dd')).elim
      | @insert x A hA ih =>
        rw [prod_insert hA]
        intro dd
        rcases pp.dvd_mul.mp dd with d1 | d2
        · exact ⟨x,mem_insert_self _ _,d1⟩
        · obtain ⟨z,hz,dd⟩ := ih d2
          exact ⟨z,mem_insert_of_mem hz,dd⟩
    obtain ⟨t,_,dt⟩ := pv (fun p : ↥(irredSuppK w.1.1.1) => if w.2 p=i then p.1 else 1) univ dv
    by_cases EE : w.2 t=i
    · rw [ite_eq_left EE] at dt
      have eq := monic_prime_dvd_prime_eq (monic_of_mem_irredSuppK p.2)
        (monic_of_mem_irredSuppK t.2) pp (prime_of_mem_irredSuppK t.2) dt
      simpa only [show t=p from Subtype.ext eq.symm] using EE
    · rw [ite_eq_right EE] at dt
      exact (pp.not_isUnit (isUnit_of_dvd_one dt)).elim
  · intro ha
    exact (show p.1 ∣ if w.2 p=i then p.1 else 1 by simp [ha]).trans
      (dvd_prod_of_mem _ (mem_univ p))

private theorem colourFactor_inj {n j : ℕ} :
    Function.Injective (colourFactor (K:=K) (n:=n) (j:=j)) := by
  rintro ⟨m,f⟩ ⟨v,g⟩ ee
  have ev : m=v := Subtype.ext (Subtype.ext (by
    rw [←colourFactor_prod (⟨m,f⟩ : ColourRows K n j), ←colourFactor_prod (⟨v,g⟩ : ColourRows K n j), ee]))
  subst v
  congr 1
  funext p
  exact ((colourFactor_dvd (⟨m,f⟩ : ColourRows K n j) p (g p)).mp
    (ee.symm ▸ (colourFactor_dvd (⟨m,g⟩ : ColourRows K n j) p (g p)).mpr rfl))

private noncomputable def fitted {n j : ℕ} (w : ColourRows K n j) : FactorRows K n j := by
  have sumd : (∑ i, (colourFactor w i).natDegree) = n := by
    rw [←natDegree_prod_of_monic _ _ (fun i _ => colourFactor_monic w i),colourFactor_prod,w.1.1.2.2]
  have le (i : Fin j) : (colourFactor w i).natDegree < n+1 := by
    have H := single_le_sum (f:=fun i=> (colourFactor w i).natDegree)
      (fun v _=>Nat.zero_le _) (mem_univ i)
    omega
  exact ⟨⟨fun i=>⟨(colourFactor w i).natDegree,le i⟩,sumd⟩,
    fun i=>⟨colourFactor w i,colourFactor_monic w i,rfl⟩⟩

/-- Colouring each distinct irreducible gives a polynomial-degree bound
for every fixed moment. The construction uses exact factor allocations. -/
theorem squarefree_colour_moment (n j : ℕ) :
    (∑ m : SquarefreeModuli K n, j^(irredSuppK m.1.1).card) ≤
      (n+1)^j * qK K^n := by
  classical
  have eq1 : Fintype.card (ColourRows K n j) =
      ∑ m : SquarefreeModuli K n, j^(irredSuppK m.1.1).card := by
    simp [ColourRows,Fintype.card_sigma]
  have inj : Function.Injective (fitted (K:=K) (n:=n) (j:=j)) := by
    intro x y he
    apply colourFactor_inj
    exact congrArg (fun z : FactorRows K n j => fun i => (z.2 i).1) he
  have layer (d : DegreeRows n j) :
      Fintype.card ((i : Fin j) → MonicDegK K (d.1 i).val) = qK K^n := by
    rw [Fintype.card_pi]
    simp only [card_monicDegK,prod_pow_eq_pow_sum,d.2]
  have eps := Fintype.card_le_of_injective _ inj
  rw [eq1,Fintype.card_sigma] at eps
  simp only [layer,sum_const,card_univ,nsmul_eq_mul] at eps
  have box : Fintype.card (DegreeRows n j) ≤ (n+1)^j := by
    apply (Fintype.card_subtype_le _).trans
    simp
  exact eps.trans (Nat.mul_le_mul_right _ box)

private theorem place_facts' {z : ℕ} {h p : K[X]} (hp : p ∈ sievePlaces z h) :
    p.Monic ∧ Irreducible p ∧ p.natDegree < z ∧ ¬ p ∣ h ∧ 1 < residueUnitCount p := by
  obtain ⟨f,g⟩ := mem_filter.mp hp
  exact ⟨(mem_smoothPrimesK_iff.mp f).1,(mem_smoothPrimesK_iff.mp f).2.1,g⟩

private noncomputable def tupleMass (K : Type*) [Field K] [Fintype K] (a b c : ℕ) : ℝ :=
  (Iq K a:ℝ) * Iq K b * Iq K c

private theorem discrepancy_real' (a b c : ℕ) (m h : K[X]) :
    |(switchedCount a b c m h:ℝ)-tupleMass K a b c/(residueUnitCount m:ℝ)| =
      switchedDiscrepancy a b c m h := by
  unfold switchedDiscrepancy tupleMass
  rw [← Real.norm_eq_abs]
  calc _ = ‖((↑(switchedCount a b c m h) - ↑(Iq K a) * ↑(Iq K b) * ↑(Iq K c) / ↑(residueUnitCount m) : ℝ) : ℂ)‖ := (Complex.norm_real _).symm
       _ = _ := by push_cast; rfl


theorem bounded_switch_weights (z L : ℕ) (h : K[X]) :
    0 < profile z L h ∧ ∃ lam : Finset K[X] → ℝ, lam ∅ = 1 ∧
      (∀ S∈supports z L h, |lam S|≤1) ∧
      (∑ S∈supports z L h,∑ T∈supports z L h,
        lam S*lam T*∏ p∈S∪T,localDensity p)=(profile z L h)⁻¹ := by
  exact bounded_optimal_form (sievePlaces z h) L localDensity (fun p hp => by
    have v : (1:ℝ)<residueUnitCount p := by exact_mod_cast (place_facts' hp).2.2.2.2
    exact ⟨inv_pos.mpr (by linarith),inv_lt_one_of_one_lt₀ v⟩)
theorem sieve_bound_with (a b c z L : ℕ) (h : K[X])
    (lam : Finset K[X] → ℝ) (l0 : lam ∅ = 1)
    (leq : (∑ S∈supports z L h,∑ T∈supports z L h,
        lam S*lam T*∏ p∈S∪T,localDensity p)=(profile z L h)⁻¹) :
      (siftedCount a b c z h:ℝ) ≤ tupleMass K a b c / profile z L h +
        ∑ S ∈ supports z L h, ∑ T ∈ supports z L h,
          |lam S * lam T| * switchedDiscrepancy a b c (divisor (S ∪ T)) h := by
  let U := supports z L h
  have sub {S : Finset K[X]} (hs : S ∈ U) : S ⊆ sievePlaces z h :=
    mem_powerset.mp (mem_filter.mp hs).1
  let u (S : Finset K[X]) (x : (K[X] × K[X]) × K[X]) :=
    if divisor S ∣ tripleProduct x-h then lam S else 0
  have rf (S : Finset K[X]) (hs : S∈U) (F : K[X]) :
      divisor S ∣ F ↔ ∀ p∈S,p∣F :=
    prod_monic_primes_dvd_iff_K (fun p hp => (place_facts' (sub hs hp)).1)
      (fun p hp => (place_facts' (sub hs hp)).2.1.prime) F
  have both (S T : Finset K[X]) (hs : S∈U) (ht : T∈U) (F : K[X]) :
      divisor (S∪T) ∣ F ↔ divisor S ∣ F ∧ divisor T ∣ F := by
    rw [rf S hs,rf T ht]
    exact (prod_monic_primes_dvd_iff_K
      (fun p hp => (place_facts' (union_subset (sub hs) (sub ht) hp)).1)
      (fun p hp => (place_facts' (union_subset (sub hs) (sub ht) hp)).2.1.prime) F).trans
      ⟨fun H => ⟨fun p hp => H p (mem_union_left T hp),fun p hp => H p (mem_union_right S hp)⟩,
       fun H p hp => (mem_union.mp hp).elim (H.1 p) (H.2 p)⟩
  have point (x : (K[X] × K[X]) × K[X]) :
      (if ∀ p∈sievePlaces z h, ¬p∣tripleProduct x-h then (1:ℝ) else 0)
        ≤ (∑ S∈U,u S x)^2 := by
    split_ifs with r
    · have E : (∅ : Finset K[X]) ∈ U := by simp [U,supports]
      have H : (∑ S∈U,u S x)=1 := by
        rw [sum_eq_single ∅]
        · simpa [u,divisor] using l0
        · intro S hs hE
          obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr hE
          exact ite_eq_right (fun dv => r p (sub hs hp) ((rf S hs _).mp dv p hp))
        · exact fun h => (h E).elim
      simp [H]
    · positivity
  have ex (S T : Finset K[X]) (hs : S ∈ U) (ht : T ∈ U) :
      ∑ x ∈ triples K a b c, u S x*u T x =
        (lam S*lam T)*(switchedCount a b c (divisor (S∪T)) h:ℝ) := by
    have eq x : u S x*u T x = if divisor (S∪T) ∣ tripleProduct x-h then lam S*lam T else 0 := by
      change (if divisor S ∣ tripleProduct x-h then lam S else 0) *
        (if divisor T ∣ tripleProduct x-h then lam T else 0) = _
      rw [both S T hs ht]
      by_cases hS : divisor S ∣ tripleProduct x-h <;>
        by_cases hT : divisor T ∣ tripleProduct x-h <;> simp [hS,hT]
    simp_rw [eq,← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    rfl
  have sumSquare :
      (∑ x∈triples K a b c,(∑ S∈U,u S x)^2) =
        ∑ S∈U,∑ T∈U,lam S*lam T*(switchedCount a b c (divisor (S∪T)) h:ℝ) := by
    simp_rw [sq,sum_mul,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl (fun S hs => ?_)
    rw [sum_comm]
    exact sum_congr rfl (fun T ht => ex S T hs ht)
  have pbound (S T : Finset K[X]) (hs : S∈U) (ht : T∈U) :
      lam S*lam T*(switchedCount a b c (divisor (S∪T)) h:ℝ) ≤
        tupleMass K a b c * (lam S*lam T*∏ p∈S∪T,localDensity p) +
        |lam S*lam T| * switchedDiscrepancy a b c (divisor (S∪T)) h := by
    rw [product_density (union_subset (sub hs) (sub ht)),← discrepancy_real',← abs_mul]
    rw [div_eq_mul_inv]
    let e := lam S*lam T*((switchedCount a b c (divisor (S∪T)) h:ℝ)
         - tupleMass K a b c * (residueUnitCount (divisor (S∪T)):ℝ)⁻¹)
    change _ ≤ _ + |e|
    have ee : lam S * lam T * (switchedCount a b c (divisor (S∪T)) h : ℝ) =
        tupleMass K a b c * (lam S * lam T * (residueUnitCount (divisor (S∪T)):ℝ)⁻¹) + e := by
      dsimp [e]; ring
    rw [ee]
    exact add_le_add_right (le_abs_self e) _
  calc _ = ∑ x∈triples K a b c, if ∀ p∈sievePlaces z h, ¬p∣tripleProduct x-h then (1:ℝ) else 0 := by
          rw [siftedCount,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
       _ ≤ _ := sum_le_sum (fun x _ => point x)
       _ = _ := sumSquare
       _ ≤ ∑ S∈U,∑ T∈U,
        (tupleMass K a b c * (lam S*lam T*∏ p∈S∪T,localDensity p) +
        |lam S*lam T| * switchedDiscrepancy a b c (divisor (S∪T)) h) :=
          sum_le_sum (fun S hs => sum_le_sum (fun T ht => pbound S T hs ht))
       _ = _ := by
         simp only [sum_add_distrib,←mul_sum]
         rw [leq,div_eq_mul_inv]


open Part39f

/-- A degree-n monic has at most six ordered prime triples, while an
individual progression contains at most q^(n-k) monics. -/
theorem switched_count_trivial {a b c n : ℕ} (eqn : a+b+c=n)
    {M h : K[X]} (hm : M.Monic) (hk : M.natDegree ≤ n) :
    switchedCount a b c M h ≤ 6*qK K^(n-M.natDegree) := by
  classical
  let t : Fin 3 → ℕ := ![a,b,c]
  let V := (primeTuples K t).filter (fun p => M ∣ (∏ i,p i)-h)
  let g : ((K[X] × K[X]) × K[X]) → (Fin 3 → K[X]) :=
    fun x => ![x.1.1,x.1.2,x.2]
  have into : switchedCount a b c M h ≤ V.card := by
    unfold switchedCount
    refine card_le_card_of_injOn g (fun x hx => ?_) (fun x _ y _ ee => ?_)
    · obtain ⟨vx,dx⟩ := mem_filter.mp hx
      obtain ⟨vxy,vz⟩ := mem_product.mp vx
      obtain ⟨v1,v2⟩ := mem_product.mp vxy
      refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => ?_),?_⟩
      · fin_cases i
        · exact v1
        · exact v2
        · exact vz
      · simpa [g,Fin.prod_univ_three] using dx
    · exact Prod.ext (Prod.ext (congrFun ee 0) (congrFun ee 1)) (congrFun ee 2)
  let AP := ((univ : Finset (MonicDegK K n)).filter (fun F => M ∣ (1:K[X])*F.1+(-h)))
  let out := AP.image Subtype.val
  have out_card : out.card = qK K^(n-M.natDegree) := by
    dsimp [out]
    rw [card_image_of_injective _ Subtype.val_injective]
    exact Part33a.card_monicDegK_ap_dvd hm isCoprime_one_left hk
  have map : ∀ p ∈ V, (∏ i,p i) ∈ out := by
    intro p hp
    obtain ⟨ht,hd⟩ := mem_filter.mp hp
    have de : (∏ i,p i).natDegree=n := by
      rw [primeTuple_degree ht]
      simpa [t,Fin.sum_univ_three] using eqn
    exact mem_image.mpr ⟨⟨_,(Part37j.tuple_factors ht).1,de⟩,
      mem_filter.mpr ⟨mem_univ _,by simpa [sub_eq_add_neg] using hd⟩,rfl⟩
  apply into.trans
  rw [card_eq_sum_ones, ←sum_fiberwise_of_maps_to (g:=fun p : Fin 3 → K[X] => ∏ i,p i) map]
  calc (∑ y ∈ out, ∑ x ∈ V.filter (fun p => (∏ i,p i)=y), (1:ℕ)) ≤ ∑ _ ∈ out, 6 := by
         refine sum_le_sum (fun y _ => ?_)
         rw [sum_const,nsmul_eq_mul,mul_one]
         have le : (V.filter (fun p => (∏ i,p i) = y)).card ≤ Part37j.tupleMultiplicity t y := by
           apply card_le_card
           intro p hp
           obtain ⟨pv,py⟩ := mem_filter.mp hp
           exact mem_filter.mpr ⟨(mem_filter.mp pv).1,py⟩
         have V := Part37j.tupleMultiplicity_le t y
         change Part37j.tupleMultiplicity t y ≤ Nat.factorial 3 at V
         exact le.trans (V.trans (by decide))
       _ = _ := by simp [out_card, Nat.mul_comm]

private theorem fBad_le_count (M : K[X]) :
    fBadModK M ≤ (2:ℝ)^(irredSuppK M).card := by
  unfold fBadModK
  rw [←prod_const]
  refine prod_le_prod₀ (fun _ _ => by positivity) (fun p _=> ?_)
  have b : 1 ≤ (qK K:ℝ) := by linarith [qK_cast_ge_two (K:=K)]
  have z : (qK K:ℝ)^(-(p.natDegree:ℤ)) ≤ 1 := by
    rw [zpow_neg,zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ b)
  linarith

/-- A polynomially summable pointwise majorant, before taking the
weighted discrepancy moment. -/
theorem switched_discrepancy_trivial {a b c n : ℕ} (eqn : a+b+c=n)
    {M h : K[X]} (hm : M.Monic) (hk : M.natDegree ≤ n) :
    switchedDiscrepancy a b c M h ≤
      7*(4:ℝ)^(irredSuppK M).card*(qK K:ℝ)^(n-M.natDegree) := by
  let q : ℝ := qK K
  have T : (switchedCount a b c M h:ℝ) ≤ 6*q^(n-M.natDegree) := by
    dsimp [q]; exact_mod_cast switched_count_trivial eqn hm hk
  have prime (a : ℕ) : (Iq K a:ℝ) ≤ q^a := by
    dsimp [q]
    have h : Iq K a ≤ qK K^a := by
      change (monicIrredFinsetK K a).card ≤ _
      calc _ ≤ ((univ : Finset (MonicDegK K a)).image Subtype.val).card := by
             apply card_le_card
             intro p hp
             obtain ⟨pm,_,pd⟩ := mem_monicIrredFinsetK_iff.mp hp
             exact mem_image.mpr ⟨⟨p,pm,pd⟩,mem_univ _,rfl⟩
           _ = _ := by rw [card_image_of_injective _ Subtype.val_injective,card_univ,card_monicDegK]
    exact_mod_cast h
  have mass_le : tupleMass K a b c ≤ q^n := by
    rw [←eqn,pow_add,pow_add]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (prime a) (prime b) (by positivity)
      (by positivity)) (by positivity) |>.trans
      (mul_le_mul_of_nonneg_left (prime c) (by positivity))
  have tpos := totient_pos hm
  have cost := normalized_totient_cost hm
  have f0 : 0≤fBadModK M := (zero_le_one.trans (fBadModK_ge_one M))
  have c4 : (fBadModK M)^2 ≤ (4:ℝ)^(irredSuppK M).card := by
    have I := pow_le_pow_left₀ f0 (fBad_le_count M) 2
    rw [←pow_mul,Nat.mul_comm,pow_mul,show (2:ℝ)^2=4 by norm_num] at I
    exact I
  have pbound : q^n/(residueUnitCount M:ℝ) ≤ (4:ℝ)^(irredSuppK M).card*q^(n-M.natDegree) := by
    apply (div_le_iff₀ tpos).mpr
    have pw : q^n=q^(n-M.natDegree)*q^M.natDegree := by rw [←pow_add,Nat.sub_add_cancel hk]
    rw [pw]
    have cv : q^M.natDegree ≤ (residueUnitCount M:ℝ)*(4:ℝ)^(irredSuppK M).card :=
      cost.trans (mul_le_mul_of_nonneg_left c4 tpos.le)
    calc _ ≤ q^(n-M.natDegree)*((residueUnitCount M:ℝ)*(4:ℝ)^(irredSuppK M).card) :=
            mul_le_mul_of_nonneg_left cv (by positivity)
         _ = _ := by ring
  rw [←discrepancy_real']
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (by positivity : 0≤(switchedCount a b c M h:ℝ)),
    abs_of_nonneg (by unfold tupleMass; positivity : 0≤tupleMass K a b c/(residueUnitCount M:ℝ))]
  have O : 1 ≤ (4:ℝ)^(irredSuppK M).card := one_le_pow₀ (by norm_num)
  have I := mul_le_mul_of_nonneg_right O (show 0≤6*q^(n-M.natDegree) by positivity)
  have J := (div_le_div_of_nonneg_right mass_le tpos.le).trans pbound
  dsimp only [q] at T I J
  nlinarith only [T,I,J]

theorem aggregated_nonneg (z L : ℕ) (h m : K[X]) (lam : Finset K[X] → ℝ) :
    0 ≤ aggregatedWeight z L h m lam := by
  unfold aggregatedWeight
  exact sum_nonneg (fun _ _ => abs_nonneg _)

/-- A support pair representing D injects into two choices of subsets
of the distinct prime factors of D. -/
theorem aggregated_weight_bound (z L : ℕ) (h m : K[X]) (hm : m.Monic)
    (lam : Finset K[X] → ℝ) (hl : ∀ S∈supports z L h, |lam S| ≤ 1) :
    aggregatedWeight z L h m lam ≤ (4:ℝ)^(irredSuppK m).card := by
  let U := supports z L h
  let H := (U ×ˢ U).filter (fun ST => divisor (ST.1∪ST.2)=m)
  have sub : H ⊆ (irredSuppK m).powerset ×ˢ (irredSuppK m).powerset := by
    intro ST hh
    obtain ⟨hp,he⟩ := mem_filter.mp hh
    obtain ⟨hs,ht⟩ := mem_product.mp hp
    have elem {S : Finset K[X]} (ha : S∈U) {p : K[X]} (hp : p∈S)
        (hu : p∈ST.1∪ST.2) : p∈irredSuppK m := by
      obtain ⟨pm,pi,_⟩ := place_facts' (mem_powerset.mp (mem_filter.mp ha).1 hp)
      exact (mem_irredSuppK_iff hm.ne_zero).mpr ⟨pm,pi,he ▸ dvd_prod_of_mem id hu⟩
    exact mem_product.mpr ⟨mem_powerset.mpr (fun p hp => elem hs hp (mem_union_left _ hp)),
      mem_powerset.mpr (fun p hp => elem ht hp (mem_union_right _ hp))⟩
  have hc : (H.card:ℝ) ≤ (4:ℝ)^(irredSuppK m).card := by
    have lr := card_le_card sub
    rw [card_product,card_powerset,←mul_pow,show (2:ℕ)*2=4 by decide] at lr
    exact_mod_cast lr
  calc aggregatedWeight z L h m lam ≤ ∑ _ ∈ H, (1:ℝ) := by
         apply sum_le_sum
         intro ST hST
         obtain ⟨h1,h2⟩ := mem_product.mp (mem_filter.mp hST).1
         rw [abs_mul]
         calc _ ≤ 1*|lam ST.2| := mul_le_mul_of_nonneg_right (hl _ h1) (abs_nonneg _)
              _ ≤ 1 := by simpa only [one_mul] using hl _ h2
       _ = (H.card:ℝ) := by rw [sum_const,nsmul_eq_mul,mul_one]
       _ ≤ _ := hc

/-- Finite actual weighted square error. The exponential factor is the
same q^n as for the unweighted scale; the modulus weight costs only a
fixed polynomial in the level. -/
theorem switched_weighted_second_moment {a b c n R z L : ℕ}
    (eqn : a+b+c=n) (r_le : R ≤ n) (h : K[X])
    (res : ∀ k : Fin (R+1), SquarefreeModuli K k.val → K[X])
    (lam : Finset K[X] → ℝ) (hl : ∀ S∈supports z L h, |lam S| ≤ 1) :
    (∑ k : Fin (R+1), ∑ m : SquarefreeModuli K k.val,
      (aggregatedWeight z L h m.1.1 lam)^2 * switchedDiscrepancy a b c m.1.1 (res k m)) ≤
        7*((R:ℝ)+1)^65*(qK K:ℝ)^n := by
  let q : ℝ := qK K
  have row (k : Fin (R+1)) :
      (∑ m : SquarefreeModuli K k.val, (aggregatedWeight z L h m.1.1 lam)^2 *
        switchedDiscrepancy a b c m.1.1 (res k m)) ≤ 7*((R:ℝ)+1)^64*q^n := by
    have kle : k.val ≤ n := by have := k.isLt; omega
    have hv : (k.val:ℝ) ≤ R := by exact_mod_cast Nat.le_of_lt_succ k.isLt
    have up := squarefree_colour_moment (K:=K) k.val 64
    have upr : (∑ m : SquarefreeModuli K k.val,(64:ℝ)^(irredSuppK m.1.1).card)
        ≤ ((k.val:ℝ)+1)^64*q^k.val := by dsimp [q]; exact_mod_cast up
    calc _ ≤ ∑ m : SquarefreeModuli K k.val,
        (7*q^(n-k.val)) * (64:ℝ)^(irredSuppK m.1.1).card := by
          apply sum_le_sum
          intro m _
          have A := pow_le_pow_left₀ (aggregated_nonneg z L h m.1.1 lam)
            (aggregated_weight_bound z L h m.1.1 m.1.2.1 lam hl) 2
          have B := switched_discrepancy_trivial eqn (h:=res k m) m.1.2.1
            (show m.1.1.natDegree ≤ n by rw [m.1.2.2]; exact kle)
          rw [m.1.2.2] at B
          let u := (4:ℝ)^(irredSuppK m.1.1).card
          calc _ ≤ u^2*(7*u*q^(n-k.val)) :=
                 mul_le_mul A B (norm_nonneg _) (by positivity)
               _ = _ := by
                 have e : u^3 = (64:ℝ)^(irredSuppK m.1.1).card := by
                   dsimp [u]
                   rw [←pow_mul,Nat.mul_comm,pow_mul,show (4:ℝ)^3=64 by norm_num]
                 rw [←e]
                 ring
       _ = (7*q^(n-k.val))*∑ m : SquarefreeModuli K k.val,(64:ℝ)^(irredSuppK m.1.1).card := by rw [mul_sum]
       _ ≤ (7*q^(n-k.val))*(((R:ℝ)+1)^64*q^k.val) := by
          apply mul_le_mul_of_nonneg_left (upr.trans ?_) (by positivity)
          gcongr
       _ = _ := by
          rw [show q^n=q^(n-k.val)*q^k.val by rw [←pow_add,Nat.sub_add_cancel kle]]
          ring
  apply (sum_le_sum (fun k _ => row k)).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,pow_succ]
  exact le_of_eq (by ring)

private theorem weighted_Cauchy {I : Type*} (s : Finset I) (a d : I→ℝ)
    (d0 : ∀ i, 0≤d i) :
    (∑ i∈s,a i*d i)^2 ≤
      (∑ i∈s,a i^2*d i)*(∑ i∈s,d i) := by
  have C := sum_mul_sq_le_sq_mul_sq s (fun i => a i*Real.sqrt (d i))
    (fun i => Real.sqrt (d i))
  have eq1 (i : I) : a i*Real.sqrt (d i)*Real.sqrt (d i)=a i*d i := by
    rw [mul_assoc,←sq,Real.sq_sqrt (d0 i)]
  have eq2 (i : I) : (a i*Real.sqrt (d i))^2=a i^2*d i := by
    rw [mul_pow,Real.sq_sqrt (d0 i)]
  simpa only [eq1,eq2,Real.sq_sqrt (d0 _)] using C

theorem switched_weighted_error_sq {a b c n R z L : ℕ}
    (eqn : a+b+c=n) (r_le : R ≤ n) (h : K[X])
    (res : ∀ k : Fin (R+1), SquarefreeModuli K k.val → K[X])
    (lam : Finset K[X] → ℝ) (hl : ∀ S∈supports z L h, |lam S| ≤ 1) :
    (∑ k : Fin (R+1), ∑ m : SquarefreeModuli K k.val,
      aggregatedWeight z L h m.1.1 lam * switchedDiscrepancy a b c m.1.1 (res k m))^2 ≤
        (7*((R:ℝ)+1)^65*(qK K:ℝ)^n) *
          (∑ k : Fin (R+1), ∑ m : SquarefreeModuli K k.val, switchedDiscrepancy a b c m.1.1 (res k m)) := by
  let I := (k : Fin (R+1)) × SquarefreeModuli K k.val
  let wt : I → ℝ := fun x => aggregatedWeight z L h x.2.1.1 lam
  let ds : I → ℝ := fun x => switchedDiscrepancy a b c x.2.1.1 (res x.1 x.2)
  have cs := weighted_Cauchy (univ : Finset I) wt ds (fun _ => norm_nonneg _)
  have row := switched_weighted_second_moment eqn r_le h res lam hl
  simp only [I,wt,ds,Fintype.sum_sigma] at cs
  exact cs.trans (mul_le_mul_of_nonneg_right row (sum_nonneg (fun _ _ =>
    sum_nonneg (fun _ _ => norm_nonneg _))))

private noncomputable def actualRemainder (R a b c z L : ℕ) (h : K[X])
    (lam : Finset K[X]→ℝ) : ℝ :=
  ∑ k : Fin (R+1), ∑ m : SquarefreeModuli K k.val,
    aggregatedWeight z L h m.1.1 lam *
      switchedDiscrepancy a b c m.1.1 (if IsCoprime h m.1.1 then h else 1)

/-- The actual finite Selberg upper bound with the true divisor-weighted
BV remainder bounded by a geometric mean. No maximal coefficient enters. -/
theorem actual_switch_upper {R T a b c z z₀ n L : ℕ} (h : K[X])
    (levRoom : 2*L ≤ R) (t2 : 2 ≤ T) (room : 6*T ≤ a) (tcube : T^3 ≤ a)
    (lg : 224 * Real.log (qK K) ≤ T) (degree : a+b+c=n)
    (za : z₀ ≤ a) (zb : z₀ ≤ b) (zc : z₀ ≤ c)
    (tz : 2*T ≤ z₀) (tn : 100000*T ≤ n) (lev : 100000*R ≤ 49999*n) :
    (siftedCount a b c z h:ℝ) ≤ tupleMass K a b c / profile z L h +
      Real.sqrt (7*((R:ℝ)+1)^65*(qK K:ℝ)^n *
        (Real.exp 3*((R:ℝ)+1)^2*
         ((T:ℝ)+((a:ℝ)+1)^4+(a:ℝ)+2+6*(R:ℝ)+3*(R:ℝ)^2+(R:ℝ)^3)*
           (qK K:ℝ)^(n-T))) := by
  obtain ⟨_,lam,l0,lbound,leq⟩ := bounded_switch_weights z L h
  obtain A := sieve_bound_with a b c z L h lam l0 leq
  rw [grouped_error a b c z L R levRoom h lam] at A
  let res (k : Fin (R+1)) (m : SquarefreeModuli K k.val) :=
    if IsCoprime h m.1.1 then h else 1
  have cop (k : Fin (R+1)) (m : SquarefreeModuli K k.val) : IsCoprime (res k m) m.1.1 := by
    unfold res
    split_ifs with h₀
    · exact h₀
    · exact isCoprime_one_left
  have C := switched_weighted_error_sq degree (by omega : R ≤ n) h res lam lbound
  have B := switched_bv_49999_bound t2 room tcube lg degree za zb zc tz tn lev res cop
  have G := C.trans (mul_le_mul_of_nonneg_left B (by positivity))
  apply A.trans
  apply add_le_add_right
  have W0 : 0 ≤ actualRemainder R a b c z L h lam := sum_nonneg (fun _ _ =>
    sum_nonneg (fun _ _ => mul_nonneg (aggregated_nonneg ..) (norm_nonneg _)))
  exact (Real.le_sqrt W0 ((sq_nonneg _).trans G)).mpr G

open Filter
open scoped Topology

private noncomputable def positiveSieveDefect (a b c z L : ℕ) (h : K[X]) : ℝ :=
  max 0 ((siftedCount a b c z h:ℝ)-tupleMass K a b c/profile z L h)

/-- The excess above the exact finite Selberg main term is smaller than
q^n times every inverse power of n. The genuine weighted error is
eliminated without changing the 0.49999 switched distribution level. -/
theorem actual_switch_upper_asymptotic (A : ℕ) (R a b c z z₀ L : ℕ→ℕ) (h : K[X])
    (degree : ∀ᶠ n in atTop, a n+b n+c n=n)
    (linear : ∀ᶠ n in atTop, n ≤ 20*z₀ n)
    (layers : ∀ᶠ n in atTop, z₀ n ≤ a n ∧ z₀ n ≤ b n ∧ z₀ n ≤ c n)
    (lev : ∀ᶠ n in atTop,100000*R n ≤ 49999*n)
    (room : ∀ᶠ n in atTop, 2*L n ≤ R n) :
    Tendsto (fun n : ℕ =>
      (positiveSieveDefect (a n) (b n) (c n) (z n) (L n) h)/(qK K:ℝ)^n * (n:ℝ)^A)
      atTop (𝓝 0) := by
  let q : ℝ := qK K
  have qp : 0<q := qK_cast_pos (K:=K)
  let res (n : ℕ) (k : Fin (R n+1)) (m : SquarefreeModuli K k.val) :=
    if IsCoprime h m.1.1 then h else 1
  have cop (n : ℕ) (k : Fin (R n+1)) (m : SquarefreeModuli K k.val) :
      IsCoprime (res n k m) m.1.1 := by
    unfold res
    split_ifs with hh
    · exact hh
    · exact isCoprime_one_left
  let U (n : ℕ) := ∑ k : Fin (R n+1), ∑ m : SquarefreeModuli K k.val,
    switchedDiscrepancy (a n) (b n) (c n) m.1.1 (res n k m)
  have bv : Tendsto (fun n : ℕ => U n/q^n*(n:ℝ)^(2*A+65)) atTop (𝓝 0) :=
    switched_bv_49999 (2*A+65) R a b c z₀ degree linear layers lev res cop
  let C : ℝ := 7*(2:ℝ)^65
  have lim : Tendsto (fun n : ℕ => Real.sqrt (C*(U n/q^n*(n:ℝ)^(2*A+65))))
      atTop (𝓝 0) := by
    simpa only [mul_zero,Real.sqrt_zero] using (bv.const_mul C).sqrt
  have pd (n : ℕ) : 0≤positiveSieveDefect (a n) (b n) (c n) (z n) (L n) h := le_max_left _ _
  have U0 (n : ℕ) : 0≤U n :=
    sum_nonneg (fun _ _=>sum_nonneg (fun _ _=>norm_nonneg _))
  apply squeeze_zero' (Eventually.of_forall fun n => by
    exact mul_nonneg (div_nonneg (pd n) (by positivity)) (by positivity)) _ lim
  filter_upwards [degree,lev,room,eventually_ge_atTop 1] with n degn lv rr n1
  obtain ⟨_,lam,l0,lbound,leq⟩ := bounded_switch_weights (z n) (L n) h
  have P := sieve_bound_with (a n) (b n) (c n) (z n) (L n) h lam l0 leq
  rw [grouped_error (a n) (b n) (c n) (z n) (L n) (R n) rr h lam] at P
  let W := actualRemainder (R n) (a n) (b n) (c n) (z n) (L n) h lam
  have W0 : 0≤W := sum_nonneg (fun _ _=>sum_nonneg (fun _ _=>
    mul_nonneg (aggregated_nonneg ..) (norm_nonneg _)))
  have Q : positiveSieveDefect (a n) (b n) (c n) (z n) (L n) h ≤ W := by
    unfold positiveSieveDefect
    change (siftedCount (a n) (b n) (c n) (z n) h:ℝ) ≤
      tupleMass K (a n) (b n) (c n)/profile (z n) (L n) h + W at P
    exact max_le W0 (by linarith)
  have E := switched_weighted_error_sq degn (by omega : R n ≤ n) h (res n) lam lbound
  change W^2 ≤ (7*((R n:ℝ)+1)^65*q^n)*U n at E
  let f := positiveSieveDefect (a n) (b n) (c n) (z n) (L n) h/q^n*(n:ℝ)^A
  have F0 : 0≤f := mul_nonneg (div_nonneg (pd n) (by positivity)) (by positivity)
  change f ≤ Real.sqrt (C*(U n/q^n*(n:ℝ)^(2*A+65)))
  have D0 : 0 ≤ C*(U n/q^n*(n:ℝ)^(2*A+65)) :=
    mul_nonneg (by dsimp [C]; positivity) (mul_nonneg (div_nonneg (U0 n) (by positivity)) (by positivity))
  apply (Real.le_sqrt F0 D0).mpr
  have H : f^2 ≤ ((7*((R n:ℝ)+1)^65*q^n)*U n)/(q^n)^2 * ((n:ℝ)^A)^2 := by
    rw [show f^2 = ((positiveSieveDefect (a n) (b n) (c n) (z n) (L n) h)^2)/(q^n)^2 * ((n:ℝ)^A)^2 by
      dsimp only [f]
      rw [mul_pow,div_pow]]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      ((pow_le_pow_left₀ (pd n) Q 2).trans E) (by positivity)) (by positivity)
  have Hn : (R n:ℝ)+1 ≤ 2*(n:ℝ) := by exact_mod_cast (show R n+1≤2*n by omega)
  calc _ ≤ _ := H
       _ = 7*((R n:ℝ)+1)^65*(U n/q^n)*((n:ℝ)^A)^2 := by
          have pn : q^n ≠ 0 := (pow_pos qp _).ne'
          have aux (c u p : ℝ) (hp : p ≠ 0) : (c*p*u)/p^2=c*(u/p) := by
            field_simp
          rw [aux _ _ _ pn]
       _ ≤ 7*(2*(n:ℝ))^65*(U n/q^n)*((n:ℝ)^A)^2 := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) Hn _) (by positivity))
            (div_nonneg (U0 n) (by positivity))) (by positivity)
       _ = _ := by
          unfold C
          rw [mul_pow,←pow_mul,Nat.mul_comm A 2,pow_add]
          ring

end SuperPolyChar2.Part55SwitchWeightedBV

#print axioms SuperPolyChar2.Part55SwitchWeightedBV.bounded_switch_weights
#print axioms SuperPolyChar2.Part55SwitchWeightedBV.squarefree_colour_moment
#print axioms SuperPolyChar2.Part55SwitchWeightedBV.switched_count_trivial
#print axioms SuperPolyChar2.Part55SwitchWeightedBV.aggregated_weight_bound
#print axioms SuperPolyChar2.Part55SwitchWeightedBV.switched_weighted_error_sq
#print axioms SuperPolyChar2.Part55SwitchWeightedBV.actual_switch_upper
#print axioms SuperPolyChar2.Part55SwitchWeightedBV.actual_switch_upper_asymptotic
