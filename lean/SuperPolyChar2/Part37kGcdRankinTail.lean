import SuperPolyChar2.Part37eLiouvilleTransfer
import SuperPolyChar2.Part35a1UnifDirAndCrossColl
import SuperPolyChar2.Part37bSquareTails

/-! # A uniform tail for the degree of a common factor with a moving polynomial -/

namespace SuperPolyChar2.Part37k

open Polynomial Finset Filter
open Char2Chowla.Part27a1 Char2Chowla.Part27a3A Char2Chowla.Part27b1A
open Char2Chowla.Part27b2A Char2Chowla.Part27b2D Char2Chowla.Part29b
open SuperPolyChar2.Part32a SuperPolyChar2.Part32c SuperPolyChar2.Part35
open SuperPolyChar2.Part36b1b
open scoped Classical Topology

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable local instance gcdTailMonics (B : ℕ) : Fintype (MonicDegK K B) := fintypeMonicDegK K B

/-- A common divisor of large degree supplies a term in the divisor moment,
including when the moving polynomial is not monic. -/
theorem gcd_tail_le_divisor_mass {h H : K[X]} (hH : H.Monic) (hh : h ∣ H)
    (B T : ℕ) {s : ℝ} (hs : 1 ≤ s) :
    s^T * ((((univ : Finset (MonicDegK K B)).filter (fun b =>
       T < (monicGcdK b.1 h).natDegree)).card : ℝ) / (qK K:ℝ)^B) ≤
      ∑ D ∈ monicDivisorsK H, (s/(qK K:ℝ))^D.natDegree := by
  classical
  let bad := (univ : Finset (MonicDegK K B)).filter (fun b => T < (monicGcdK b.1 h).natDegree)
  have hq := qK_cast_pos (K:=K)
  have hs0 : 0 ≤ s := by linarith
  have hx (b : MonicDegK K B) (hb : b ∈ bad) :
      s^T ≤ ∑ D ∈ monicDivisorsK H, if D ∣ b.1 then s^D.natDegree else 0 := by
    let g := monicGcdK b.1 h
    have hg : g ∈ monicDivisorsK H := (mem_monicDivisorsK hH.ne_zero).mpr
      ⟨monicGcdK_monic _ _, dvd_trans (monicGcdK_dvd_right (Or.inl b.2.1.ne_zero)) hh⟩
    have hgb : g ∣ b.1 := monicGcdK_dvd_left (Or.inl b.2.1.ne_zero)
    have hle := Finset.single_le_sum (s := monicDivisorsK H)
      (f := fun D : K[X] => if D ∣ b.1 then s^D.natDegree else 0)
      (fun _ _ => by split_ifs <;> positivity) hg
    rw [ite_eq_left hgb] at hle
    exact (pow_le_pow_right₀ hs (Finset.mem_filter.mp hb).2.le).trans hle
  have hc := Finset.sum_le_sum hx
  rw [Finset.sum_const,nsmul_eq_mul] at hc
  have hmajor : (bad.card:ℝ)*s^T ≤
      ∑ D ∈ monicDivisorsK H, (s^D.natDegree)*((dvdFinsetK K B D).card:ℝ) := by
    rw [Finset.sum_comm] at hc
    apply hc.trans
    apply Finset.sum_le_sum
    intro D _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,mul_comm (s^_)]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hs0 _)
    exact_mod_cast (Finset.card_le_card (t := dvdFinsetK K B D) (fun b hb =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hb).2⟩))
  rw [← mul_div_assoc, mul_comm (s^T)]
  apply (div_le_div_of_nonneg_right hmajor (by positivity : 0 ≤ (qK K:ℝ)^B)).trans
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro D hD
  rw [card_monicDegK_dvd B ((mem_monicDivisorsK hH.ne_zero).mp hD).1,div_pow]
  split_ifs with hfit
  · push_cast
    have hpow : (qK K:ℝ)^(B-D.natDegree) * (qK K:ℝ)^D.natDegree = (qK K:ℝ)^B := by
      rw [←pow_add,Nat.sub_add_cancel hfit]
    rw [div_le_div_iff₀ (by positivity) (by positivity),mul_assoc,hpow]
  · simp [div_nonneg (pow_nonneg hs0 _) (pow_nonneg hq.le _)]

omit [CharP K 2] in
private theorem divisor_mass_as_euler {H : K[X]} (hH : H.Monic) (z : ℝ) :
    ∑ D ∈ monicDivisorsK H, z^D.natDegree =
    ∏ P : irredSuppK H, ∑ j : Fin (multK H P.1+1), (z^P.1.natDegree)^j.val := by
  classical
  let U := irredSuppK H
  let X := ∀ P : U, Fin (multK H P.1+1)
  let F (x : X) : K[X] := ∏ P : U, P.1 ^ (x P).val
  have hmem (x : X) : F x ∈ monicDivisorsK H := by
    apply (mem_monicDivisorsK hH.ne_zero).mpr
    refine ⟨Polynomial.monic_prod_of_monic _ _ (fun P _ => (monic_of_mem_irredSuppK P.2).pow _), ?_⟩
    conv_rhs => rw [monic_eq_prod_irredSuppK hH]
    rw [← Finset.prod_coe_sort (irredSuppK H) (fun P => P ^ multK H P)]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun P _ => pow_dvd_pow P.1 (Nat.lt_succ_iff.mp (x P).2))
  let map (x : X) : monicDivisorsK H := ⟨F x, hmem x⟩
  have hsurj : Function.Surjective map := by
    intro D
    obtain ⟨hDm,hdH⟩ := (mem_monicDivisorsK hH.ne_zero).mp D.2
    have hle (P : U) : multK D.1 P.1 ≤ multK H P.1 :=
      (pow_dvd_iff_multK_le (monic_of_mem_irredSuppK P.2) (prime_of_mem_irredSuppK P.2) hH.ne_zero _).mp
        (dvd_trans ((pow_dvd_iff_multK_le (monic_of_mem_irredSuppK P.2) (prime_of_mem_irredSuppK P.2)
          hDm.ne_zero _).mpr le_rfl) hdH)
    refine ⟨fun P => ⟨multK D.1 P.1,Nat.lt_succ_of_le (hle P)⟩, Subtype.ext ?_⟩
    change (∏ P : U, P.1^multK D.1 P.1) = D.1
    have hsub : irredSuppK D.1 ⊆ irredSuppK H := fun P hp => by
      obtain ⟨hm,hi,hd⟩ := (mem_irredSuppK_iff hDm.ne_zero).mp hp
      exact (mem_irredSuppK_iff hH.ne_zero).mpr ⟨hm,hi,dvd_trans hd hdH⟩
    rw [Finset.prod_coe_sort U (fun P => P^multK D.1 P), ← Finset.prod_subset hsub]
    · exact (monic_eq_prod_irredSuppK hDm).symm
    · intro P hP hn
      have hz : multK D.1 P = 0 := by
        by_contra hc
        exact hn ((mem_irredSuppK_iff hDm.ne_zero).mpr ⟨monic_of_mem_irredSuppK hP,
          irreducible_of_mem_irredSuppK hP, (dvd_iff_multK_pos (monic_of_mem_irredSuppK hP)
          (prime_of_mem_irredSuppK hP) hDm.ne_zero).mpr (Nat.pos_of_ne_zero hc)⟩)
      rw [hz,pow_zero]
  have hcard : Fintype.card X = Fintype.card (monicDivisorsK H) := by
    rw [Fintype.card_coe,card_monicDivisorsK_eq_prod hH]
    dsimp only [X]
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    exact Finset.prod_coe_sort U (fun P => multK H P+1)
  let e := Equiv.ofBijective map ((Fintype.bijective_iff_surjective_and_card map).mpr ⟨hsurj,hcard⟩)
  rw [← Finset.sum_coe_sort (monicDivisorsK H) (fun D => z^D.natDegree),
    ← e.sum_comp (fun D => z^D.1.natDegree), Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  change z^(∏ P : U, P.1 ^ (x P).val).natDegree = ∏ P : U, (z^P.1.natDegree)^(x P).val
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun P _ => (monic_of_mem_irredSuppK P.2).pow _)]
  simp_rw [←pow_mul]
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  exact Finset.sum_congr rfl (fun P _ => ((monic_of_mem_irredSuppK P.2).natDegree_pow _).trans (Nat.mul_comm _ _))

private theorem weighted_prime_factors_le {H : K[X]} (hH : H ≠ 0) (L : ℕ)
    (hL : H.natDegree ≤ 2^L) :
    ∑ P ∈ irredSuppK H, ((9/8:ℝ)/(qK K:ℝ))^P.natDegree ≤ 10*(9/8:ℝ)^L := by
  classical
  let q : ℝ := qK K
  let s := (9/8:ℝ)
  let z := s/q
  have hq : 2 ≤ q := qK_cast_ge_two (K:=K)
  have hq0 : 0 < q := by linarith
  have hs : 0 < s := by norm_num [s]
  have hz : 0 ≤ z := div_nonneg hs.le hq0.le
  have hz1 : z ≤ 1 := (div_le_one hq0).mpr (by dsimp [s]; linarith)
  let U := irredSuppK H
  let lo := U.filter (fun P => P.natDegree ≤ L)
  let hi := U.filter (fun P => ¬ P.natDegree ≤ L)
  have hsmall : ∑ P ∈ lo,z^P.natDegree ≤ 9*s^L := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := range (L+1)) (g := Polynomial.natDegree)
        (fun P (hP : P ∈ lo) => Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.mem_filter.mp hP).2)))
        (fun P => z^P.natDegree)]
    calc _ ≤ ∑ j ∈ range (L+1),s^j := by
          apply Finset.sum_le_sum
          intro j _
          let T := lo.filter (fun P => P.natDegree = j)
          have hsub : T ⊆ (univ : Finset (MonicDegK K j)).image Subtype.val := by
            intro P hP
            obtain ⟨hP', he⟩ := Finset.mem_filter.mp hP
            exact Finset.mem_image.mpr ⟨⟨P,monic_of_mem_irredSuppK (Finset.mem_filter.mp hP').1,he⟩,
              Finset.mem_univ _,rfl⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ, card_monicDegK] at hc
          have hc' : (T.card:ℝ) ≤ q^j := by dsimp [q]; exact_mod_cast hc
          rw [Finset.sum_congr rfl (fun P hP => by rw [(Finset.mem_filter.mp hP).2]),
            Finset.sum_const,nsmul_eq_mul]
          calc _ ≤ q^j*z^j := mul_le_mul_of_nonneg_right hc' (pow_nonneg hz _)
               _ = _ := by dsimp only [z]; rw [←mul_pow,mul_div_cancel₀ _ hq0.ne']
         _ ≤ _ := by
           rw [geom_sum_eq (by norm_num [s] : s ≠ 1),pow_succ,
             div_le_iff₀ (show 0 < s-1 by norm_num [s])]
           have he : 9*s^L*(s-1) = s^L*s := by
             rw [show 9*s^L*(s-1) = s^L*(9*(s-1)) by ring,show 9*(s-1)=s by norm_num [s]]
           linarith only [he]
  have hlarge : ∑ P ∈ hi,z^P.natDegree ≤ s^L := by
    have hc := (Finset.card_le_card (s:=hi) (Finset.filter_subset _ U)).trans
      ((card_irredSuppK_le_natDegree_35a hH).trans hL)
    have hc' : (hi.card:ℝ) ≤ q^L := (show (hi.card:ℝ) ≤ (2:ℝ)^L by exact_mod_cast hc).trans
      (pow_le_pow_left₀ (by norm_num) hq _)
    calc _ ≤ ∑ _P ∈ hi,z^L := Finset.sum_le_sum (fun P hP => pow_le_pow_of_le_one hz hz1
            (by have h := (Finset.mem_filter.mp hP).2; omega))
         _ = (hi.card:ℝ)*z^L := by simp
         _ ≤ q^L*z^L := mul_le_mul_of_nonneg_right hc' (pow_nonneg hz _)
         _ = _ := by dsimp only [z]; rw [←mul_pow,mul_div_cancel₀ _ hq0.ne']
  change (∑ P ∈ U,z^P.natDegree) ≤ 10*s^L
  rw [← Finset.sum_filter_add_sum_filter_not U (fun P => P.natDegree ≤ L)]
  linarith only [hsmall,hlarge]

theorem gcd_tail_rankin {h : K[X]} (hh : h ≠ 0) (B T L : ℕ) (hL : h.natDegree ≤ 2^L) :
    (( (univ : Finset (MonicDegK K B)).filter (fun b =>
       T < (monicGcdK b.1 h).natDegree)).card : ℝ) / (qK K:ℝ)^B ≤
      Real.exp (30*(9/8:ℝ)^L - Real.log (9/8) * T) := by
  classical
  let H := monicizeNonzeroK h
  have hH := monicizeNonzeroK_monic h
  have hHH : h ∣ H := dvd_monicizeNonzeroK_of_ne_zero hh
  let q : ℝ := qK K
  let s := (9/8:ℝ)
  let z := s/q
  have hq : 2 ≤ q := qK_cast_ge_two (K:=K)
  have hq0 : 0 < q := by linarith
  have hs : 0 < s := by norm_num [s]
  have hz0 : 0 ≤ z := div_nonneg hs.le hq0.le
  have hz : z ≤ 9/16 := by apply (div_le_iff₀ hq0).mpr; dsimp [s]; linarith
  have hsum := gcd_tail_le_divisor_mass hH hHH B T (show 1 ≤ s by norm_num [s])
  rw [divisor_mass_as_euler hH] at hsum
  have heuler : (∏ P : irredSuppK H, ∑ j : Fin (multK H P.1+1), (z^P.1.natDegree)^j.val) ≤
      Real.exp (30*s^L) := by
    have heach (P : irredSuppK H) :
        (∑ j : Fin (multK H P.1+1), (z^P.1.natDegree)^j.val) ≤ Real.exp (3*z^P.1.natDegree) := by
      let x := z^P.1.natDegree
      have hx0 : 0 ≤ x := pow_nonneg hz0 _
      have hdeg := Irreducible.natDegree_pos (irreducible_of_mem_irredSuppK P.2)
      have hx : x ≤ 9/16 := (show x ≤ z^1 from pow_le_pow_of_le_one hz0 (by linarith) hdeg).trans (by simpa using hz)
      have hx1 : x ≠ 1 := by linarith
      calc
        _ = (1-x^(multK H P.1+1))/(1-x) := by
          change (∑ j : Fin (multK H P.1+1), x^j.val) = _
          rw [Fin.sum_univ_eq_sum_range (fun k => x^k),geom_sum_eq hx1]
          field_simp; ring
        _ ≤ 1+3*x := by
          rw [div_le_iff₀ (by linarith : 0 < 1-x)]
          nlinarith [pow_nonneg hx0 (multK H P.1+1),mul_nonneg hx0 (by linarith : 0 ≤ 2-3*x)]
        _ ≤ _ := by simpa [x,add_comm] using Real.add_one_le_exp (3*x)
    calc _ ≤ ∏ P : irredSuppK H, Real.exp (3*z^P.1.natDegree) :=
            Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity)) (fun P _ => heach P)
         _ = Real.exp (3*∑ P ∈ irredSuppK H,z^P.natDegree) := by
           rw [←Real.exp_sum, ← Finset.sum_coe_sort (irredSuppK H) (fun P => z^P.natDegree), Finset.mul_sum]
         _ ≤ _ := by
           apply Real.exp_le_exp.mpr
           have ht := weighted_prime_factors_le hH.ne_zero L ((monicizeNonzeroK_natDegree_le h).trans hL)
           change (∑ P ∈ irredSuppK H,z^P.natDegree) ≤ 10*s^L at ht
           linarith
  have hbound := hsum.trans heuler
  rw [Real.exp_sub, mul_comm (Real.log _) (T:ℝ),Real.exp_nat_mul,Real.exp_log hs]
  apply (le_div_iff₀ (pow_pos hs T)).mpr
  simpa only [mul_comm] using hbound

private theorem rankin_cost_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ A : ℕ in atTop, 30*(9/8:ℝ)^(Nat.log 2 (2*A+2)+1) ≤ ε * A.sqrt.sqrt := by
  let η := ε/30
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (128 / η^5 + 2)
  have hN2 : 1 ≤ N := by
    have : 0 ≤ 128/η^5 := by positivity
    exact_mod_cast (by linarith : (1:ℝ) ≤ N)
  filter_upwards [eventually_ge_atTop ((N^2)^2)] with A hA
  let t := A.sqrt.sqrt
  have htN : N ≤ t := Nat.le_sqrt'.mpr (Nat.le_sqrt'.mpr hA)
  have ht : 1 ≤ t := hN2.trans htN
  have hA1 : A ≤ (t+1)^4 := by
    have h₁ : A ≤ (A.sqrt+1)^2 := by simpa [pow_two] using (Nat.lt_succ_sqrt A).le
    have h₂ : A.sqrt < (t+1)^2 := by simpa [t,pow_two] using Nat.lt_succ_sqrt A.sqrt
    calc A ≤ (A.sqrt+1)^2 := h₁
         _ ≤ ((t+1)^2)^2 := Nat.pow_le_pow_left (by omega) _
         _ = _ := by ring
  let L := Nat.log 2 (2*A+2)+1
  have hA0 : 1 ≤ A := Nat.le_trans (pow_pos (pow_pos (by omega : 0 < N) 2) 2) hA
  have hL : 2^L ≤ 8*A := by
    dsimp only [L]; rw [pow_succ]
    have := Nat.pow_log_le_self 2 (by omega : 2*A+2 ≠ 0)
    omega
  have hpow : ((9/8:ℝ)^L)^5 ≤ (128:ℝ)*(t:ℝ)^4 := by
    have hh : ((9/8:ℝ)^L)^5 = ((9/8:ℝ)^5)^L := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
    calc _ = _ := hh
         _ ≤ (2:ℝ)^L := pow_le_pow_left₀ (by norm_num) (by norm_num) _
         _ ≤ 8*(A:ℝ) := by exact_mod_cast hL
         _ ≤ 8*((t:ℝ)+1)^4 := by exact_mod_cast Nat.mul_le_mul_left 8 hA1
         _ ≤ 8*((t:ℝ)+(t:ℝ))^4 := by gcongr; exact_mod_cast ht
         _ = _ := by ring
  have ht' : 128 / η^5 < (t:ℝ) := by
    have hh : (N:ℝ) ≤ t := by exact_mod_cast htN
    linarith only [hN,hh]
  have hstrict : 128 < η^5 * (t:ℝ) := by simpa only [mul_comm] using (div_lt_iff₀ (pow_pos hη 5)).mp ht'
  have ht0 : 0 < (t:ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hpow' : ((9/8:ℝ)^L)^5 ≤ (η*(t:ℝ))^5 := by
    apply hpow.trans
    calc 128*(t:ℝ)^4 ≤ (η^5*t)*(t:ℝ)^4 := mul_le_mul_of_nonneg_right hstrict.le (by positivity)
         _ = _ := by ring
  have hfinal : (9/8:ℝ)^L ≤ η*t := by
    by_contra! h; exact (not_lt_of_ge hpow') (pow_lt_pow_left₀ h (by positivity) (by decide))
  change 30*(9/8:ℝ)^L ≤ ε*t
  dsimp [η] at hfinal
  linarith only [hfinal]

/-- An exponential tail in the cutoff, uniformly for all shifts of degree
at most 2A+2 and every short degree B. The cutoff may be as small as the
twice-iterated integer square root of A. -/
theorem moving_gcd_tail_eventually :
    ∀ᶠ A : ℕ in atTop, ∀ B T : ℕ, A.sqrt.sqrt ≤ T → ∀ h : K[X], h ≠ 0 →
      h.natDegree ≤ 2*A+2 →
      (((univ : Finset (MonicDegK K B)).filter (fun b =>
        T < (monicGcdK b.1 h).natDegree)).card : ℝ) / (qK K:ℝ)^B ≤
        Real.exp (-(Real.log (9/8)/2)*T) := by
  have hk : 0 < Real.log (9/8 : ℝ) / 2 := by positivity
  filter_upwards [rankin_cost_eventually hk] with A hA
  intro B T hT h hh hdeg
  apply (gcd_tail_rankin hh B T (Nat.log 2 (2*A+2)+1)
    (hdeg.trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le)).trans
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left (show (A.sqrt.sqrt:ℝ) ≤ T by exact_mod_cast hT) hk.le
  linarith only [hA,h]

/-- The two exceptional conditions needed for a composite short factor. -/
def exceptSlope (h : K[X]) (T : ℕ) (b : K[X]) : Prop :=
  T < (monicGcdK b h).natDegree ∨ ∃ z : K[X], z.Monic ∧ T < z.natDegree ∧ z^2 ∣ b

omit [Fintype K] [CharP K 2] in
theorem common_divisor_degree_le_of_retained {b h d : K[X]} {T : ℕ} (hb : b ≠ 0)
    (hgood : ¬ exceptSlope h T b) (hdb : d ∣ b) (hdh : d ∣ h) : d.natDegree ≤ T := by
  have hd := dvd_monicGcdK (Or.inl hb) hdb hdh
  exact (Polynomial.natDegree_le_of_dvd hd (monicGcdK_monic b h).ne_zero).trans
    (le_of_not_gt (fun e => hgood (Or.inl e)))

omit [Fintype K] [CharP K 2] in
theorem no_large_square_of_retained {b h : K[X]} {T : ℕ} (hgood : ¬ exceptSlope h T b) :
    ¬ ∃ z : K[X], z.Monic ∧ T < z.natDegree ∧ z^2 ∣ b := fun he => hgood (Or.inr he)

/-- Uniform simultaneous removal of large common factors and large square
divisors. The cutoff may be increased without changing the bound. -/
theorem exceptional_slope_density :
    ∀ᶠ A : ℕ in atTop, ∀ B T : ℕ, A.sqrt.sqrt ≤ T → ∀ h : K[X], h ≠ 0 →
      h.natDegree ≤ 2*A+2 →
      (((univ : Finset (MonicDegK K B)).filter (fun b => exceptSlope h T b.1)).card : ℝ) /
        (qK K:ℝ)^B ≤ 2*Real.exp (-(Real.log (9/8)/2)*T) := by
  classical
  filter_upwards [moving_gcd_tail_eventually (K:=K)] with A hg
  intro B T ht h hh hd
  let G := (univ : Finset (MonicDegK K B)).filter (fun b => T < (monicGcdK b.1 h).natDegree)
  let S := (univ : Finset (MonicDegK K B)).filter (fun b =>
    ∃ z : K[X], z.Monic ∧ T+1 ≤ z.natDegree ∧ z^2 ∣ b.1)
  have hsub : (univ.filter (fun b : MonicDegK K B => exceptSlope h T b.1)) ⊆ G∪S := by
    intro b hb
    exact (Finset.mem_filter.mp hb).2.elim (fun g => Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,g⟩)) (fun s => Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,s⟩))
  have hq := qK_cast_pos (K:=K)
  have hi : (qK K:ℝ)⁻¹ ≤ (1/2:ℝ) := by
    rw [one_div]; exact (inv_le_inv₀ hq (by norm_num)).mpr (qK_cast_ge_two (K:=K))
  have hsq : (S.card:ℝ)/(qK K:ℝ)^B ≤ Real.exp (-(Real.log (9/8)/2)*T) := by
    apply (Part37b.density_large_square_divisor_le (K:=K) B (T+1)).trans
    calc _ ≤ ((1/2:ℝ)^(T+1))/(1/2:ℝ) :=
            div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) hi _) (by norm_num) (by linarith)
         _ = (1/2:ℝ)^T := by rw [pow_succ]; ring
         _ = Real.exp (-(Real.log 2)*T) := by
           rw [neg_mul,Real.exp_neg,mul_comm,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2), one_div, inv_pow]
         _ ≤ _ := by
           have hl := Real.log_le_log (by norm_num : (0:ℝ)<9/8) (by norm_num : (9/8:ℝ)≤2)
           exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)])
             (Nat.cast_nonneg T))
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le G S)
  calc _ ≤ ((G.card:ℝ)+S.card)/(qK K:ℝ)^B := div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
       _ ≤ _ := by rw [add_div]; linarith only [hg B T ht h hh hd,hsq]

end SuperPolyChar2.Part37k
