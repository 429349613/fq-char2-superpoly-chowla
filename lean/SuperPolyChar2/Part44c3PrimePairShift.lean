import SuperPolyChar2.Part44cFullBoxWalsh
import SuperPolyChar2.Part44c2FiniteShiftSpectrum
import SuperPolyChar2.Part39sComplexWeights
import SuperPolyChar2.Part42aFiniteLargeSieve

/-! # Full-height mean square on semiprimes, including equal factor degrees -/
namespace SuperPolyChar2.Part44c
open Polynomial Finset Filter Char2Chowla.Part25d1 Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part35 Part39a Part39s
open scoped Classical Topology
abbrev PrimeSet (n : ℕ) := ↥(monicIrredFinsetK F n)
noncomputable local instance (n : ℕ) : Fintype (degreeLT F n) := fintypeDegreeLTK F n

private noncomputable def keys (A B : ℕ) (i : PrimeSet A × PrimeSet B) : degreeLT F (A+B+2) :=
  ⟨i.1.1*i.2.1,mem_degreeLTK_of_natDegree_lt (by
    have ha := mem_monicIrredFinsetK_iff.mp i.1.2
    have hb := mem_monicIrredFinsetK_iff.mp i.2.2
    rw [natDegree_mul ha.1.ne_zero hb.1.ne_zero,ha.2.2,hb.2.2];omega)⟩

/-- An ordered product of two monic primes can be represented in at most
two ways, even when the two degrees agree. -/
theorem prime_product_multiplicity (A B : ℕ) (z : degreeLT F (A+B+2)) :
    (univ.filter (fun i : PrimeSet A × PrimeSet B => keys A B i=z)).card≤2 := by
  classical
  let s := univ.filter (fun i : PrimeSet A × PrimeSet B => keys A B i=z)
  change s.card≤2
  rcases s.eq_empty_or_nonempty with hs|⟨j,hj⟩
  · simp [hs]
  have k {i} (hi : i∈s) : i.1.1*i.2.1=j.1.1*j.2.1 :=
    congrArg Subtype.val ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  have he : s.card≤({j.1.1,j.2.1}:Finset F[X]).card := by
    apply Finset.card_le_card_of_injOn (fun i : PrimeSet A × PrimeSet B => i.1.1)
    · intro i hi
      have p := mem_monicIrredFinsetK_iff.mp i.1.2
      have q := mem_monicIrredFinsetK_iff.mp j.1.2
      have v := mem_monicIrredFinsetK_iff.mp j.2.2
      have hd : i.1.1∣j.1.1*j.2.1 := k hi ▸ dvd_mul_right _ _
      rcases p.2.1.prime.dvd_mul.mp hd with h|h
      · exact Finset.mem_insert.mpr (Or.inl (monic_prime_dvd_prime_eq p.1 q.1 p.2.1.prime q.2.1.prime h))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
          (monic_prime_dvd_prime_eq p.1 v.1 p.2.1.prime v.2.1.prime h)))
    · intro i hi i' hi' eq
      have he := (k hi).trans (k hi').symm
      simp only at eq
      rw [eq] at he
      exact Prod.ext (Subtype.ext eq) (Subtype.ext (mul_left_cancel₀
        (mem_monicIrredFinsetK_iff.mp i'.1.2).1.ne_zero he))
  exact he.trans (Finset.card_insert_le .. |>.trans (by simp))

/-- Ordered prime pairs with any fixed complex weights, normalized by the
number of pairs. In particular all weights may be one. -/
noncomputable def primePairShift (A B : ℕ) (w : PrimeSet A × PrimeSet B→ℂ) (h : F[X]) : ℂ :=
  complexAvg (fun i => w i*((muK (i.1.1*i.2.1+h):ℝ):ℂ))

private theorem prime_lower {d : ℕ} (hd : 1≤d) : 0<Iq F d ∧
    (2:ℝ)^d≤2*(d:ℝ)*(Iq F d:ℝ) := by
  have H := Iq_lower_bound (K:=F) hd
  rw [show qK F=2 by decide] at H
  constructor
  · by_contra! he
    rw [Nat.eq_zero_of_le_zero he,mul_zero,mul_zero] at H
    exact (Nat.not_le_of_gt (pow_pos (by decide : 0<(2:ℕ)) _)) H
  · exact_mod_cast (by rw [mul_assoc];exact H : 2^d≤2*d*Iq F d)

private theorem key_ratio {A B : ℕ} (hA : 1≤A) (hB : 1≤B) :
    (Fintype.card (degreeLT F (A+B+2)):ℝ)*2/(Fintype.card (PrimeSet A × PrimeSet B):ℝ)≤32*A*B := by
  rw [card_degreeLTK,show qK F=2 by decide,Nat.cast_pow,Nat.cast_ofNat,Fintype.card_prod,Nat.cast_mul,
    show Fintype.card (PrimeSet A)=Iq F A by simp only [PrimeSet,Fintype.card_coe,Iq],
    show Fintype.card (PrimeSet B)=Iq F B by simp only [PrimeSet,Fintype.card_coe,Iq]]
  have hIa : 0<(Iq F A:ℝ) := by exact_mod_cast (prime_lower hA).1
  have hIb : 0<(Iq F B:ℝ) := by exact_mod_cast (prime_lower hB).1
  rw [div_le_iff₀ (mul_pos hIa hIb),pow_add,pow_add]
  have bound := mul_le_mul (prime_lower hA).2 (prime_lower hB).2 (by positivity) (by positivity)
  nlinarith only [bound]

private theorem real_shift_sq {A B : ℕ} (hA : 1≤A) (hB : 1≤B) (w : PrimeSet A × PrimeSet B →ℝ)
    (hw : ∀ i, |w i|≤1) {H : ℝ} (hH : ∀ γ, |walshHat (fun h : degreeLT F (A+B+2) => (muK h.1:ℝ)) γ|≤H) :
    wAvg (fun h : degreeLT F (A+B+2) => (wAvg (fun i : PrimeSet A × PrimeSet B => w i*
      (muK (i.1.1*i.2.1+h.1):ℝ)))^2) ≤ H^2*(32*A*B) := by
  let _ : Nonempty (PrimeSet A) := Fintype.card_pos_iff.mp (by
    simpa only [PrimeSet,Fintype.card_coe,Iq] using (prime_lower hA).1)
  let _ : Nonempty (PrimeSet B) := Fintype.card_pos_iff.mp (by
    simpa only [PrimeSet,Fintype.card_coe,Iq] using (prime_lower hB).1)
  have he := translated_mean_square (degreeLT_add_self_K (A+B+2))
    (fun h : degreeLT F (A+B+2) => (muK h.1:ℝ)) hH (keys A B) w hw 2 (fun z => by
      convert! prime_product_multiplicity A B z using 1
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and])
  simp only [Nat.cast_ofNat] at he
  apply le_trans _ (he.trans (mul_le_mul_of_nonneg_left (key_ratio hA hB) (sq_nonneg H)))
  apply le_of_eq
  congr 1
  funext x;congr 2
  funext i
  change _ = _*(muK (x.1+i.1.1*i.2.1):ℝ)
  rw [add_comm]

/-- Every fixed exponent strictly below 1/40 gives a mean-square bound over
the entire natural shift box. Both prime degrees may vary with their sum. -/
theorem weighted_prime_pairs_full_height (c : ℝ) (hc : c<1/40) :
    ∀ᶠ n : ℕ in atTop, ∀ A B : ℕ, 1≤B → B≤A → A+B=n →
      ∀ w : PrimeSet A × PrimeSet B→ℂ, (∀ i,‖w i‖≤1) →
      wAvg (fun h : degreeLT F (n+2) => ‖primePairShift A B w h.1‖^2) ≤ (2:ℝ)^(-c*n) := by
  obtain ⟨C,hC,HH⟩ := full_box_walsh
  have hconst : 0<576*C^2 := by positivity
  filter_upwards [Part41k.absorb_q_polynomial (by norm_num : 1<(2:ℝ)) hc hconst 4,eventually_ge_atTop 1]
    with n hs hn A B hB hBA he w hw
  subst n
  let D := A+B+2
  let H := C*D*(2:ℝ)^(-(1/80:ℝ)*D)
  have hH := HH D
  have re := real_shift_sq (by omega : 1≤A) hB (fun i => (w i).re)
    (fun i => (Complex.abs_re_le_norm _).trans (hw i)) hH
  have im := real_shift_sq (by omega : 1≤A) hB (fun i => (w i).im)
    (fun i => (Complex.abs_im_le_norm _).trans (hw i)) hH
  let V (h : degreeLT F D) (i : PrimeSet A × PrimeSet B) : ℝ := muK (i.1.1*i.2.1+h.1)
  have rect (h : degreeLT F D) : ‖primePairShift A B w h.1‖^2=
      (wAvg (fun i => (w i).re*V h i))^2+(wAvg (fun i => (w i).im*V h i))^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [primePairShift,complexAvg,Complex.div_ofReal_re,Complex.div_ofReal_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.re_sum,Complex.im_sum,
      mul_zero,sub_zero,zero_add,V,wAvg,sq]
  simp_rw [rect]
  rw [show wAvg (fun h : degreeLT F D => (wAvg (fun i => (w i).re*V h i))^2+
    (wAvg (fun i => (w i).im*V h i))^2) = wAvg (fun h => (wAvg (fun i => (w i).re*V h i))^2)+
      wAvg (fun h => (wAvg (fun i => (w i).im*V h i))^2) by simp [wAvg,sum_add_distrib,add_div]]
  apply (add_le_add re im).trans (le_trans _ hs)
  let n : ℝ := (A:ℝ)+B
  have n1 : (1:ℝ)≤n := by dsimp [n];exact_mod_cast (by omega : 1≤A+B)
  have d3 : (D:ℝ)≤3*n := by dsimp [D,n];push_cast;linarith
  have ab : (A:ℝ)*B≤n^2 := by
    rw [sq]
    exact mul_le_mul (le_add_of_nonneg_right (Nat.cast_nonneg B)) (le_add_of_nonneg_left (Nat.cast_nonneg A))
      (Nat.cast_nonneg B) (by dsimp [n];positivity)
  have hp : ((2:ℝ)^(-(1/80:ℝ)*(D:ℝ)))^2 ≤ (2:ℝ)^(-(1/40:ℝ)*n) := by
    rw [← Real.rpow_natCast _ 2,←Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    dsimp [n,D];push_cast;linarith
  have he := mul_le_mul (pow_le_pow_left₀ (by positivity) d3 2) ab (by positivity) (by positivity)
  have hmain := mul_le_mul he hp (by positivity) (by positivity)
  have hscaled := mul_le_mul_of_nonneg_left hmain (show 0≤64*C^2 by positivity)
  simp only [Nat.cast_add] at *
  change (C*D*_)^2*(32*(A:ℝ)*B)+(C*D*_)^2*(32*(A:ℝ)*B) ≤ _
  dsimp only [n] at hscaled
  nlinarith only [hscaled]

/-- For the moving monic target N of degree n+1, averaging over that layer
alone costs exactly a factor of two relative to the full shift box. -/
theorem prime_pairs_moving_monic_target (c : ℝ) (hc : c<1/40) :
    ∀ᶠ n : ℕ in atTop, ∀ A B : ℕ, 1≤B → B≤A → A+B=n →
      ∀ w : PrimeSet A × PrimeSet B→ℂ, (∀ i,‖w i‖≤1) →
      let _ : Fintype (MonicDegK F (n+1)) := fintypeMonicDegK F (n+1)
      wAvg (fun N : MonicDegK F (n+1) => ‖primePairShift A B w N.1‖^2)≤2*(2:ℝ)^(-c*n) := by
  filter_upwards [weighted_prime_pairs_full_height c hc] with n H A B hB hBA hs w hw
  let _ : Fintype (MonicDegK F (n+1)) := fintypeMonicDegK F (n+1)
  intro inst
  let e (v : MonicDegK F (n+1)) : degreeLT F (n+2) :=
    ⟨v.1,mem_degreeLTK_of_natDegree_lt (by rw [v.2.2];omega)⟩
  have h := Part42a.restrict_second_moment e (by intro x y he;exact Subtype.ext (congrArg (fun z : degreeLT F (n+2) => z.1) he))
    (fun v => ‖primePairShift A B w v.1‖)
  have ratio : (Fintype.card (degreeLT F (n+2)):ℝ)/(Fintype.card (MonicDegK F (n+1)):ℝ)=2 := by
    rw [card_degreeLTK,card_monicDegK,show qK F=2 by decide,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,
      pow_succ (2:ℝ) (n+1)]
    field_simp
  rw [ratio] at h
  exact h.trans (mul_le_mul_of_nonneg_left (H A B hB hBA hs w hw) (by norm_num))

/-- At a threshold t the exceptional fraction in the whole shift box is
bounded by its mean square divided by t². The threshold may also vary with n. -/
theorem prime_pairs_exception_fraction (c : ℝ) (hc : c<1/40) :
    ∀ᶠ n : ℕ in atTop, ∀ A B : ℕ, 1≤B → B≤A → A+B=n →
      ∀ w : PrimeSet A × PrimeSet B→ℂ, (∀ i,‖w i‖≤1) → ∀ t : ℝ,0<t →
      wAvg (fun h : degreeLT F (n+2) => if t≤‖primePairShift A B w h.1‖ then (1:ℝ) else 0)≤
        (2:ℝ)^(-c*n)/t^2 := by
  filter_upwards [weighted_prime_pairs_full_height c hc] with n H A B hB hBA hs w hw t ht
  simpa only [abs_norm] using Part43d.exceptional_fraction_le
    (fun h : degreeLT F (n+2) => ‖primePairShift A B w h.1‖) ht (H A B hB hBA hs w hw)

end SuperPolyChar2.Part44c
