import SuperPolyChar2.Part58BExceptionDivisors
import SuperPolyChar2.Part58BExceptionWronskian
import SuperPolyChar2.Part58BExceptionBudget

/-! # Small repeated primes in the first Wronskian

The shift equation forces the loss in congruence counting to come only
from the shift and the squarefull part of the outer modulus. We use this
directly on the common parameter, with no independence assumption.
-/
namespace SuperPolyChar2.Part58BExceptionSmallSquares

open Polynomial Finset Char2Chowla.Part27a1
open Part58BExceptionDivisors Part58BExceptionWronskian
open Filter Part58BExceptions
open scoped Classical Topology
noncomputable section

local notation "𝔽" => ZMod 2

private theorem split_coprime (d : 𝔽[X]) :
    IsCoprime (sqfreePartK d) (sqfullPartK d) := by
  unfold sqfreePartK sqfullPartK
  refine IsCoprime.prod_left (fun P hP => IsCoprime.prod_right (fun R hR => ?_))
  obtain ⟨hp, ep⟩ := mem_filter.mp hP
  obtain ⟨hr, er⟩ := mem_filter.mp hR
  apply IsCoprime.pow_right
  apply (irreducible_of_mem_irredSuppK hp).coprime_iff_not_dvd.mpr
  intro hd
  have e := monic_prime_dvd_prime_eq (monic_of_mem_irredSuppK hp)
    (monic_of_mem_irredSuppK hr) (prime_of_mem_irredSuppK hp) (prime_of_mem_irredSuppK hr) hd
  rw [e] at ep
  omega

theorem simple_part_coprime_derivative {d : 𝔽[X]} (hd : d.Monic) :
    IsCoprime (sqfreePartK d) (derivative d) := by
  have hs : IsCoprime (sqfreePartK d) (derivative (sqfreePartK d)) :=
    PerfectField.separable_iff_squarefree.mpr (sqfreePartK_squarefree d)
  obtain ⟨u, v, h⟩ := hs.mul_right (split_coprime d)
  have he := congrArg derivative (monic_eq_sqfreePartK_mul_sqfullPartK hd)
  rw [derivative_mul] at he
  refine ⟨u - v * derivative (sqfullPartK d), v, ?_⟩
  rw [he]
  linear_combination h

/-- Explicit certificate: even after translating by an arbitrary multiple
of d, the two coefficients generate an ideal containing h·pow(d). -/
theorem shift_certificate {a b c d h : 𝔽[X]} (hd : d.Monic) (he : a*b + h = c*d)
    (x : 𝔽[X]) :
    ∃ u v : 𝔽[X], h * sqfullPartK d = u*d + v*(W d a + d*x) := by
  obtain ⟨r, s, hs⟩ := simple_part_coprime_derivative hd
  have hq := W_sq d a
  rw [derivative_mul] at hq
  have hder : derivative d * h = (c * derivative d + b * derivative a) * d -
      b * W d a ^ 2 := by
    rw [hq, show h = c*d - a*b by rw [← he]; ring]
    ring
  have hbez : h * sqfullPartK d = r*h*d + s * (derivative d * h) * sqfullPartK d := by
    calc
      _ = (r * sqfreePartK d + s * derivative d) * h * sqfullPartK d := by rw [hs, one_mul]
      _ = r*h*(sqfreePartK d * sqfullPartK d) + s*(derivative d*h)*sqfullPartK d := by ring
      _ = _ := by rw [← monic_eq_sqfreePartK_mul_sqfullPartK hd]
  refine ⟨r*h + s * (c * derivative d + b * derivative a + b * W d a * x) * sqfullPartK d,
    -s * b * W d a * sqfullPartK d, ?_⟩
  rw [hbez, hder]
  ring

theorem gcd_shift_dvd {a b c d h : 𝔽[X]} (hd : d.Monic) (he : a*b + h = c*d)
    (x : 𝔽[X]) :
    gcd d (W d a + d*x) ∣ h * sqfullPartK d := by
  obtain ⟨u, v, e⟩ := shift_certificate hd he x
  rw [e]
  exact dvd_add (dvd_mul_of_dvd_right (gcd_dvd_left ..) _)
    (dvd_mul_of_dvd_right (gcd_dvd_right ..) _)

/-- Any two solutions give D | h·pow(d)·(y−x). Multiplication by the
nonzero loss polynomial is injective and increases the dimension only by
its degree. This avoids dividing by a gcd inside the residue count. -/
theorem shifted_layer_dvd_card {a b c d h D : 𝔽[X]} (hd : d.Monic)
    (he : a*b + h = c*d) (hh : h ≠ 0) (hm : D.Monic) (top : Bool) (k : ℕ) :
    ((layer 𝔽 top k).filter (fun y => D ∣ W d a + d*y)).card ≤
      2 ^ (k + (h * sqfullPartK d).natDegree - D.natDegree) := by
  let H := h * sqfullPartK d
  have hH : H ≠ 0 := mul_ne_zero hh (sqfullPartK_monic d).ne_zero
  let S := (layer 𝔽 top k).filter (fun y => D ∣ W d a + d*y)
  by_cases hn : S.Nonempty
  · obtain ⟨x, hx⟩ := hn
    obtain ⟨hxl, hxd⟩ := mem_filter.mp hx
    obtain ⟨u, v, cert⟩ := shift_certificate hd he x
    have ht := layer_residue_le hm 0 false (k + H.natDegree)
    simp only [qK, ZMod.card, add_zero] at ht
    refine le_trans (card_le_card_of_injOn (fun y => H * (y - x)) ?_ ?_) ht
    · intro y hy
      obtain ⟨hyl, hyd⟩ := mem_filter.mp hy
      change H * (y - x) ∈ (layer 𝔽 false (k + H.natDegree)).filter (fun z => D ∣ z)
      apply mem_filter.mpr
      constructor
      · apply mem_low.mpr
        have hs := diff_mem_low hyl hxl
        by_cases hz : y - x = 0
        · rw [hz, mul_zero]
          exact (degreeLT 𝔽 _).zero_mem
        have hl := (natDegree_lt_iff_degree_lt hz).mpr (mem_degreeLT.mp hs)
        rw [mem_degreeLT, ← natDegree_lt_iff_degree_lt (mul_ne_zero hH hz), natDegree_mul hH hz]
        omega
      · have hdiff : D ∣ d * (y - x) := by
          rw [show d * (y - x) = (W d a + d*y) - (W d a + d*x) by ring]
          exact dvd_sub hyd hxd
        rw [show H * (y - x) = u * (d * (y - x)) + v * (W d a + d*x) * (y - x) by
          unfold H; rw [cert]; ring]
        exact dvd_add (dvd_mul_of_dvd_right hdiff _) (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right hxd _) _)
    · intro y _ z _ h
      exact sub_left_injective (mul_left_cancel₀ hH h)
  · change S.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp hn, card_empty]
    exact Nat.zero_le _

/-- Heavy squarefull part without a repeated prime of degree above ℓ. -/
def smallRepeated (T ℓ : ℕ) (z : 𝔽[X]) : Prop :=
  T ≤ (sqfullPartK z).natDegree ∧
    ∀ P ∈ irredSuppK z, 2 ≤ multK z P → P.natDegree ≤ ℓ

theorem small_square_layer {a b c d h : 𝔽[X]} (hd : d.Monic)
    (he : a*b + h = c*d) (hh : h ≠ 0) (top : Bool) {k T ℓ : ℕ} (hk : T + 2*ℓ ≤ k) :
    ((layer 𝔽 top k).filter (fun y => smallRepeated T ℓ (W d a + d*y))).card *
      2 ^ ((T + 1) / 2) ≤ 8 * 2 ^ (k + (h * sqfullPartK d).natDegree) := by
  refine powerful_cutoff_tail _ (fun y => W d a + d*y)
    (k + (h * sqfullPartK d).natDegree) T ℓ (by omega)
    (fun _ hx => (mem_filter.mp hx).2.1) (fun _ hx => (mem_filter.mp hx).2.2) ?_
  intro D hm _ _
  apply le_trans _ (shifted_layer_dvd_card hd he hh hm top k)
  apply card_le_card
  intro y hy
  exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hy).1).1, (mem_filter.mp hy).2⟩

/-- The genuine Q₁ small-square screen on the common parameter u.
For monic u of degree m take top=true. The bound also holds on the full
difference space (top=false). No signed cancellation or Weil bound. -/
theorem small_square_common_parameter {a b c d h : 𝔽[X]} (hd : d.Monic)
    (he : a*b + h = c*d) (hh : h ≠ 0) (top : Bool) {m T ℓ : ℕ} (hk : T + 2*ℓ ≤ m/2) :
    ((layer 𝔽 top m).filter (fun u => smallRepeated T ℓ (W d (a + d*u)))).card *
      2 ^ ((T + 1) / 2) ≤ 8 * 2 ^ (m + h.natDegree + (sqfullPartK d).natDegree) := by
  have hw := W_event_card (M := (1 : 𝔽[X])) (A := m) monic_one squarefree_one
    (by simp) top (fun y => smallRepeated T ℓ (W d a + d*y))
  have heq (u : 𝔽[X]) : W (1 : 𝔽[X]) u = split1K u := by simp [W]
  simp only [heq, natDegree_one, add_zero, qK, ZMod.card] at hw
  simp only [W_progression, hw]
  have hevent := small_square_layer hd he hh (outputTop top m) hk
  rw [mul_right_comm]
  apply (Nat.mul_le_mul_right (2 ^ (m - m/2)) hevent).trans_eq
  rw [mul_assoc, ← pow_add, natDegree_mul hh (sqfullPartK_monic d).ne_zero]
  congr 2
  omega

/-- A repeated prime above both individual loss degrees cannot divide d.
This gives the coprimality needed for the common-variable large-square
screen; it suffices even that P divides the first Wronskian once. -/
theorem large_prime_coprime {a b c d h P : 𝔽[X]} (hd : d.Monic)
    (he : a*b + h = c*d) (hh : h ≠ 0) (hp : Prime P)
    (ph : h.natDegree < P.natDegree) (pd : (sqfullPartK d).natDegree < P.natDegree)
    {u : 𝔽[X]} (hq : P ∣ W d (a + d*u)) : IsCoprime P d := by
  apply hp.irreducible.coprime_iff_not_dvd.mpr
  intro hpd
  rw [W_progression] at hq
  have H := dvd_trans (dvd_gcd hpd hq) (gcd_shift_dvd hd he (split1K u))
  rcases hp.dvd_mul.mp H with H | H
  · exact (not_le_of_gt ph) (natDegree_le_of_dvd H hh)
  · exact (not_le_of_gt pd) (natDegree_le_of_dvd H (sqfullPartK_monic d).ne_zero)

/-- Genuine block sum over all eligible monic pairs, including the
outer multiplicity. Any choice of base representative is allowed;
only pairs compatible with the shift are counted. -/
def smallSquareMass (h : 𝔽[X]) (base : 𝔽[X] → 𝔽[X] → 𝔽[X]) (i j m R T ℓ : ℕ) : ℕ :=
  ∑ b ∈ layer 𝔽 true i, ∑ d ∈ (layer 𝔽 true j).filter
    (fun d => (sqfullPartK d).natDegree ≤ R ∧ d ∣ base b d * b + h),
    ((layer 𝔽 true m).filter (fun u => smallRepeated T ℓ (W d (base b d + d*u)))).card

/-- With n=i+j+m this gives 8·2^(n+deg h+R−⌈T/2⌉) without a degree
summation loss, unconditionally for every admissible integer cutoff. -/
theorem small_square_block {h : 𝔽[X]} (hh : h ≠ 0) (base : 𝔽[X] → 𝔽[X] → 𝔽[X])
    (i j m R T ℓ : ℕ) (hk : T + 2*ℓ ≤ m/2) :
    smallSquareMass h base i j m R T ℓ * 2 ^ ((T + 1) / 2) ≤
      8 * 2 ^ (i + j + m + h.natDegree + R) := by
  unfold smallSquareMass
  rw [sum_mul]
  calc
    _ ≤ ∑ _ ∈ layer 𝔽 true i, 2 ^ j * (8 * 2 ^ (m + h.natDegree + R)) := by
      apply sum_le_sum
      intro b _
      rw [sum_mul]
      let S := (layer 𝔽 true j).filter
        (fun d => (sqfullPartK d).natDegree ≤ R ∧ d ∣ base b d * b + h)
      calc
        _ ≤ ∑ _ ∈ S, 8 * 2 ^ (m + h.natDegree + R) := by
          apply sum_le_sum
          intro d hd
          obtain ⟨hm, hr, c, hc⟩ := mem_filter.mp hd
          have he : base b d * b + h = c * d := hc.trans (mul_comm _ _)
          refine (small_square_common_parameter (mem_top.mp hm).1 he hh true hk).trans ?_
          exact Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right (by decide)
            (Nat.add_le_add_left hr _))
        _ ≤ _ := by
          rw [sum_const, smul_eq_mul]
          apply Nat.mul_le_mul_right
          have H : (layer 𝔽 true j).card = 2 ^ j := by
            simp only [card_layer, qK, ZMod.card]
          exact (card_le_card (filter_subset _ _)).trans H.le
    _ = _ := by
      rw [sum_const, smul_eq_mul, card_layer]
      simp only [qK, ZMod.card, pow_add]
      ring

/-- Integer cutoffs from the complementary range, after removing the
common divisor. Pairs with a larger squarefull part of d are screened
separately. The factor 31/8000000 comes from .031 / (2000·4). -/
def complementaryMass (h : 𝔽[X]) (base : 𝔽[X] → 𝔽[X] → 𝔽[X]) (n i j : ℕ) : ℝ :=
  let m := n - i - j
  let T := (m + 1999) / 2000
  if 1000 * (i+j) ≤ 969*n then
    (smallSquareMass h base i j m (T/4) T ((3*n+999)/1000) : ℝ)
  else 0

theorem complementary_mass_decay {h : 𝔽[X]} (hh : h ≠ 0)
    (base : 𝔽[X] → 𝔽[X] → 𝔽[X]) {n : ℕ} (hn : 400 ≤ n) (i j : ℕ) :
    complementaryMass h base n i j / (2 : ℝ)^n ≤
      8 * (2 : ℝ)^h.natDegree * ((2 : ℝ)^(-31/8000000 : ℝ))^n := by
  unfold complementaryMass
  dsimp only
  split_ifs with hr
  · let m := n - i - j
    let T := (m + 1999) / 2000
    let ℓ := (3 * n + 999) / 1000
    let A := smallSquareMass h base i j m (T/4) T ℓ
    have hnm : i + j + m = n := by unfold m; omega
    have hk : T + 2*ℓ ≤ m/2 := by unfold ℓ T m; omega
    have he : (A : ℝ) * 2 ^ ((T+1)/2) ≤ 8 * (2 : ℝ) ^ (n + h.natDegree + T/4) := by
      have hb := small_square_block hh base i j m (T/4) T ℓ hk
      rw [hnm] at hb
      exact_mod_cast hb
    have hg : 8000000 * ((T/4 : ℕ) : ℝ) + 31*(n : ℝ) ≤
        8000000 * (((T+1)/2 : ℕ) : ℝ) := by
      exact_mod_cast (show 8000000*(T/4) + 31*n ≤ 8000000*((T+1)/2) by unfold T m; omega)
    change (A : ℝ) / _ ≤ _
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 2^n)).mpr
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2 ^ ((T+1)/2))
    apply he.trans
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_natCast (2:ℝ) h.natDegree, ← Real.rpow_natCast (2:ℝ) n,
      ← Real.rpow_natCast (2:ℝ) ((T+1)/2),
      ← Real.rpow_natCast (2:ℝ) (n + h.natDegree + T/4)]
    simp only [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith
  · rw [zero_div]; positivity

/-- Unconditional weighted o(2^n) for the small repeated-prime screen
alone, summed over all complementary pairs of degrees. -/
theorem weighted_small_square_screen {h : 𝔽[X]} (hh : h ≠ 0)
    (base : 𝔽[X] → 𝔽[X] → 𝔽[X]) :
    Tendsto (fun n : ℕ => blockMass (complementaryMass h base) n / (2 : ℝ)^n)
      atTop (𝓝 0) := by
  apply weighted_exception_budget (C := 8 * (2 : ℝ)^h.natDegree)
    (ρ := (2 : ℝ)^(-31/8000000 : ℝ)) (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)) 0
  · intro n i j
    unfold complementaryMass
    dsimp only
    split_ifs <;> positivity
  · filter_upwards [eventually_ge_atTop (400 : ℕ)] with n hn
    intro i _ j _
    simpa only [pow_zero, mul_one] using complementary_mass_decay hh base hn i j

end
end SuperPolyChar2.Part58BExceptionSmallSquares

#print axioms SuperPolyChar2.Part58BExceptionSmallSquares.simple_part_coprime_derivative
#print axioms SuperPolyChar2.Part58BExceptionSmallSquares.shift_certificate
#print axioms SuperPolyChar2.Part58BExceptionSmallSquares.gcd_shift_dvd
#print axioms SuperPolyChar2.Part58BExceptionSmallSquares.shifted_layer_dvd_card
#print axioms SuperPolyChar2.Part58BExceptionSmallSquares.small_square_common_parameter
#print axioms SuperPolyChar2.Part58BExceptionSmallSquares.large_prime_coprime
#print axioms SuperPolyChar2.Part58BExceptionSmallSquares.small_square_block
#print axioms SuperPolyChar2.Part58BExceptionSmallSquares.complementary_mass_decay
#print axioms SuperPolyChar2.Part58BExceptionSmallSquares.weighted_small_square_screen
