import SuperPolyChar2.Part32aAxisFrobeniusAndXC
import SuperPolyChar2.Part33aSelberg1DApModQ

/-! # Part 58B: differentiated congruence kernel in characteristic two

The equation is `P² ∣ w Q - E`, where `E = axisD H w` satisfies
`E² = (H w)'`. We work directly with divisibility, including for lifts.
-/

namespace SuperPolyChar2.Part58BExceptionDifferential

open Polynomial Finset SuperPolyChar2.Part32a SuperPolyChar2.Part33a
open Char2Chowla.Part27a1 Char2Chowla.Part27b1A Char2Chowla.Part27b2A
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
variable {P H Q w : K[X]}

local instance (n : ℕ) : Fintype (degreeLT K n) := fintypeDegreeLTK K n

/-- The unsquared cross term and its differential identity. -/
theorem cross_term (H w : K[X]) :
    axisD H w = split0K H * split1K w + split1K H * split0K w ∧
    (axisD H w)^2 = H.derivative * w + H * w.derivative := by
  refine ⟨axisD_eq H w, ?_⟩
  unfold axisD
  rw [← derivative_eq_split1K_sq, derivative_mul]

omit [Fintype K] in
/-- Differentiation preserves the full square modulus, not just its radical. -/
theorem differentiate_square {F : K[X]} (h : P^2 ∣ F) : P^2 ∣ F.derivative := by
  obtain ⟨Z, rfl⟩ := h
  refine ⟨Z.derivative, ?_⟩
  rw [derivative_mul, sq P, derivative_mul, mul_comm P.derivative P,
    CharTwo.add_self_eq_zero, zero_mul, zero_add]

/-- Cleared form of the quadratic equation E² = c E on a difference
in the zero-derivative stratum. No inversion is required. -/
theorem quadratic_kernel (hw : P^2 ∣ w*Q - axisD H w)
    (hz : (axisD H w).derivative = 0) :
    P ∣ axisD H w * (Q^2 * axisD H w - (H.derivative * Q - H * Q.derivative)) := by
  have hd := differentiate_square hw
  rw [map_sub, derivative_mul, hz, sub_zero] at hd
  apply dvd_trans (show P ∣ P^2 from ⟨P, sq P⟩)
  have hid : axisD H w * (Q^2 * axisD H w - (H.derivative * Q - H * Q.derivative)) =
      H*Q*(w.derivative*Q+w*Q.derivative) +
        (H.derivative*Q-H*Q.derivative)*(w*Q-axisD H w) := by
    linear_combination Q^2 * (cross_term H w).2
  rw [hid]
  exact dvd_add (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_right hw _)

/-- When the value and derivative both vanish at P, the two split
coordinates vanish, equivalently w is zero at the square modulus. -/
theorem square_of_jet (hp : Irreducible P) (hw : P ∣ w) (hd : P ∣ w.derivative) :
    P^2 ∣ w := by
  rw [derivative_eq_split1K_sq] at hd
  have hB := hp.prime.dvd_of_dvd_pow hd
  have hA : P ∣ (split0K w)^2 := by
    conv_rhs at hw => rw [frobenius_split_exists_K w]
    exact (dvd_add_left (dvd_mul_of_dvd_right hd X)).mp hw
  exact (irred_sq_dvd_iff_splits hp).mpr ⟨hp.prime.dvd_of_dvd_pow hA, hB⟩

/-- A zero root in the difference equation determines a unique residue
of w modulo P² when P does not divide Q. -/
theorem zero_root (hp : Irreducible P) (hq : ¬ P ∣ Q)
    (hw : P^2 ∣ w*Q - axisD H w) (hz : (axisD H w).derivative = 0)
    (he : P ∣ axisD H w) : P^2 ∣ w := by
  have hp2 : P ∣ P^2 := ⟨P, sq P⟩
  have hw0 : P ∣ w := (hp.prime.dvd_or_dvd
    ((dvd_sub_left he).mp (hp2.trans hw))).resolve_right hq
  have hd := hp2.trans (differentiate_square hw)
  rw [map_sub, derivative_mul, hz, sub_zero] at hd
  exact square_of_jet hp hw0 ((hp.prime.dvd_or_dvd
    ((dvd_add_left (dvd_mul_of_dvd_left hw0 _)).mp hd)).resolve_right hq)

variable {N : ℕ}

omit [CharP K 2] in
/-- A single residue class gives the exact lifting exponent, even for
a box shorter than the modulus. -/
theorem lift_count {D : K[X]} (hm : D.Monic) (s : Finset (degreeLT K N))
    (hs : ∀ a ∈ s, ∀ b ∈ s, D ∣ a.val - b.val) :
    s.card ≤ qK K ^ (N - D.natDegree) := by
  rcases s.eq_empty_or_nonempty with h | ⟨b, hb⟩
  · simp [h]
  have hsub : s ⊆ univ.filter (fun a : degreeLT K N => D ∣ 1 * a.val + -b.val) := by
    intro a ha
    exact mem_filter.mpr ⟨mem_univ _, by simpa only [one_mul, ← sub_eq_add_neg] using hs a ha b hb⟩
  apply (card_le_card hsub).trans
  rcases le_total D.natDegree N with h | h
  · exact (card_degreeLTK_ap_dvd hm (isCoprime_one_left) h).le
  · rw [Nat.sub_eq_zero_of_le h, pow_zero]
    exact card_degreeLTK_ap_dvd_le_one hm isCoprime_one_left h

private theorem on_difference {a b : K[X]}
    (ha : P^2 ∣ a*Q - axisD H a) (hb : P^2 ∣ b*Q - axisD H b) :
    P^2 ∣ (a-b)*Q - axisD H (a-b) := by
  rw [sub_mul, show axisD H (a-b) = axisD H a - axisD H b by
    rw [CharTwo.sub_eq_add, axisD_add, CharTwo.sub_eq_add]]
  convert dvd_sub ha hb using 1
  ring

private theorem derivative_difference {a b : K[X]}
    (h : (axisD H a).derivative = (axisD H b).derivative) :
    (axisD H (a-b)).derivative = 0 := by
  rw [CharTwo.sub_eq_add, axisD_add, map_add, h, CharTwo.add_self_eq_zero]

/-- Within a fixed derivative stratum the solutions occupy at most
two residue classes modulo P². Each class costs at most q^((N-2 deg P)₊). -/
theorem stratum_bound (hp : Irreducible P) (hm : P.Monic) (hq : ¬ P ∣ Q)
    (s : Finset (degreeLT K N))
    (hs : ∀ a ∈ s, P^2 ∣ a.val*Q - axisD H a.val)
    (hd : ∀ a ∈ s, ∀ b ∈ s, (axisD H a.val).derivative = (axisD H b.val).derivative) :
    s.card ≤ 2 * qK K ^ (N - 2 * P.natDegree) := by
  rcases s.eq_empty_or_nonempty with he | ⟨b, hb⟩
  · simp [he]
  let z (a : degreeLT K N) := P ∣ axisD H a.val - axisD H b.val
  have alt (a : degreeLT K N) (ha : a ∈ s) (hn : ¬ z a) :
      P ∣ Q^2 * (axisD H a.val - axisD H b.val) - (H.derivative * Q - H * Q.derivative) := by
    have h := quadratic_kernel (on_difference (hs a ha) (hs b hb))
      (derivative_difference (hd a ha b hb))
    rw [show axisD H (a.val-b.val) = axisD H a.val - axisD H b.val by
      rw [CharTwo.sub_eq_add, axisD_add, CharTwo.sub_eq_add]] at h
    exact (hp.prime.dvd_or_dvd h).resolve_left hn
  have pair (a : degreeLT K N) (ha : a ∈ s) (c : degreeLT K N) (hc : c ∈ s)
      (he : z a ↔ z c) : P^2 ∣ a.val - c.val := by
    apply zero_root hp hq (on_difference (hs a ha) (hs c hc))
      (derivative_difference (hd a ha c hc))
    rw [CharTwo.sub_eq_add, axisD_add, ← CharTwo.sub_eq_add]
    by_cases h : z a
    · convert dvd_sub h (he.mp h) using 1
      ring
    · have hne := dvd_sub (alt a ha h) (alt c hc (mt he.mpr h))
      have hdiv : P ∣ Q^2 * (axisD H a.val - axisD H c.val) := by
        convert hne using 1
        ring
      exact (hp.prime.dvd_or_dvd hdiv).resolve_left (fun hq2 => hq (hp.prime.dvd_of_dvd_pow hq2))
  rw [← card_filter_add_card_filter_not z, two_mul, ← hm.natDegree_pow 2]
  apply Nat.add_le_add
  · apply lift_count (hm.pow 2)
    intro a ha c hc
    obtain ⟨ha, hza⟩ := mem_filter.mp ha
    obtain ⟨hc, hzc⟩ := mem_filter.mp hc
    exact pair a ha c hc (iff_of_true hza hzc)
  · apply lift_count (hm.pow 2)
    intro a ha c hc
    obtain ⟨ha, hza⟩ := mem_filter.mp ha
    obtain ⟨hc, hzc⟩ := mem_filter.mp hc
    exact pair a ha c hc (iff_of_false hza hzc)

omit [CharP K 2] [Fintype K] in
private theorem mul_mem_box (H : K[X]) (a : degreeLT K N) :
    H * a.val ∈ degreeLT K (N + H.natDegree) := by
  rw [mem_degreeLT]
  by_cases h : H * a.val = 0
  · rw [h, degree_zero]
    exact WithBot.bot_lt_coe _
  have ha := natDegree_lt_of_mem_degreeLTK a.property (right_ne_zero_of_mul h)
  rw [degree_eq_natDegree h]
  have hh : (H*a.val).natDegree < N + H.natDegree := natDegree_mul_le.trans_lt (by omega)
  exact WithBot.coe_lt_coe.mpr hh

private theorem odd_box {F : K[X]} (hf : F ∈ degreeLT K N) :
    split1K F ∈ degreeLT K (N/2) := by
  rw [mem_degreeLT, degree_lt_iff_coeff_zero]
  intro j hj
  rw [coeff_split1K, (degree_lt_iff_coeff_zero F N).mp (mem_degreeLT.mp hf)
    (2*j+1) (by omega), map_zero]

private theorem even_box {F : K[X]} (hf : F ∈ degreeLT K N) :
    split0K F ∈ degreeLT K ((N+1)/2) := by
  rw [mem_degreeLT, degree_lt_iff_coeff_zero]
  intro j hj
  rw [coeff_split0K, (degree_lt_iff_coeff_zero F N).mp (mem_degreeLT.mp hf)
    (2*j) (by omega), map_zero]

/-- All strata together: the two odd-coordinate projections encoding E'
consume only floor((N + deg H)/4) field coordinates. -/
theorem unit_bound (hp : Irreducible P) (hm : P.Monic) (hq : ¬ P ∣ Q)
    (s : Finset (degreeLT K N))
    (hs : ∀ a ∈ s, P^2 ∣ a.val*Q - axisD H a.val) :
    s.card ≤ 2 * qK K ^ ((N - 2 * P.natDegree) + (N + H.natDegree)/4) := by
  let tag (a : degreeLT K N) : degreeLT K ((N + H.natDegree)/2/2) :=
    ⟨split1K (axisD H a.val), odd_box (odd_box (mul_mem_box H a))⟩
  rw [pow_add, ← mul_assoc, show (N+H.natDegree)/4 = (N+H.natDegree)/2/2 by omega,
    ← card_degreeLTK (K := K) ((N+H.natDegree)/2/2), ← card_univ]
  apply card_le_mul_card_image_of_maps_to (f := tag) (fun _ _ => mem_univ _)
  intro b _
  apply stratum_bound hp hm hq _ (H := H) (fun a ha => hs a (mem_filter.mp ha).1)
  intro a ha c hc
  have he : split1K (axisD H a.val) = split1K (axisD H c.val) :=
    congrArg Subtype.val ((mem_filter.mp ha).2.trans (mem_filter.mp hc).2.symm)
  rw [derivative_eq_split1K_sq, derivative_eq_split1K_sq, he]

/-- In the nonunit branch there is one linear condition on the two
split components, provided P does not divide H. -/
theorem nonunit_constraint (hq : P ∣ Q) (hh : ¬ P ∣ H)
    (hw : P^2 ∣ w*Q - axisD H w) :
    (¬ P ∣ split0K H ∨ ¬ P ∣ split1K H) ∧
      P ∣ split0K H * split1K w + split1K H * split0K w := by
  have hp2 : P ∣ P^2 := ⟨P, sq P⟩
  constructor
  · by_contra! hx
    apply hh
    conv_rhs => rw [frobenius_split_exists_K H]
    exact dvd_add (dvd_pow hx.1 (by decide)) (dvd_mul_of_dvd_right (dvd_pow hx.2 (by decide)) _)
  · rw [← axisD_eq]
    exact (dvd_sub_right (dvd_mul_of_dvd_right hq w)).mp (hp2.trans hw)

private theorem nonunit_projection (hp : Irreducible P) (hm : P.Monic)
    (hq : P ∣ Q) (hh : ¬ P ∣ H)
    (s : Finset (degreeLT K N))
    (hs : ∀ a ∈ s, P^2 ∣ a.val*Q - axisD H a.val)
    {M : ℕ} (tag : degreeLT K N → degreeLT K M)
    (heq : ∀ a b, tag a = tag b → P ∣ axisE H a.val - axisE H b.val) :
    s.card ≤ qK K ^ ((N - 2 * P.natDegree) + M) := by
  rw [pow_add, ← card_degreeLTK (K := K) M, ← card_univ]
  apply card_le_mul_card_image_of_maps_to (f := tag) (fun _ _ => mem_univ _)
  intro t _
  rw [← hm.natDegree_pow 2]
  apply lift_count (hm.pow 2)
  intro a ha b hb
  obtain ⟨ha, hat⟩ := mem_filter.mp ha
  obtain ⟨hb, hbt⟩ := mem_filter.mp hb
  have hcop : IsCoprime (P^2) H := (hp.coprime_iff_not_dvd.mpr hh).pow_left
  apply hcop.dvd_of_dvd_mul_left
  apply (irred_sq_dvd_iff_splits hp).mpr
  change P ∣ axisE H (a.val - b.val) ∧ P ∣ axisD H (a.val - b.val)
  constructor
  · rw [CharTwo.sub_eq_add, axisE_add, ← CharTwo.sub_eq_add]
    exact heq a b (hat.trans hbt.symm)
  · rw [axisD_eq]
    exact (nonunit_constraint hq hh (on_difference (hs a ha) (hs b hb))).2

/-- The nonunit kernel, including zero. Project to the even component
of H w or its residue mod P according to which has the smaller box. -/
theorem nonunit_bound (hp : Irreducible P) (hm : P.Monic)
    (hq : P ∣ Q) (hh : ¬ P ∣ H)
    (s : Finset (degreeLT K N))
    (hs : ∀ a ∈ s, P^2 ∣ a.val*Q - axisD H a.val) :
    s.card ≤ qK K ^ ((N - 2 * P.natDegree) + min ((N + H.natDegree + 1)/2) P.natDegree) := by
  rcases le_total ((N + H.natDegree + 1)/2) P.natDegree with h | h
  · rw [min_eq_left h]
    apply nonunit_projection hp hm hq hh s hs (fun a => ⟨axisE H a.val, even_box (mul_mem_box H a)⟩)
    intro a b he
    have he' : axisE H a.val = axisE H b.val := congrArg Subtype.val he
    rw [he', sub_self]
    exact dvd_zero _
  · rw [min_eq_right h]
    apply nonunit_projection hp hm hq hh s hs
      (fun a => ⟨axisE H a.val %ₘ P, modByMonic_mem_degreeLTK hm _⟩)
    intro a b he
    have he' : axisE H a.val %ₘ P = axisE H b.val %ₘ P := congrArg Subtype.val he
    have h₁ := dvd_sub_modByMonic_K (axisE H a.val) P
    rw [he'] at h₁
    convert dvd_sub h₁ (dvd_sub_modByMonic_K (axisE H b.val) P) using 1
    ring

/-- Binary cost in the original difference box. For H = gh, g ∣ h
and deg h = 2, we have N ≤ v+2 and deg H ≤ 4, where v = j-i.
This is the bound per fixed b,c,P, not the cost of selecting c.
The nonunit case still requires the separate Wronskian distribution. -/
theorem binary_cost {P H Q : (ZMod 2)[X]} {v : ℕ}
    (hp : Irreducible P) (hm : P.Monic) (hh : ¬ P ∣ H)
    (hn : N ≤ v + 2) (hH : H.natDegree ≤ 4)
    (s : Finset (degreeLT (ZMod 2) N))
    (hs : ∀ a ∈ s, P^2 ∣ a.val*Q - axisD H a.val) :
    s.card ≤ if P ∣ Q then 2 ^ (v - min P.natDegree (v/2) + 3)
      else 2 ^ (v - min v (2*P.natDegree) + v/4 + 5) := by
  have hq : qK (ZMod 2) = 2 := by decide
  split
  next h =>
      have hb := nonunit_bound hp hm h hh s hs
      rw [hq] at hb
      exact hb.trans (Nat.pow_le_pow_right (by decide) (by omega))
  next h =>
      have hb := unit_bound hp hm h s hs
      rw [hq, mul_comm, ← pow_succ] at hb
      exact hb.trans (Nat.pow_le_pow_right (by decide) (by omega))

#print axioms quadratic_kernel
#print axioms stratum_bound
#print axioms unit_bound
#print axioms nonunit_bound
#print axioms binary_cost

end
end SuperPolyChar2.Part58BExceptionDifferential
