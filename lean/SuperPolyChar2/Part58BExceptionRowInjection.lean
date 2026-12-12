import SuperPolyChar2.Part46h1MarkedSwap
import SuperPolyChar2.Part58BExceptionAssembly
import SuperPolyChar2.Part58BExceptionDifferentialBudget

/-! # Lifting the differentiated row bound to the actual square screen -/

namespace SuperPolyChar2.Part58BExceptions
open Polynomial Finset Filter Part58 Part58BExceptionWronskian Part58BExceptionCoverage
open Part58BExceptionDifferential Char2Chowla.Part27a1 Part36b1b Part46f Part46h1
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 800000

/-- A triple is retained if some prime and some square decomposition produce
a congruence row. The prime and decomposition need not be unique. -/
def rowTriples (H : R) (n i j ℓ : ℕ) : Finset (R × R × R) :=
  (range (i/2+1)).biUnion fun e => (rowIndices i ℓ e).biUnion fun p =>
    (layer (ZMod 2) true (n-j)).biUnion fun c =>
      (squareRow j (p.2.1^2*p.2.2) c H p.1).image fun d => (p.2.1^2*p.2.2,c,d)

variable {H : R} {n i j ℓ s : ℕ}

theorem rowTriples_card :
    (rowTriples H n i j ℓ).card ≤ ∑ e ∈ range (i/2+1), blockCount H n i j ℓ e := by
  unfold rowTriples blockCount
  refine card_biUnion_le.trans (sum_le_sum fun e _ => ?_)
  refine card_biUnion_le.trans (sum_le_sum fun p _ => ?_)
  exact card_biUnion_le.trans (sum_le_sum fun c _ => card_image_le)

private theorem row_member {a b c d : R} (hr : (a,b,c,d) ∈ squareRows H n i j ℓ s) :
    (b,c,d) ∈ rowTriples H n i j ℓ := by
  obtain ⟨hm,heq,_,_,_,_,P,hPm,hPi,hPd,hP,hPw⟩ := mem_filter.mp hr
  obtain ⟨_,hbc⟩ := mem_product.mp hm
  obtain ⟨hb,hcd⟩ := mem_product.mp hbc
  obtain ⟨hc,hd⟩ := mem_product.mp hcd
  change b ∈ monics (ZMod 2) i at hb
  obtain ⟨hbm,hbd⟩ := mem_monic_layer.mp hb
  obtain ⟨M,u,hMm,hMs,hu,he⟩ := FrobObstruction.exists_sqfree_core_mul_sq hbm.ne_zero
  rw [mul_comm] at he
  have um : u.Monic := by
    have hz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    exact (hz _).resolve_left (leadingCoeff_ne_zero.mpr hu)
  have hdeg : 2*u.natDegree + M.natDegree = i := by
    rw [he,natDegree_mul (pow_ne_zero _ hu) hMm.ne_zero,natDegree_pow] at hbd
    exact hbd
  have hp : ¬ P ∣ u := by
    intro hdv
    apply hP
    rw [he]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_pow hdv (by decide : 2 ≠ 0)) _) _) _
  have idx : (P,u,M) ∈ rowIndices i ℓ u.natDegree := by
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_top.mpr ⟨hPm,hPd⟩,
        mem_product.mpr ⟨mem_top.mpr ⟨um,rfl⟩,mem_top.mpr ⟨hMm,?_⟩⟩⟩,hPi,hp,hMs⟩
    change M.natDegree = i-2*u.natDegree
    omega
  unfold rowTriples
  refine mem_biUnion.mpr ⟨u.natDegree,mem_range.mpr (by omega),mem_biUnion.mpr
    ⟨(P,u,M),idx,mem_biUnion.mpr ⟨c,mem_top.mpr (mem_monic_layer.mp hc),?_⟩⟩⟩
  rw [he] at heq ⊢
  exact mem_image.mpr ⟨d,mem_filter.mpr ⟨mem_top.mpr (mem_monic_layer.mp hd),a,heq,hPw⟩,rfl⟩

/-- Projecting away a is injective, since b is monic. The remaining
triple belongs to at least one of the enumerated row images. -/
theorem squareRows_le_blockCount :
    (squareRows H n i j ℓ s).card ≤ ∑ e ∈ range (i/2+1), blockCount H n i j ℓ e := by
  refine le_trans ?_ rowTriples_card
  apply card_le_card_of_injOn (fun z => z.2)
  · rintro ⟨a,b,c,d⟩ hr
    exact row_member hr
  · rintro ⟨a,b,c,d⟩ hr ⟨a',b',c',d'⟩ hr' h
    change (b,c,d) = (b',c',d') at h
    cases h
    have hb := (mem_monic_layer.mp
      (mem_product.mp (mem_product.mp (mem_filter.mp hr).1).2).1).1.ne_zero
    have eq : a*b+H = c*d := (mem_filter.mp hr).2.1
    have eq' : a'*b+H = c*d := (mem_filter.mp hr').2.1
    have ea := mul_right_cancel₀ hb (add_right_cancel (eq.trans eq'.symm))
    rw [ea]

/-- Absorb one degree sum and a constant number of bits in the allowed
uniform loss. This lemma is independent of the branch exponent. -/
theorem absorb_square_sum (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ i ≤ n, ∀ k : ℝ,
      ((i/2+1 : ℕ) : ℝ) * (2:ℝ)^(k+c) ≤ (2:ℝ)^(k+(n:ℝ)/1000) := by
  have lim := tendsto_pow_const_mul_const_pow_of_lt_one 1
    (by positivity : 0 ≤ (2:ℝ)^(-1/1000:ℝ))
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  filter_upwards [lim.eventually (gt_mem_nhds (by positivity : (0:ℝ) < (2:ℝ)^(-c))),
    eventually_ge_atTop (2:ℕ)] with n hn hn2
  intro i hi k
  rw [pow_one, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)] at hn
  have hc : ((i/2+1 : ℕ) : ℝ) ≤ (n:ℝ) :=
    Nat.cast_le.mpr (by omega)
  calc
    _ ≤ (n:ℝ)*(2:ℝ)^(k+c) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = ((n:ℝ)*(2:ℝ)^((-1/1000:ℝ)*n))*(2:ℝ)^(k+c+(n:ℝ)/1000) := by
      rw [mul_assoc, ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      congr 2
      ring
    _ ≤ (2:ℝ)^(-c)*(2:ℝ)^(k+c+(n:ℝ)/1000) :=
      mul_le_mul_of_nonneg_right hn.le (by positivity)
    _ = _ := by rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]; congr 1; ring

/-- The differentiated component of the six estimates for actual rows,
including both the unit and nonunit cases, without any counting assumption. -/
theorem square_derivative (hh : H ≠ 0) (hdeg : H.natDegree ≤ 2) :
    ∀ᶠ n : ℕ in atTop, ∀ i ≤ n, ∀ j ℓ s : ℕ, squareRange n i j ℓ s →
      (squareRows H n i j ℓ s).card / (2:ℝ)^n ≤
        (2:ℝ)^(kernel n (j-i : ℕ) ℓ + (n:ℝ)/1000) := by
  filter_upwards [absorb_square_sum 6, eventually_ge_atTop (1000:ℕ)] with n hsum hn
  intro i hi j ℓ s hr
  obtain ⟨hij,_,ht,hℓ,_⟩ := hr
  have h := all_squares_kernel (x:=ℓ) (n:=n) hh hdeg (by omega) hij (by omega)
  refine le_trans ?_ (h.trans (hsum i hi _))
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (squareRows_le_blockCount (H:=H) (n:=n) (i:=i) (j:=j) (ℓ:=ℓ) (s:=s))

end
end SuperPolyChar2.Part58BExceptions
#print axioms SuperPolyChar2.Part58BExceptions.squareRows_le_blockCount
#print axioms SuperPolyChar2.Part58BExceptions.square_derivative
