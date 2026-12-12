import SuperPolyChar2.ExtensionPatterns
import SuperPolyChar2.ExtensionPollack
import SuperPolyChar2.Part55SwitchSieveAssembly

/-! # Simultaneous relative errors over strict rough degree patterns

Normalization keeps the exact class size, rather than approximating it by a
limiting simplex volume. The finite estimates below include both conventions
for repeated factors and take the maximum before averaging over shifts.
-/
namespace SuperPolyChar2.ExtensionPatternLimit
open Finset Filter Polynomial Char2Chowla.Part27a1
open Part53HayesBinary Part53ArithmeticBoxes Part53InfiniteSingular
open Part53TwinNormalizationTransfer ExtensionTransfer ExtensionPollack ExtensionPatterns
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1500000

def classSize (n : ℕ) (p : Pattern) : ℝ := (patternClass B n p).card

def classFactor (n : ℕ) (p : Pattern) : ℝ := classSize n p / Iq B n

/-- Actual count with a prescribed degree multiset in the second argument. -/
def classCount (n : ℕ) (p : Pattern) (h : Digits n) : ℝ :=
  shifted (weight n p) h

theorem count_eq (n : ℕ) (p : Pattern) (h : Digits n) :
    classCount n p h = (((monicIrredFinsetK B n).filter
      (fun P => P + tail h ∈ patternClass B n p)).card : ℝ) := by
  unfold classCount shifted weight
  calc
    _ = ∑ _ ∈ (monicIrredFinsetK B n).filter (fun P => P + tail h ∈ patternClass B n p), (1:ℝ) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro P _
      by_cases hp : P + tail h ∈ patternClass B n p <;> simp [hp]
    _ = _ := by simp

def relative (n : ℕ) (p : Pattern) (h : Digits n) : ℝ :=
  (n:ℝ) * classCount n p h / (classSize n p * singularSeries (tail h)) - 1

/-- The zero inserted in the maximum only handles empty families. -/
def worst (u : ℝ) (n : ℕ) (h : Digits n) : ℝ :=
  (insert 0 ((patterns u n).image (fun p => (relative n p h)^2))).max'
    (insert_nonempty _ _)

def meanWorst (u : ℝ) (n : ℕ) : ℝ :=
  (∑ h ∈ nonzeroAdmissible n, worst u n h) / (nonzeroAdmissible n).card

private def massRatio (n : ℕ) : ℝ := (n:ℝ) * Iq B n / (2:ℝ)^n

private theorem norm_bound {x y z a b c L : ℝ} (ha : |a| ≤ 18 * L)
    (hb : |b| ≤ 18 * L) (hc : |c| ≤ 18 * L) :
    (a*x - b*y + c*z)^2 ≤ 972 * L^2 * (x^2 + y^2 + z^2) := by
  have term (t v : ℝ) (ht : |t| ≤ 18 * L) : (t*v)^2 ≤ (18*L)^2 * v^2 := by
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg t) ht 2
  have h : (a*x - b*y + c*z)^2 ≤ 3*((a*x)^2+(b*y)^2+(c*z)^2) := by
    nlinarith only [sq_nonneg (a*x + b*y),sq_nonneg (b*y + c*z),sq_nonneg (a*x - c*z)]
  linarith only [h,term a x ha,term b y hb,term c z hc]

private theorem relative_bound {n : ℕ} (hn : 1 ≤ n) (p : Pattern) {h : Digits n}
    (hh : h ∈ nonzeroAdmissible n) {L : ℝ} (hL : 1 ≤ L)
    (size : (2:ℝ)^n ≤ L * classSize n p) (hr : 1/2 ≤ massRatio n) :
    (relative n p h)^2 ≤ 972 * L^2 *
    ((shiftError n (weight n p) (classFactor n p) h)^2 +
      (ExtensionRatio.pairError n h)^2 + (1-massRatio n)^2) := by
  let s := singularSeries (tail h)
  have hs : 1/9 ≤ s := by
    apply singularSeries_admissible_lower _ (mem_filter.mp (mem_erase.mp hh).2).2
    intro z
    apply (mem_erase.mp hh).1
    funext i
    rw [← tail_coeff h i,z,coeff_zero]
    rfl
  have sp : 0 < s := by linarith only [hs]
  have np : (1:ℝ) ≤ n := by exact_mod_cast hn
  have np' : (0:ℝ) < n := by linarith
  have rp : 0 < massRatio n := by linarith
  have cp : 0 < classSize n p := by
    by_contra! e
    have bad := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ L) e
    exact (not_le_of_gt (by positivity : (0:ℝ) < 2^n)) (size.trans bad)
  let a := (2:ℝ)^n / ((n:ℝ)*classSize n p*s)
  let b := 1/(massRatio n*s)
  let c := 1/massRatio n
  have ha : |a| ≤ 18 * L := by
    unfold a
    rw [abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
    refine size.trans ?_
    have lo := mul_le_mul np hs (by norm_num) np'.le
    have g : 1 ≤ 18 * ((n:ℝ) * s) := by linarith only [lo]
    calc
      _ ≤ L * classSize n p * (18 * ((n:ℝ) * s)) :=
        le_mul_of_one_le_right (mul_nonneg (by linarith) cp.le) g
      _ = _ := by ring
  have hb : |b| ≤ 18 * L := by
    unfold b
    rw [abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
    have hs' := mul_le_mul hr hs (by norm_num) rp.le
    linarith only [mul_le_mul hL hs' (by norm_num) (by linarith : 0 ≤ L)]
  have hc : |c| ≤ 18 * L := by
    unfold c
    rw [abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul hL hr (by norm_num) (by linarith : 0 ≤ L)]
  have eq : relative n p h = a * shiftError n (weight n p) (classFactor n p) h -
      b * ExtensionRatio.pairError n h + c * (1-massRatio n) := by
    have ip : (Iq B n:ℝ) ≠ 0 := by
      intro z
      simp [massRatio,z] at rp
    unfold relative classCount shiftError classFactor ExtensionRatio.pairError ExtensionRatio.scaledPairs
    unfold a b c massRatio
    unfold s at *
    field_simp
    ring
  rw [eq]
  exact norm_bound ha hb hc

private theorem prime_defect {n : ℕ} (hn : 1 ≤ n) :
    (1 - massRatio n)^2 ≤ 4 / (2:ℝ)^n := by
  have H := Part55SwitchSieveAssembly.normalized_prime_error (K:=B) n hn
  simp only [qK,B,ZMod.card,Nat.cast_ofNat] at H
  refine (pow_le_pow_left₀ H.1 H.2 2).trans ?_
  rw [div_pow, ← pow_mul]
  have a : ((2:ℝ)^((n/2+1)*2)) ≤ 2^(n+2) := by
    apply pow_le_pow_right₀ (by norm_num)
    omega
  rw [pow_add] at a
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right a (by positivity : (0:ℝ) ≤ 2^n)]


private theorem sum_square {n : ℕ} (hn : 3 ≤ n) (p : Pattern) {L v : ℝ} (hL : 1 ≤ L)
    (size : (2:ℝ)^n ≤ L * classSize n p) (hr : 1/2 ≤ massRatio n)
    (v0 : (1:ℝ)/(2:ℝ)^n ≤ v)
    (data : (∑ h : Digits n, (shiftError n (weight n p) (classFactor n p) h)^2) /
        (2:ℝ)^n ≤ v)
    (pair : (∑ h ∈ nonzeroAdmissible n, (ExtensionRatio.pairError n h)^2)/(2:ℝ)^n ≤ v) :
    (∑ h ∈ nonzeroAdmissible n, (relative n p h)^2) / (nonzeroAdmissible n).card ≤
      19440 * L^2 * v := by
  have hv : 0 ≤ v := le_trans (by positivity) v0
  have slice := ExtensionRatio.slice_card hn
  have cp := lt_of_lt_of_le (by positivity : (0:ℝ)<2^n/8) slice
  have sub : (∑ h ∈ nonzeroAdmissible n, (shiftError n (weight n p) (classFactor n p) h)^2) ≤
      ∑ h : Digits n, (shiftError n (weight n p) (classFactor n p) h)^2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  have u1 := (sub.trans ((div_le_iff₀ (by positivity : (0:ℝ)<2^n)).mp data)).trans
    (mul_le_mul_of_nonneg_left (show (2:ℝ)^n ≤ 8*(nonzeroAdmissible n).card by linarith) hv)
  have u2 := ((div_le_iff₀ (by positivity : (0:ℝ)<2^n)).mp pair).trans
    (mul_le_mul_of_nonneg_left (show (2:ℝ)^n ≤ 8*(nonzeroAdmissible n).card by linarith) hv)
  have u3 : (1 - massRatio n)^2 ≤ 4*v := (prime_defect (by omega : 1 ≤ n)).trans
    (by rw [div_eq_mul_one_div 4]; exact mul_le_mul_of_nonneg_left v0 (by norm_num))
  rw [div_le_iff₀ cp]
  apply (sum_le_sum fun h hh => relative_bound (by omega : 1 ≤ n) p hh hL size hr).trans
  rw [←mul_sum,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul]
  have bound := add_le_add (add_le_add u1 u2) (mul_le_mul_of_nonneg_left u3 cp.le)
  refine (mul_le_mul_of_nonneg_left bound (by positivity : (0:ℝ) ≤ 972*L^2)).trans ?_
  exact le_of_eq (by ring)

theorem worst_le_sum (u : ℝ) (n : ℕ) (h : Digits n) :
    worst u n h ≤ ∑ p ∈ patterns u n, (relative n p h)^2 := by
  unfold worst
  apply max'_le
  intro x hx
  rcases mem_insert.mp hx with rfl|hi
  · exact sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
  exact single_le_sum (f:=fun p => (relative n p h)^2) (fun _ _ => sq_nonneg _) hp

theorem relative_sq_le_worst {u : ℝ} {n : ℕ} {p : Pattern} (hp : p ∈ patterns u n)
    (h : Digits n) : (relative n p h)^2 ≤ worst u n h :=
  le_max' (insert 0 ((patterns u n).image (fun q => (relative n q h)^2))) _
    (mem_insert_of_mem (mem_image_of_mem (fun q => (relative n q h)^2) hp))

private theorem maximum_bound {n : ℕ} (hn : 3 ≤ n) (u : ℝ) {L v : ℝ} (hL : 1 ≤ L)
    (size : ∀ p ∈ patterns u n, (2:ℝ)^n ≤ L * classSize n p) (hr : 1/2 ≤ massRatio n)
    (v0 : (1:ℝ)/(2:ℝ)^n ≤ v)
    (data : ∀ p ∈ patterns u n, (∑ h : Digits n, (shiftError n (weight n p) (classFactor n p) h)^2)
      / (2:ℝ)^n ≤ v)
    (pair : (∑ h ∈ nonzeroAdmissible n, (ExtensionRatio.pairError n h)^2)/(2:ℝ)^n ≤ v) :
    meanWorst u n ≤ (patterns u n).card * (19440 * L^2 * v) := by
  apply (div_le_div_of_nonneg_right
    (sum_le_sum fun h (_ : h ∈ nonzeroAdmissible n) => worst_le_sum u n h)
    (Nat.cast_nonneg (α:=ℝ) (nonzeroAdmissible n).card)).trans
  rw [sum_comm, sum_div]
  convert sum_le_sum (fun p hp => sum_square hn p hL (size p hp) hr v0 (data p hp) pair) using 1
  simp

private theorem absorb {η α : ℝ} (h : η < α) (k : ℕ) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * (n:ℝ)^k * ((2:ℝ)^(-α))^n ≤ ((2:ℝ)^(-η))^n := by
  have lt : (2:ℝ)^(-α)/(2:ℝ)^(-η) < 1 := (div_lt_one (by positivity)).mpr
    (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_neg h))
  have t := (tendsto_pow_const_mul_const_pow_of_lt_one k (by positivity) lt).const_mul C
  rw [mul_zero] at t
  filter_upwards [t.eventually_le_const (show (0:ℝ) < 1 by norm_num)] with n hn
  change C * ((n:ℝ)^k * ((2:ℝ)^(-α)/(2:ℝ)^(-η))^n) ≤ 1 at hn
  rw [mul_assoc]
  rwa [div_pow, ←mul_div_assoc,←mul_div_assoc,div_le_one (by positivity)] at hn

private theorem pattern_loss (u : ℝ) {η α : ℝ} (h : η < α) :
    ∀ᶠ n : ℕ in atTop,
      ((patterns u n).card:ℝ) *
        (19440 * (4*(n:ℝ)^⌈u⌉₊*⌈u⌉₊.factorial)^2 * ((2:ℝ)^(-α))^n) ≤ ((2:ℝ)^(-η))^n := by
  let k := ⌈u⌉₊
  let C := ((k:ℝ)+1) * 2^k * 2 * (19440 * (4 * (k.factorial:ℝ))^2)
  filter_upwards [absorb h (k+k+k) C,eventually_ge_atTop (1:ℕ)] with n hn np
  have h1 : ((patterns u n).card:ℝ) ≤ ((k:ℝ)+1) * ((n:ℝ)+1)^k * 2 := by
    exact_mod_cast patterns_card u n
  have h2 : (n:ℝ) + 1 ≤ 2*n := by linarith only [show (1:ℝ) ≤ n by exact_mod_cast np]
  have h3 : ((patterns u n).card:ℝ) ≤ ((k:ℝ)+1) * (2*(n:ℝ))^k * 2 := by
    refine h1.trans ?_
    gcongr
  refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans (le_trans (le_of_eq ?_) hn)
  unfold C k
  rw [mul_pow, pow_add, pow_add]
  ring


/-- Simultaneous exponential relative mean square. The assumptions are the
classical prime-pair estimate and a common polynomial bound on the arithmetic
input data for all admissible degree patterns. -/
theorem simultaneous {u η : ℝ} (hu : 1 < u) (hη : η < 1/2) (hc : η < 2/u)
    (poll : PollackInput) (A : ℕ)
    (input : ∀ᶠ n : ℕ in atTop, ∀ p ∈ patterns u n,
      TransferInputs n (weight n p) (classFactor n p) u ((n:ℝ)^A)) :
    ∀ᶠ n : ℕ in atTop, meanWorst u n ≤ ((2:ℝ)^(-η))^n := by
  obtain ⟨α,ha,hb⟩ := exists_between (lt_min hη hc)
  obtain ⟨ha1,ha2⟩ := lt_min_iff.mp hb
  have pr : Tendsto massRatio atTop (𝓝 1) := by
    unfold massRatio
    simpa only [qK, B, ZMod.card, Nat.cast_ofNat] using Part46m2.prime_ratio_one B
  filter_upwards [transfer_uniform ha1 ha2 A, input, normalized_pair_bound poll ha1,
    pattern_loss u ha, uniform_size hu, pr.eventually (eventually_ge_nhds (show (1:ℝ)/2 < 1 by norm_num)),
    eventually_ge_atTop (3:ℕ)] with n ht hd hp loss sz hr hn
  let k := ⌈u⌉₊
  let L := 4 * (n:ℝ)^k * k.factorial
  have np : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hL : 1 ≤ L :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (by norm_num) (one_le_pow₀ np)) (by exact_mod_cast Nat.factorial_pos k)
  have size (p : Pattern) (h : p ∈ patterns u n) : (2:ℝ)^n ≤ L * classSize n p := by
    unfold L classSize
    rw [mul_assoc (4*(n:ℝ)^k)]
    exact_mod_cast sz p h
  have base : (1:ℝ)/(2:ℝ)^n ≤ ((2:ℝ)^(-α))^n := by
    rw [one_div, ← inv_pow, ← Real.rpow_neg_one]
    apply pow_le_pow_left₀ (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  exact (maximum_bound hn u hL size hr base (fun p h => ht _ _ (hd p h)) hp).trans loss

end
end SuperPolyChar2.ExtensionPatternLimit

#print axioms SuperPolyChar2.ExtensionPatternLimit.count_eq
#print axioms SuperPolyChar2.ExtensionPatternLimit.worst_le_sum
#print axioms SuperPolyChar2.ExtensionPatternLimit.relative_sq_le_worst
#print axioms SuperPolyChar2.ExtensionPatternLimit.simultaneous
