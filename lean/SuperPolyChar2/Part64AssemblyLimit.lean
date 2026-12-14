import SuperPolyChar2.Part64AssemblyAlgebra
import SuperPolyChar2.Part64CollarSplice
import SuperPolyChar2.Part64PowerTailEnd

/-! The terminal transfer uses the two actual, differently oriented
mixed channels. The analytic inputs are explicit until supplied. -/
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter Part63 Part63.S94Splice Part46f
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical Topology
noncomputable section
attribute [local instance] fintypeMonicDegK
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

def CompactLimit (K : Type*) [Field K] [Fintype K] [CharP K 2] : Prop :=
  ∀ x : ℝ, 20000 < x → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∀ H : K[X], Admissible n H →
      dist (compactCorrelation x n H / scale n H) 1 < ε

def MixedOneLimit (K : Type*) [Field K] [Fintype K] [CharP K 2] : Prop :=
  ∀ x : ℝ, 20000 < x → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∀ H : K[X], Admissible n H →
      dist (movingGatedBracket (n-1) H
        (movingSmoothDivisor (n-1) (s86SmoothDegreeWeight x (n-1))) movingLambda /
        scale n H) 1 < ε

def MixedTwoLimit (K : Type*) [Field K] [Fintype K] [CharP K 2] : Prop :=
  ∀ x : ℝ, 20000 < x → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∀ H : K[X], Admissible n H →
      dist (movingGatedBracket (n-1) H movingLambda
        (movingSmoothDivisor n (s86SmoothDegreeWeight x n)) / scale n H) 1 < ε

def CofactorLimit (K : Type*) [Field K] [Fintype K] [CharP K 2] : Prop :=
  ∀ x : ℝ, 20000 < x → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∀ H : K[X], Admissible n H →
      |movingGatedBracket (n-1) H
        (movingSmoothCofactor (n-1) (s86SmoothDegreeWeight x (n-1)))
        (movingSmoothCofactor n (s86SmoothDegreeWeight x n))| / scale n H < ε

def CollarComparison (K : Type*) [Field K] [Fintype K] [CharP K 2] : Prop :=
  ∃ C : ℝ, ∀ x : ℝ, 20000 < x → ∀ᶠ n : ℕ in atTop, ∀ H : K[X], Admissible n H →
    dist (mixedMangoldt n H / scale n H) (compactCorrelation x n H / scale n H) ≤
      C * smoothCollarRate x

theorem goldbach_scale_pos {n : ℕ} {H : K[X]} (ha : Admissible n H) : 0 < scale n H :=
  mul_pos (pow_pos (qK_cast_pos (K:=K)) _)
    ((show (0:ℝ) < 1/9 by norm_num).trans_le (movingSingular_ge_ninth ha.2.2))

private theorem sub_abs_le (x y : ℝ) : |x-y| ≤ |x|+|y| := by
  simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le x 0 y

theorem compact_limit_of_channels (L : MixedOneLimit K) (R : MixedTwoLimit K)
    (B : CofactorLimit K) : CompactLimit K := by
  intro x hx ε he
  have hp : 0 < ε/7 := by positivity
  filter_upwards [L x hx _ hp, R x hx _ hp, B x hx _ hp,
    unequal_ch1 (K:=K) x hx _ hp, unequal_collar_left (K:=K) .low x hx _ hp,
    unequal_collar_right (K:=K) .low x hx _ hp, eventually_gt_atTop (1:ℕ)]
    with n hL hR hB h1 hC₀ hC₁ hn
  intro H ha
  let S := scale n H
  let br := movingGatedBracket (n-1) H
  let D₀ := movingSmoothDivisor (K:=K) (n-1) (s86SmoothDegreeWeight x (n-1))
  let D₁ := movingSmoothDivisor (K:=K) n (s86SmoothDegreeWeight x n)
  let G₀ := movingSmoothCofactor (K:=K) (n-1) (s86SmoothDegreeWeight x (n-1))
  let G₁ := movingSmoothCofactor (K:=K) n (s86SmoothDegreeWeight x n)
  let C₀ := movingSmoothDivisor (K:=K) (n-1) (hWeight x (n-1))
  let C₁ := movingSmoothDivisor (K:=K) n (hWeight x n)
  let a := br D₀ movingLambda / S - 1
  let b := br movingLambda D₁ / S - 1
  let c := br D₀ D₁ / S - 1
  let d := br C₀ D₁ / S
  let e := br D₀ C₁ / S
  let f := br G₀ G₁ / S
  have ea : |a| < ε/7 := by simpa only [Real.dist_eq] using hL H ha
  have eb : |b| < ε/7 := by simpa only [Real.dist_eq] using hR H ha
  have ec : |c| < ε/7 := by simpa only [Real.dist_eq, divisorWeight] using h1 H ha
  have ed : |d| < ε/7 := by simpa only [Real.dist_eq, sub_zero, divisorWeight] using hC₀ H ha
  have ee : |e| < ε/7 := by simpa only [Real.dist_eq, sub_zero, divisorWeight] using hC₁ H ha
  have ef : |f| < ε/7 := by
    unfold f S
    rw [abs_div,abs_of_pos (goldbach_scale_pos ha)]
    exact hB H ha
  have id : compactCorrelation x n H / S - 1 = a+b-c-d-e+f := by
    rw [compactCorrelation_channels x hn ha.1 ha.2.1]
    dsimp only [S,br,D₀,D₁,G₀,G₁,C₀,C₁,a,b,c,d,e,f]
    ring
  change dist (compactCorrelation x n H / S) 1 < ε
  rw [Real.dist_eq,id]
  have hab := abs_add_le a b
  have habc := sub_abs_le (a+b) c
  have habcd := sub_abs_le (a+b-c) d
  have habcde := sub_abs_le (a+b-c-d) e
  have habcdef := abs_add_le (a+b-c-d-e) f
  linarith only [ea,eb,ec,ed,ee,ef,hab,habc,habcd,habcde,habcdef,he]

theorem uniform_limit_of_mangoldt
    (h : ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop,
      ∀ H : K[X], Admissible n H → dist (mixedMangoldt n H / scale n H) 1 < ε) :
    UniformLimit K := by
  intro ε he
  have hq : (0:ℝ) < qK K := qK_cast_pos (K:=K)
  have half : 0 < ε/2 := by positivity
  have ht := (Part63.MovingPrimePower.power_bound_tendsto (K:=K)).const_mul (qK K : ℝ)
  rw [mul_zero] at ht
  have hsmall := ht.eventually (gt_mem_nhds (show 0 < ε/18 by positivity))
  filter_upwards [h (ε/2) half, hsmall, eventually_gt_atTop (1:ℕ)]
    with n hm hs hn
  intro H ha
  let E : ℝ := 2 * ((n:ℝ)^2 * (Real.sqrt (qK K))^n)
  have eq : (qK K : ℝ)^n = (qK K : ℝ)^(n-1) * qK K := by
    conv_lhs => rw [show n = n-1+1 by omega, pow_succ]
  have qr (y : ℝ) : (qK K : ℝ) * (y / (qK K : ℝ)^n) = y / (qK K : ℝ)^(n-1) := by
    rw [eq]
    field_simp
  have hs' : E / (qK K : ℝ)^(n-1) < ε/18 := by
    change (qK K : ℝ) * (E / (qK K : ℝ)^n) < ε/18 at hs
    rwa [qr] at hs
  have s : 0 < Part63.movingSingular H :=
    ((show (0:ℝ) < 1/9 by norm_num).trans_le (movingSingular_ge_ninth ha.2.2))
  have es : E / scale n H < ε/2 := by
    rw [scale, ← div_div, div_lt_iff₀ s]
    apply hs'.trans_le
    calc
      ε/18 = (ε/2) * (1/9) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (movingSingular_ge_ninth ha.2.2) half.le
  have hdiff :
      dist (mixedMangoldt n H / scale n H)
        ((n:ℝ)*((n-1:ℕ):ℝ)*Part64.count n H/scale n H) < ε/2 := by
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos (goldbach_scale_pos ha)]
    exact (div_le_div_of_nonneg_right (mixed_power_error hn ha) (goldbach_scale_pos ha).le).trans_lt es
  have htri := dist_triangle ((n:ℝ)*((n-1:ℕ):ℝ)*Part64.count n H/scale n H)
    (mixedMangoldt n H / scale n H) 1
  rw [dist_comm _ (mixedMangoldt n H / scale n H)] at htri
  linarith only [htri,hdiff,hm H ha]

theorem uniform_limit_of_actual_channels (L : MixedOneLimit K) (R : MixedTwoLimit K)
    (B : CofactorLimit K) (A : CollarComparison K) : UniformLimit K := by
  obtain ⟨C,hC⟩ := A
  exact uniform_limit_of_mangoldt
    (uniform_from_smooth_compact_collar (C:=C) (compact_limit_of_channels L R B) hC)

end
end SuperPolyChar2.Part64

#print axioms SuperPolyChar2.Part64.compact_limit_of_channels
#print axioms SuperPolyChar2.Part64.uniform_limit_of_mangoldt
#print axioms SuperPolyChar2.Part64.uniform_limit_of_actual_channels

