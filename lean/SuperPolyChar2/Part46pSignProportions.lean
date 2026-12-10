import SuperPolyChar2.Part46kSquarefreePrimeDensity

/-! # Möbius signs among squarefree shifted irreducibles -/

namespace SuperPolyChar2.Part46p

open Filter Finset Polynomial Char2Chowla.Part27a1 Char2Chowla.Part27b2A Part46k
open scoped Topology Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable def signedMean (h : K[X]) (n : ℕ) : ℝ :=
  ((∑ P ∈ monicIrredFinsetK K n, muK (P+h):ℤ):ℝ) / Iq K n

noncomputable def squarefreeMass (h : K[X]) (n : ℕ) : ℝ :=
  primeMass K n fun P => Squarefree (P+h)

noncomputable def signMass (sign : ℤ) (h : K[X]) (n : ℕ) : ℝ :=
  primeMass K n fun P => muK (P+h)=sign

omit [CharP K 2] in
/-- Each component is counted with respect to the same original prime layer.
Repeated prime factors in P+h contribute to neither sign. -/
theorem sign_mass_identities (h : K[X]) (n : ℕ) :
    signMass 1 h n + signMass (-1) h n = squarefreeMass h n ∧
    signMass 1 h n - signMass (-1) h n = signedMean h n := by
  classical
  let S := monicIrredFinsetK K n
  let pos (p:K[X]) : ℤ := if muK (p+h)=1 then 1 else 0
  let neg (p:K[X]) : ℤ := if muK (p+h)= -1 then 1 else 0
  have loc (p : K[X]) : pos p + neg p = (if Squarefree (p+h) then 1 else 0) ∧
      pos p - neg p = muK (p+h) := by
    by_cases hs : Squarefree (p+h)
    · have hr : muK (p+h)=1 ∨ muK (p+h)= -1 := by
        rw [muK, ite_eq_left hs]; exact neg_one_pow_eq_or ..
      rcases hr with hr|hr <;> simp [pos,neg,hr,hs]
    · simp [pos,neg,muK,hs]
  have posc : ∑ p ∈ S,pos p = ((S.filter (fun p => muK (p+h)=1)).card:ℤ) := by simp [pos]
  have negc : ∑ p ∈ S,neg p = ((S.filter (fun p => muK (p+h)= -1)).card:ℤ) := by simp [neg]
  have eqA : (∑ p ∈ S,pos p)+(∑ p ∈ S,neg p)=((S.filter (fun p => Squarefree (p+h))).card:ℤ) := by
    rw [←sum_add_distrib]
    simpa only [sum_boole] using (sum_congr rfl (fun p (_ : p∈S) => (loc p).1))
  have eqD : (∑ p ∈ S,pos p)-(∑ p ∈ S,neg p)=∑ p ∈ S,muK (p+h) := by
    rw [←sum_sub_distrib]
    exact sum_congr rfl (fun p _ => (loc p).2)
  rw [posc,negc] at eqA eqD
  unfold signMass squarefreeMass signedMean primeMass
  rw [←add_div,←sub_div]
  constructor
  · apply congrArg (fun x : ℝ => x / Iq K n)
    exact_mod_cast eqA
  · apply congrArg (fun x : ℝ => x / Iq K n)
    exact_mod_cast eqD

/-- These are proportions within the shifted squarefree prime layer. -/
noncomputable def conditionalSign (s : ℤ) (h : K[X]) (n : ℕ) : ℝ :=
  signMass s h n / squarefreeMass h n

omit [CharP K 2] in
private theorem sign_nonneg (s : ℤ) (h : K[X]) (n : ℕ) : 0≤signMass s h n := by
  unfold signMass primeMass; positivity

omit [CharP K 2] in
private theorem conditional_le_one (s : ℤ) (hs : s=1 ∨ s= -1) (h : K[X]) (n : ℕ) :
    conditionalSign s h n ≤ 1 := by
  have H := (sign_mass_identities h n).1
  have p := sign_nonneg 1 h n
  have m := sign_nonneg (-1) h n
  unfold conditionalSign
  by_cases zero : squarefreeMass h n=0
  · simp [zero]
  apply (div_le_one (lt_of_le_of_ne (by linarith) (Ne.symm zero))).mpr
  rcases hs with rfl|rfl <;> linarith

omit [CharP K 2] in
/-- Convert a quantitative upper envelope for the signed prime sum into
the actual limsup and both lower densities within the squarefree layer. -/
theorem sign_proportions_of_bound (h : K[X])
    (density : Tendsto (squarefreeMass h) atTop (𝓝 (squarefreeConstant K h)))
    (H : ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop,
      |signedMean h n| ≤ squarefreeConstant K h * Real.log 2 + ε) :
    limsup (fun n => |signedMean h n|) atTop ≤ squarefreeConstant K h * Real.log 2 ∧
    limsup (fun n => |signedMean h n|/squarefreeConstant K h) atTop ≤ Real.log 2 ∧
    ∀ s : ℤ, (s=1 ∨ s= -1) →
      (1-Real.log 2)/2 ≤ liminf (conditionalSign s h) atTop := by
  let c := squarefreeConstant K h
  let L := Real.log 2
  have hc : 0<c := squarefreeConstant_pos h
  have hL : 0<L := Real.log_pos (by norm_num)
  have env (ε:ℝ) (hε:0<ε) : ∀ᶠ n:ℕ in atTop, |signedMean h n| ≤ c*L+ε := H ε hε
  constructor
  · apply (forall_gt_iff_le).mp
    intro z hz
    obtain ⟨y,hy,hyz⟩ := exists_between hz
    refine lt_of_le_of_lt ?_ hyz
    have HH := env (y-c*L) (by linarith)
    apply limsup_le_of_le (isCoboundedUnder_le_of_le atTop (fun n => abs_nonneg (signedMean h n)))
    filter_upwards [HH] with n hn; linarith
  constructor
  · apply (forall_gt_iff_le).mp
    intro z hz
    obtain ⟨y,hy,hyz⟩ := exists_between hz
    refine lt_of_le_of_lt ?_ hyz
    have HH := env (c*(y-L)) (mul_pos hc (sub_pos.mpr hy))
    apply limsup_le_of_le (isCoboundedUnder_le_of_le atTop
      (fun n => div_nonneg (abs_nonneg (signedMean h n)) hc.le))
    filter_upwards [HH] with n hn
    apply (div_le_iff₀ hc).mpr
    linarith
  intro s hs
  apply (forall_lt_iff_le).mp
  intro z hz
  obtain ⟨y,hzy,hy⟩ := exists_between hz
  apply lt_of_lt_of_le hzy
  let a := 1-2*y
  have ha : L<a := by change L<1-2*y;change y<(1-L)/2 at hy;linarith
  let ε := c*(a-L)/2
  have hε : 0 < ε := by dsimp only [ε]; positivity [sub_pos.mpr ha]
  have cut : c*L+ε < c*a := by dsimp only [ε]; nlinarith [mul_pos hc (sub_pos.mpr ha)]
  have near := (density.mul_const a).eventually_const_lt cut
  apply le_liminf_of_le (isCoboundedUnder_ge_of_le atTop (conditional_le_one s hs h))
  filter_upwards [density.eventually_const_lt hc,near,env ε hε] with n pos hl bound
  change c*L+ε < squarefreeMass h n*a at hl
  change 0<squarefreeMass h n at pos
  have err : |signedMean h n| ≤ squarefreeMass h n*(1-2*y) := bound.trans hl.le
  have eq := sign_mass_identities h n
  have hh := abs_le.mp err
  apply (le_div_iff₀ pos).mpr
  rcases hs with rfl|rfl <;> linarith [eq.1,eq.2,hh.1,hh.2]

/-- Version using the fixed-modulus prime progression input and the signed
sum over precisely the same set of degree-n irreducibles. -/
theorem sign_proportions_of_prime_bound (h : K[X]) (hap : FixedPrimeAP K h)
    (bound : ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop,
      |((∑ P ∈ monicIrredFinsetK K n, muK (P+h):ℤ):ℝ)| / (Iq K n:ℝ) ≤
        squarefreeConstant K h * Real.log 2 + ε) :
    limsup (fun n => |signedMean h n|) atTop ≤ squarefreeConstant K h * Real.log 2 ∧
    limsup (fun n => |signedMean h n|/squarefreeConstant K h) atTop ≤ Real.log 2 ∧
    ∀ s : ℤ, (s=1 ∨ s= -1) →
      (1-Real.log 2)/2 ≤ liminf (conditionalSign s h) atTop := by
  apply sign_proportions_of_bound h (squarefree_prime_density h hap)
  intro ε he
  filter_upwards [bound ε he] with n hn
  simpa only [signedMean, abs_div, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (Iq K n))] using hn

end SuperPolyChar2.Part46p
