import SuperPolyChar2.Part54CAuxBernoulli
import SuperPolyChar2.Part54CStripModelConstant
import SuperPolyChar2.Part54CMajorantModel

/-! # O(n^-3) for the genuine three-channel polynomial sieve model -/
namespace SuperPolyChar2.Part54CStripModelMain
open Filter Finset Polynomial
open Part54CBernoulliPolynomial Part54CBernoulliRows Part54CStripThreeChannel
open Part54CStripMajorant Part54CMajorantRows Part54CStripModelConstant
open Part54CAuxBernoulli Part54CStripAux Part54CRIUpperMass Part54CMajorantModel
open Part55SwitchProfile Part55SwitchSieveAssembly Part55ChenThreshold Part47e Char2Chowla.Part27a1
open scoped Classical
set_option maxHeartbeats 1400000

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable def auxPattern (h : K[X]) (n : ℕ) (x : majorPlaces h n → Bool) : ℝ :=
  subsetWeight (auxSupport h n) (required (majorPlaces h n)) (auxCoeff h n) x

noncomputable def majorPattern (h : K[X]) (n : ℕ) (x : majorPlaces h n → Bool) : ℝ :=
  subsetWeight (majorSupport h n) (required (majorPlaces h n)) (majorCoeff h n) x

noncomputable def jointMean (h : K[X]) (n : ℕ) : ℝ :=
  ∑ a : majorPlaces h n→Bool, ∑ b : majorPlaces h n→Bool, ∑ c : majorPlaces h n→Bool,
    (auxPattern h n a*auxPattern h n b*majorPattern h n c) *
      ∏ p : majorPlaces h n, hitMass (residueRecip (p:K[X])) (a p) (b p) (c p)


omit [CharP K 2] in
private theorem prod_residueRecip_le (S : Finset K[X]) (mon : ∀ p ∈ S, p.Monic) :
    (∏ p : S, (1+8*(residueRecip (p:K[X]))^2))  ≤
      Real.exp (8/(1-(qK K:ℝ)⁻¹)) := by
  have E : (∏ p : S, (1+8*(residueRecip (p:K[X]))^2)) =
      (∏ p ∈ S, (1+8*((qK K:ℝ)⁻¹)^(2*p.natDegree))) := by
    simp only [residueRecip,←inv_pow,←pow_mul,Nat.mul_comm 2]
    simpa only [Finset.attach_eq_univ] using
      (Finset.prod_attach S (fun p : K[X] => (1+8*((qK K:ℝ)⁻¹)^(p.natDegree*2))))
  rw [E]
  exact local_tensor_constant S mon

section AbstractBound

variable {I : Type*} [Fintype I]

private theorem channel_nonneg (u : I→ℝ) (u0 : ∀ p, 0 ≤ u p) (u1 : ∀ p,u p ≤ 1/4)
    (f : (I→Bool)→ℝ) (f0 : ∀ x,0 ≤ f x) : 0 ≤ meanChannel u f := by
  unfold meanChannel
  exact sum_nonneg fun x _ =>
    mul_nonneg (f0 x) (prod_nonneg fun p _ => bern_nonnegative (u0 p) (u1 p) (x p))

private noncomputable def finiteJoint (u : I→ℝ) (f g : (I→Bool)→ℝ) : ℝ :=
  ∑ a : I→Bool, ∑ b : I→Bool, ∑ c : I→Bool,
    (f a*f b*g c)*∏ p : I, hitMass (u p) (a p) (b p) (c p)

private theorem finite_majorant_bound (u : I→ℝ)
    (u0 : ∀ p,0 ≤ u p) (u1 : ∀ p,u p ≤ 1/4)
    (f g : (I→Bool)→ℝ) (f0 : ∀ x,0 ≤ f x) (g0 : ∀ x,0 ≤ g x)
    (E A B : ℝ) (E0 : 0 ≤ E) (A0 : 0 ≤ A)
    (t : (∏ p : I, (1+8*(u p)^2))  ≤  E)
    (Af : meanChannel u f ≤ A) (Bg : meanChannel u g ≤ B) :
    finiteJoint u f g ≤ E*(A*A*B) := by
  unfold finiteJoint
  have fm := channel_nonneg u u0 u1 f f0
  have gm := channel_nonneg u u0 u1 g g0
  have B0 := gm.trans Bg
  calc
    _  ≤  (∏ p : I, (1+8*(u p)^2))*(meanChannel u f*meanChannel u f*meanChannel u g) :=
      strip_three_channel u u0 u1 f f g f0 f0 g0
    _  ≤  E*(meanChannel u f*meanChannel u f*meanChannel u g) :=
      mul_le_mul_of_nonneg_right t (mul_nonneg (mul_nonneg fm fm) gm)
    _  ≤  E*(A*A*B) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul Af Af fm A0) Bg gm (mul_nonneg A0 A0)) E0

end AbstractBound

private theorem actual_aux_mean (h : K[X]) (hh : h ≠ 0)
    (admissible : ∀ p : K[X], p.Monic → Irreducible p → residueUnitCount p ≤ 1 → p∣h)
    {n : ℕ} (hn : 100 ≤ n) :
    meanChannel (fun p : majorPlaces h n => residueRecip (p:K[X])) (auxPattern h n) =
      mass h (n/100) (n/20) true := by
  unfold auxPattern
  exact aux_pattern_mean hh admissible hn

private theorem actual_major_mean (h : K[X]) (hh : h ≠ 0)
    (admissible : ∀ p : K[X], p.Monic → Irreducible p → residueUnitCount p ≤ 1 → p∣h)
    {n : ℕ} (hn : 100 ≤ n) (hd : h.natDegree<zDegree n) :
    meanChannel (fun p : majorPlaces h n => residueRecip (p:K[X])) (majorPattern h n) =
      majorantMass h n := by
  unfold majorPattern majorantMass
  exact major_pattern_mean hh admissible hn hd

private theorem actual_finite_bound (h : K[X]) (hh : h ≠ 0)
    (admissible : ∀ p : K[X], p.Monic → Irreducible p → residueUnitCount p ≤ 1 → p∣h)
    {n : ℕ} (hn : 100 ≤ n) (hd : h.natDegree<zDegree n)
    (cap : ∀ p∈majorPlaces h n, residueRecip p ≤ 1/4)
    (A B : ℝ) (A0 : 0 ≤ A)
    (ha : mass h (n/100) (n/20) true  ≤  A) (hb : majorantMass h n  ≤  B) :
    jointMean h n  ≤  Real.exp (8/(1-(qK K:ℝ)⁻¹))*(A*A*B) := by
  let S := majorPlaces h n
  let u : S→ℝ := fun p => residueRecip (p:K[X])
  have u0 : ∀ p,0 ≤ u p := by intro p; dsimp [u,residueRecip];positivity
  have u1 : ∀ p,u p ≤ 1/4 := fun p => cap p.val p.property
  have f0 : ∀ x,0 ≤ auxPattern h n x := aux_pattern_nonnegative hh admissible hn
  have g0 : ∀ x,0 ≤ majorPattern h n x := major_pattern_nonnegative hh admissible hn hd
  have P (p : K[X]) (hp : p∈S) : p.Monic := by
    change p∈sievePlaces (ordinaryLevelDegree n+1) h at hp
    rw [sievePlaces_filter] at hp
    exact (mem_allPlaces.mp (mem_filter.mp hp).1).1
  have t : (∏ p : S, (1+8*(u p)^2))  ≤  Real.exp (8/(1-(qK K:ℝ)⁻¹)) :=
    prod_residueRecip_le S P
  have Af : meanChannel u (auxPattern h n) ≤ A :=
    (actual_aux_mean h hh admissible hn).trans_le ha
  have Bg : meanChannel u (majorPattern h n) ≤ B :=
    (actual_major_mean h hh admissible hn hd).trans_le hb
  have eq : jointMean h n = finiteJoint u (auxPattern h n) (majorPattern h n) := by
    unfold jointMean finiteJoint
    refine Finset.sum_congr (Finset.ext fun _ => by simp only [Finset.mem_univ]) ?_
    intro a _
    refine Finset.sum_congr (Finset.ext fun _ => by simp only [Finset.mem_univ]) ?_
    intro b _
    refine Finset.sum_congr (Finset.ext fun _ => by simp only [Finset.mem_univ]) ?_
    intro c _
    rfl
  rw [eq]
  exact finite_majorant_bound u u0 u1 (auxPattern h n) (majorPattern h n) f0 g0
    _ A B (Real.exp_nonneg _) A0 t Af Bg

theorem joint_mean_upper (h : K[X]) (hh : h ≠ 0)
    (admissible : ∀ p : K[X], p.Monic → Irreducible p → residueUnitCount p ≤ 1 → p∣h)
    (cap : ∀ᶠ n : ℕ in atTop, ∀ p∈majorPlaces h n, residueRecip p ≤ 1/4)
    (degree : ∀ᶠ n : ℕ in atTop, h.natDegree<zDegree n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, jointMean h n  ≤  C/(n:ℝ)^3 := by
  obtain ⟨A,a0,HA⟩ := mass_bound_one_hundred h hh
  obtain ⟨B,b0,HB⟩ := majorant_mass_bound h hh
  let E := Real.exp (8/(1-(qK K:ℝ)⁻¹))
  refine ⟨E*A*A*B,by positivity,?_⟩
  filter_upwards [HA,HB,cap,degree,eventually_ge_atTop (100:ℕ)] with n hA hB hcap hdegree hn
  have I := actual_finite_bound h hh admissible hn hdegree hcap (A/(n:ℝ)) (B/(n:ℝ))
    (by positivity) ((le_abs_self _).trans (hA true)) ((le_abs_self _).trans hB)
  exact I.trans_eq (by change E*((A/n)*(A/n)*(B/n)) = _; ring)

end SuperPolyChar2.Part54CStripModelMain
#print axioms SuperPolyChar2.Part54CStripModelMain.joint_mean_upper
