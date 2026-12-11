import SuperPolyChar2.Part52BinMoments

/-! # Exact product-law tilt for the joint input and output sieve -/
namespace SuperPolyChar2.Part52BernoulliTilt
open Finset Part52BinMoments
open scoped Classical

def normalizer (p t : ℝ) : ℝ := (1-p)+p*t
noncomputable def tilted (p t : ℝ) : ℝ := p*t/normalizer p t

theorem tilted_compl {p t : ℝ} (hn : normalizer p t≠0) :
    1-tilted p t = (1-p)/normalizer p t := by
  unfold tilted
  field_simp
  unfold normalizer
  ring

/-- A weight which factors over present input bits changes only their
individual probabilities and the product of normalizers. -/
theorem mass_tilt {ι : Type*} (S A : Finset ι) (p t : ι→ℝ)
    (sub : A⊆S) (hn : ∀ i∈S, normalizer (p i) (t i)≠0) :
    bernoulliMass S A p*(∏ i∈A,t i) =
      (∏ i∈S,normalizer (p i) (t i)) *
      bernoulliMass S A (fun i => tilted (p i) (t i)) := by
  unfold bernoulliMass
  have part : (∏ i∈S\A,normalizer (p i) (t i)) *
      (∏ i∈A,normalizer (p i) (t i)) = ∏ i∈S,normalizer (p i) (t i) :=
    prod_sdiff sub
  have e1 : (∏ i∈A,normalizer (p i) (t i)) *
      (∏ i∈A,tilted (p i) (t i)) = ∏ i∈A,(p i*t i) := by
    rw [←prod_mul_distrib]
    apply prod_congr rfl
    intro i hi
    unfold tilted
    field_simp [hn i (sub hi)]
  have e2 : (∏ i∈S\A,normalizer (p i) (t i)) *
      (∏ i∈S\A,(1-tilted (p i) (t i))) = ∏ i∈S\A,(1-p i) := by
    rw [←prod_mul_distrib]
    apply prod_congr rfl
    intro i hi
    have h := hn i (mem_sdiff.mp hi).1
    rw [tilted_compl h]
    field_simp [h]
  rw [←part]
  calc
    _ = (∏ i∈A,(p i*t i))*(∏ i∈S\A,(1-p i)) := by rw [prod_mul_distrib]; ring
    _ = _ := by rw [←e1,←e2]; ac_rfl

/-- The same exact change of law holds for arbitrary observables on the
input bits, so it can carry the input sieve's upper-minus-lower gap. -/
theorem sum_tilt {ι : Type*} (S : Finset ι) (p t : ι→ℝ)
    (hn : ∀ i∈S, normalizer (p i) (t i)≠0) (f : Finset ι→ℝ) :
    (∑ A∈S.powerset, bernoulliMass S A p*(∏ i∈A,t i)*f A) =
      (∏ i∈S,normalizer (p i) (t i)) *
      ∑ A∈S.powerset, bernoulliMass S A (fun i => tilted (p i) (t i))*f A := by
  rw [mul_sum]
  apply sum_congr rfl
  intro A hA
  rw [mass_tilt S A p t (mem_powerset.mp hA) hn,mul_assoc]

theorem normalizer_mul_compl {p t : ℝ} (hn : normalizer p t≠0) :
    normalizer p t*(1-tilted p t)=1-p := by
  rw [tilted_compl hn]
  field_simp

/-- The normalizing product cancels against the tilted all-good
probability exactly; an Euler-product inequality is unnecessary. -/
theorem normalized_all_good {ι : Type*} (S : Finset ι) (p t : ι→ℝ)
    (hn : ∀ i∈S, normalizer (p i) (t i)≠0) :
    (∏ i∈S,normalizer (p i) (t i))*(∏ i∈S,(1-tilted (p i) (t i))) =
      ∏ i∈S,(1-p i) := by
  rw [←prod_mul_distrib]
  exact prod_congr rfl (fun i hi => normalizer_mul_compl (hn i hi))

/-- Where the two prohibited residues are distinct, the tilt induced
by the output sieve takes 1/Q exactly to 1/(Q-1). -/
theorem residue_tilt (Q : ℝ) (hQ : 4≤Q) :
    tilted (1/Q) ((Q-1)/(Q-2)) = 1/(Q-1) := by
  have h0 : Q≠0 := by linarith
  have h1 : Q-1≠0 := by linarith
  have h2 : Q-2≠0 := by linarith
  have N : normalizer (1/Q) ((Q-1)/(Q-2))≠0 := by
    unfold normalizer
    have H : 0≤(1/Q)*((Q-1)/(Q-2)) :=
      mul_nonneg (div_nonneg (by norm_num) (by linarith))
        (div_nonneg (by linarith) (by linarith))
    have J : 1/Q<1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  unfold tilted
  apply (div_eq_div_iff N h1).mpr
  unfold normalizer
  field_simp [h0,h1,h2]; ring

/-- The conditional output bound and the tilted input gap combine at
product density. The two probabilistic estimates are explicit premises. -/
theorem joint_bound {ι : Type*} (S : Finset ι) (p t : ι→ℝ)
    (p0 : ∀ i∈S, 0≤p i) (p1 : ∀ i∈S, p i≤1)
    (hn : ∀ i∈S, 0<normalizer (p i) (t i))
    (G W : Finset ι→ℝ) (V E : ℝ) (V0 : 0≤V)
    (G0 : ∀ A∈S.powerset, 0≤G A)
    (upper : ∀ A∈S.powerset, W A≤V*(∏ i∈A,t i))
    (gap : (∑ A∈S.powerset, bernoulliMass S A (fun i => tilted (p i) (t i))*G A) ≤
      (∏ i∈S,(1-tilted (p i) (t i)))*E) :
    (∑ A∈S.powerset, bernoulliMass S A p*G A*W A) ≤
      V*(∏ i∈S,(1-p i))*E := by
  let Z := ∏ i∈S,normalizer (p i) (t i)
  have Z0 : 0≤Z := prod_nonneg fun i hi => (hn i hi).le
  have L : (∑ A∈S.powerset, bernoulliMass S A p*G A*W A) ≤
      V*∑ A∈S.powerset, bernoulliMass S A p*(∏ i∈A,t i)*G A := by
    rw [mul_sum]
    apply sum_le_sum
    intro A hA
    have A0 : 0≤bernoulliMass S A p := by
      unfold bernoulliMass
      exact mul_nonneg (prod_nonneg fun i hi => p0 i (mem_powerset.mp hA hi))
        (prod_nonneg fun i hi => sub_nonneg.mpr (p1 i (mem_sdiff.mp hi).1))
    exact (mul_le_mul_of_nonneg_left (upper A hA) (mul_nonneg A0 (G0 A hA))).trans_eq (by ring)
  rw [sum_tilt S p t (fun i hi => (hn i hi).ne') G] at L
  have R := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left gap Z0) V0
  apply (L.trans R).trans_eq
  rw [←mul_assoc Z,normalized_all_good S p t (fun i hi => (hn i hi).ne')]
  ring

end SuperPolyChar2.Part52BernoulliTilt
#print axioms SuperPolyChar2.Part52BernoulliTilt.sum_tilt

#print axioms SuperPolyChar2.Part52BernoulliTilt.normalized_all_good
#print axioms SuperPolyChar2.Part52BernoulliTilt.residue_tilt

#print axioms SuperPolyChar2.Part52BernoulliTilt.joint_bound
