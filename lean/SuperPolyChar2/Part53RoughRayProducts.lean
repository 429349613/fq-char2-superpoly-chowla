import SuperPolyChar2.Part53RayPrime

/-! # Ordered rough-prime layers and their exact ray weight separation -/
namespace SuperPolyChar2.Part53RoughRayProducts
open Finset Polynomial Char2Chowla.Part27a1
open scoped Classical
noncomputable section

/-- A degree composition has one dependent coordinate. This is the
degree-counting saving needed for the q^n/n, not q^n, scale. -/
theorem composition_card {r n : ℕ} (D : Finset (Fin (r+1) → ℕ))
    (hd : ∀ d ∈ D, ∑ i, d i = n) : D.card ≤ (n+1)^r := by
  classical
  let e (d : D) : Fin r → Fin (n+1) := fun i =>
    ⟨d.1 i.succ, Nat.lt_succ_of_le (by
      rw [← hd d.1 d.2]
      exact Finset.single_le_sum (f := d.1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i.succ))⟩
  have he : Function.Injective e := by
    intro a b eq
    apply Subtype.ext
    have hs (i : Fin r) : a.1 i.succ = b.1 i.succ :=
      congrArg (fun g : Fin r → Fin (n+1) => (g i).val) eq
    ext i
    refine Fin.cases ?_ hs i
    have ha := hd a.1 a.2
    have hb := hd b.1 b.2
    rw [Fin.sum_univ_succ] at ha hb
    simp_rw [hs] at ha
    omega
  have hc := Fintype.card_le_of_injective e he
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] using hc

variable {K : Type*} [Field K] [Fintype K]

def degreePrime (w : K[X] → ℂ) (d : ℕ) : ℂ :=
  ∑ P ∈ monicIrredFinsetK K d, w P

/-- For one fixed degree composition, the ordered prime-tuple sum
factorizes exactly. This applies to the actual Hayes weight since
zero extension is multiplicative on monics. -/
theorem ordered_prime_separation {r : ℕ} (w : K[X] → ℂ) (d : Fin r → ℕ) :
    (∑ t ∈ Fintype.piFinset (fun i : Fin r => monicIrredFinsetK K (d i)),
      ∏ i : Fin r, w (t i)) = ∏ i, degreePrime w (d i) := by
  symm
  exact Finset.prod_univ_sum (fun i : Fin r => monicIrredFinsetK K (d i)) (fun _ P => w P)

/-- Relative cancellation on each prime degree row implies a
uniform quantitative estimate for the corresponding ordered
rough layer. The argument does not use Weil or arithmetic/analytic
inputs besides the displayed one-dimensional bounds. -/
theorem ordered_rough_bound {r n z : ℕ} (D : Finset (Fin (r+1) → ℕ))
    (w : K[X] → ℂ) {δ q : ℝ} (hδ : 0 ≤ δ) (hq : 0 ≤ q)
    (hz : 0 < z)
    (hs : ∀ d ∈ D, ∑ i, d i = n) (hd : ∀ d ∈ D, ∀ i, z ≤ d i)
    (prime : ∀ d ≥ z, ‖degreePrime w d‖ ≤ δ*q^d/(d:ℝ)) :
    ‖∑ d ∈ D, ∏ i, degreePrime w (d i)‖ ≤
      (n+1:ℝ)^r * (δ/(z:ℝ))^(r+1) * q^n := by
  have zpos : (0:ℝ) < z := by exact_mod_cast hz
  have row (d : Fin (r+1) → ℕ) (hD : d ∈ D) :
      ‖∏ i, degreePrime w (d i)‖ ≤ (δ/(z:ℝ))^(r+1)*q^n := by
    rw [norm_prod]
    calc
      _ ≤ ∏ i, (δ/(z:ℝ))*q^(d i) := by
        apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
        intro i _
        have ge : (z:ℝ) ≤ d i := by exact_mod_cast hd d hD i
        have pos := zpos.trans_le ge
        rw [div_mul_eq_mul_div]
        exact (prime (d i) (hd d hD i)).trans
          (div_le_div_of_nonneg_left (by positivity) zpos ge)
      _ = _ := by
        rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
          prod_pow_eq_pow_sum, hs d hD]
  apply (norm_sum_le _ _).trans
  refine (sum_le_sum row).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have card : (D.card:ℝ) ≤ (n+1:ℝ)^r := by
    exact_mod_cast composition_card D hs
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right card
    (show 0 ≤ (δ/(z:ℝ))^(r+1)*q^n by positivity)

omit [Fintype K] in
/-- Elementary factor-count gate. In particular, n<3z forces at most
two prime factors with multiplicity, and n<4z at most three. -/
theorem normalized_factor_count (F : K[X]) {z : ℕ}
    (h : ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors F, z ≤ P.natDegree) :
    (UniqueFactorizationMonoid.normalizedFactors F).card*z ≤ F.natDegree := by
  have h' : ∀ x ∈ (UniqueFactorizationMonoid.normalizedFactors F).map natDegree, z ≤ x := by
    intro x hx
    obtain ⟨P,hP,rfl⟩ := Multiset.mem_map.mp hx
    exact h P hP
  simpa only [Multiset.card_map,nsmul_eq_mul,Nat.cast_id,sum_natDegree_normalizedFactors]
    using Multiset.card_nsmul_le_sum h'


omit [Fintype K] in
/-- Three rows distinguish the positive rough weight, Möbius, and
Liouville. The square diagonal is a genuine correction for the
first and third rows and is exactly absent from the second. -/
theorem two_prime_signs {P Q : K[X]} (hP : P.Monic) (hQ : Q.Monic)
    (p : Irreducible P) (q : Irreducible Q) :
    muK (P*Q) = (if P=Q then 0 else 1) ∧ lambdaK (P*Q) = 1 := by
  have lam (R : K[X]) (hr : Irreducible R) : lambdaK R = -1 := by
    simp [lambdaK, hr.ne_zero, UniqueFactorizationMonoid.normalizedFactors_irreducible hr]
  refine ⟨?_,by rw [lambdaK_mul, lam P p, lam Q q]; norm_num⟩
  by_cases h : P=Q
  · subst Q
    rw [ite_eq_left rfl]
    apply muK_of_not_squarefree
    intro sf
    exact p.not_isUnit (sf P (dvd_refl _))
  · rw [ite_eq_right h, muK_mul_coprime
      (p.coprime_iff_not_dvd.mpr (fun dv => h (eq_of_monic_of_associated hP hQ
        (p.associated_of_dvd q dv)))), muK_irreducible p, muK_irreducible q]
    norm_num

omit [Fintype K] in
/-- Unordered factorization: the ordered semiprime product has exactly
two representatives off the diagonal, and one on the diagonal. -/
theorem two_products_unique {P Q R S : K[X]}
    (hP : P.Monic) (_hQ : Q.Monic) (hR : R.Monic) (hS : S.Monic)
    (p : Irreducible P) (r : Irreducible R) (s : Irreducible S)
    (he : P*Q=R*S) :
    (P=R ∧ Q=S) ∨ (P=S ∧ Q=R) := by
  have d : P ∣ R*S := he ▸ dvd_mul_right P Q
  rcases p.prime.dvd_mul.mp d with dv | dv
  · have E := eq_of_monic_of_associated hP hR (p.associated_of_dvd r dv)
    exact Or.inl ⟨E, mul_left_cancel₀ hR.ne_zero (by simpa only [E] using he)⟩
  · have E := eq_of_monic_of_associated hP hS (p.associated_of_dvd s dv)
    exact Or.inr ⟨E, mul_left_cancel₀ hS.ne_zero (by simpa only [E,mul_comm R S] using he)⟩

omit [Fintype K] in
/-- Multiplicativity on actual monic inputs extends to every prime
tuple, including the rays' zero extension at forbidden residues. -/
theorem actual_weight_product {J : Type*} (s : Finset J) (P : J → K[X])
    (hp : ∀ i ∈ s, (P i).Monic) (v : Part53RayEuler.MonicWeight K) :
    Part53RayPrime.valueOnMonics v (∏ i ∈ s, P i) =
      ∏ i ∈ s, Part53RayPrime.valueOnMonics v (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [Part53RayPrime.valueOnMonics] using v.one
  | @insert i s hi ih =>
    have hm := hp i (mem_insert_self i s)
    have hms : ∀ j ∈ s, (P j).Monic := fun j hj => hp j (mem_insert_of_mem hj)
    have hprod := Polynomial.monic_prod_of_monic s P hms
    rw [prod_insert hi, prod_insert hi, ← ih hms]
    simpa only [Part53RayPrime.valueOnMonics, dite_eq_left hm, dite_eq_left hprod,
      dite_eq_left (hm.mul hprod)] using v.mul hm hprod


omit [Fintype K] in
/-- Exact correction for ordering the actual monic prime-pair layer.
No assumption about the sign/size of the weight appears. -/
theorem ordered_pairs_correction (S : Finset (K[X] × K[X]))
    (hs : ∀ b ∈ S, b.1.Monic ∧ Irreducible b.1 ∧ b.2.Monic ∧ Irreducible b.2)
    (sym : ∀ b ∈ S, b.swap ∈ S) (w : K[X] → ℂ) :
    let π := fun b : K[X] × K[X] => b.1*b.2
    let T := S.image π
    let D := (S.filter (fun b => b.1=b.2)).image π
    (∑ b ∈ S, w (π b)) = 2*(∑ F ∈ T, w F) - ∑ F ∈ D, w F := by
  classical
  dsimp only
  let π := fun b : K[X] × K[X] => b.1*b.2
  let T := S.image π
  let D := (S.filter (fun b => b.1=b.2)).image π
  change (∑ b ∈ S, w (π b)) = 2*(∑ F ∈ T, w F) - ∑ F ∈ D, w F
  have Dsub : D ⊆ T := image_subset_image (filter_subset ..)
  have rewrite := (sum_fiberwise_of_maps_to (s:=S) (t:=T) (g:=π)
    (fun b hb => mem_image.mpr ⟨b,hb,rfl⟩) (fun b => w (π b))).symm
  have dd : ∑ F ∈ D, w F = ∑ F ∈ T, if F ∈ D then w F else 0 := by
    rw [← sum_filter]
    have hh : T.filter (fun F => F ∈ D) = D := by
      ext F; simp only [mem_filter]; exact ⟨And.right,fun h => ⟨Dsub h,h⟩⟩
    rw [hh]
  rw [rewrite, dd, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro F hF
  obtain ⟨b,hb,he⟩ := mem_image.mp hF
  obtain ⟨b₁,bi₁,b₂,bi₂⟩ := hs b hb
  have unique (c : K[X] × K[X]) (hc : c ∈ S) (eq : π c = F) :
      c = b ∨ c = b.swap := by
    obtain ⟨c₁,ci₁,c₂,_⟩ := hs c hc
    rcases two_products_unique c₁ c₂ b₁ b₂ ci₁ bi₁ bi₂ (eq.trans he.symm) with h | h
    · exact Or.inl (Prod.ext h.1 h.2)
    · exact Or.inr (Prod.ext h.1 h.2)
  have fiber : S.filter (fun c => π c=F) = {b,b.swap} := by
    ext c
    simp only [mem_filter,mem_insert,mem_singleton]
    constructor
    · exact fun h => unique c h.1 h.2
    · rintro (rfl | rfl)
      · exact ⟨hb,he⟩
      · exact ⟨sym b hb,by simpa [π,mul_comm] using he⟩
  have dcase : F ∈ D ↔ b.1=b.2 := by
    constructor
    · intro h
      obtain ⟨c,hc,hcF⟩ := mem_image.mp h
      obtain ⟨hcs,hcd⟩ := mem_filter.mp hc
      rcases unique c hcs hcF with rfl | hh
      · exact hcd
      · simpa [hh,eq_comm] using hcd
    · intro h
      exact mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,h⟩,he⟩
  change (∑ c ∈ S.filter (fun c => π c=F), w (π c)) =
    2*w F - if F ∈ D then w F else 0
  simp only [dcase]
  have sumconst : (∑ c ∈ S.filter (fun c => π c=F), w (π c)) =
      ∑ _c ∈ S.filter (fun c => π c=F), w F :=
    sum_congr rfl fun c hc => by rw [(mem_filter.mp hc).2]
  rw [sumconst,fiber]
  by_cases h : b.1=b.2
  · have sw : b.swap=b := Prod.ext h.symm h
    simp [h,sw,two_mul]
  · have sw : b ≠ b.swap := fun hh => h (congrArg Prod.fst hh)
    rw [sum_insert (by simpa using sw),sum_singleton,ite_eq_right h]
    ring

end
end SuperPolyChar2.Part53RoughRayProducts
#print axioms SuperPolyChar2.Part53RoughRayProducts.composition_card
#print axioms SuperPolyChar2.Part53RoughRayProducts.ordered_prime_separation
#print axioms SuperPolyChar2.Part53RoughRayProducts.ordered_rough_bound
#print axioms SuperPolyChar2.Part53RoughRayProducts.normalized_factor_count

#print axioms SuperPolyChar2.Part53RoughRayProducts.two_prime_signs
#print axioms SuperPolyChar2.Part53RoughRayProducts.two_products_unique
#print axioms SuperPolyChar2.Part53RoughRayProducts.actual_weight_product


#print axioms SuperPolyChar2.Part53RoughRayProducts.ordered_pairs_correction


