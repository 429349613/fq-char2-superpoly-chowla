import SuperPolyChar2.Part33aSelberg1DApModQ
import SuperPolyChar2.Part32c1DirSelectionAndMertens
import Mathlib.RingTheory.PrincipalIdealDomain

/-! Exact short CRT for the twisted four-way Brun term, including primes
dividing the moving shift. Only truncated divisibility polynomials use CRT;
no independence of the full sieve band is asserted. -/

namespace SuperPolyChar2.Part63
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical
attribute [local instance] fintypeMonicDegK
noncomputable section

variable {K : Type*} [Field K] [Fintype K]

/-- The *ungated* common layer used after dropping the gate on the fifth
(nonnegative) term. The two outer divisors need not be squarefree. -/
def compactCRTLayer (n : ℕ) (A B h : K[X]) : Finset (MonicDegK K n) :=
  univ.filter fun F => A ∣ F.val ∧ B ∣ F.val + h

@[simp] theorem mem_compactCRTLayer {n : ℕ} {A B h : K[X]} {F : MonicDegK K n} :
    F ∈ compactCRTLayer n A B h ↔ A ∣ F.val ∧ B ∣ F.val + h := by
  simp [compactCRTLayer]

/-- Exact joint incidence, including shared factors of the two short tags.
An overlap is possible precisely when the common divisor divides the shift;
it is then counted once through the lcm, not twice through the product. -/
theorem card_compactCRTLayer {n : ℕ} {A B : K[X]} (h : K[X])
    (ha : A ≠ 0) (hb : B ≠ 0) (hs : (lcm A B).natDegree ≤ n) :
    (compactCRTLayer n A B h).card =
      if gcd A B ∣ h then qK K ^ (n - (lcm A B).natDegree) else 0 := by
  by_cases hg : gcd A B ∣ h
  · rw [ite_eq_left hg]
    obtain ⟨u,v,he⟩ := (gcd_dvd_iff_exists A B).mp hg
    have hm : (lcm A B).Monic := by
      rw [← _root_.normalize_lcm]
      exact monic_normalize (ne_zero_of_dvd_ne_zero (mul_ne_zero ha hb) (lcm_dvd_mul A B))
    have heq : compactCRTLayer n A B h =
        (univ : Finset (MonicDegK K n)).filter
          (fun F => lcm A B ∣ 1 * F.val + A*u) := by
      ext F
      rw [mem_compactCRTLayer, mem_filter, one_mul, he, ← add_assoc]
      constructor
      · rintro ⟨hA,hB⟩
        exact ⟨mem_univ _, _root_.lcm_dvd (dvd_add hA (dvd_mul_right A u))
          ((dvd_add_left (dvd_mul_right B v)).mp hB)⟩
      · rintro ⟨_,hh⟩
        exact ⟨(dvd_add_left (dvd_mul_right A u)).mp ((dvd_lcm_left A B).trans hh),
          dvd_add ((dvd_lcm_right A B).trans hh) (dvd_mul_right B v)⟩
    rw [heq, Part33a.card_monicDegK_ap_dvd hm (isCoprime_one_left) hs]
  · rw [ite_eq_right hg, card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro F hF
    obtain ⟨hA,hB⟩ := mem_compactCRTLayer.mp hF
    apply hg
    simpa using dvd_sub ((gcd_dvd_right A B).trans hB) ((gcd_dvd_left A B).trans hA)

/-- Coprime base layer; its normalized mass is exactly q^(-deg A-deg B). -/
theorem card_compactCRTLayer_coprime {n : ℕ} {A B : K[X]} (h : K[X])
    (ha : A.Monic) (hb : B.Monic) (hc : IsCoprime A B)
    (hs : A.natDegree + B.natDegree ≤ n) :
    (compactCRTLayer n A B h).card = qK K ^ (n - (A.natDegree + B.natDegree)) := by
  have he : (lcm A B).natDegree = A.natDegree + B.natDegree := by
    rw [← natDegree_mul ha.ne_zero hb.ne_zero]
    apply le_antisymm
    · exact natDegree_le_of_dvd (lcm_dvd_mul A B) (mul_ne_zero ha.ne_zero hb.ne_zero)
    · exact natDegree_le_of_dvd (hc.mul_dvd (dvd_lcm_left _ _) (dvd_lcm_right _ _))
        (ne_zero_of_dvd_ne_zero (mul_ne_zero ha.ne_zero hb.ne_zero) (lcm_dvd_mul A B))
  rw [card_compactCRTLayer h ha.ne_zero hb.ne_zero (he.trans_le hs),
    ite_eq_left (((gcd_isUnit_iff A B).mpr hc).dvd : gcd A B ∣ h), he]

/-- In the two-sided truncated polynomial arbitrary real weights are allowed.
The degree budget is just i+j+2z' ≤ n and concerns only the pair of tags
being counted. This is not a CRT assertion for the full prime band. -/
theorem compactBrun_truncated_CRT {n z' : ℕ} {D M : K[X]} (h : K[X])
    (hD : D.Monic) (hM : M.Monic)
    (budget : D.natDegree + M.natDegree + 2*z' ≤ n)
    (S T : Finset K[X]) (α β : K[X] → ℝ)
    (hs : ∀ E ∈ S, E.Monic ∧ E.natDegree ≤ z')
    (ht : ∀ G ∈ T, G.Monic ∧ G.natDegree ≤ z') :
    (∑ F ∈ compactCRTLayer n D M h,
      (∑ E ∈ S, if D * E ∣ F.val then α E else 0) *
      (∑ G ∈ T, if M * G ∣ F.val + h then β G else 0)) =
      ∑ E ∈ S, ∑ G ∈ T, if gcd (D*E) (M*G) ∣ h
        then (qK K : ℝ)^(n - (lcm (D*E) (M*G)).natDegree) * (α E * β G)
        else 0 := by
  simp_rw [sum_mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro E hE
  rw [sum_comm]
  apply sum_congr rfl
  intro G hG
  obtain ⟨em,ed⟩ := hs E hE
  obtain ⟨gm,gd⟩ := ht G hG
  have hA := (hD.mul em).ne_zero
  have hB := (hM.mul gm).ne_zero
  have hd : (lcm (D*E) (M*G)).natDegree ≤ n := by
    have he := natDegree_le_of_dvd (lcm_dvd_mul (D*E) (M*G)) (mul_ne_zero hA hB)
    rw [natDegree_mul hA hB, natDegree_mul hD.ne_zero em.ne_zero,
      natDegree_mul hM.ne_zero gm.ne_zero] at he
    omega
  have heq : (compactCRTLayer n D M h).filter (fun F => D*E ∣ F.val ∧ M*G ∣ F.val+h) =
      compactCRTLayer n (D*E) (M*G) h := by
    ext F
    rw [mem_filter, mem_compactCRTLayer, mem_compactCRTLayer]
    exact ⟨And.right, fun p => ⟨⟨(dvd_mul_right D E).trans p.1,
      (dvd_mul_right M G).trans p.2⟩,p⟩⟩
  calc
    _ = ∑ _F ∈ compactCRTLayer n (D*E) (M*G) h, α E * β G := by
      rw [← heq, sum_filter]
      apply sum_congr rfl
      intro F _
      by_cases hl : D * E ∣ F.val <;> by_cases hr : M * G ∣ F.val + h <;>
        simp [hl, hr]
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_compactCRTLayer h hA hB hd]
      split <;> simp

/-- The two forbidden residue classes on the real cofactor layer.
The left condition means P divides F/D, including higher valuations of D;
the right one means P divides (F+h)/M. -/
def compactBrunHits (n : ℕ) (D M h P : K[X]) : Finset (MonicDegK K n) :=
  compactCRTLayer n (D*P) M h ∪ compactCRTLayer n D (M*P) h

/-- For a prime dividing the shift both hits coincide whenever D M is a
unit mod P. In particular, the joint hit is *not* a product of marginals. -/
theorem compactBrun_hits_equal {n : ℕ} {D M h P : K[X]} (hp : Prime P)
    (hd : ¬ P ∣ D) (hm : ¬ P ∣ M) (hh : P ∣ h) :
    compactCRTLayer n (D*P) M h = compactCRTLayer n D (M*P) h := by
  ext F
  rw [mem_compactCRTLayer, mem_compactCRTLayer]
  constructor
  · rintro ⟨hf,hg⟩
    have hpf : P ∣ F.val := (dvd_mul_left P D).trans hf
    exact ⟨(dvd_mul_right D P).trans hf,
      (hp.coprime_iff_not_dvd.mpr hm).symm.mul_dvd hg (dvd_add hpf hh)⟩
  · rintro ⟨hf,hg⟩
    have hpg : P ∣ F.val + h := (dvd_mul_left P M).trans hg
    exact ⟨(hp.coprime_iff_not_dvd.mpr hd).symm.mul_dvd hf ((dvd_add_left hh).mp hpg),
      (dvd_mul_right M P).trans hg⟩

/-- On a prime not dividing the shift the two tagged hits are disjoint. -/
theorem compactBrun_hits_disjoint {n : ℕ} {D M h P : K[X]} (hh : ¬ P ∣ h) :
    Disjoint (compactCRTLayer n (D*P) M h) (compactCRTLayer n D (M*P) h) := by
  apply disjoint_left.mpr
  intro F hF hG
  have hf : P ∣ F.val := (dvd_mul_left P D).trans (mem_compactCRTLayer.mp hF).1
  have hg : P ∣ F.val+h := (dvd_mul_left P M).trans (mem_compactCRTLayer.mp hG).2
  exact hh ((dvd_add_right hf).mp hg)

/-- Moving-target four-way Brun, branch 5: exactly one forbidden class
for P dividing D M h and two otherwise. No restriction on the multiplicity
of P in D, M or h. Only a single P is tested in this formula. -/
theorem card_compactBrunHits {n : ℕ} {D M h P : K[X]}
    (hD : D.Monic) (hM : M.Monic) (hP : P.Monic) (hp : Prime P)
    (hc : IsCoprime D M) (hu : IsCoprime (D*M) h)
    (budget : D.natDegree + M.natDegree + P.natDegree ≤ n) :
    (compactBrunHits n D M h P).card = (if P ∣ D*M*h then 1 else 2) *
      qK K ^ (n - (D.natDegree + M.natDegree + P.natDegree)) := by
  have hL (hm : ¬ P ∣ M) : (compactCRTLayer n (D*P) M h).card =
      qK K ^ (n - (D.natDegree + M.natDegree + P.natDegree)) := by
    have he : (D*P).natDegree + M.natDegree = D.natDegree + M.natDegree + P.natDegree := by
      rw [natDegree_mul hD.ne_zero hP.ne_zero, add_right_comm]
    rw [card_compactCRTLayer_coprime h (hD.mul hP) hM
      (hc.mul_left (hp.coprime_iff_not_dvd.mpr hm)) (he.trans_le budget), he]
  have hR (hd : ¬ P ∣ D) : (compactCRTLayer n D (M*P) h).card =
      qK K ^ (n - (D.natDegree + M.natDegree + P.natDegree)) := by
    have he : D.natDegree + (M*P).natDegree = D.natDegree + M.natDegree + P.natDegree := by
      rw [natDegree_mul hM.ne_zero hP.ne_zero, add_assoc]
    rw [card_compactCRTLayer_coprime h hD (hM.mul hP)
      (hc.mul_right (hp.coprime_iff_not_dvd.mpr hd).symm) (he.trans_le budget), he]
  unfold compactBrunHits
  by_cases hd : P ∣ D
  · have hm : ¬ P ∣ M := fun hm => hp.not_isUnit (hc.isUnit_of_dvd' hd hm)
    have hh : ¬ P ∣ h := fun hh => hp.not_isUnit (hu.isUnit_of_dvd' (dvd_mul_of_dvd_left hd M) hh)
    have he : compactCRTLayer n D (M*P) h = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro F hF
      obtain ⟨hf,hg⟩ := mem_compactCRTLayer.mp hF
      exact hh ((dvd_add_right (hd.trans hf)).mp ((dvd_mul_left P M).trans hg))
    rw [he, union_empty, hL hm, ite_eq_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd M) h),
      one_mul]
  by_cases hm : P ∣ M
  · have hh : ¬ P ∣ h := fun hh => hp.not_isUnit (hu.isUnit_of_dvd' (dvd_mul_of_dvd_right hm D) hh)
    have he : compactCRTLayer n (D*P) M h = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro F hF
      obtain ⟨hf,hg⟩ := mem_compactCRTLayer.mp hF
      exact hh ((dvd_add_right ((dvd_mul_left P D).trans hf)).mp (hm.trans hg))
    rw [he, empty_union, hR hd, ite_eq_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hm D) h),
      one_mul]
  by_cases hh : P ∣ h
  · rw [compactBrun_hits_equal hp hd hm hh, union_idempotent, hR hd,
      ite_eq_left (dvd_mul_of_dvd_right hh (D*M)), one_mul]
  have hne : ¬ P ∣ D*M*h := fun h0 => (hp.dvd_or_dvd h0).elim
    (fun h1 => (hp.dvd_or_dvd h1).elim hd hm) hh
  rw [card_union_of_disjoint (compactBrun_hits_disjoint hh), hL hm, hR hd, ite_eq_right hne, two_mul]

/-- Exact five-branch telescoping behind the thin diagonal. Only the fifth
branch may have its sign and unit gate discarded by positivity. -/
theorem compactBrun_telescope (D M A B : ℝ) :
    (1-D) + D*(1-M) + D*M*(1-A) + D*M*A*(1-B) + D*M*A*B = 1 := by
  ring

/-- Reassigning a nonempty tag of degree e changes *each* of the four
short-degree pairs by at least 24 u^4. The degree slack is stated as an
integer budget, not as an implicit large-n assumption. -/
theorem compactBrun_reindex_slack {i j e n u s : ℕ}
    (h₁ : i ≤ j + 6*u^4) (h₂ : j ≤ i + 6*u^4) (he : 30*u^4 ≤ e)
    (hi : 2*i + 2*s ≤ n) (hj : 2*j + 2*s ≤ n) (hs : 2*e ≤ s)
    (hei : e ≤ i) (hej : e ≤ j) :
    i-e + 24*u^4 ≤ j ∧ j-e + 24*u^4 ≤ i ∧
    j + 24*u^4 ≤ i+e ∧ i + 24*u^4 ≤ j+e ∧
    2*(i+e) + s ≤ n ∧ 2*(j+e) + s ≤ n ∧ i+j+2*e ≤ n := by
  omega

/-- Exact count of the thin seam, including the endpoints of the window.
For each i encode the allowed j as j+6u^4-i in [0,12u^4]. -/
theorem compactBrun_seam_card (S : Finset (ℕ × ℕ)) (n u : ℕ)
    (hs : ∀ p ∈ S, p.1 ≤ n ∧ p.1 ≤ p.2 + 6*u^4 ∧ p.2 ≤ p.1 + 6*u^4) :
    S.card ≤ (n+1) * (12*u^4+1) := by
  let f : ℕ × ℕ → ℕ × ℕ := fun p => (p.1,p.2+6*u^4-p.1)
  have hle : S.card ≤ ((range (n+1)) ×ˢ range (12*u^4+1)).card := by
    apply card_le_card_of_injOn f
    · intro p hp
      obtain ⟨hn,h₁,h₂⟩ := hs p hp
      simp only [mem_coe, mem_product, mem_range, f]
      omega
    · intro p hp r hr hh
      obtain ⟨_,h₁,_⟩ := hs p hp
      obtain ⟨_,h₂,_⟩ := hs r hr
      have eq₁ := congrArg Prod.fst hh
      change p.1 = r.1 at eq₁
      have eq₂ : p.2+6*u^4-p.1 = r.2+6*u^4-r.1 := congrArg Prod.snd hh
      exact Prod.ext eq₁ (by omega)
  simpa only [card_product, card_range] using hle

/-- The seam geometry turns a bound for a single cell into the correct
total exponent. The cell bound itself is an explicit hypothesis. -/
theorem compactBrun_seam_sum (S : Finset (ℕ × ℕ)) {n u : ℕ}
    (hn : 1 ≤ n) (hu : 1 ≤ u)
    (hs : ∀ p ∈ S, p.1 ≤ n ∧ p.1 ≤ p.2 + 6*u^4 ∧ p.2 ≤ p.1 + 6*u^4)
    (f : ℕ × ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ p ∈ S, |f p| ≤ C * (u:ℝ)^28 / (n:ℝ)^4) :
    (∑ p ∈ S, |f p|) ≤ 26 * C * (u:ℝ)^32 / (n:ℝ)^3 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hu4 : 1 ≤ u^4 := Nat.one_le_pow 4 u hu
  have hcard : (S.card : ℝ) ≤ (2*(n:ℝ)) * (13*(u:ℝ)^4) := by
    exact_mod_cast (compactBrun_seam_card S n u hs).trans
      (Nat.mul_le_mul (show n+1 ≤ 2*n by omega) (show 12*u^4+1 ≤ 13*u^4 by omega))
  calc
    _ ≤ ∑ _p ∈ S, C * (u:ℝ)^28 / (n:ℝ)^4 := sum_le_sum hf
    _ = S.card * (C * (u:ℝ)^28 / (n:ℝ)^4) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 2*n * (13*(u:ℝ)^4) * (C * (u:ℝ)^28 / (n:ℝ)^4) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by field_simp; ring

section BrunTail
variable {ι : Type*} [DecidableEq ι]

/-- Local signed weights: a and b for a single hit; c for both hits.
In the moving-target model c can be as large as the marginal 1/|P|. -/
def compactBrunJoint (I : Finset ι) (a b c : ι → ℝ) (S T : Finset ι) : ℝ :=
  ∏ p ∈ I, if p ∈ S then (if p ∈ T then c p else a p)
    else (if p ∈ T then b p else 1)

private theorem compactBrun_select_prod (I : Finset ι) (a b : ι → ℝ) :
    (∑ S ∈ I.powerset, ∏ p ∈ I, if p ∈ S then a p else b p) =
      ∏ p ∈ I, (a p + b p) := by
  rw [prod_add]
  apply sum_congr rfl
  intro S hs
  have hsub := mem_powerset.mp hs
  have he : I.filter (fun p => p ∉ S) = I \ S := by ext; simp
  rw [prod_ite, filter_mem_eq_inter, inter_eq_right.mpr hsub, he]

/-- Generating product of the complete *model*. This identity does not
invoke independence of polynomial congruences outside the CRT range. -/
theorem compactBrun_full_model (I : Finset ι) (a b c : ι → ℝ) :
    (∑ S ∈ I.powerset, ∑ T ∈ I.powerset, compactBrunJoint I a b c S T) =
      ∏ p ∈ I, (c p + a p + (b p + 1)) := by
  rw [← compactBrun_select_prod I (fun p => c p + a p) (fun p => b p + 1)]
  apply sum_congr rfl
  intro S _
  let f := fun p => if p ∈ S then c p else b p
  let g := fun p => if p ∈ S then a p else (1:ℝ)
  calc
    _ = ∑ T ∈ I.powerset, ∏ p ∈ I, if p ∈ T then f p else g p := by
      apply sum_congr rfl
      intro T _
      apply prod_congr rfl
      intro p _
      by_cases hs : p ∈ S <;> by_cases ht : p ∈ T <;> simp [hs, ht, f, g]
    _ = _ := by
      rw [compactBrun_select_prod]
      apply prod_congr rfl
      intro p _
      by_cases hs : p ∈ S <;> simp [hs, f, g]

private theorem compactBrun_rankin_left (I : Finset ι) (a b c : ι → ℝ)
    {ℓ : ι → ℝ} (hb : ∀ p ∈ I, |a p| ≤ ℓ p ∧ |b p| ≤ ℓ p ∧ |c p| ≤ ℓ p) :
    (∑ S ∈ I.powerset, ∑ T ∈ I.powerset,
      (16:ℝ)^S.card * |compactBrunJoint I a b c S T|) ≤
      Real.exp (33 * ∑ p ∈ I, ℓ p) := by
  let a' := fun p => 16 * |a p|
  let b' := fun p => |b p|
  let c' := fun p => 16 * |c p|
  calc
    _ = ∑ S ∈ I.powerset, ∑ T ∈ I.powerset, compactBrunJoint I a' b' c' S T := by
      apply sum_congr rfl
      intro S hs
      apply sum_congr rfl
      intro T _
      have hr : (16:ℝ)^S.card = ∏ p ∈ I, if p ∈ S then (16:ℝ) else 1 := by
        rw [prod_ite_mem I S (fun _ => (16:ℝ)), inter_eq_right.mpr (mem_powerset.mp hs),
          prod_const]
      unfold compactBrunJoint
      rw [hr, abs_prod, ← prod_mul_distrib]
      apply prod_congr rfl
      intro p _
      by_cases hs' : p ∈ S <;> by_cases ht : p ∈ T <;> simp [hs', ht, a', b', c']
    _ ≤ _ := by
      rw [compactBrun_full_model, mul_sum, Real.exp_sum]
      refine prod_le_prod₀ (fun p _ => ?_) (fun p hp => ?_)
      · dsimp [a', b', c']
        positivity
      · obtain ⟨ha,hb',hc⟩ := hb p hp
        dsimp [a',b',c']
        linarith only [ha, hb', hc, Real.add_one_le_exp (33 * ℓ p)]

private theorem compactBrun_rankin_right (I : Finset ι) (a b c : ι → ℝ)
    {ℓ : ι → ℝ} (hb : ∀ p ∈ I, |a p| ≤ ℓ p ∧ |b p| ≤ ℓ p ∧ |c p| ≤ ℓ p) :
    (∑ S ∈ I.powerset, ∑ T ∈ I.powerset,
      (16:ℝ)^T.card * |compactBrunJoint I a b c S T|) ≤
      Real.exp (33 * ∑ p ∈ I, ℓ p) := by
  rw [sum_comm]
  apply le_trans _ (compactBrun_rankin_left I b a c
    (ℓ := ℓ) (fun p hp => ⟨(hb p hp).2.1,(hb p hp).1,(hb p hp).2.2⟩))
  apply le_of_eq
  apply sum_congr rfl
  intro T _
  apply sum_congr rfl
  intro S _
  have he : compactBrunJoint I a b c S T = compactBrunJoint I b a c T S := by
    apply prod_congr rfl
    intro p _
    by_cases hs : p ∈ S <;> by_cases ht : p ∈ T <;> simp [hs, ht]
  rw [he]

/-- Truncate the number of distinct tags separately on the two sides. -/
def compactBrunTrunc (I : Finset ι) (R : ℕ) (a b c : ι → ℝ) : ℝ :=
  ∑ S ∈ I.powerset, ∑ T ∈ I.powerset,
    if S.card ≤ R ∧ T.card ≤ R then compactBrunJoint I a b c S T else 0

/-- Two-sided Bonferroni tail by one Rankin evaluation at 16 in each
coordinate. The coefficient 33 = 16+1+16 explicitly pays for coincident
hits on primes dividing the shift rather than setting them to zero. -/
theorem compactBrun_rankin_tail (I : Finset ι) (R : ℕ) (a b c : ι → ℝ)
    {ℓ : ι → ℝ} (hb : ∀ p ∈ I, |a p| ≤ ℓ p ∧ |b p| ≤ ℓ p ∧ |c p| ≤ ℓ p) :
    (16:ℝ)^R * |compactBrunTrunc I R a b c -
      ∏ p ∈ I, (c p + a p + (b p + 1))| ≤
        2 * Real.exp (33 * ∑ p ∈ I, ℓ p) := by
  rw [← compactBrun_full_model]
  let J := compactBrunJoint I a b c
  let E := fun S T => (if S.card ≤ R ∧ T.card ≤ R then J S T else 0) - J S T
  have he : compactBrunTrunc I R a b c -
      (∑ S ∈ I.powerset, ∑ T ∈ I.powerset, J S T) =
      (∑ S ∈ I.powerset, ∑ T ∈ I.powerset, E S T) := by
    simp only [compactBrunTrunc, E, J, sum_sub_distrib]
  rw [he]
  have hp : 0 ≤ (16:ℝ)^R := by positivity
  calc
    _ ≤ (16:ℝ)^R * ∑ S ∈ I.powerset, ∑ T ∈ I.powerset, |E S T| :=
      mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
        (sum_le_sum (fun _ _ => abs_sum_le_sum_abs _ _))) hp
    _ ≤ ∑ S ∈ I.powerset, ∑ T ∈ I.powerset,
        ((16:ℝ)^S.card * |J S T| + (16:ℝ)^T.card * |J S T|) := by
      simp_rw [mul_sum]
      apply sum_le_sum
      intro S _
      apply sum_le_sum
      intro T _
      by_cases h : S.card ≤ R ∧ T.card ≤ R
      · simp only [E, ite_eq_left h, sub_self, abs_zero, mul_zero]
        positivity
      · simp only [E, ite_eq_right h, zero_sub, abs_neg]
        rw [← add_mul]
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        rcases le_total S.card R with hS | hS
        · exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 16)
            (show R ≤ T.card by omega)).trans (le_add_of_nonneg_left (by positivity))
        · exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 16) hS).trans
            (le_add_of_nonneg_right (by positivity))
    _ ≤ _ := by
      simp only [sum_add_distrib, two_mul]
      exact add_le_add (compactBrun_rankin_left I a b c hb) (compactBrun_rankin_right I a b c hb)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
/-- The S68 ceiling u ≥ log₂(n) suffices: 16^(24u) ≥ n^96 while
the Rankin product costs at most e^33 n^33. No Stirling bound is needed. -/
theorem compactBrun_tail_pow63 (I : Finset ι) (a b c : ι → ℝ)
    {ℓ : ι → ℝ} (hb : ∀ p ∈ I, |a p| ≤ ℓ p ∧ |b p| ≤ ℓ p ∧ |c p| ≤ ℓ p)
    {n u : ℕ} (hn : 1 ≤ n) (hu : n ≤ 2^u)
    (hm : ∑ p ∈ I, ℓ p ≤ Real.log (n:ℝ) + 1) :
    |compactBrunTrunc I (24*u) a b c - ∏ p ∈ I, (c p + a p + (b p + 1))| ≤
      2 * Real.exp 33 / (n:ℝ)^63 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : (n:ℝ)^96 ≤ (16:ℝ)^(24*u) := by
    calc
      _ ≤ ((2:ℝ)^u)^96 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hu) _
      _ = _ := by
        rw [show (16:ℝ) = 2^4 by norm_num, ← pow_mul, ← pow_mul, show u*96 = 4*(24*u) by omega]
  have he : Real.exp (33 * ∑ p ∈ I, ℓ p) ≤ (n:ℝ)^33 * Real.exp 33 := by
    calc
      _ ≤ Real.exp (33 * Real.log (n:ℝ) + 33) :=
        Real.exp_le_exp.mpr (by linarith only [hm])
      _ = _ := by
        rw [Real.exp_add, show (33:ℝ) = ((33:ℕ):ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hn']
  refine (le_div_iff₀ (pow_pos hn' 63)).mpr ?_
  refine (mul_le_mul_iff_left₀ (pow_pos hn' 33)).mp ?_
  rw [mul_assoc, ← pow_add, show 63 + 33 = 96 by decide, mul_comm _ ((n:ℝ)^96)]
  calc
    _ ≤ (16:ℝ)^(24*u) * |compactBrunTrunc I (24*u) a b c -
        ∏ p ∈ I, (c p + a p + (b p + 1))| := mul_le_mul_of_nonneg_right hr (abs_nonneg _)
    _ ≤ 2 * Real.exp (33 * ∑ p ∈ I, ℓ p) := compactBrun_rankin_tail I _ a b c hb
    _ ≤ 2 * ((n:ℝ)^33 * Real.exp 33) := by linarith only [he]
    _ = _ := by ac_rfl

end BrunTail

def compactBrunNorm (p : K[X]) : ℝ := 1 / (qK K : ℝ)^p.natDegree

/-- A uniform upper bound valid for *any* sub-band of irreducibles. -/
theorem compactBrun_band_mass [CharP K 2] (I : Finset K[X]) {n : ℕ}
    (hn : 1 ≤ n) (hI : I ⊆ smoothPrimesK K n) :
    ∑ p ∈ I, compactBrunNorm p ≤ Real.log (n:ℝ) + 1 := by
  have hq : (0:ℝ) < qK K := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  calc
    _ ≤ ∑ p ∈ smoothPrimesK K n, compactBrunNorm p :=
      sum_le_sum_of_subset_of_nonneg hI (fun p _ _ => by unfold compactBrunNorm; positivity)
    _ = ∑ d ∈ Icc 1 n, ∑ p ∈ monicIrredFinsetK K d, compactBrunNorm p := by
      unfold smoothPrimesK
      exact sum_biUnion (fun _ _ _ _ hne => by
        rw [Function.onFun, disjoint_left]
        intro p h₁ h₂
        exact hne ((mem_monicIrredFinsetK_iff.mp h₁).2.2.symm.trans
          (mem_monicIrredFinsetK_iff.mp h₂).2.2))
    _ ≤ ∑ d ∈ Icc 1 n, (1:ℝ) / d := by
      apply sum_le_sum
      intro d hd
      have hpos := (mem_Icc.mp hd).1
      have hd' : (0:ℝ) < d := by exact_mod_cast hpos
      have hup : (d:ℝ) * Iq K d ≤ (qK K : ℝ)^d := by exact_mod_cast Iq_upper_bound (K := K) hpos
      have he (p : K[X]) (hp : p ∈ monicIrredFinsetK K d) :
          compactBrunNorm p = 1 / (qK K : ℝ)^d := by
        rw [compactBrunNorm, (mem_monicIrredFinsetK_iff.mp hp).2.2]
      rw [sum_congr rfl he, sum_const, nsmul_eq_mul]
      change (Iq K d : ℝ) * (1 / (qK K : ℝ)^d) ≤ 1 / d
      field_simp
      linarith only [hup]
    _ ≤ _ := by simpa using Part32c.sum_inv_Icc_le_log le_rfl hn

/-- Single-side signed marginal: the other outer divisor forbids this hit. -/
def compactBrunSingle (A p : K[X]) : ℝ := if p ∣ A then 0 else -compactBrunNorm p

/-- For the double hit, coincident bad classes contribute the full marginal. -/
def compactBrunBoth (h p : K[X]) : ℝ := if p ∣ h then compactBrunNorm p else 0

theorem compactBrun_local_factor {D M h p : K[X]} (hp : Prime p)
    (hc : IsCoprime D M) (hu : IsCoprime (D*M) h) :
    compactBrunBoth h p + compactBrunSingle M p + (compactBrunSingle D p + 1) =
      1 - (if p ∣ D*M*h then 1 else 2) * compactBrunNorm p := by
  have hd : p ∣ D * M * h ↔ (p ∣ D ∨ p ∣ M) ∨ p ∣ h := by rw [hp.dvd_mul, hp.dvd_mul]
  unfold compactBrunBoth compactBrunSingle
  by_cases hD : p ∣ D
  · have hM : ¬ p ∣ M := fun hM => hp.not_isUnit (hc.isUnit_of_dvd' hD hM)
    have hh : ¬ p ∣ h := fun hh => hp.not_isUnit (hu.isUnit_of_dvd' (dvd_mul_of_dvd_left hD M) hh)
    simp [hd,hD,hM,hh]; ring
  by_cases hM : p ∣ M
  · have hh : ¬ p ∣ h := fun hh => hp.not_isUnit (hu.isUnit_of_dvd' (dvd_mul_of_dvd_right hM D) hh)
    simp [hd,hD,hM,hh]; ring
  by_cases hh : p ∣ h <;> simp [hd,hD,hM,hh] <;> ring

/-- Branch-5 truncation versus the correct moving-shift Euler product.
The model has *no* dependence on a bound for the degree of h. -/
theorem compactBrun_model_tail [CharP K 2] {D M h : K[X]}
    (hc : IsCoprime D M) (hu : IsCoprime (D*M) h)
    (I : Finset K[X]) {n u : ℕ} (hn : 1 ≤ n) (hut : n ≤ 2^u)
    (hI : I ⊆ smoothPrimesK K n) :
    |compactBrunTrunc I (24*u) (compactBrunSingle M) (compactBrunSingle D)
        (compactBrunBoth h) -
      ∏ p ∈ I, (1 - (if p ∣ D*M*h then 1 else 2) * compactBrunNorm p)| ≤
        2 * Real.exp 33 / (n:ℝ)^63 := by
  have he (p : K[X]) (hp : p ∈ I) :
      compactBrunBoth h p + compactBrunSingle M p + (compactBrunSingle D p + 1) =
        1 - (if p ∣ D*M*h then 1 else 2) * compactBrunNorm p :=
    compactBrun_local_factor
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp (mem_smoothPrimesK_iff.mp (hI hp)).2.1)
      hc hu
  rw [← prod_congr rfl he]
  refine compactBrun_tail_pow63 I _ _ _ ?_ hn hut (compactBrun_band_mass I hn hI)
  intro p _
  have hb : 0 ≤ compactBrunNorm p := by unfold compactBrunNorm; positivity
  unfold compactBrunSingle compactBrunBoth
  split_ifs <;> simp [abs_of_nonneg hb, hb]

/-- The actual compatibility test on a pair of selected prime sets. -/
def compactBrunCompatible (D M h : K[X]) (S T : Finset K[X]) : Prop :=
  (∀ p ∈ S, ¬ p ∣ M) ∧ (∀ p ∈ T, ¬ p ∣ D) ∧ (∀ p ∈ S ∩ T, p ∣ h)

private theorem compactBrunJoint_zero {I S T : Finset K[X]} {D M h : K[X]}
    (hs : S ⊆ I) (ht : T ⊆ I)
    (hp : ∀ p ∈ I, Prime p) (hu : IsCoprime (D*M) h)
    (hbad : ¬ compactBrunCompatible D M h S T) :
    compactBrunJoint I (compactBrunSingle M) (compactBrunSingle D) (compactBrunBoth h) S T = 0 := by
  by_contra hne
  have hn (p : K[X]) (hi : p ∈ I) :
      (if p ∈ S then (if p ∈ T then compactBrunBoth h p else compactBrunSingle M p)
        else (if p ∈ T then compactBrunSingle D p else 1)) ≠ 0 :=
    fun he => hne (prod_eq_zero hi he)
  apply hbad
  refine ⟨?_,?_,?_⟩
  · intro p hS hm
    have hh : ¬ p ∣ h := fun hd =>
      (hp p (hs hS)).not_isUnit (hu.isUnit_of_dvd' (dvd_mul_of_dvd_right hm D) hd)
    apply hn p (hs hS)
    simp [hS,compactBrunBoth,compactBrunSingle,hm,hh]
  · intro p hT hd
    have hh : ¬ p ∣ h := fun he =>
      (hp p (ht hT)).not_isUnit (hu.isUnit_of_dvd' (dvd_mul_of_dvd_left hd M) he)
    apply hn p (ht hT)
    simp [hT,compactBrunBoth,compactBrunSingle,hd,hh]
  · intro p hST
    obtain ⟨hS,hT⟩ := mem_inter.mp hST
    by_contra hh
    apply hn p (hs hS)
    simp [hS,hT,compactBrunBoth,hh]

private theorem compactBrunJoint_eval {I S T : Finset K[X]} {D M h : K[X]}
    (hs : S ⊆ I) (ht : T ⊆ I)
    (hok : compactBrunCompatible D M h S T) :
    compactBrunJoint I (compactBrunSingle M) (compactBrunSingle D) (compactBrunBoth h) S T =
      (-1:ℝ)^S.card * (-1:ℝ)^T.card *
        (1 / (qK K : ℝ)^(∑ p ∈ S ∪ T, p.natDegree)) := by
  calc
    _ = ∏ p ∈ I, ((if p ∈ S then (-1:ℝ) else 1) * (if p ∈ T then (-1:ℝ) else 1) *
        (if p ∈ S ∪ T then compactBrunNorm p else 1)) := by
      apply prod_congr rfl
      intro p _
      by_cases hS : p ∈ S
      · by_cases hT : p ∈ T
        · have hh := hok.2.2 p (mem_inter.mpr ⟨hS,hT⟩)
          simp [hS,hT,compactBrunBoth,hh]
        · simp [hS,hT,compactBrunSingle,hok.1 p hS]
      · by_cases hT : p ∈ T
        · simp [hS,hT,compactBrunSingle,hok.2.1 p hT]
        · simp [hS,hT]
    _ = _ := by
      rw [prod_mul_distrib, prod_mul_distrib,
        prod_ite_mem I S (fun _ => (-1:ℝ)), prod_ite_mem I T (fun _ => (-1:ℝ)),
        prod_ite_mem I (S ∪ T) compactBrunNorm, inter_eq_right.mpr hs, inter_eq_right.mpr ht,
        inter_eq_right.mpr (union_subset hs ht), prod_const, prod_const]
      simp only [compactBrunNorm, prod_div_distrib, prod_const_one, prod_pow_eq_pow_sum]

private theorem compactBrun_layer_empty {I S T : Finset K[X]} {D M h : K[X]} {n : ℕ}
    (hs : S ⊆ I) (ht : T ⊆ I)
    (hp : ∀ p ∈ I, Prime p) (hu : IsCoprime (D*M) h)
    (hbad : ¬ compactBrunCompatible D M h S T) :
    compactCRTLayer n (D * ∏ p ∈ S, p) (M * ∏ p ∈ T, p) h = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro F hF
  obtain ⟨hl,hr⟩ := mem_compactCRTLayer.mp hF
  have hl' (p) (hm : p ∈ S) : p ∣ F.val :=
    (dvd_mul_of_dvd_right (dvd_prod_of_mem (fun p => p) hm) D).trans hl
  have hr' (p) (hm : p ∈ T) : p ∣ F.val+h :=
    (dvd_mul_of_dvd_right (dvd_prod_of_mem (fun p => p) hm) M).trans hr
  apply hbad
  refine ⟨?_,?_,?_⟩
  · intro p hS hm
    have hg := (hm.trans (dvd_mul_right _ _)).trans hr
    exact (hp p (hs hS)).not_isUnit
      (hu.isUnit_of_dvd' (dvd_mul_of_dvd_right hm D) ((dvd_add_right (hl' p hS)).mp hg))
  · intro p hT hd
    have hf := (hd.trans (dvd_mul_right _ _)).trans hl
    exact (hp p (ht hT)).not_isUnit
      (hu.isUnit_of_dvd' (dvd_mul_of_dvd_left hd M) ((dvd_add_right hf).mp (hr' p hT)))
  · intro p hST
    obtain ⟨hS,hT⟩ := mem_inter.mp hST
    exact (dvd_add_right (hl' p hS)).mp (hr' p hT)

/-- For compatible tags all common marked primes divide h. Therefore
a shared selection need be imposed only on the left. This remains true
when a tag on just one side already divides that side's outer divisor. -/
private theorem compactBrun_layer_erase {I S T : Finset K[X]} {D M h : K[X]} {n : ℕ}
    (hs : S ⊆ I) (ht : T ⊆ I)
    (hm : ∀ p ∈ I, p.Monic) (hp : ∀ p ∈ I, Prime p)
    (hok : compactBrunCompatible D M h S T) :
    compactCRTLayer n (D * ∏ p ∈ S, p) (M * ∏ p ∈ T, p) h =
      compactCRTLayer n (D * ∏ p ∈ S, p) (M * ∏ p ∈ T \ S, p) h := by
  have hmon (p) (h : p ∈ T ∩ S) := hm p (ht (mem_inter.mp h).1)
  have hpr (p) (h : p ∈ T ∩ S) := hp p (ht (mem_inter.mp h).1)
  have hde : M * (∏ p ∈ T, p) = (∏ p ∈ T ∩ S, p) * (M * ∏ p ∈ T \ S, p) := by
    rw [← prod_inter_mul_prod_sdiff T S (fun p => p)]
    ac_rfl
  rw [hde]
  ext F
  rw [mem_compactCRTLayer,mem_compactCRTLayer]
  constructor
  · exact fun hx => ⟨hx.1, (dvd_mul_left _ _).trans hx.2⟩
  rintro ⟨hf,hg⟩
  refine ⟨hf, IsCoprime.mul_dvd ?_ ?_ hg⟩
  · apply IsCoprime.prod_left
    intro p hTS
    obtain ⟨hT,hS⟩ := mem_inter.mp hTS
    have hx := hpr p hTS
    apply (hx.coprime_iff_not_dvd.mpr (hok.1 p hS)).mul_right
    apply IsCoprime.prod_right
    intro r hr
    obtain ⟨hrT,hrS⟩ := mem_sdiff.mp hr
    apply hx.coprime_iff_not_dvd.mpr
    intro hpr'
    have he := monic_prime_dvd_prime_eq (hm p (hs hS)) (hm r (ht hrT)) hx (hp r (ht hrT)) hpr'
    exact hrS (he ▸ hS)
  · refine (prod_monic_primes_dvd_iff_K hmon hpr _).mpr ?_
    intro p hTS
    obtain ⟨hT,hS⟩ := mem_inter.mp hTS
    exact dvd_add ((dvd_mul_of_dvd_right (dvd_prod_of_mem (fun p => p) hS) D).trans hf)
      (hok.2.2 p (mem_inter.mpr ⟨hS,hT⟩))

private theorem compactBrun_layer_card {I S T : Finset K[X]} {D M h : K[X]} {n : ℕ}
    (hD : D.Monic) (hM : M.Monic) (hc : IsCoprime D M)
    (hs : S ⊆ I) (ht : T ⊆ I)
    (hm : ∀ p ∈ I, p.Monic) (hp : ∀ p ∈ I, Prime p)
    (hok : compactBrunCompatible D M h S T)
    (hdeg : D.natDegree + M.natDegree + (∑ p ∈ S ∪ T, p.natDegree) ≤ n) :
    (compactCRTLayer n (D * ∏ p ∈ S, p) (M * ∏ p ∈ T, p) h).card =
      qK K ^ (n - (D.natDegree + M.natDegree + (∑ p ∈ S ∪ T, p.natDegree))) := by
  rw [compactBrun_layer_erase hs ht hm hp hok]
  have hsm (p) (h : p ∈ S) := hm p (hs h)
  have htm (p) (h : p ∈ T \ S) := hm p (ht (mem_sdiff.mp h).1)
  have hS := monic_prod_of_monic S (fun p => p) hsm
  have hT := monic_prod_of_monic (T \ S) (fun p => p) htm
  have hc' : IsCoprime (D * ∏ p ∈ S, p) (M * ∏ p ∈ T \ S, p) := by
    apply IsCoprime.mul_left
    · apply hc.mul_right
      apply IsCoprime.prod_right
      intro p hpt
      have hT' := (mem_sdiff.mp hpt).1
      exact ((hp p (ht hT')).coprime_iff_not_dvd.mpr (hok.2.1 p hT')).symm
    apply IsCoprime.prod_left
    intro p hps
    have hpr := hp p (hs hps)
    apply (hpr.coprime_iff_not_dvd.mpr (hok.1 p hps)).mul_right
    apply IsCoprime.prod_right
    intro r hr
    obtain ⟨hrT,hrS⟩ := mem_sdiff.mp hr
    apply hpr.coprime_iff_not_dvd.mpr
    intro hdiv
    have he := monic_prime_dvd_prime_eq (hsm p hps) (htm r hr) hpr (hp r (ht hrT)) hdiv
    exact hrS (he ▸ hps)
  have he : (D * ∏ p ∈ S, p).natDegree + (M * ∏ p ∈ T \ S, p).natDegree =
      D.natDegree + M.natDegree + (∑ p ∈ S ∪ T, p.natDegree) := by
    rw [natDegree_mul hD.ne_zero hS.ne_zero, natDegree_mul hM.ne_zero hT.ne_zero,
      natDegree_prod_of_monic S (fun p => p) hsm,
      natDegree_prod_of_monic (T \ S) (fun p => p) htm,
      ← union_sdiff_self_eq_union (s := S) (t := T), sum_union disjoint_sdiff]
    ac_rfl
  rw [card_compactCRTLayer_coprime h (hD.mul hS) (hM.mul hT) hc' (he.trans_le hdeg), he]

/-- A single signed monomial of the two-sided truncated sieve, evaluated on
the real monic layer and identified with its local model. -/
theorem compactBrun_monomial {I S T : Finset K[X]} {D M h : K[X]} {n : ℕ}
    (hD : D.Monic) (hM : M.Monic) (hc : IsCoprime D M) (hu : IsCoprime (D*M) h)
    (hs : S ⊆ I) (ht : T ⊆ I)
    (hm : ∀ p ∈ I, p.Monic) (hp : ∀ p ∈ I, Prime p)
    (hdeg : D.natDegree + M.natDegree + (∑ p ∈ S ∪ T, p.natDegree) ≤ n) :
    ((compactCRTLayer n (D * ∏ p ∈ S, p) (M * ∏ p ∈ T, p) h).card : ℝ) *
      ((-1:ℝ)^S.card * (-1:ℝ)^T.card) =
      (compactCRTLayer n D M h).card *
        compactBrunJoint I (compactBrunSingle M) (compactBrunSingle D) (compactBrunBoth h) S T := by
  by_cases hok : compactBrunCompatible D M h S T
  · rw [compactBrunJoint_eval hs ht hok, compactBrun_layer_card hD hM hc hs ht hm hp hok hdeg,
      card_compactCRTLayer_coprime h hD hM hc (by omega)]
    push_cast
    let d := D.natDegree + M.natDegree
    let k := ∑ p ∈ S ∪ T, p.natDegree
    have he : (qK K:ℝ)^(n - d) = (qK K:ℝ)^(n - (d+k)) * (qK K:ℝ)^k := by
      rw [← pow_add, show n - (d+k) + k = n - d by dsimp [d,k]; omega]
    rw [he]
    have hq : (0:ℝ) < qK K := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
    dsimp [d,k]
    field_simp
  · rw [compactBrunJoint_zero hs ht hp hu hok, compactBrun_layer_empty hs ht hp hu hok]
    simp

/-- Truncated Brun weight on a cofactor: the outer divisor D is tested
inside each divisibility condition, so no division or choice is involved. -/
def compactBrunWeight (I : Finset K[X]) (R : ℕ) (D F : K[X]) : ℝ :=
  ∑ S ∈ I.powerset, if S.card ≤ R ∧ (D * ∏ p ∈ S, p) ∣ F then (-1:ℝ)^S.card else 0

/-- Exact bridge between both actual truncated weights and the finite model.
Each selected prime has degree at most z. Crucially the budget need only
cover the union of two selections of at most R primes each. -/
theorem compactBrun_layer_model {D M h : K[X]} {n z R : ℕ} (I : Finset K[X])
    (hD : D.Monic) (hM : M.Monic) (hc : IsCoprime D M) (hu : IsCoprime (D*M) h)
    (hI : I ⊆ smoothPrimesK K z)
    (budget : D.natDegree + M.natDegree + 2*(R*z) ≤ n) :
    (∑ F ∈ compactCRTLayer n D M h,
        compactBrunWeight I R D F.val * compactBrunWeight I R M (F.val+h)) =
      (compactCRTLayer n D M h).card *
        compactBrunTrunc I R (compactBrunSingle M) (compactBrunSingle D) (compactBrunBoth h) := by
  have hm (p) (hp : p ∈ I) := (mem_smoothPrimesK_iff.mp (hI hp)).1
  have hp (p) (hi : p ∈ I) := UniqueFactorizationMonoid.irreducible_iff_prime.mp
    (mem_smoothPrimesK_iff.mp (hI hi)).2.1
  unfold compactBrunWeight compactBrunTrunc
  simp_rw [sum_mul_sum]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro S hS
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro T hT
  have hs := mem_powerset.mp hS
  have ht := mem_powerset.mp hT
  by_cases hsc : S.card ≤ R
  · by_cases htc : T.card ≤ R
    · have hdeg : D.natDegree + M.natDegree + (∑ p ∈ S ∪ T, p.natDegree) ≤ n := by
        have hw : (∑ p ∈ S ∪ T, p.natDegree) ≤ 2*(R*z) := by
          calc
            _ ≤ ∑ _p ∈ S ∪ T, z := sum_le_sum (fun _ hst =>
                (mem_smoothPrimesK_iff.mp (hI (union_subset hs ht hst))).2.2)
            _ = (S ∪ T).card * z := by rw [sum_const, smul_eq_mul]
            _ ≤ (2*R)*z := Nat.mul_le_mul_right z ((card_union_le _ _).trans (by omega))
            _ = _ := mul_assoc _ _ _
        omega
      rw [ite_eq_left (And.intro hsc htc), ← compactBrun_monomial hD hM hc hu hs ht hm hp hdeg]
      let A := D * ∏ p ∈ S, p
      let B := M * ∏ p ∈ T, p
      have he : (compactCRTLayer n D M h).filter (fun F => A ∣ F.val ∧ B ∣ F.val + h) =
          compactCRTLayer n A B h := by
        ext F
        rw [mem_filter, mem_compactCRTLayer, mem_compactCRTLayer]
        exact ⟨And.right, fun a => ⟨⟨(dvd_mul_right D _).trans a.1, (dvd_mul_right M _).trans a.2⟩,a⟩⟩
      rw [← nsmul_eq_mul, ← sum_const, ← he, sum_filter]
      apply sum_congr rfl
      intro F _
      dsimp only [A,B]
      by_cases hd : (D * ∏ p ∈ S, p) ∣ F.val <;>
        by_cases hg : (M * ∏ p ∈ T, p) ∣ F.val+h <;> simp [hsc,htc,hd,hg]
    · simp [htc]
  · simp [hsc]

/-- Quantitative two-sided Brun approximation on the actual monic layer.
It includes the moving-target overlap and needs no distribution hypothesis.
The outer D,M are fixed here; their own Brun weights have not yet been summed. -/
theorem compactBrun_actual_tail [CharP K 2] {D M h : K[X]} {n u z : ℕ} (I : Finset K[X])
    (hD : D.Monic) (hM : M.Monic) (hc : IsCoprime D M) (hu : IsCoprime (D*M) h)
    (hn : 1 ≤ n) (hut : n ≤ 2^u) (hz : z ≤ n) (hI : I ⊆ smoothPrimesK K z)
    (budget : D.natDegree + M.natDegree + 2*((24*u)*z) ≤ n) :
    |(∑ F ∈ compactCRTLayer n D M h,
        compactBrunWeight I (24*u) D F.val * compactBrunWeight I (24*u) M (F.val+h)) -
      (compactCRTLayer n D M h).card *
        ∏ p ∈ I, (1 - (if p ∣ D*M*h then 1 else 2) * compactBrunNorm p)| ≤
      (compactCRTLayer n D M h).card * (2 * Real.exp 33 / (n:ℝ)^63) := by
  have hi : I ⊆ smoothPrimesK K n := by
    intro p hp
    obtain ⟨hm,hir,hd⟩ := mem_smoothPrimesK_iff.mp (hI hp)
    exact mem_smoothPrimesK_iff.mpr ⟨hm,hir,hd.trans hz⟩
  rw [compactBrun_layer_model I hD hM hc hu hI budget, ← mul_sub, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (compactBrun_model_tail hc hu I hn hut hi) (Nat.cast_nonneg _)

end
end SuperPolyChar2.Part63
