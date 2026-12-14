import SuperPolyChar2.Part63CompactBrunMass
import SuperPolyChar2.Part63S94CompactDominance

/-! S94 §5: exact tag migration across complementary monic divisors.
   The square obstruction is local to the sieve band, not an assumption
   that either of the original polynomials is squarefree. -/
namespace SuperPolyChar2.Part63
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A Part46f Part46h1
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]

def compactBrunDivs (i : ℕ) (F : K[X]) : Finset K[X] :=
  (monics K i).filter (fun D => D ∣ F)

@[simp] theorem mem_compactBrunDivs {i : ℕ} {D F : K[X]} :
    D ∈ compactBrunDivs i F ↔ D.Monic ∧ D.natDegree = i ∧ D ∣ F := by
  rw [compactBrunDivs, mem_filter, mem_monic_layer]
  exact and_assoc

omit [Fintype K] in
theorem compactBrun_quotient {F D : K[X]} (hF : F.Monic)
    (hD : D.Monic) (hd : D ∣ F) :
    (F /ₘ D).Monic ∧ D * (F /ₘ D) = F ∧
      D.natDegree + (F /ₘ D).natDegree = F.natDegree := by
  obtain ⟨A,rfl⟩ := hd
  rw [mul_divByMonic_cancel_left _ hD]
  have hm := Monic.of_mul_monic_left hD hF
  exact ⟨hm,rfl,(hD.natDegree_mul hm).symm⟩

omit [Fintype K] in
theorem compactBrun_product_quotient {E D C : K[X]} (hE : E.Monic) (hD : D.Monic) :
    D * (E*C) /ₘ (E*D) = C := by
  rw [show D*(E*C) = (E*D)*C by ring, mul_divByMonic_cancel_left _ (hE.mul hD)]

/-- Complement map between monic divisor layers, including both end degrees. -/
theorem compactBrun_complement_sum {M : Type*} [AddCommMonoid M] {F : K[X]} {n i : ℕ}
    (hF : F.Monic) (hn : F.natDegree = n) (hi : i ≤ n)
    (a : K[X] → M) :
    (∑ A ∈ compactBrunDivs (n-i) F, a A) =
      ∑ D ∈ compactBrunDivs i F, a (F /ₘ D) := by
  symm
  apply sum_bij (fun D _ => F /ₘ D)
  · intro D h
    obtain ⟨dm,di,dd⟩ := mem_compactBrunDivs.mp h
    obtain ⟨am,he,hd⟩ := compactBrun_quotient hF dm dd
    exact mem_compactBrunDivs.mpr ⟨am, by omega, ⟨D, by rw [mul_comm,he]⟩⟩
  · intro D h E h' he
    obtain ⟨dm,_,dd⟩ := mem_compactBrunDivs.mp h
    obtain ⟨em,_,ed⟩ := mem_compactBrunDivs.mp h'
    obtain ⟨am,hd,_⟩ := compactBrun_quotient hF dm dd
    have hE := (compactBrun_quotient hF em ed).2.1
    exact mul_right_cancel₀ am.ne_zero (by rw [hd, he, hE])
  · intro A h
    obtain ⟨am,ad,aa⟩ := mem_compactBrunDivs.mp h
    obtain ⟨dm,he,hd⟩ := compactBrun_quotient hF am aa
    have hrev : (F /ₘ A)*A = F := by rwa [mul_comm]
    exact ⟨F /ₘ A, mem_compactBrunDivs.mpr ⟨dm, by omega, ⟨A,hrev.symm⟩⟩,
      by
        calc F /ₘ (F /ₘ A) = ((F /ₘ A)*A) /ₘ (F /ₘ A) := congrArg (· /ₘ (F /ₘ A)) hrev.symm
           _ = A := mul_divByMonic_cancel_left _ dm⟩
  · intro D _
    rfl

/-- Moving a fixed tag E from the long cofactor to the short divisor is
a bijection. Conversely the equality can be read from right to left.
Both quotients are exact, not polynomial quotient approximations. -/
theorem compactBrun_tag_migrate {M : Type*} [AddCommMonoid M] {i e : ℕ}
    {E F : K[X]} (hE : E.Monic) (he : E.natDegree = e) (hF : F.Monic)
    (a : K[X] → K[X] → M) :
    (∑ D ∈ compactBrunDivs i F,
      if E ∣ F /ₘ D then a D ((F /ₘ D) /ₘ E) else 0) =
    ∑ D ∈ compactBrunDivs (i+e) F,
      if E ∣ D then a (D /ₘ E) (F /ₘ D) else 0 := by
  simp only [← sum_filter]
  apply sum_bij (fun D _ => E*D)
  · intro D hd
    obtain ⟨hd,hcd⟩ := mem_filter.mp hd
    obtain ⟨hm,di,hdiv⟩ := mem_compactBrunDivs.mp hd
    obtain ⟨A,hA⟩ := hcd
    have hF' := (compactBrun_quotient hF hm hdiv).2.1
    rw [hA,show D*(E*A)=E*D*A by ring] at hF'
    exact mem_filter.mpr ⟨mem_compactBrunDivs.mpr
      ⟨hE.mul hm, by rw [hE.natDegree_mul hm,he,di]; omega, ⟨A,hF'.symm⟩⟩, dvd_mul_right ..⟩
  · intro D _ D' _ h
    exact mul_left_cancel₀ hE.ne_zero h
  · intro D' hd'
    obtain ⟨hd',hed'⟩ := mem_filter.mp hd'
    obtain ⟨hm,di,hdiv⟩ := mem_compactBrunDivs.mp hd'
    obtain ⟨D,rfl⟩ := hed'
    have hD := Monic.of_mul_monic_left hE hm
    have hi : D.natDegree = i := by rw [hE.natDegree_mul hD,he] at di; omega
    obtain ⟨A,hA⟩ := hdiv
    have hF' : F = D * (E*A) := hA.trans (by ring)
    refine ⟨D, mem_filter.mpr ⟨mem_compactBrunDivs.mpr ⟨hD,hi,⟨_,hF'⟩⟩,?_⟩, rfl⟩
    rw [hF',mul_divByMonic_cancel_left _ hD]
    exact dvd_mul_right ..
  · intro D h
    obtain ⟨hd,hcd⟩ := mem_filter.mp h
    obtain ⟨hm,_,hdiv⟩ := mem_compactBrunDivs.mp hd
    obtain ⟨A,hA⟩ := hcd
    have hF' : F = D*(E*A) := ((compactBrun_quotient hF hm hdiv).2.1).symm.trans
      (congrArg (D * ·) hA)
    rw [hA,mul_divByMonic_cancel_left _ hE, mul_divByMonic_cancel_left _ hE]
    conv_rhs => rw [hF',compactBrun_product_quotient hE hm]

/-- Nonempty sets of tagged primes, separated by their total tag degree. -/
def compactBrunTags (I : Finset K[X]) (R e : ℕ) : Finset (Finset K[X]) :=
  I.powerset.filter fun S => S ≠ ∅ ∧ S.card ≤ R ∧ (∏ P ∈ S, P).natDegree = e

omit [Fintype K] in
@[simp] theorem mem_compactBrunTags {I S : Finset K[X]} {R e : ℕ} :
    S ∈ compactBrunTags I R e ↔
      S ⊆ I ∧ S ≠ ∅ ∧ S.card ≤ R ∧ (∏ P ∈ S, P).natDegree = e := by
  simp [compactBrunTags]

omit [Fintype K] in
theorem compactBrun_tag_squarefree (I : Finset K[X])
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P)
    {S : Finset K[X]} (hS : S ⊆ I) :
      (∏ P ∈ S, P).Monic ∧ Squarefree (∏ P ∈ S, P) ∧
        muK (∏ P ∈ S, P) = (-1:ℤ)^S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert P S hp ih =>
    have hPi := hI P (hS (mem_insert_self _ _))
    have hSi : S ⊆ I := fun p h => hS (mem_insert_of_mem h)
    obtain ⟨hm,hs,hμ⟩ := ih hSi
    have hc : IsCoprime P (∏ Q ∈ S, Q) := by
      apply IsCoprime.prod_right
      intro Q hQ
      apply hPi.2.coprime_iff_not_dvd.mpr
      intro hd
      exact hp ((eq_of_monic_of_associated hPi.1 (hI Q (hSi hQ)).1
        (hPi.2.associated_of_dvd (hI Q (hSi hQ)).2 hd)) ▸ hQ)
    rw [prod_insert hp,card_insert_of_notMem hp]
    refine ⟨hPi.1.mul hm,squarefree_mul_of_isCoprime hc hPi.2.squarefree hs,?_⟩
    rw [muK_mul_coprime hc,muK_irreducible hPi.2,hμ,pow_succ']
  
omit [Fintype K] in
private theorem compactBrun_prime_dvd_tag {P : K[X]} (hp : Prime P) (S : Finset K[X]) :
    P ∣ ∏ Q ∈ S,Q → ∃ Q ∈ S, P ∣ Q := by
  induction S using Finset.induction_on with
  | empty =>
    intro h
    exact (hp.not_isUnit (isUnit_of_dvd_one (by simpa using h))).elim
  | @insert Q S hQ ih =>
    rw [prod_insert hQ]
    intro h
    rcases hp.dvd_or_dvd h with hd | hd
    · exact ⟨Q,mem_insert_self _ _,hd⟩
    · obtain ⟨R,hR,hd'⟩ := ih hd
      exact ⟨R,mem_insert_of_mem hR,hd'⟩

omit [Fintype K] in
theorem compactBrun_tag_injective (I : Finset K[X])
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P)
    {S T : Finset K[X]} (hS : S ⊆ I) (hT : T ⊆ I)
    (h : (∏ P ∈ S,P) = ∏ P ∈ T,P) : S = T := by
  have subset (S T : Finset K[X]) (hS : S ⊆ I) (hT : T ⊆ I)
      (h : (∏ P ∈ S,P) = ∏ P ∈ T,P) : S ⊆ T := by
    intro P hP
    have hd := dvd_prod_of_mem (fun Q : K[X] => Q) hP
    rw [h] at hd
    obtain ⟨Q,hQ,hPQ⟩ := compactBrun_prime_dvd_tag (hI P (hS hP)).2.prime T hd
    exact (eq_of_monic_of_associated (hI P (hS hP)).1 (hI Q (hT hQ)).1
      ((hI P (hS hP)).2.associated_of_dvd (hI Q (hT hQ)).2 hPQ)) ▸ hQ
  exact subset_antisymm (subset S T hS hT h) (subset T S hT hS h.symm)

def compactBrunGood (I : Finset K[X]) (F : K[X]) : Prop :=
  ∀ P ∈ I, ¬ P^2 ∣ F

omit [Fintype K] in
theorem compactBrun_tag_coprime_of_good {I S : Finset K[X]} {F A : K[X]}
    (hI : ∀ P ∈ I, Irreducible P) (hS : S ⊆ I)
    (hg : compactBrunGood I F) (hA : (∏ P ∈ S,P)*A ∣ F) :
    IsCoprime (∏ P ∈ S,P) A := by
  apply IsCoprime.prod_left
  intro P hP
  exact (hI P (hS hP)).coprime_iff_not_dvd.mpr fun hd =>
    hg P (hS hP) ((show P^2 ∣ (∏ Q ∈ S,Q)*A from by
      rw [pow_two]
      exact mul_dvd_mul (dvd_prod_of_mem (fun Q : K[X] => Q) hP) hd).trans hA)

/-- The actual even-order Brun weight, used without any altered coefficients. -/
abbrev compactBrunU (I : Finset K[X]) (R : ℕ) (F : K[X]) : ℝ :=
  compactBrunWeight I R 1 F

abbrev compactBrunMu (F : K[X]) : ℝ := (muK F : ℝ)

def compactBrunRow (i : ℕ) (a b : K[X] → ℝ) (F : K[X]) : ℝ :=
  ∑ D ∈ compactBrunDivs i F, a D * b (F /ₘ D)

theorem compactBrunRow_mu {F : K[X]} {n i : ℕ} (hF : F.Monic)
    (hn : F.natDegree = n) (hi : i ≤ n) :
    movingMuRow (n-i) F = compactBrunRow i (fun _ => 1) compactBrunMu F := by
  rw [movingMuRow, ← sum_filter]
  simp_rw [compactBrunRow,one_mul]
  exact compactBrun_complement_sum hF hn hi compactBrunMu

omit [Fintype K] in
theorem compactBrun_tag_degree {I S : Finset K[X]} {R y z e : ℕ}
    (hI : ∀ P ∈ I, P.Monic ∧ y ≤ P.natDegree ∧ P.natDegree ≤ z)
    (hS : S ∈ compactBrunTags I R e) :
    y ≤ e ∧ e ≤ R*z := by
  obtain ⟨hs,hn,hc,he⟩ := mem_compactBrunTags.mp hS
  have hm (P : K[X]) (hp : P ∈ S) := (hI P (hs hp)).1
  obtain ⟨P,hP⟩ := Finset.nonempty_iff_ne_empty.mpr hn
  refine ⟨(hI P (hs hP)).2.1.trans ?_,?_⟩
  · rw [← he]
    exact natDegree_le_of_dvd (dvd_prod_of_mem (fun Q : K[X] => Q) hP)
      (monic_prod_of_monic S id hm).ne_zero
  · rw [← he,natDegree_prod_of_monic _ _ hm]
    calc
      _ ≤ ∑ _ ∈ S,z := sum_le_sum (fun P hP => (hI P (hs hP)).2.2)
      _ = S.card*z := by simp
      _ ≤ R*z := Nat.mul_le_mul_right _ hc

omit [Fintype K] in
theorem compactBrun_one_sub_tags {I : Finset K[X]} {z : ℕ}
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P ∧ P.natDegree ≤ z)
    (R : ℕ) (F : K[X]) :
    1 - compactBrunU I R F =
      -(∑ e ∈ range (R*z+1), ∑ S ∈ compactBrunTags I R e,
        if (∏ P ∈ S,P) ∣ F then compactBrunMu (∏ P ∈ S,P) else 0) := by
  let W := I.powerset.filter (fun S => S.card ≤ R)
  let f : Finset K[X] → ℝ := fun S =>
    if (∏ P ∈ S,P) ∣ F then compactBrunMu (∏ P ∈ S,P) else 0
  have hW : ∅ ∈ W := by simp [W]
  have heq : compactBrunU I R F = ∑ S ∈ W, f S := by
    unfold compactBrunU compactBrunWeight
    simp only [W, sum_filter,one_mul]
    apply sum_congr rfl
    intro S hs
    by_cases hc : S.card ≤ R
    · have h := (compactBrun_tag_squarefree I (fun P hP => ⟨(hI P hP).1,(hI P hP).2.1⟩)
        (mem_powerset.mp hs)).2.2
      simp [f,compactBrunMu,h,hc]
    · simp [hc]
  have hf0 : f ∅ = 1 := by simp [f]
  rw [heq, ← sum_erase_add W f hW, hf0]
  have hs (S : Finset K[X]) (hm : S ∈ W.erase ∅) :
      (∏ P ∈ S,P).natDegree ∈ range (R*z+1) := by
    obtain ⟨hne,hS⟩ := mem_erase.mp hm
    obtain ⟨hS,hR⟩ := mem_filter.mp hS
    have hb : S ∈ compactBrunTags I R (∏ P ∈ S,P).natDegree :=
      mem_compactBrunTags.mpr ⟨mem_powerset.mp hS,hne,hR,rfl⟩
    exact mem_range.mpr (Nat.lt_succ_of_le
      (compactBrun_tag_degree (y := 0)
        (fun P hP => ⟨(hI P hP).1,Nat.zero_le _,(hI P hP).2.2⟩) hb).2)
  rw [← sum_fiberwise_of_maps_to hs]
  have h : ∀ e : ℕ, (W.erase ∅).filter (fun S => (∏ P ∈ S,P).natDegree = e) =
      compactBrunTags I R e := by
    intro e
    ext S
    simp only [mem_filter,mem_erase,mem_powerset,mem_compactBrunTags,W]
    tauto
  simp only [h]
  ring

/-- The two weights seen by the long axis: a count on the enlarged cofactor,
or the original short weight evaluated at every cofactor D/E. -/
def compactBrunTagsOn (I : Finset K[X]) (R e : ℕ) (a : K[X] → ℝ) (F : K[X]) : ℝ :=
  ∑ S ∈ compactBrunTags I R e,
    if (∏ P ∈ S,P) ∣ F then a (F /ₘ (∏ P ∈ S,P)) else 0

omit [Fintype K] in
private theorem compactBrun_tag_mu {I S : Finset K[X]} {F V : K[X]}
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P) (hS : S ⊆ I)
    (hg : compactBrunGood I F) (hm : V.Monic) (hv : V ∣ F)
    (hd : (∏ P ∈ S,P) ∣ V) :
    compactBrunMu (∏ P ∈ S,P) * compactBrunMu (V /ₘ (∏ P ∈ S,P)) = compactBrunMu V := by
  have hE := (compactBrun_tag_squarefree I hI hS).1
  have hV := (compactBrun_quotient hm hE hd).2.1
  have h := compactBrun_tag_coprime_of_good (fun P hP => (hI P hP).2) hS hg
    ((congrArg (· ∣ F) hV).mpr hv)
  exact_mod_cast ((muK_mul_coprime h).symm.trans (congrArg muK hV))

omit [Fintype K] in
private theorem compactBrun_tag_mu_sq {I S : Finset K[X]}
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P) (hS : S ⊆ I) :
    compactBrunMu (∏ P ∈ S,P)^2 = 1 := by
  rw [compactBrunMu, (compactBrun_tag_squarefree I hI hS).2.2, Int.cast_pow,
    Int.cast_neg,Int.cast_one, ← pow_mul,mul_comm,pow_mul]
  norm_num

/-- Branches 1/2: detach a tag from the short divisor and absorb its
Möbius sign into the enlarged cofactor. -/
theorem compactBrun_tag_down {I S : Finset K[X]} {F : K[X]} {i e : ℕ}
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P) (hS : S ⊆ I)
    (he : (∏ P ∈ S,P).natDegree = e) (hi : e ≤ i)
    (hF : F.Monic) (hg : compactBrunGood I F) :
    let E := ∏ P ∈ S,P
    (∑ D ∈ compactBrunDivs i F,
      if E ∣ D then compactBrunMu E * compactBrunMu (F /ₘ D) else 0) =
    ∑ D ∈ compactBrunDivs (i-e) F,
      if E ∣ F /ₘ D then compactBrunMu (F /ₘ D) else 0 := by
  intro E
  have hE : E.Monic := (compactBrun_tag_squarefree I hI hS).1
  have ht := (compactBrun_tag_migrate (i := i-e) hE he hF
    (fun _ C => compactBrunMu E * compactBrunMu C)).symm
  rw [Nat.sub_add_cancel hi] at ht
  refine ht.trans (sum_congr rfl ?_)
  intro D hD
  split_ifs with hd
  · obtain ⟨hm,_,hdd⟩ := mem_compactBrunDivs.mp hD
    obtain ⟨hm',hx,_⟩ := compactBrun_quotient hF hm hdd
    exact compactBrun_tag_mu hI hS hg hm' ⟨D,by rw [mul_comm,hx]⟩ hd
  · rfl

/-- Branches 3/4: migrate a cofactor tag into the short divisor. The short
weight a is kept at the true argument D'/E. -/
theorem compactBrun_tag_up {I S : Finset K[X]} {F : K[X]} {i e : ℕ}
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P) (hS : S ⊆ I)
    (he : (∏ P ∈ S,P).natDegree = e) (hF : F.Monic)
    (hg : compactBrunGood I F) (a : K[X] → ℝ) :
    let E := ∏ P ∈ S,P
    (∑ D ∈ compactBrunDivs i F,
      if E ∣ F /ₘ D then a D * (compactBrunMu E * compactBrunMu (F /ₘ D)) else 0) =
    ∑ D ∈ compactBrunDivs (i+e) F,
      if E ∣ D then a (D /ₘ E) * compactBrunMu (F /ₘ D) else 0 := by
  intro E
  have hE : E.Monic := (compactBrun_tag_squarefree I hI hS).1
  refine (sum_congr rfl ?_).trans (compactBrun_tag_migrate hE he hF
    (fun D C => a D * compactBrunMu C))
  intro D hD
  split_ifs with hd
  · obtain ⟨hm,_,hdd⟩ := mem_compactBrunDivs.mp hD
    obtain ⟨hm',hx,_⟩ := compactBrun_quotient hF hm hdd
    dsimp only [E] at hd ⊢
    rw [← compactBrun_tag_mu hI hS hg hm' ⟨D,by rw [mul_comm,hx]⟩ hd]
    calc
      _ = a D * (compactBrunMu (∏ P ∈ S,P)^2 *
          compactBrunMu (F /ₘ D /ₘ (∏ P ∈ S,P))) := by ring
      _ = _ := by rw [compactBrun_tag_mu_sq hI hS,one_mul]
  · rfl

/-- The first row is the unmodified short-divisor Brun expansion. -/
theorem compactBrun_move_down_row {I : Finset K[X]} {i R z : ℕ} {F : K[X]}
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P ∧ P.natDegree ≤ z)
    (hF : F.Monic) (hg : compactBrunGood I F) (hfit : R*z ≤ i) :
    compactBrunRow i (fun D => 1 - compactBrunU I R D) compactBrunMu F =
      -(∑ e ∈ range (R*z+1), compactBrunRow (i-e) (fun _ => 1)
        (fun A => compactBrunMu A * compactBrunTagsOn I R e (fun _ => 1) A) F) := by
  let E (S : Finset K[X]) := ∏ P ∈ S,P
  calc
    _ = -(∑ D ∈ compactBrunDivs i F, ∑ e ∈ range (R*z+1),
          ∑ S ∈ compactBrunTags I R e,
            if E S ∣ D then compactBrunMu (E S) * compactBrunMu (F /ₘ D) else 0) := by
      unfold compactBrunRow
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro D _
      dsimp only
      rw [compactBrun_one_sub_tags hI,neg_mul,sum_mul]
      congr 1
      apply sum_congr rfl
      intro e _
      rw [sum_mul]
      apply sum_congr rfl
      intro S _
      by_cases hd : E S ∣ D
      · simp [E] at hd; simp [E,hd]
      · simp [E] at hd; simp [E,hd]
    _ = _ := by
      congr 1
      rw [sum_comm]
      apply sum_congr rfl
      intro e he
      rw [sum_comm]
      calc
        _ = ∑ S ∈ compactBrunTags I R e, ∑ D ∈ compactBrunDivs (i-e) F,
          if E S ∣ F /ₘ D then compactBrunMu (F /ₘ D) else 0 := by
          apply sum_congr rfl
          intro S hS
          have hs := mem_compactBrunTags.mp hS
          exact compactBrun_tag_down (fun P hP => ⟨(hI P hP).1,(hI P hP).2.1⟩)
            hs.1 hs.2.2.2 ((Nat.le_of_lt_succ (mem_range.mp he)).trans hfit) hF hg
        _ = _ := by
          rw [sum_comm]
          simp only [compactBrunRow,one_mul,compactBrunTagsOn,mul_sum]
          apply sum_congr rfl
          intro D _
          apply sum_congr rfl
          intro S _
          by_cases hd : E S ∣ F /ₘ D
          · simp [E] at hd; simp [E,hd]
          · simp [E] at hd; simp [E,hd]

/-- Arbitrary short weights a, applied at their **original** argument. -/
theorem compactBrun_move_up_row {I : Finset K[X]} {i R z : ℕ} {F : K[X]}
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P ∧ P.natDegree ≤ z)
    (hF : F.Monic) (hg : compactBrunGood I F) (a : K[X] → ℝ) :
    compactBrunRow i a (fun A => compactBrunMu A * (1 - compactBrunU I R A)) F =
      -(∑ e ∈ range (R*z+1), compactBrunRow (i+e)
        (compactBrunTagsOn I R e a) compactBrunMu F) := by
  let E (S : Finset K[X]) := ∏ P ∈ S,P
  calc
    _ = -(∑ D ∈ compactBrunDivs i F, ∑ e ∈ range (R*z+1),
          ∑ S ∈ compactBrunTags I R e,
            if E S ∣ F /ₘ D then a D * (compactBrunMu (E S) * compactBrunMu (F /ₘ D)) else 0) := by
      unfold compactBrunRow
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro D _
      dsimp only
      rw [compactBrun_one_sub_tags hI,mul_neg,mul_neg,mul_sum]
      congr 1
      rw [mul_sum]
      apply sum_congr rfl
      intro e _
      simp only [mul_sum]
      apply sum_congr rfl
      intro S _
      by_cases hd : E S ∣ F /ₘ D
      · simp only [E,ite_eq_left hd]
        ring
      · simp only [E,ite_eq_right hd,mul_zero]
    _ = _ := by
      congr 1
      rw [sum_comm]
      apply sum_congr rfl
      intro e _
      rw [sum_comm]
      calc
        _ = ∑ S ∈ compactBrunTags I R e, ∑ D ∈ compactBrunDivs (i+e) F,
          if E S ∣ D then a (D /ₘ (E S)) * compactBrunMu (F /ₘ D) else 0 := by
          apply sum_congr rfl
          intro S hS
          have hs := mem_compactBrunTags.mp hS
          exact compactBrun_tag_up (fun P hP => ⟨(hI P hP).1,(hI P hP).2.1⟩)
            hs.1 hs.2.2.2 hF hg a
        _ = _ := by
          rw [sum_comm]
          simp only [compactBrunRow,compactBrunTagsOn,sum_mul]
          apply sum_congr rfl
          intro D _
          apply sum_congr rfl
          intro S _
          by_cases hd : E S ∣ D
          · simp [E] at hd; simp [E,hd]
          · simp [E] at hd; simp [E,hd]

attribute [local instance] fintypeMonicDegK

/-- Usual unweighted row in the short-factor convention. -/
abbrev compactBrunPlain (i : ℕ) : K[X] → ℝ :=
  compactBrunRow i (fun _ => 1) compactBrunMu

/-- Sieve only the short divisor. -/
abbrev compactBrunShort (I : Finset K[X]) (R i : ℕ) : K[X] → ℝ :=
  compactBrunRow i (compactBrunU I R) compactBrunMu

/-- Sieve the short divisor and the long cofactor. -/
abbrev compactBrunDouble (I : Finset K[X]) (R i : ℕ) : K[X] → ℝ :=
  compactBrunRow i (compactBrunU I R) (fun A => compactBrunMu A * compactBrunU I R A)

abbrev compactBrunDown (I : Finset K[X]) (R i e : ℕ) : K[X] → ℝ :=
  compactBrunRow (i-e) (fun _ => 1)
    (fun A => compactBrunMu A * compactBrunTagsOn I R e (fun _ => 1) A)

abbrev compactBrunUp (I : Finset K[X]) (R i e : ℕ) : K[X] → ℝ :=
  compactBrunRow (i+e) (compactBrunTagsOn I R e (compactBrunU I R)) compactBrunMu

private theorem compactBrun_gap_down {I : Finset K[X]} {i R z : ℕ} {F : K[X]}
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P ∧ P.natDegree ≤ z)
    (hF : F.Monic) (hg : compactBrunGood I F) (hfit : R*z ≤ i) :
    (∑ e ∈ range (R*z+1), compactBrunDown I R i e F) =
      compactBrunShort I R i F - compactBrunPlain i F := by
  have h := compactBrun_move_down_row hI hF hg hfit
  have hsplit : compactBrunRow i (fun D => 1 - compactBrunU I R D) compactBrunMu F =
      compactBrunPlain i F - compactBrunShort I R i F := by
    simp only [compactBrunRow,sub_mul,sum_sub_distrib]
  rw [hsplit] at h
  linarith

private theorem compactBrun_gap_up {I : Finset K[X]} {i R z : ℕ} {F : K[X]}
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P ∧ P.natDegree ≤ z)
    (hF : F.Monic) (hg : compactBrunGood I F) :
    (∑ e ∈ range (R*z+1), compactBrunUp I R i e F) =
      compactBrunDouble I R i F - compactBrunShort I R i F := by
  have h := compactBrun_move_up_row (R := R) (i := i) hI hF hg (compactBrunU I R)
  have hsplit : compactBrunRow i (compactBrunU I R)
      (fun A => compactBrunMu A * (1 - compactBrunU I R A)) F =
      compactBrunShort I R i F - compactBrunDouble I R i F := by
    simp only [compactBrunRow,mul_sub,mul_one,sum_sub_distrib]
  rw [hsplit] at h
  linarith

/-- The four reindexed contributions, before taking absolute values. -/
def compactBrunFourAt (I : Finset K[X]) (R z i j : ℕ) (F G : K[X]) : ℝ :=
  ∑ e ∈ range (R*z+1),
    (compactBrunDown I R i e F * compactBrunPlain j G +
      compactBrunShort I R i F * compactBrunDown I R j e G +
      compactBrunUp I R i e F * compactBrunShort I R j G +
      compactBrunDouble I R i F * compactBrunUp I R j e G)

/-- The exact correction is supported on a short-band prime square in
one of the two original polynomials. -/
def compactBrunCorrection (I : Finset K[X]) (R z i j : ℕ) (F G : K[X]) : ℝ :=
  if compactBrunGood I F ∧ compactBrunGood I G then 0 else
    compactBrunPlain i F * compactBrunPlain j G +
      compactBrunFourAt I R z i j F G -
        compactBrunDouble I R i F * compactBrunDouble I R j G

theorem compactBrun_pointwise {I : Finset K[X]} {R z i j : ℕ} {F G : K[X]}
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P ∧ P.natDegree ≤ z)
    (hF : F.Monic) (hG : G.Monic) (hi : R*z ≤ i) (hj : R*z ≤ j) :
    compactBrunPlain i F * compactBrunPlain j G =
      compactBrunDouble I R i F * compactBrunDouble I R j G -
        compactBrunFourAt I R z i j F G + compactBrunCorrection I R z i j F G := by
  unfold compactBrunCorrection
  split_ifs with hg
  · simp only [add_zero,compactBrunFourAt,sum_add_distrib,← sum_mul,← mul_sum,
      compactBrun_gap_down hI hF hg.1 hi,compactBrun_gap_down hI hG hg.2 hj,
      compactBrun_gap_up (i := i) hI hF hg.1,compactBrun_gap_up (i := j) hI hG hg.2]
    ring
  · ring

theorem compactBrunRow_univ (i : ℕ) (a b : K[X] → ℝ) (F : K[X]) :
    compactBrunRow i a b F = ∑ D : MonicDegK K i,
      if D.val ∣ F then a D.val * b (F /ₘ D.val) else 0 := by
  rw [compactBrunRow,compactBrunDivs,sum_filter]
  apply sum_bij (fun D hd => (⟨D,mem_monic_layer.mp hd⟩ : MonicDegK K i))
  · intro D hD
    exact mem_univ _
  · intro D hd M hm he
    exact congrArg Subtype.val he
  · intro D _
    exact ⟨D.val,mem_monic_layer.mpr D.property,rfl⟩
  · intros
    rfl

/-- The fifth term in the real joint cell is exactly the previously
bounded term, not a fresh upper envelope. -/
theorem compactBrun_fifth_eq_bracket (n i j u y z : ℕ) (h : K[X]) :
    compactBrunFifth n i j u y z h =
      movingGatedBracket n h (compactBrunDouble (compactBrunBand K y z) (24*u) i)
        (compactBrunDouble (compactBrunBand K y z) (24*u) j) := by
  rw [compactBrunFifth_as_cofactor_sum]
  unfold movingGatedBracket
  simp only [compactCRTLayer,sum_filter,compactBrunRow_univ]
  simp_rw [sum_comm (s := (univ : Finset (MonicDegK K j)))
    (t := (univ : Finset (MonicDegK K n)))]
  rw [sum_comm (s := (univ : Finset (MonicDegK K i))) (t := (univ : Finset (MonicDegK K n)))]
  apply sum_congr rfl
  intro F _
  by_cases hg : IsCoprime h F.val
  · simp only [ite_true,hg,sum_mul,mul_sum]
    rw [sum_comm (s := (univ : Finset (MonicDegK K j)))
      (t := (univ : Finset (MonicDegK K i)))]
    apply sum_congr rfl
    intro D _
    apply sum_congr rfl
    intro M _
    by_cases hd : D.val ∣ F.val <;> by_cases hm : M.val ∣ F.val + h
    · simp only [hd,hm,and_true,ite_true]
      ring
    · simp [hm]
    · simp [hd]
    · simp [hd]
  · simp [hg]

/-- Signed four-branch sum in the long-axis orientation: its first
argument is always the larger short degree (j, i, i+e, j+e). -/
def compactBrunFourCells (I : Finset K[X]) (R z n i j : ℕ) (h : K[X]) : ℝ :=
  ∑ e ∈ range (R*z+1),
    (movingGatedBracket n h (compactBrunPlain j) (compactBrunDown I R i e) +
     movingGatedBracket n h (compactBrunShort I R i) (compactBrunDown I R j e) +
     movingGatedBracket n h (compactBrunUp I R i e) (compactBrunShort I R j) +
     movingGatedBracket n h (compactBrunUp I R j e) (compactBrunDouble I R i))

theorem compactBrun_fourCells_eq [CharP K 2] {n : ℕ} {h : K[X]} (hd : h.degree < n)
    (I : Finset K[X]) (R z i j : ℕ) :
    compactBrunFourCells I R z n i j h =
      ∑ F : MonicDegK K n, if IsCoprime h F.val then
        compactBrunFourAt I R z i j F.val (F.val+h) else 0 := by
  unfold compactBrunFourCells
  simp_rw [movingGatedBracket_comm hd (compactBrunPlain j) (compactBrunDown I R i _),
    movingGatedBracket_comm hd (compactBrunUp I R j _) (compactBrunDouble I R i)]
  simp only [movingGatedBracket,← sum_add_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro F _
  by_cases hc : IsCoprime h F.val <;> simp [hc,compactBrunFourAt]

/-- S94's whole cofactor cell is the already bounded fifth branch minus
four explicit LA sums, plus the actual short-square-supported correction. -/
theorem compactBrun_cell_reindex [CharP K 2] {n i j u y z : ℕ} {h : K[X]}
    (hd : h.degree < n) (hi : i ≤ n) (hj : j ≤ n) (hfit : (24*u)*z ≤ min i j) :
    moveCofactorCell n h i j =
      compactBrunFifth n i j u y z h -
      compactBrunFourCells (compactBrunBand K y z) (24*u) z n i j h +
      ∑ F : MonicDegK K n, if IsCoprime h F.val then
        compactBrunCorrection (compactBrunBand K y z) (24*u) z i j F.val (F.val+h) else 0 := by
  let I := compactBrunBand K y z
  have hI (P : K[X]) (hp : P ∈ I) : P.Monic ∧ Irreducible P ∧ P.natDegree ≤ z := by
    obtain ⟨hm,hp',_,hz⟩ := mem_compactBrunBand.mp hp
    exact ⟨hm,hp',hz⟩
  rw [compactBrun_fifth_eq_bracket,compactBrun_fourCells_eq hd,
    moveCofactorCell,movingGatedBracket,movingGatedBracket,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro F _
  have hF := F.property
  have hG : (F.val+h).Monic ∧ (F.val+h).natDegree = n := (monicMovingShift hd F).property
  by_cases hc : IsCoprime h F.val
  · simp only [ite_true,hc,
      compactBrunRow_mu hF.1 hF.2 hi,compactBrunRow_mu hG.1 hG.2 hj]
    exact compactBrun_pointwise hI hF.1 hG.1 (hfit.trans (min_le_left ..))
      (hfit.trans (min_le_right ..))
  · simp [hc]

/-- An actual tag is a monic squarefree polynomial, not a multiset with
uncontrolled multiplicities. -/
def compactBrunTagPolys (I : Finset K[X]) (R e : ℕ) : Finset K[X] :=
  (compactBrunTags I R e).image fun S => ∏ P ∈ S,P

omit [Fintype K] in
theorem compactBrunTagPolys_spec {I : Finset K[X]} {R e : ℕ} {E : K[X]}
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P)
    (he : E ∈ compactBrunTagPolys I R e) :
    E.Monic ∧ Squarefree E ∧ E.natDegree = e := by
  obtain ⟨S,hS,rfl⟩ := mem_image.mp he
  have hs := mem_compactBrunTags.mp hS
  have hprod := compactBrun_tag_squarefree I hI hs.1
  exact ⟨hprod.1,hprod.2.1,hs.2.2.2⟩

omit [Fintype K] in
theorem compactBrunTagsOn_poly_sum {I : Finset K[X]} (R e : ℕ)
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P) (a : K[X] → ℝ) (F : K[X]) :
    compactBrunTagsOn I R e a F =
      ∑ E ∈ compactBrunTagPolys I R e, if E ∣ F then a (F /ₘ E) else 0 := by
  unfold compactBrunTagsOn compactBrunTagPolys
  rw [sum_image (fun S hS T hT h => compactBrun_tag_injective I hI
    (mem_compactBrunTags.mp hS).1 (mem_compactBrunTags.mp hT).1 h)]

theorem compactBrunTagsOn_abs_le {I : Finset K[X]} {F : K[X]} (hF : F.Monic)
    (R e : ℕ) (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P) (a : K[X] → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (ha : ∀ A : K[X], A.Monic → A ∣ F → |a A| ≤ C) :
    |compactBrunTagsOn I R e a F| ≤
      ((Part36b1b.monicDivisorsK F).card:ℝ) * C := by
  rw [compactBrunTagsOn_poly_sum R e hI,← sum_filter]
  let S := (compactBrunTagPolys I R e).filter (· ∣ F)
  change |∑ E ∈ S,a (F /ₘ E)| ≤ _
  have hS : S ⊆ Part36b1b.monicDivisorsK F := by
    intro E he
    obtain ⟨he,hd⟩ := mem_filter.mp he
    exact (Part36b1b.mem_monicDivisorsK hF.ne_zero).mpr ⟨(compactBrunTagPolys_spec hI he).1,hd⟩
  calc
    _ ≤ ∑ E ∈ S, |a (F /ₘ E)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ S, C := by
      apply sum_le_sum
      intro E he
      obtain ⟨he,hd⟩ := mem_filter.mp he
      have hm := compactBrunTagPolys_spec hI he
      obtain ⟨hFm,hq,_⟩ := compactBrun_quotient hF hm.1 hd
      exact ha _ hFm ⟨E,by rw [mul_comm,hq]⟩
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hS) hC

omit [Fintype K] in
/-- Every nonzero migrated tag lies in the long-axis domain, with
linear compact slack and a gap at least 24u⁴. -/
theorem compactBrun_migration_window {n i j u y z e s : ℕ} {I : Finset K[X]}
    (hI : ∀ P ∈ I, P.Monic ∧ y ≤ P.natDegree ∧ P.natDegree ≤ z)
    (he : (compactBrunTags I (24*u) e).Nonempty)
    (hy : 30*u^4 ≤ y)
    (hc : (24*u)*z ≤ min i j) (hs : 2*((24*u)*z) ≤ s)
    (hi : 2*i+2*s ≤ n) (hj : 2*j+2*s ≤ n)
    (hij : i ≤ j+6*u^4) (hji : j ≤ i+6*u^4) :
    i-e + 24*u^4 ≤ j ∧ j-e + 24*u^4 ≤ i ∧
    j + 24*u^4 ≤ i+e ∧ i + 24*u^4 ≤ j+e ∧
    2*(i+e)+s ≤ n ∧ 2*(j+e)+s ≤ n ∧ i+j+2*e ≤ n := by
  obtain ⟨S,hS⟩ := he
  obtain ⟨hye,hez⟩ := compactBrun_tag_degree hI hS
  exact compactBrun_reindex_slack hij hji (hy.trans hye) hi hj
    ((Nat.mul_le_mul_left 2 hez).trans hs)
      (hez.trans (hc.trans (min_le_left ..))) (hez.trans (hc.trans (min_le_right ..)))

omit [Fintype K] in
/-- Transport the real h-unit gate to both short factors and the first
cofactor, preserving the original CRT incidence layer. -/
theorem compactBrun_crt_gate {F D M h : K[X]}
    (hmF : F.Monic) (hmD : D.Monic) (hd : D ∣ F) (hm : M ∣ F+h) :
    IsCoprime h F ↔ (IsCoprime D M ∧ IsCoprime (D*M) h) ∧
      IsCoprime h (F /ₘ D) := by
  constructor
  · intro H
    obtain ⟨a,b,hh⟩ := H
    have hXY : IsCoprime F (F+h) := ⟨b-a,a,by linear_combination hh⟩
    have hYh : IsCoprime (F+h) h := ⟨b,a-b,by linear_combination hh⟩
    have hXh : IsCoprime F h := IsCoprime.symm ⟨a,b,hh⟩
    have he := (compactBrun_quotient hmF hmD hd).2.1
    refine ⟨⟨(hXY.of_isCoprime_of_dvd_left hd).of_isCoprime_of_dvd_right hm,
      (hXh.of_isCoprime_of_dvd_left hd).mul_left (hYh.of_isCoprime_of_dvd_left hm)⟩,?_⟩
    exact hXh.symm.of_isCoprime_of_dvd_right ⟨D, by rw [mul_comm,he]⟩
  · rintro ⟨⟨_,hh⟩,hq⟩
    have hD : IsCoprime h D := hh.symm.of_isCoprime_of_dvd_right (dvd_mul_right D M)
    have he := (compactBrun_quotient hmF hmD hd).2.1
    exact he ▸ hD.mul_right hq

private theorem compactBrun_ite_sum {ι : Type*} (s : Finset ι) (p : Prop) [Decidable p]
    (f : ι → ℝ) :
    (if p then ∑ x ∈ s,f x else 0) = ∑ x ∈ s, if p then f x else 0 := by
  by_cases hp : p <;> simp [hp]

/-- The form used by the analytic LA input: D and M are the genuine short
monic variables, A=F/D and B=(F+h)/M. The J_h factor is inside α(A). -/
theorem compactBrun_bracket_CRT (n i j : ℕ) (h : K[X]) (β α γ κ : K[X] → ℝ) :
    movingGatedBracket n h (compactBrunRow i β α) (compactBrunRow j γ κ) =
      ∑ D : MonicDegK K i, ∑ M : MonicDegK K j,
        if IsCoprime D.val M.val ∧ IsCoprime (D.val*M.val) h then
          ∑ F ∈ compactCRTLayer n D.val M.val h,
            if IsCoprime h (F.val /ₘ D.val) then
              β D.val * α (F.val /ₘ D.val) * (γ M.val * κ ((F.val+h) /ₘ M.val)) else 0
        else 0 := by
  unfold movingGatedBracket
  simp only [compactBrunRow_univ,compactCRTLayer,sum_filter,compactBrun_ite_sum]
  simp_rw [sum_comm (s := (univ : Finset (MonicDegK K j)))
    (t := (univ : Finset (MonicDegK K n)))]
  rw [sum_comm (s := (univ : Finset (MonicDegK K i))) (t := (univ : Finset (MonicDegK K n)))]
  apply sum_congr rfl
  intro F _
  have hprod (f : MonicDegK K i → ℝ) (g : MonicDegK K j → ℝ) :
      (∑ D,f D)*(∑ M,g M) = ∑ D,∑ M,f D*g M := by
    rw [sum_mul]
    simp_rw [mul_sum]
  simp only [hprod,compactBrun_ite_sum]
  apply sum_congr rfl
  intro D _
  apply sum_congr rfl
  intro M _
  by_cases hd : D.val ∣ F.val <;> by_cases hm : M.val ∣ F.val+h
  · have he := compactBrun_crt_gate F.property.1 D.property.1 hd hm
    simp only [hd,hm,ite_true,true_and]
    rw [he]
    by_cases hA : IsCoprime D.val M.val ∧ IsCoprime (D.val*M.val) h <;>
      by_cases hB : IsCoprime h (F.val /ₘ D.val) <;> simp [hA,hB]
  · simp [hm]
  · simp [hd]
  · simp [hd]

end
end SuperPolyChar2.Part63
