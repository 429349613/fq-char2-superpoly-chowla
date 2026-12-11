import SuperPolyChar2.Part53MixedActualAssembly
import SuperPolyChar2.Part53ArithmeticBoxCount
import SuperPolyChar2.Part53U3Liouville

/-! # Exact digit correlation and shifted pair-bin normalization at u=3 -/
namespace SuperPolyChar2.Part53U3CorrelationNormalization
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part53HayesBinary Part53ArithmeticBoxes Part53BoxParseval
open Part53MixedActualAssembly Part53FixedRoughBinPrime Part53U3BinMain
open Part53RoughU3Constants (cut)
open scoped Classical
noncomputable section
set_option maxHeartbeats 850000
attribute [local instance] fintypeMonicDegK
abbrev F := ZMod 2

private theorem sum_prime_digits {n : ℕ} (v : Digits n → ℝ) :
    (∑ x : Digits n, primeProfile n x * v x) =
    ∑ P ∈ monicIrredFinsetK F n, v (fun i => P.coeff i.val) := by
  classical
  let S := (univ : Finset (Digits n)).filter (fun x => Irreducible (monicOf x).val)
  have he : (∑ x : Digits n, primeProfile n x * v x) = ∑ x ∈ S, v x := by
    unfold S
    rw [sum_filter]
    apply sum_congr rfl
    intro x _
    unfold primeProfile
    split <;> simp_all
  rw [he]
  refine sum_bij (fun x _ => (monicOf x).val) ?_ ?_ ?_ ?_
  · intro x hx
    exact mem_monicIrredFinsetK_iff.mpr ⟨(monicOf x).property.1,
      (mem_filter.mp hx).2,(monicOf x).property.2⟩
  · intro x _ y _ h
    exact (monicEquiv n).injective (Subtype.ext h)
  · intro P hP
    obtain ⟨hm,hi,hd⟩ := mem_monicIrredFinsetK_iff.mp hP
    let Q : MonicDegK F n := ⟨P,hm,hd⟩
    let x := (monicEquiv n).symm Q
    have h : (monicOf x).val=P :=
      congrArg Subtype.val ((monicEquiv n).apply_symm_apply Q)
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,by rw [h]; exact hi⟩,h⟩
  · intro x _
    congr
    exact funext (fun i => (monicOf_coeff x i).symm)

private theorem rough_cut_iff {K : Type*} [Field K] [Fintype K] {n : ℕ} {P : K[X]} (pm : P.Monic) :
    Rough (cut n) P ↔ ∀ Q∈smoothPrimesK K (n/3),¬Q∣P := by
  constructor
  · intro r Q hQ hD
    obtain ⟨qm,_,qd,qi⟩ := mem_smoothPrimesK.mp hQ
    have H := r Q ((Polynomial.mem_normalizedFactors_iff pm.ne_zero).mpr ⟨qi,qm,hD⟩)
    unfold cut at H
    omega
  · intro r Q hQ
    obtain ⟨qi,qm,hD⟩ := (Polynomial.mem_normalizedFactors_iff pm.ne_zero).mp hQ
    by_contra! c
    exact r Q (mem_smoothPrimesK.mpr ⟨qm,qi.natDegree_pos,by unfold cut at c; omega,qi⟩) hD


/-- Every free digit shift has degree strictly below the monic layer. -/
theorem freeShift_degree {n : ℕ} (x : Digits n) :
    tail x=0 ∨ (tail x).natDegree<n := by
  by_cases h : tail x=0
  · exact Or.inl h
  · right
    have d := tail_degree x
    rw [degree_eq_natDegree h] at d
    exact_mod_cast d
/-- The unnormalized actual shifted population, shared by all three profiles. -/
def shiftedProfile (s : Population) (n : ℕ) (h : F[X]) : ℝ :=
  ∑ P ∈ Part53ActualU3Twins.roughShift n h, profileSign s (P+h)

theorem shiftedProfile_rough (n : ℕ) (h : F[X]) :
    shiftedProfile .rough n h = (Part53ActualU3Twins.roughShift n h).card := by
  simp [shiftedProfile,profileSign]

theorem shiftedProfile_mobius (n : ℕ) (h : F[X]) :
    shiftedProfile .moebius n h = Part53ActualU3Twins.signedShift n h := by
  simp [shiftedProfile,profileSign,Part53ActualU3Twins.signedShift]

theorem shiftedProfile_liouville (n : ℕ) (h : F[X]) :
    shiftedProfile .liouville n h = Part53U3Liouville.liouvilleShift n h := by
  simp [shiftedProfile,profileSign,Part53U3Liouville.liouvilleShift]

/-- The actual rough/μ/λ correlation at the free shift is normalized only
by the full digit layer cardinal 2^n, with no prime density omitted. -/
theorem correlation_eq_shiftedProfile (s : Population) {n : ℕ} (h : Digits n) :
    correlation (primeProfile n) (roughProfile s n) h =
      shiftedProfile s n (tail h)/(2:ℝ)^n := by
  have card : Fintype.card (Digits n)=2^n := by simp [Digits,ZMod.card]
  unfold correlation shiftedProfile Part53ActualU3Twins.roughShift
  rw [sum_prime_digits,card,Nat.cast_pow,Nat.cast_ofNat,sum_filter]
  congr 1
  apply sum_congr rfl
  intro P hP
  obtain ⟨pm,_,pd⟩ := mem_monicIrredFinsetK_iff.mp hP
  let Q : MonicDegK F n := ⟨P,pm,pd⟩
  let x := (monicEquiv n).symm Q
  have px : (monicOf x).val=P := congrArg Subtype.val ((monicEquiv n).apply_symm_apply Q)
  change roughProfile s n (x+h) = _
  unfold roughProfile
  have m : (P+tail h).Monic := by rw [←px,←monicOf_add]; exact (monicOf (x+h)).property.1
  rw [monicOf_add,px]
  have iff := rough_cut_iff (n:=n) m
  by_cases ok : ∀ R∈smoothPrimesK F (n/3), ¬R∣P+tail h
  · rw [ite_eq_left (iff.mpr ok),ite_eq_left ok]
  · rw [ite_eq_right (fun hv => ok (iff.mp hv)),ite_eq_right ok]


private theorem mem_roughMonics_layer {K : Type*} [Field K] [Fintype K] {n z : ℕ} {G : K[X]} :
    G ∈ roughMonics (K:=K) n z ↔ G.Monic ∧ G.natDegree=n ∧ Rough z G := by
  simp only [roughMonics,mem_filter,Part53FixedRoughBinPrime.monics,mem_image,mem_univ,
    true_and,Subtype.exists]
  constructor
  · rintro ⟨⟨P,hP,rfl⟩,hR⟩
    exact ⟨hP.1,hP.2,hR⟩
  · rintro ⟨hm,hd,hr⟩
    exact ⟨⟨G,⟨hm,hd⟩,rfl⟩,hr⟩
private theorem sum_rough_digits {n : ℕ} (s : Population) (v : F[X]→ℝ) :
    (∑ x : Digits n, roughProfile s n x * v (monicOf x).val) =
      ∑ G ∈ roughMonics (K:=F) n (cut n), profileSign s G * v G := by
  classical
  let S := (univ : Finset (Digits n)).filter (fun x => Rough (cut n) (monicOf x).val)
  have he : (∑ x : Digits n, roughProfile s n x * v (monicOf x).val) =
      ∑ x ∈ S, profileSign s (monicOf x).val * v (monicOf x).val := by
    unfold S
    rw [sum_filter]
    apply sum_congr rfl
    intro x _
    unfold roughProfile
    split <;> simp_all
  rw [he]
  refine sum_bij (fun x _ => (monicOf x).val) ?_ ?_ ?_ ?_
  · intro x hx
    exact mem_roughMonics_layer.mpr ⟨(monicOf x).property.1,(monicOf x).property.2,(mem_filter.mp hx).2⟩
  · intro x _ y _ h
    exact (monicEquiv n).injective (Subtype.ext h)
  · intro G hG
    obtain ⟨hm,hd,hR⟩ := mem_roughMonics_layer.mp hG
    let Q : MonicDegK F n := ⟨G,hm,hd⟩
    let x := (monicEquiv n).symm Q
    have h : (monicOf x).val=G :=
      congrArg Subtype.val ((monicEquiv n).apply_symm_apply Q)
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,by rw [h]; exact hR⟩,h⟩
  · intro x _
    rfl

theorem arithmeticPoint_tail {n w : ℕ} (W : F[X]) (wn : w≤n) (h : Digits n) :
    arithmeticPoint W w n (tail h) = boxMap W wn h := by
  apply Prod.ext
  · rfl
  · funext j
    exact tail_coeff h ⟨n-1-j.val,by have := j.isLt; omega⟩

private theorem digit_add_cancel {n : ℕ} (x y : Digits n) : x+(x+y)=y := by
  have xx : x+x=0 := by
    funext i
    exact CharTwo.add_self_eq_zero _
  rw [←add_assoc,xx,zero_add]

private theorem poly_add_cancel {n : ℕ} (x y : Digits n) :
    (monicOf x).val + (monicOf y).val = tail (x+y) := by
  change (X^n+tail x)+(X^n+tail y)=tail (x+y)
  rw [map_add]
  calc
    _ = X^n+X^n+(tail x+tail y) := by abel
    _ = _ := by rw [CharTwo.add_self_eq_zero,zero_add]

private theorem shifted_row_bin {n w : ℕ} (W : F[X]) (wn : w≤n)
    (c : AdjoinRoot W × Digits w) (s : Population) (x : Digits n) :
    (∑ h : Digits n, if boxMap W wn h=c then roughProfile s n (x+h) else 0) =
      ∑ G ∈ roughMonics (K:=F) n (cut n),
        if arithmeticPoint W w n (G+(monicOf x).val)=c then (signWeight s G).re else 0 := by
  let a (h : Digits n) := if boxMap W wn h=c then roughProfile s n (x+h) else 0
  have move : (∑ h : Digits n,a h) = ∑ y : Digits n,a (x+y) :=
    (Fintype.sum_equiv (Equiv.addLeft x) (fun y=>a (x+y)) a (fun _=>rfl)).symm
  change (∑ h : Digits n,a h) = _
  rw [move]
  let v (G : F[X]) : ℝ := if arithmeticPoint W w n (G+(monicOf x).val)=c then 1 else 0
  calc
    _ = ∑ y : Digits n, roughProfile s n y * v (monicOf y).val := by
      apply sum_congr rfl
      intro y _
      simp only [a,v,digit_add_cancel]
      rw [add_comm (monicOf y).val,poly_add_cancel,arithmeticPoint_tail W wn]
      split <;> simp_all
    _ = _ := by
      rw [sum_rough_digits]
      apply sum_congr rfl
      intro G _
      have e : profileSign s G = (signWeight s G).re := by
        rw [←profileSign_cast]
        exact (Complex.ofReal_re _).symm
      rw [e]
      unfold v
      split <;> simp_all

/-- Summing the unnormalized digit-correlation numerator over any
actual shift label gives exactly the arithmetic pair bin. -/
theorem bin_numerator_eq_actualPairBin {n w : ℕ} (W : F[X]) (wn : w≤n)
    (c : AdjoinRoot W × Digits w) (s : Population) :
    (∑ h ∈ (univ : Finset (Digits n)).filter (fun h=>boxMap W wn h=c),
      ∑ x : Digits n, primeProfile n x * roughProfile s n (x+h)) = actualPairBin c s n := by
  rw [sum_comm]
  have H (x : Digits n) :
      (∑ h ∈ ((univ : Finset (Digits n)).filter (fun h => boxMap W wn h=c)),
          primeProfile n x * roughProfile s n (x+h)) =
      primeProfile n x * ∑ h : Digits n,
        if boxMap W wn h=c then roughProfile s n (x+h) else 0 := by
    rw [←mul_sum,sum_filter]
  simp_rw [H]
  rw [sum_prime_digits,actualPairBin_shift]
  apply sum_congr rfl
  intro P hP
  obtain ⟨pm,_,pd⟩ := mem_monicIrredFinsetK_iff.mp hP
  let Q : MonicDegK F n := ⟨P,pm,pd⟩
  let x := (monicEquiv n).symm Q
  have h : (monicOf x).val=P :=
    congrArg Subtype.val ((monicEquiv n).apply_symm_apply Q)
  change (∑ h : Digits n, if boxMap W wn h=c then roughProfile s n (x+h) else 0)=_
  rw [shifted_row_bin W wn c s x,h]


private theorem average_to_label {n w : ℕ} {W : F[X]} (hm : W.Monic)
    (size : W.natDegree+w≤n) (wn : w≤n) (x : Digits n) (f : Digits n → ℝ) :
    average (boxMap W wn).ker f x =
      (∑ h ∈ (univ : Finset (Digits n)).filter (fun h => boxMap W wn h=boxMap W wn x),f h) /
        (2:ℝ)^(n-w-W.natDegree) := by
  let e : {h : Digits n // boxMap W wn h=boxMap W wn x} ≃
      {P : MonicDegK F n // absoluteBox W wn P=absoluteBox W wn (monicOf x)} :=
    (monicEquiv n).subtypeEquiv (fun y => (absoluteBox_eq_iff W wn y x).symm)
  have S := Fintype.sum_equiv e (fun h => f h.val)
    (fun P => f ((monicEquiv n).symm P.val)) (fun h => by
      change f h.val = f ((monicEquiv n).symm (monicEquiv n h.val))
      rw [(monicEquiv n).symm_apply_apply])
  have E := average_eq_absoluteBox W wn (fun P => f ((monicEquiv n).symm P)) x
  have EF : (fun y => f ((monicEquiv n).symm (monicOf y))) = f := by
    funext y
    exact congrArg f ((monicEquiv n).symm_apply_apply y)
  rw [EF] at E
  rw [E,←S,←Finset.sum_subtype (p:=(fun h => boxMap W wn h=boxMap W wn x))
    ((univ : Finset (Digits n)).filter (fun h => boxMap W wn h=boxMap W wn x))
    (fun _ => by simp) f]
  congr 1
  have card : Fintype.card {P : MonicDegK F n // absoluteBox W wn P=absoluteBox W wn (monicOf x)} =
      2^(n-w-W.natDegree) := by
    rw [Fintype.card_subtype]
    convert Part53ArithmeticBoxCount.absolute_box_card hm size wn
      (absoluteBox W wn (monicOf x)).1 (absoluteBox W wn (monicOf x)).2 using 1
    congr 1
    ext
    simp
  exact_mod_cast card
/-- The average of the normalized Walsh correlation is the exact pair-bin
mass divided by the full digit-layer size and the shift-fibre cardinal. -/
theorem average_correlation_eq_pairBin {n w : ℕ} {W : F[X]} (hm : W.Monic)
    (size : W.natDegree+w≤n) (wn : w≤n) (x : Digits n) (s : Population) :
    average (boxMap W wn).ker (correlation (primeProfile n) (roughProfile s n)) x =
      actualPairBin (boxMap W wn x) s n / ((2:ℝ)^n * (2:ℝ)^(n-w-W.natDegree)) := by
  rw [average_to_label hm size wn x]
  unfold correlation
  have card : Fintype.card (Digits n)=2^n := by simp [Digits,ZMod.card]
  rw [card,←sum_div,bin_numerator_eq_actualPairBin,Nat.cast_pow,Nat.cast_ofNat,div_div]

/-- With raw shift counts instead, the same exact bin has only the
fibre-cardinality normalization. -/
theorem average_shiftedProfile_eq_pairBin {n w : ℕ} {W : F[X]} (hm : W.Monic)
    (size : W.natDegree+w≤n) (wn : w≤n) (x : Digits n) (s : Population) :
    average (boxMap W wn).ker (fun h => shiftedProfile s n (tail h)) x =
      actualPairBin (boxMap W wn x) s n / (2:ℝ)^(n-w-W.natDegree) := by
  rw [average_to_label hm size wn x]
  congr 1
  rw [←bin_numerator_eq_actualPairBin W wn (boxMap W wn x) s]
  apply sum_congr rfl
  intro h _
  have e := correlation_eq_shiftedProfile s h
  have card : Fintype.card (Digits n)=2^n := by simp [Digits,ZMod.card]
  unfold correlation at e
  rw [card,Nat.cast_pow,Nat.cast_ofNat] at e
  exact (div_left_inj₀ (by positivity : (2:ℝ)^n≠0)).mp e.symm

end
end SuperPolyChar2.Part53U3CorrelationNormalization
#print axioms SuperPolyChar2.Part53U3CorrelationNormalization.correlation_eq_shiftedProfile
#print axioms SuperPolyChar2.Part53U3CorrelationNormalization.bin_numerator_eq_actualPairBin
#print axioms SuperPolyChar2.Part53U3CorrelationNormalization.average_correlation_eq_pairBin
#print axioms SuperPolyChar2.Part53U3CorrelationNormalization.average_shiftedProfile_eq_pairBin
