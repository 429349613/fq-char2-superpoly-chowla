import SuperPolyChar2.Part53GeneralMovingBoxes
import SuperPolyChar2.Part53U3PrincipalGlue

/-! # Exact actual strict-linear-cutoff pair-bin normalization in the binary digit model -/
namespace SuperPolyChar2.Part53GeneralBoxNormalization
open Polynomial Finset Filter Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part53HayesBinary Part53ArithmeticBoxes Part53BoxParseval Part53RaySeries
open Part53MixedActualAssembly (primeProfile)
open Part53FixedRoughBinPrime Part53GeneralPooledLimit Part53GeneralFixedBoxes
open Part53GeneralMovingBoxes Part53DickmanBuchstab Part53ArithmeticBoxDensity
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 850000
attribute [local instance] fintypeMonicDegK
abbrev F := ZMod 2

/-- Actual rough, Möbius and Liouville profiles at the strict cutoff
`floor(n/u)+1`, on the same binary digits as the established Walsh layer. -/
def strictProfile (u : ℝ) (s : Population) (n : ℕ) (x : Part53HayesBinary.Digits n) : ℝ :=
  if Rough (strictCut u n) (monicOf x).val then (signWeight s (monicOf x).val).re else 0

/-- Raw shift counts on the actual strict rough layer. -/
def shiftedProfile (u : ℝ) (s : Population) (n : ℕ) (h : F[X]) : ℝ :=
  ∑ P ∈ monicIrredFinsetK F n,
    if Rough (strictCut u n) (P+h) then (signWeight s (P+h)).re else 0

private theorem sum_prime_digits {n : ℕ} (v : Part53HayesBinary.Digits n → ℝ) :
    (∑ x : Part53HayesBinary.Digits n, primeProfile n x * v x) =
    ∑ P ∈ monicIrredFinsetK F n, v (fun i => P.coeff i.val) := by
  classical
  let S := (univ : Finset (Part53HayesBinary.Digits n)).filter (fun x => Irreducible (monicOf x).val)
  have he : (∑ x : Part53HayesBinary.Digits n, primeProfile n x * v x) = ∑ x ∈ S, v x := by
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

/-- True shifted counts divided by the full layer cardinal, not by the
number of primes, agree with the digit correlation exactly. -/
theorem correlation_eq_shiftedProfile (u : ℝ) (s : Population)
    {n : ℕ} (h : Part53HayesBinary.Digits n) :
    correlation (primeProfile n) (strictProfile u s n) h =
      shiftedProfile u s n (tail h)/(2:ℝ)^n := by
  have card : Fintype.card (Part53HayesBinary.Digits n)=2^n := by simp [Part53HayesBinary.Digits,ZMod.card]
  unfold correlation shiftedProfile
  rw [sum_prime_digits,card,Nat.cast_pow,Nat.cast_ofNat]
  congr 1
  apply sum_congr rfl
  intro P hP
  obtain ⟨pm,_,pd⟩ := mem_monicIrredFinsetK_iff.mp hP
  let Q : MonicDegK F n := ⟨P,pm,pd⟩
  let x := (monicEquiv n).symm Q
  have xp : (monicOf x).val=P := congrArg Subtype.val ((monicEquiv n).apply_symm_apply Q)
  change strictProfile u s n (x+h) = _
  unfold strictProfile
  rw [monicOf_add,xp]

private theorem mem_roughMonics_layer {K : Type*} [Field K] [Fintype K] {n z : ℕ} {G : K[X]} :
    G ∈ roughMonics (K:=K) n z ↔ G.Monic ∧ G.natDegree=n ∧ Rough z G := by
  simp only [roughMonics,mem_filter,Part53FixedRoughBinPrime.monics,mem_image,mem_univ,
    true_and,Subtype.exists]
  constructor
  · rintro ⟨⟨P,hP,rfl⟩,hR⟩
    exact ⟨hP.1,hP.2,hR⟩
  · rintro ⟨hm,hd,hr⟩
    exact ⟨⟨G,⟨hm,hd⟩,rfl⟩,hr⟩
private theorem sum_rough_digits {n : ℕ} (u : ℝ) (s : Population) (v : F[X]→ℝ) :
    (∑ x : Part53HayesBinary.Digits n, strictProfile u s n x * v (monicOf x).val) =
      ∑ G ∈ roughMonics (K:=F) n (strictCut u n), (signWeight s G).re * v G := by
  classical
  let S := (univ : Finset (Part53HayesBinary.Digits n)).filter (fun x => Rough (strictCut u n) (monicOf x).val)
  have he : (∑ x : Part53HayesBinary.Digits n, strictProfile u s n x * v (monicOf x).val) =
      ∑ x ∈ S, (signWeight s (monicOf x).val).re * v (monicOf x).val := by
    unfold S
    rw [sum_filter]
    apply sum_congr rfl
    intro x _
    unfold strictProfile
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

theorem arithmeticPoint_tail {n w : ℕ} (W : F[X]) (wn : w≤n) (h : Part53HayesBinary.Digits n) :
    arithmeticPoint W w n (tail h) = boxMap W wn h := by
  apply Prod.ext
  · rfl
  · funext j
    exact tail_coeff h ⟨n-1-j.val,by have := j.isLt; omega⟩

private theorem digit_add_cancel {n : ℕ} (x y : Part53HayesBinary.Digits n) : x+(x+y)=y := by
  have xx : x+x=0 := by
    funext i
    exact CharTwo.add_self_eq_zero _
  rw [←add_assoc,xx,zero_add]

private theorem poly_add_cancel {n : ℕ} (x y : Part53HayesBinary.Digits n) :
    (monicOf x).val + (monicOf y).val = tail (x+y) := by
  change (X^n+tail x)+(X^n+tail y)=tail (x+y)
  rw [map_add]
  calc
    _ = X^n+X^n+(tail x+tail y) := by abel
    _ = _ := by rw [CharTwo.add_self_eq_zero,zero_add]

private theorem shifted_row_bin {n w : ℕ} (W : F[X]) (wn : w≤n)
    (c : AdjoinRoot W × Part53HayesBinary.Digits w) (u : ℝ) (s : Population) (x : Part53HayesBinary.Digits n) :
    (∑ h : Part53HayesBinary.Digits n, if boxMap W wn h=c then strictProfile u s n (x+h) else 0) =
      ∑ G ∈ roughMonics (K:=F) n (strictCut u n),
        if arithmeticPoint W w n (G+(monicOf x).val)=c then (signWeight s G).re else 0 := by
  let a (h : Part53HayesBinary.Digits n) := if boxMap W wn h=c then strictProfile u s n (x+h) else 0
  have move : (∑ h : Part53HayesBinary.Digits n,a h) = ∑ y : Part53HayesBinary.Digits n,a (x+y) :=
    (Fintype.sum_equiv (Equiv.addLeft x) (fun y=>a (x+y)) a (fun _=>rfl)).symm
  change (∑ h : Part53HayesBinary.Digits n,a h) = _
  rw [move]
  let v (G : F[X]) : ℝ := if arithmeticPoint W w n (G+(monicOf x).val)=c then 1 else 0
  calc
    _ = ∑ y : Part53HayesBinary.Digits n, strictProfile u s n y * v (monicOf y).val := by
      apply sum_congr rfl
      intro y _
      simp only [a,v,digit_add_cancel]
      rw [add_comm (monicOf y).val,poly_add_cancel,arithmeticPoint_tail W wn]
      split <;> simp_all
    _ = _ := by
      rw [sum_rough_digits u]
      apply sum_congr rfl
      intro G _
      unfold v
      split <;> simp_all

/-- Summing the unnormalized digit-correlation numerator over any
actual shift label gives exactly the arithmetic pair bin. -/
theorem bin_numerator_eq_actualPairBin {n w : ℕ} (W : F[X]) (wn : w≤n)
    (c : AdjoinRoot W × Part53HayesBinary.Digits w) (u : ℝ) (s : Population) :
    (∑ h ∈ (univ : Finset (Part53HayesBinary.Digits n)).filter (fun h=>boxMap W wn h=c),
      ∑ x : Part53HayesBinary.Digits n, primeProfile n x * strictProfile u s n (x+h)) = actualPairBin c u s n := by
  rw [sum_comm]
  have H (x : Part53HayesBinary.Digits n) :
      (∑ h ∈ ((univ : Finset (Part53HayesBinary.Digits n)).filter (fun h => boxMap W wn h=c)),
          primeProfile n x * strictProfile u s n (x+h)) =
      primeProfile n x * ∑ h : Part53HayesBinary.Digits n,
        if boxMap W wn h=c then strictProfile u s n (x+h) else 0 := by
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
  change (∑ h : Part53HayesBinary.Digits n, if boxMap W wn h=c then strictProfile u s n (x+h) else 0)=_
  rw [shifted_row_bin W wn c u s x,h]
  apply sum_congr rfl
  intro G _
  by_cases hc : arithmeticPoint W w n (G+P)=c <;> simp [hc]


private theorem average_to_label {n w : ℕ} {W : F[X]} (hm : W.Monic)
    (size : W.natDegree+w≤n) (wn : w≤n) (x : Part53HayesBinary.Digits n) (f : Part53HayesBinary.Digits n → ℝ) :
    average (boxMap W wn).ker f x =
      (∑ h ∈ (univ : Finset (Part53HayesBinary.Digits n)).filter (fun h => boxMap W wn h=boxMap W wn x),f h) /
        (2:ℝ)^(n-w-W.natDegree) := by
  let e : {h : Part53HayesBinary.Digits n // boxMap W wn h=boxMap W wn x} ≃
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
    ((univ : Finset (Part53HayesBinary.Digits n)).filter (fun h => boxMap W wn h=boxMap W wn x))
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
    (size : W.natDegree+w≤n) (wn : w≤n) (x : Part53HayesBinary.Digits n) (u : ℝ) (s : Population) :
    average (boxMap W wn).ker (correlation (primeProfile n) (strictProfile u s n)) x =
      actualPairBin (boxMap W wn x) u s n / ((2:ℝ)^n * (2:ℝ)^(n-w-W.natDegree)) := by
  rw [average_to_label hm size wn x]
  unfold correlation
  have card : Fintype.card (Part53HayesBinary.Digits n)=2^n := by simp [Part53HayesBinary.Digits,ZMod.card]
  rw [card,←sum_div,bin_numerator_eq_actualPairBin,Nat.cast_pow,Nat.cast_ofNat,div_div]


private theorem multiplier_eq_count_mul {M : F[X]} (hm : M.Monic) {k : ℕ}
    [Fintype (AdjoinRoot M)] [Fintype (Ray M k)]
    (c : AdjoinRoot M × Part53HayesBinary.Digits k) :
    multiplier k c.1 = (2:ℝ)^(M.natDegree+k)*localFactor c := by
  unfold multiplier localFactor
  rw [Part53U3PrincipalGlue.card_box hm,Part53U3PrincipalGlue.card_ray_eq_goodBox]
  push_cast
  unfold goodBoxCard
  ring

/-- The exact principal-box error identity on the two-prime scale.
The arithmetic error is multiplied by the ambient number of boxes,
not by the number of available unit classes. -/
theorem scaled_box_error_eq {M : F[X]} (hm : M.Monic) {k n : ℕ}
    [Fintype (AdjoinRoot M)] [Fintype (Ray M k)]
    (size : M.natDegree+k≤n) (kn : k≤n)
    (x : Part53HayesBinary.Digits n) (u : ℝ) (s : Population) :
    (n:ℝ)^2*average (boxMap M kn).ker
        (correlation (primeProfile n) (strictProfile u s n)) x -
      multiplier k (AdjoinRoot.mk M (tail x))*classicalConstant s u =
    (2:ℝ)^(M.natDegree+k)*error (boxMap M kn x) u s n := by
  let c := boxMap M kn x
  have pt := congrArg Prod.fst (arithmeticPoint_tail M kn x)
  change AdjoinRoot.mk M (tail x) = c.1 at pt
  rw [pt,average_correlation_eq_pairBin hm size kn,multiplier_eq_count_mul hm c]
  unfold error
  have q : (qK F:ℝ)=2 := by exact_mod_cast (show qK F=2 by decide)
  rw [q]
  let d := M.natDegree+k
  have de : d+(n-k-M.natDegree)=n := by dsimp [d]; omega
  have hp : (2:ℝ)^n=(2:ℝ)^d*(2:ℝ)^(n-k-M.natDegree) := by rw [←pow_add,de]
  change (n:ℝ)^2*(actualPairBin c u s n/((2:ℝ)^n*(2:ℝ)^(n-k-M.natDegree))) -
    (2:ℝ)^d*localFactor c*classicalConstant s u =
      (2:ℝ)^d*(((n:ℝ)/(2:ℝ)^n)^2*actualPairBin c u s n-localFactor c*classicalConstant s u)
  rw [hp]
  have H1 : (2:ℝ)^d ≠ 0 := by positivity
  have H2 : (2:ℝ)^(n-k-M.natDegree) ≠ 0 := by positivity
  field_simp [H1,H2]

/-- One schedule gives simultaneous error o(1) for the actual projected
correlations at every free shift. This statement controls the center,
and supplies no estimate on the deviation from that center. -/
theorem exists_normalized_moving_center
    (W : ℕ → F[X]) (hm : ∀ k, (W k).Monic)
    [∀ k, Fintype (AdjoinRoot (W k))] [∀ k, Fintype (Part53RaySeries.Ray (W k) k)]
    [∀ k, Fintype (MulChar (Part53RaySeries.Ray (W k) k) ℂ)]
    {u : ℝ} (hu : 1<u) (cap : ℕ → ℕ) (hcap : Tendsto cap atTop atTop)
    (extra : ℕ → ℕ → Prop) (hextra : ∀ k, ∀ᶠ n in atTop, extra k n) :
    ∃ w : ℕ → ℕ, Monotone w ∧ Tendsto w atTop atTop ∧
      (∀ᶠ n in atTop, (W (w n)).natDegree+w n≤n ∧ w n≤cap n ∧ extra (w n) n) ∧
      (∀ e > (0:ℝ), ∀ᶠ n in atTop, ∀ (kn : w n≤n)
        (x : Part53HayesBinary.Digits n) (s : Population),
        |(n:ℝ)^2*average (boxMap (W (w n)) kn).ker
          (correlation (primeProfile n) (strictProfile u s n)) x -
          multiplier (w n) (AdjoinRoot.mk (W (w n)) (tail x))*classicalConstant s u| < e) := by
  let weight (k : ℕ) := (2:ℝ)^((W k).natDegree+k)
  obtain ⟨w,hw,hw',hf,ha⟩ := actual_moving_box_uniform W u hu hm
    cap hcap weight (fun k => by dsimp [weight]; positivity) extra hextra
  refine ⟨w,hw,hw',hf,fun e he => ?_⟩
  filter_upwards [hf,ha e he] with n hh hn kn x s
  rw [scaled_box_error_eq (hm (w n)) hh.1 kn x u s,abs_mul,
    abs_of_nonneg (show 0≤(2:ℝ)^((W (w n)).natDegree+w n) by positivity)]
  exact hn (boxMap (W (w n)) kn x) s


end
end SuperPolyChar2.Part53GeneralBoxNormalization
#print axioms SuperPolyChar2.Part53GeneralBoxNormalization.correlation_eq_shiftedProfile
#print axioms SuperPolyChar2.Part53GeneralBoxNormalization.average_correlation_eq_pairBin

#print axioms SuperPolyChar2.Part53GeneralBoxNormalization.scaled_box_error_eq
#print axioms SuperPolyChar2.Part53GeneralBoxNormalization.exists_normalized_moving_center

