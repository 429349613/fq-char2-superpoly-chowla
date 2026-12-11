import SuperPolyChar2.Part53ActualFrequencyBridge
import SuperPolyChar2.Part53RayTransport

/-! # Actual arithmetic boxes in the binary additive shift space -/
namespace SuperPolyChar2.Part53ArithmeticBoxes
open Polynomial Finset Char2Chowla.Part27a1
open Part53HayesBinary Part53ActualFrequencyBridge Part53BoxParseval
open scoped Classical
noncomputable section
set_option maxHeartbeats 850000
abbrev B := ZMod 2

/-- Low-to-high coefficients of the freely varying tail. -/
def tail {n : ℕ} : Digits n →+ B[X] where
  toFun x := ∑ i : Fin n, monomial i.val (x i)
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply,map_add,sum_add_distrib]

theorem tail_coeff {n : ℕ} (x : Digits n) (i : Fin n) :
    (tail x).coeff i.val=x i := by
  change (∑ j : Fin n, monomial j.val (x j)).coeff i.val=_
  rw [finsetSum_coeff,sum_eq_single i]
  · simp
  · intro j _ ne
    have dd : j.val≠i.val := fun e => ne (Fin.ext e)
    simp [coeff_monomial,Ne.symm dd]
  · simp

theorem tail_coeff_ge {n : ℕ} (x : Digits n) {j : ℕ} (hj : n≤j) :
    (tail x).coeff j=0 := by
  change (∑ i : Fin n, monomial i.val (x i)).coeff j=_
  rw [finsetSum_coeff]
  apply sum_eq_zero
  intro i _
  have dd : i.val≠j := by have := i.isLt; omega
  simp [coeff_monomial,Ne.symm dd]

theorem tail_degree {n : ℕ} (x : Digits n) : (tail x).degree < (n:WithBot ℕ) := by
  exact (degree_lt_iff_coeff_zero _ _).mpr (fun j hj => tail_coeff_ge x hj)

def monicOf {n : ℕ} (x : Digits n) : MonicDegK B n := by
  have d : (tail x).degree < (X^n : B[X]).degree := by
    rw [degree_X_pow]
    exact tail_degree x
  exact ⟨X^n+tail x,(monic_X_pow n).add_of_left d,
    (natDegree_add_eq_left_of_degree_lt d).trans (natDegree_X_pow n)⟩

theorem monicOf_coeff {n : ℕ} (x : Digits n) (i : Fin n) :
    (monicOf x).val.coeff i.val=x i := by
  change (X^n+tail x).coeff i.val=_
  have dd : n≠i.val := by have := i.isLt; omega
  simp [coeff_X_pow,Ne.symm dd,tail_coeff]

/-- The actual monic layer is an affine translate of the binary digit space. -/
def monicEquiv (n : ℕ) : Digits n ≃ MonicDegK B n where
  toFun := monicOf
  invFun P i := P.val.coeff i.val
  left_inv x := funext (monicOf_coeff x)
  right_inv P := by
    apply Subtype.ext
    ext j
    by_cases low : j<n
    · exact monicOf_coeff (fun i : Fin n => P.val.coeff i.val) ⟨j,low⟩
    · obtain eq|gt := eq_or_lt_of_le (Nat.le_of_not_gt low)
      · subst j
        let Q := monicOf (fun i : Fin n => P.val.coeff i.val)
        change Q.val.coeff n = P.val.coeff n
        have C (A : MonicDegK B n) : A.val.coeff n = 1 :=
          (congrArg A.val.coeff A.property.2.symm).trans
            ((coeff_natDegree (p:=A.val)).trans A.property.1.leadingCoeff)
        exact (C Q).trans (C P).symm
      · rw [coeff_eq_zero_of_natDegree_lt,coeff_eq_zero_of_natDegree_lt]
        · rw [P.property.2]; exact gt
        · rw [(monicOf (fun i : Fin n => P.val.coeff i.val)).property.2]; exact gt

/-- Highest w free coefficients, in the actual top-digit/reversal order. -/
def top {n w : ℕ} (wn : w≤n) : Digits n →+ Digits w where
  toFun x j := x ⟨n-1-j.val,by have := j.isLt; omega⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def boxMap {n w : ℕ} (W : B[X]) (wn : w≤n) :
    Digits n →+ AdjoinRoot W × Digits w :=
  ((AdjoinRoot.mk W).toAddMonoidHom.comp tail).prod (top wn)

/-- Consequently the residue is the true monic residue up to its fixed
leading-term offset; there is no condition on the modulus here. -/
theorem box_residue_monic {n w : ℕ} (W : B[X]) (wn : w≤n) (x : Digits n) :
    AdjoinRoot.mk W (monicOf x).val =
      AdjoinRoot.mk W ((X:B[X])^n)+(boxMap W wn x).1 := by
  change AdjoinRoot.mk W ((X:B[X])^n+tail x) = _
  rw [map_add]
  rfl

theorem box_top_monic {n w : ℕ} (W : B[X]) (wn : w≤n) (x : Digits n) (j : Fin w) :
    (boxMap W wn x).2 j=(monicOf x).val.coeff (n-1-j.val) :=
  (monicOf_coeff x ⟨n-1-j.val,by have := j.isLt; omega⟩).symm

/-- The Laurent residue functional for the actual finite additive phase. -/
def laurent (M a : B[X]) : B[X] →+ B where
  toFun x := ((X*(a*x)) /ₘ M).coeff 0
  map_zero' := by simp
  map_add' x y := by simp only [mul_add,add_divByMonic,coeff_add]

private theorem laurent_monomial (M a : B[X]) (j : ℕ) (v : B) :
    laurent M a (monomial j v)=ratBit M a j*v := by
  have binary : ∀ u : B,u=0 ∨ u=1 := by decide
  rcases binary v with z|o
  · simp [z]
  · rw [o,mul_one,←X_pow_eq_monomial]
    rfl

theorem pairing_ratBit {n : ℕ} (M a : B[X]) (x : Digits n) :
    pairing (fun i : Fin n => ratBit M a i.val) x=laurent M a (tail x) := by
  change (∑ i : Fin n,ratBit M a i.val*x i)=laurent M a (∑ i : Fin n,monomial i.val (x i))
  rw [map_sum]
  exact sum_congr rfl (fun i _ => (laurent_monomial M a i.val (x i)).symm)

private theorem laurent_period {M : B[X]} (hm : M.Monic) (a x y : B[X])
    (d : M ∣ x-y) : laurent M a x=laurent M a y := by
  have Z : laurent M a (x-y)=0 := by
    obtain ⟨c,e⟩ := d
    rw [e]
    change ((X*(a*(M*c)))/ₘ M).coeff 0=0
    rw [show X*(a*(M*c))=M*(X*(a*c)) by ring,
      mul_divByMonic_cancel_left _ hm,coeff_X_mul_zero]
  rwa [map_sub,sub_eq_zero] at Z

private theorem upper_pairing_of_top {n k w : ℕ} (wn : w≤n) (kw : k≤w)
    (b : Digits k) {x y : Digits n} (topEq : top wn x=top wn y) :
    pairing (upperBit b) x=pairing (upperBit b) y := by
  unfold pairing
  apply sum_congr rfl
  intro i _
  by_cases low : i.val<n-k
  · rw [upperBit_zero_below b i low,zero_mul,zero_mul]
  · let j : Fin w := ⟨n-1-i.val,by have := i.isLt; omega⟩
    have E := congrFun topEq j
    have IJ : (⟨n-1-j.val,by have := j.isLt; omega⟩ : Fin n)=i :=
      Fin.ext (by dsimp [j]; have := i.isLt; omega)
    change x (⟨n-1-j.val,_⟩ : Fin n)=y ⟨n-1-j.val,_⟩ at E
    rw [IJ] at E
    rw [E]

/-- Every genuine rational-plus-top frequency with denominator dividing W
and height covered by the box is retained. In particular this applies to
all such modes with total conductor at most w. -/
theorem arithmetic_mode_retained {n k w : ℕ} {M W : B[X]}
    (hm : M.Monic) (dvd : M ∣ W) (wn : w≤n) (kw : k≤w)
    (a : B[X]) (b : Digits k) :
    (fun i : Fin n => ratBit M a i.val+upperBit b i) ∈ retained (boxMap W wn).ker := by
  apply (retained_ker_iff (boxMap W wn) _).mpr
  intro x y e
  have residue : AdjoinRoot.mk W (tail x)=AdjoinRoot.mk W (tail y) := congrArg Prod.fst e
  have ht : top wn x=top wn y := congrArg Prod.snd e
  have R : pairing (fun i : Fin n => ratBit M a i.val) x =
      pairing (fun i : Fin n => ratBit M a i.val) y := by
    rw [pairing_ratBit,pairing_ratBit]
    exact laurent_period hm a _ _ (dvd.trans (AdjoinRoot.mk_eq_mk.mp residue))
  have T := upper_pairing_of_top wn kw b ht
  have comb (v : Digits n) :
      pairing (fun i : Fin n => ratBit M a i.val+upperBit b i) v =
        pairing (fun i : Fin n => ratBit M a i.val) v+pairing (upperBit b) v := by
    simp only [pairing,add_mul,sum_add_distrib]
  unfold walsh
  rw [comb,comb,R,T]

theorem low_conductor_retained {n k w : ℕ} {M W : B[X]} (hm : M.Monic)
    (dvd : M ∣ W) (wn : w≤n) (size : M.natDegree+k≤w) (a : B[X]) (b : Digits k) :
    (fun i : Fin n => ratBit M a i.val+upperBit b i) ∈ retained (boxMap W wn).ker :=
  arithmetic_mode_retained hm dvd wn (by omega) a b

/-- The arithmetic coordinates on the actual monic layer. -/
def absoluteBox {n w : ℕ} (W : B[X]) (_wn : w≤n) (P : MonicDegK B n) :
    AdjoinRoot W × Digits w :=
  (AdjoinRoot.mk W P.val, fun j => P.val.coeff (n-1-j.val))

theorem absoluteBox_eq_iff {n w : ℕ} (W : B[X]) (wn : w≤n) (x y : Digits n) :
    absoluteBox W wn (monicOf x)=absoluteBox W wn (monicOf y) ↔
      boxMap W wn x=boxMap W wn y := by
  have E (v : Digits n) :
      absoluteBox W wn (monicOf v) =
        (AdjoinRoot.mk W ((X:B[X])^n),0)+boxMap W wn v := by
    apply Prod.ext
    · exact box_residue_monic W wn v
    · funext j
      change _ = 0+(boxMap W wn v).2 j
      rw [zero_add,box_top_monic]
      rfl
  rw [E,E]
  exact ⟨fun h => add_left_cancel h,fun h => congrArg (_ + ·) h⟩

def fibreEquiv {n w : ℕ} (W : B[X]) (wn : w≤n) (x : Digits n) :
    (boxMap W wn).ker ≃
      {P : MonicDegK B n // absoluteBox W wn P=absoluteBox W wn (monicOf x)} :=
  ((Equiv.addLeft x).subtypeEquiv (fun h => by
    change boxMap W wn h=0 ↔ boxMap W wn (x+h)=boxMap W wn x
    rw [map_add]
    exact ⟨fun H => by rw [H,add_zero],fun H => add_left_cancel (H.trans (add_zero _).symm)⟩)).trans
  ((monicEquiv n).subtypeEquiv (fun y => (absoluteBox_eq_iff W wn y x).symm))

/-- Kernel averaging in the Walsh variance is exactly averaging over
the corresponding absolute monic residue/top-digit box. -/
theorem average_eq_absoluteBox {n w : ℕ} (W : B[X]) (wn : w≤n)
    (f : MonicDegK B n → ℝ) (x : Digits n)
    [Fintype (MonicDegK B n)] :
    average (boxMap W wn).ker (fun y => f (monicOf y)) x =
      (∑ P : {P : MonicDegK B n // absoluteBox W wn P=absoluteBox W wn (monicOf x)},f P.val) /
        (Fintype.card {P : MonicDegK B n //
          absoluteBox W wn P=absoluteBox W wn (monicOf x)}:ℝ) := by
  let _ : DecidablePred (fun a : Digits n => a ∈ (boxMap W wn).ker) :=
    fun a => Classical.propDecidable (a ∈ (boxMap W wn).ker)
  let e := fibreEquiv W wn x
  have D := Fintype.card_congr e
  have S := Fintype.sum_equiv e
    (fun h : (boxMap W wn).ker => f (monicOf (x+(h:Digits n))))
    (fun P => f P.val) (fun _ => rfl)
  unfold average
  exact congrArg₂ (fun a b : ℝ => a/b) S (congrArg (Nat.cast : ℕ → ℝ) D)
/-- Adding a binary shift corresponds to adding its actual free polynomial. -/
theorem monicOf_add {n : ℕ} (x h : Digits n) :
    (monicOf (x+h)).val = (monicOf x).val+tail h := by
  change X^n+tail (x+h)=(X^n+tail x)+tail h
  rw [map_add,add_assoc]

/-- Exact off-box variance for the physically defined arithmetic fiber average. -/
theorem arithmetic_offbox_variance {n w : ℕ} (W : B[X]) (wn : w≤n)
    (f g : Digits n → ℝ) [Fintype (MonicDegK B n)] :
    (∑ x, (correlation f g x -
      ((∑ P : {P : MonicDegK B n // absoluteBox W wn P=absoluteBox W wn (monicOf x)},
        correlation f g ((monicEquiv n).symm P.val)) /
       (Fintype.card {P : MonicDegK B n //
         absoluteBox W wn P=absoluteBox W wn (monicOf x)}:ℝ)))^2) /
      (Fintype.card (Digits n):ℝ) =
      ∑ a ∈ (univ : Finset (Digits n)) \ retained (boxMap W wn).ker,
        (transform f a*transform g a)^2 := by
  have E (x : Digits n) := average_eq_absoluteBox W wn
    (fun P => correlation f g ((monicEquiv n).symm P)) x
  have G : (fun y : Digits n => correlation f g ((monicEquiv n).symm (monicOf y))) =
      correlation f g := by
    funext y
    rw [show monicOf y=monicEquiv n y by rfl,(monicEquiv n).symm_apply_apply]
  simp_rw [G] at E
  simp_rw [←E]
  exact average_offbox_variance (boxMap W wn).ker f g
end
end SuperPolyChar2.Part53ArithmeticBoxes
#print axioms SuperPolyChar2.Part53ArithmeticBoxes.monicEquiv
#print axioms SuperPolyChar2.Part53ArithmeticBoxes.low_conductor_retained

#print axioms SuperPolyChar2.Part53ArithmeticBoxes.average_eq_absoluteBox


#print axioms SuperPolyChar2.Part53ArithmeticBoxes.arithmetic_offbox_variance

