import SuperPolyChar2.Part53PrimePowerBox
import SuperPolyChar2.Part53ArithmeticBoxes

/-! # The actual normalized finite-box multiplier is the singular product -/
namespace SuperPolyChar2.Part53ArithmeticBoxDensity
open Polynomial Finset Char2Chowla.Part27a1
open Part53HayesBinary Part53ArithmeticBoxes Part53PrimePowerBox
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000

def goodBoxCard {W : B[X]} [Fintype (AdjoinRoot W)] (w : ℕ) (h : AdjoinRoot W) : ℕ :=
  (univ.filter (fun b : AdjoinRoot W × Digits w => IsUnit b.1 ∧ IsUnit (b.1+h))).card

def multiplier {W : B[X]} [Fintype (AdjoinRoot W)] (w : ℕ) (h : AdjoinRoot W) : ℝ :=
  (Fintype.card (AdjoinRoot W × Digits w):ℝ) * (goodBoxCard w h:ℝ) /
    (goodBoxCard w (0:AdjoinRoot W):ℝ)^2

/-- The normalized principal finite-box multiplier is exactly the
ordinary singular product, also when the screening modulus retains
prime powers. The good one-sided box count is goodBoxCard at shift zero. -/
theorem primePower_multiplier {I : Type*} [Fintype I]
    (P : I → B[X]) (m : I → ℕ) (pm : ∀ i, (P i).Monic)
    (cop : Pairwise (Function.onFun IsCoprime P))
    [∀ i, Fact (Irreducible (P i))]
    [∀ i, Fintype (AdjoinRoot (P i))]
    [∀ i, Fintype (AdjoinRoot ((P i)^(m i+1)))]
    [Fintype (AdjoinRoot (∏ i, (P i)^(m i+1)))]
    (w : ℕ) (h : AdjoinRoot (∏ i, (P i)^(m i+1))) :
    let cp : Pairwise (Function.onFun IsCoprime (fun i : I => (P i)^(m i+1))) :=
      fun _ _ ne => (cop ne).pow
    let hbar (i : I) : AdjoinRoot (P i) :=
      primePowerReduce (P i) (m i)
        (Part53AbsoluteRayBins.crtProduct (fun j => (P j)^(m j+1)) cp h i)
    multiplier w h =
      ∏ i, Part53AbsoluteRayBins.singular (2^(P i).natDegree:ℝ) (decide (hbar i=0)) := by
  dsimp only
  let W := ∏ i, (P i)^(m i+1)
  let cp : Pairwise (Function.onFun IsCoprime (fun i : I => (P i)^(m i+1))) :=
    fun _ _ ne => (cop ne).pow
  let e := Part53AbsoluteRayBins.crtProduct (fun i => (P i)^(m i+1)) cp
  let red (v : AdjoinRoot W) (i : I) := primePowerReduce (P i) (m i) (e v i)
  let beta (v : AdjoinRoot W) (i : I) : ℕ := if red v i=0 then 1 else 2
  let s (i : I) : ℝ := 2^(P i).natDegree
  let l (i : I) : ℝ := 2^(m i*(P i).natDegree)
  have s2 (i : I) : 2≤(2:ℕ)^(P i).natDegree := by
    calc
      _ = (2:ℕ)^1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Fact.out : Irreducible (P i)).natDegree_pos
  have s2R (i : I) : 2 ≤ s i := by dsimp only [s]; exact_mod_cast s2 i
  have wm : W.Monic := monic_prod_of_monic _ _ (fun i _ => (pm i).pow _)
  have wd : W.natDegree = ∑ i,(m i+1)*(P i).natDegree := by
    dsimp [W]
    rw [natDegree_prod_of_monic _ _ (fun i _ => (pm i).pow _)]
    simp_rw [(pm _).natDegree_pow]
  have cardW : Fintype.card (AdjoinRoot W)=2^W.natDegree := by
    rw [Fintype.card_congr (AdjoinRoot.powerBasisAux' wm).equivFun.toEquiv]
    simp [ZMod.card]
  have allC : (Fintype.card (AdjoinRoot W × Digits w):ℝ)=
      (2:ℝ)^w * ∏ i,s i*l i := by
    rw [Fintype.card_prod,cardW,Fintype.card_fun,Fintype.card_fin,ZMod.card,
      Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,wd,mul_comm]
    congr 1
    rw [←prod_pow_eq_pow_sum]
    apply prod_congr rfl
    intro i _
    dsimp only [s,l]
    rw [add_mul,one_mul,pow_add,mul_comm]
  have good (v : AdjoinRoot W) : (goodBoxCard w v:ℝ)=
      (2:ℝ)^w * ∏ i,(s i-(beta v i:ℝ))*l i := by
    unfold goodBoxCard
    have E := primePower_absolute_pair_count P m pm cop w v
    change (univ.filter (fun x : AdjoinRoot W × Digits w => IsUnit x.1 ∧ IsUnit (x.1+v))).card =
      2^w * ∏ i,(2^(P i).natDegree-beta v i)*2^(m i*(P i).natDegree) at E
    rw [E,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_prod]
    congr 1
    apply prod_congr rfl
    intro i _
    have b2 : beta v i≤2 := by dsimp only [beta]; split <;> decide
    rw [Nat.cast_mul,Nat.cast_sub (b2.trans (s2 i)),Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
  have b0 (i : I) : beta 0 i=1 := by simp [beta,red]
  change (Fintype.card (AdjoinRoot W × Digits w):ℝ)*(goodBoxCard w h:ℝ)/
    (goodBoxCard w (0:AdjoinRoot W):ℝ)^2 =
    ∏ i, Part53AbsoluteRayBins.singular (s i) (decide (red h i=0))
  rw [allC,good h,good 0]
  simp_rw [b0,Nat.cast_one]
  rw [mul_mul_mul_comm,mul_pow,show (2:ℝ)^w*2^w=((2:ℝ)^w)^2 by ring,
    mul_div_mul_left _ _ (by positivity : ((2:ℝ)^w)^2≠0)]
  rw [←prod_mul_distrib,←prod_pow,←prod_div_distrib]
  apply prod_congr rfl
  intro i _
  have L : l i≠0 := by dsimp only [l]; positivity
  have N : s i-1≠0 := by linarith [s2R i]
  by_cases z : red h i=0
  · simp only [beta,z,ite_true,Nat.cast_one,decide_true,Part53AbsoluteRayBins.singular]
    field_simp [L,N]
  · simp only [beta,z,ite_false,Nat.cast_ofNat,decide_false,Part53AbsoluteRayBins.singular,Bool.false_eq_true]
    field_simp [L,N]

/-- On a polynomial shift, each local test in the normalized multiplier
is exactly divisibility by that prime, as in the typical-tail theorem. -/
theorem primePower_multiplier_shift {I : Type*} [Fintype I]
    (P : I → B[X]) (m : I → ℕ) (pm : ∀ i, (P i).Monic)
    (cop : Pairwise (Function.onFun IsCoprime P))
    [∀ i, Fact (Irreducible (P i))]
    [∀ i, Fintype (AdjoinRoot (P i))]
    [∀ i, Fintype (AdjoinRoot ((P i)^(m i+1)))]
    [Fintype (AdjoinRoot (∏ i, (P i)^(m i+1)))]
    (w : ℕ) (h : B[X]) :
    multiplier w (AdjoinRoot.mk (∏ i, (P i)^(m i+1)) h) =
      ∏ i, Part53AbsoluteRayBins.singular (2^(P i).natDegree:ℝ) (decide (P i ∣ h)) := by
  rw [primePower_multiplier P m pm cop]
  apply prod_congr rfl
  intro i _
  dsimp only
  change Part53AbsoluteRayBins.singular (2^(P i).natDegree:ℝ)
    (decide (AdjoinRoot.mk (P i) h=0)) = _
  by_cases hd : P i ∣ h
  · have hz : AdjoinRoot.mk (P i) h=0 := AdjoinRoot.mk_eq_zero.mpr hd
    simp [hd,hz]
  · have hn : AdjoinRoot.mk (P i) h≠0 := fun hz => hd (AdjoinRoot.mk_eq_zero.mp hz)
    simp [hd,hn]
end
end SuperPolyChar2.Part53ArithmeticBoxDensity
#print axioms SuperPolyChar2.Part53ArithmeticBoxDensity.primePower_multiplier


#print axioms SuperPolyChar2.Part53ArithmeticBoxDensity.primePower_multiplier_shift



