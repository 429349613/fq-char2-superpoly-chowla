import SuperPolyChar2.Part53VaughanLayers

namespace SuperPolyChar2.Part53AdditiveMinorArc
open Polynomial Finset Part46f Part46h1 Part53VaughanLayers
open Part53ArithmeticBoxes Part53ActualTypeIIRank Part53HayesBinary Part53ActualFrequencyBridge
open Part52PrimeVaughan Part53AdditiveVaughanArithmetic Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical
noncomputable section
abbrev F := ZMod 2

def TrueMinor {n : ℕ} (R : ℕ) (gamma : Digits n) : Prop :=
   ¬ ∃ N c : F[X], ∃ k : ℕ, k ≤ n ∧ N.Monic ∧
     IsUnit (AdjoinRoot.mk N c) ∧ N.natDegree+k≤2*R ∧
     ∃ b : Digits k, ∀ i : Fin n, gamma i=ratBit N c i.val+upperBit b i

/-- Uniform additive minor-arc bound on the entire degree-n Mangoldt sum.
Squared form avoids rounding or square-root artifacts. -/
theorem mangoldt_minor_squared {n R : ℕ} (hn : R<n) (gamma : Digits n)
    (hminor : TrueMinor R gamma) :
    ((∑ G ∈ monics F n, (mangoldt G : ℝ)*asSign (digitFunctional gamma G)) / (2:ℝ)^n)^2 ≤
      ((n+1:ℕ):ℝ)^7 / (2:ℝ)^R := by
  have hoff : ¬ ∃ M a : F[X], M.Monic ∧ IsUnit (AdjoinRoot.mk M a) ∧
      M.natDegree≤R+R ∧ ∀ i : Fin n, gamma i=ratBit M a i.val := by
    rintro ⟨M,a,hm,ha,hd,he⟩
    apply hminor
    refine ⟨M,a,0,by omega,hm,ha,by omega,0,?_⟩
    intro i
    rw [upperBit_zero_below (0 : Digits 0) i (by simp),add_zero]
    exact he i
  rw [mangoldt_phase_off_typeI hn gamma hoff, sum_div]
  let a := Part53AdditiveVaughanArithmetic.convolution
    (fun D : F[X] => muK D - cutWeight R muK D) (fun _=>1)
  let S := (range (n+1)).filter (fun j => R<j ∧ R<n-j)
  let T (j : ℕ) := ∑ D ∈ monics F j, ∑ G ∈ monics F (n-j),
      (a D : ℝ) * (mangoldt G : ℝ) * asSign (digitFunctional gamma (D*G))
  change (∑ j ∈ S, T j / (2:ℝ)^n)^2 ≤ _
  have hlocal (j) (hj : j ∈ S) :
      (T j / (2:ℝ)^n)^2 ≤ ((n+1:ℕ):ℝ)^5 / (2:ℝ)^R := by
    obtain ⟨hr,hl,hu⟩ := mem_filter.mp hj
    have hAlt : j ≤ n := by have := mem_range.mp hr; omega
    let B := n-j
    let r := (distributionMatrix (digitFunctional gamma) j B).rank
    have hrank : R ≤ r := rank_at_least_off_ray gamma (by omega)
      (by omega) (by dsimp [B]; omega) (fun ⟨M,c,k,hk,hm,hc,hd,b,he⟩ =>
        hminor ⟨M,c,k,hk,hm,hc,by omega,b,he⟩)
    have rle : r≤j := by
      simpa [r] using (distributionMatrix (digitFunctional gamma) j B).rank_le_card_height
    have poweq : (2:ℝ)^n=(2:ℝ)^B*(2:ℝ)^j := by
      rw [←pow_add,show B+j=n by dsimp [B]; omega]
    have hlayer : (T j / (2:ℝ)^B)^2 ≤ ((j+1:ℕ):ℝ)^3*(B:ℝ)^2*(2:ℝ)^(2*j-r) :=
      mangoldt_typeII_layer_bound (A:=j) (B:=B) (by dsimp [B]; omega) R (digitFunctional gamma)
    have hcA : ((j+1:ℕ):ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast (by omega : j+1≤n+1)
    have hcB : (B:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast (by dsimp [B]; omega : B≤n+1)
    have hmul : ((j+1:ℕ):ℝ)^3*(B:ℝ)^2 ≤ ((n+1:ℕ):ℝ)^5 := by
      rw [show 5=3+2 by decide,pow_add]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) hcA _)
        (pow_le_pow_left₀ (by positivity) hcB _) (by positivity) (by positivity)
    have he : 2*j-r+R≤2*j := by omega
    have hp : (2:ℝ)^(2*j-r) * (2:ℝ)^R ≤ ((2:ℝ)^j)^2 := by
      rw [←pow_add,pow_two,←pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    rw [poweq,←div_div,div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ (((j+1:ℕ):ℝ)^3*(B:ℝ)^2*(2:ℝ)^(2*j-r)) * (2:ℝ)^R :=
        mul_le_mul_of_nonneg_right hlayer (by positivity)
      _ = (((j+1:ℕ):ℝ)^3*(B:ℝ)^2) * ((2:ℝ)^(2*j-r) * (2:ℝ)^R) := by ring
      _ ≤ _ := mul_le_mul hmul hp (by positivity) (by positivity)
  have hc : (S.card:ℝ) ≤ ((n+1:ℕ):ℝ) := by
    exact_mod_cast (card_filter_le _ _).trans_eq (card_range _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ))
    (fun j => T j/(2:ℝ)^n)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hcs
  exact hcs.trans (by
    calc
      _ ≤ (S.card:ℝ) * ∑ _j ∈ S, (((n+1:ℕ):ℝ)^5 / (2:ℝ)^R) :=
        mul_le_mul_of_nonneg_left (sum_le_sum hlocal) (by positivity)
      _ = (S.card:ℝ)^2 * (((n+1:ℕ):ℝ)^5 / (2:ℝ)^R) := by
        simp only [sum_const,nsmul_eq_mul]; ring
      _ ≤ ((n+1:ℕ):ℝ)^2 * (((n+1:ℕ):ℝ)^5 / (2:ℝ)^R) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc _) (by positivity)
      _ = _ := by ring)


/-- Reindex the additive Mangoldt sum as prime powers without assuming the
phase is multiplicative. The phase is applied at the actual polynomial P^e. -/
theorem mangoldt_phase_prime_powers {K : Type*} [Field K] [Fintype K]
    (phase : K[X] → ℝ) (n : ℕ) :
    (∑ G ∈ monics K n, (mangoldt G : ℝ)*phase G) =
    ∑ d ∈ n.divisors, ∑ P ∈ monicIrredFinsetK K d, (d:ℝ)*phase (P^(n/d)) := by
  have he (G) (hg : G∈monics K n) : G.natDegree=n := (mem_monic_layer.mp hg).2
  rw [sum_congr rfl (fun G hg => by rw [mangoldt,he G hg])]
  simp only [primePowerWeight,Int.cast_sum,sum_mul,Int.cast_ite,Int.cast_natCast,Int.cast_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  rw [sum_comm]
  apply sum_congr rfl
  intro P hp
  obtain ⟨pm,_,pd⟩ := mem_monicIrredFinsetK_iff.mp hp
  let Q := P^(n/d)
  have qm : Q.Monic := pm.pow _
  have qd : Q.natDegree=n := by
    dsimp [Q]
    rw [pm.natDegree_pow,pd,Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)]
  change (∑ G ∈ monics K n, (if Q ∣ G then (d:ℝ) else 0)*phase G) = (d:ℝ)*phase Q
  rw [sum_eq_single Q]
  · simp
  · intro G hg hne
    have nd : ¬ Q ∣ G := by
      intro h
      exact hne (eq_of_monic_of_dvd_of_natDegree_le qm (mem_monic_layer.mp hg).1 h
        (by rw [he G hg,qd]))
    simp [nd]
  · intro h
    exact (h (mem_monic_layer.mpr ⟨qm,qd⟩)).elim

/-- Proper-prime-power error valid for an arbitrary bounded additive phase,
not a multiplicative character. -/
theorem additive_proper_prime_power_error {K : Type*} [Field K] [Fintype K] [CharP K 2]
    (phase : K[X] → ℝ) (hp : ∀ G, |phase G|≤1) {n : ℕ} (hn : 0<n) :
    |(∑ G ∈ monics K n, (mangoldt G : ℝ)*phase G) -
        (n:ℝ)*∑ P ∈ monicIrredFinsetK K n, phase P| ≤
        (n:ℝ)*(Real.sqrt (qK K))^n := by
  rw [mangoldt_phase_prime_powers]
  let row (d : ℕ) := ∑ P ∈ monicIrredFinsetK K d,(d:ℝ)*phase (P^(n/d))
  have er : (∑ d ∈ n.divisors,row d) - (n:ℝ)*∑ P ∈ monicIrredFinsetK K n, phase P =
      ∑ d ∈ n.properDivisors, row d := by
    rw [← Nat.insert_self_properDivisors hn.ne',sum_insert Nat.self_notMem_properDivisors]
    simp only [row,Nat.div_self hn,pow_one,←mul_sum]
    ring
  change |(∑ d ∈ n.divisors,row d) - (n:ℝ)*∑ P ∈ monicIrredFinsetK K n, phase P| ≤ _
  rw [er]
  have q0 := (qK_cast_pos (K:=K)).le
  have q1 : (1:ℝ)≤qK K := by linarith [qK_cast_ge_two (K:=K)]
  have root1 := Real.one_le_sqrt.mpr q1
  have bound (d : ℕ) (hd : d∈n.properDivisors) : |row d|≤(Real.sqrt (qK K))^n := by
    obtain ⟨hdn,lt⟩ := Nat.mem_properDivisors.mp hd
    have dp := Nat.pos_of_mem_properDivisors hd
    have twice : 2*d≤n := by
      obtain ⟨k,rfl⟩ := hdn
      by_cases hk : 2≤k
      · simpa [mul_comm] using Nat.mul_le_mul_left d hk
      · interval_cases k <;> simp_all
    have rowbd : |row d| ≤ d * (Iq K d : ℝ) := by
      apply (abs_sum_le_sum_abs ..).trans
      calc
        _ ≤ ∑ _P ∈ monicIrredFinsetK K d,(d:ℝ) := sum_le_sum fun P _ => by
          rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (d:ℝ))]
          exact mul_le_of_le_one_right (by positivity) (hp _)
        _ = _ := by simp only [sum_const,nsmul_eq_mul,Iq];ring
    calc |row d| ≤ d*(Iq K d:ℝ) := rowbd
         _ ≤ (qK K:ℝ)^d := by exact_mod_cast Iq_upper_bound (K:=K) dp
         _ = (Real.sqrt (qK K))^(2*d) := by rw [pow_mul,Real.sq_sqrt q0]
         _ ≤ _ := pow_le_pow_right₀ root1 twice
  apply (abs_sum_le_sum_abs ..).trans ((sum_le_sum bound).trans ?_)
  have count : n.properDivisors.card ≤ n := by
    simpa using (card_le_card (show n.properDivisors ⊆ range n from
      fun d hd => mem_range.mpr (Nat.mem_properDivisors.mp hd).2))
  simp only [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast count) (by positivity)


/-- Uniform true minor-arc bound for the actual binary prime Fourier
numerator, including proper prime powers. -/
theorem prime_minor_squared {n R : ℕ} (hn : R<n) (gamma : Digits n)
    (hminor : TrueMinor R gamma) :
    (((n:ℝ)*∑ P ∈ monicIrredFinsetK F n, asSign (digitFunctional gamma P)) / (2:ℝ)^n)^2 ≤
      2 * (((n+1:ℕ):ℝ)^7 / (2:ℝ)^R + (n:ℝ)^2 / (2:ℝ)^n) := by
  let phase (P : F[X]) := asSign (digitFunctional gamma P)
  let M := ∑ G ∈ monics F n, (mangoldt G : ℝ) * phase G
  let T := (n:ℝ) * ∑ P ∈ monicIrredFinsetK F n, phase P
  have hp (P : F[X]) : |phase P|≤1 := by
    rcases (by decide : ∀ x : F, x=0 ∨ x=1) (digitFunctional gamma P) with h|h
    · simp [phase,asSign,h,Char2Chowla.Part1.signZ2_zero]
    · simp [phase,asSign,h,Char2Chowla.Part1.signZ2_one]
  have err := additive_proper_prime_power_error phase hp (show 0<n by omega)
  have hq : qK F=2 := by simp [qK,F]
  rw [hq,Nat.cast_ofNat] at err
  change |M-T| ≤ (n:ℝ)*(Real.sqrt 2)^n at err
  have esq : ((M-T)/(2:ℝ)^n)^2 ≤ (n:ℝ)^2/(2:ℝ)^n := by
    rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
    have e := pow_le_pow_left₀ (abs_nonneg (M-T)) err 2
    rw [sq_abs,mul_pow,←pow_mul,Nat.mul_comm n 2,pow_mul (Real.sqrt 2) 2 n,
      Real.sq_sqrt (by norm_num : (0:ℝ)≤2)] at e
    calc
      _ ≤ ((n:ℝ)^2 * (2:ℝ)^n) * (2:ℝ)^n :=
        mul_le_mul_of_nonneg_right e (by positivity)
      _ = _ := by ring
  have m2 : (M/(2:ℝ)^n)^2 ≤ ((n+1:ℕ):ℝ)^7 / (2:ℝ)^R :=
    mangoldt_minor_squared hn gamma hminor
  change (T/(2:ℝ)^n)^2 ≤ _
  have eq : T/(2:ℝ)^n=M/(2:ℝ)^n-(M-T)/(2:ℝ)^n := by ring
  rw [eq]
  nlinarith [sq_nonneg (M/(2:ℝ)^n+(M-T)/(2:ℝ)^n)]


/-- Prime indicator on the actual digit box, ready for off-box Parseval. -/
def primeDigits {n : ℕ} (x : Digits n) : ℝ :=
  if Irreducible (monicOf x).val then 1 else 0

theorem transform_primeDigits {n : ℕ} (gamma : Digits n) :
    Part53BoxParseval.transform primeDigits gamma =
    (∑ P ∈ monicIrredFinsetK F n, asSign (digitFunctional gamma P)) / (2:ℝ)^n := by
  have hcard : Fintype.card (Digits n)=2^n := by simp [Digits,ZMod.card]
  unfold Part53BoxParseval.transform
  rw [hcard,Nat.cast_pow,Nat.cast_ofNat]
  congr 1
  classical
  let good := (univ : Finset (Digits n)).filter (fun x => Irreducible (monicOf x).val)
  have E : (∑ x : Digits n, primeDigits x * walsh gamma x) = ∑ x ∈ good, walsh gamma x := by
    unfold good
    rw [sum_filter]
    apply sum_congr rfl
    intro x _
    unfold primeDigits
    split <;> simp_all
  rw [E]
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
    rw [digitFunctional_agrees,Part53TypeIRayBridge.additiveEval_pairing]
    simp only [monicOf_coeff,walsh,asSign]

theorem prime_transform_minor_squared {n R : ℕ} (hn : R<n) (gamma : Digits n)
    (hminor : TrueMinor R gamma) :
    ((n:ℝ)*Part53BoxParseval.transform primeDigits gamma)^2 ≤
      2 * (((n+1:ℕ):ℝ)^7 / (2:ℝ)^R + (n:ℝ)^2 / (2:ℝ)^n) := by
  rw [transform_primeDigits,←mul_div_assoc]
  exact prime_minor_squared hn gamma hminor

end
end SuperPolyChar2.Part53AdditiveMinorArc
#print axioms SuperPolyChar2.Part53AdditiveMinorArc.mangoldt_minor_squared
#print axioms SuperPolyChar2.Part53AdditiveMinorArc.additive_proper_prime_power_error
#print axioms SuperPolyChar2.Part53AdditiveMinorArc.prime_minor_squared
#print axioms SuperPolyChar2.Part53AdditiveMinorArc.prime_transform_minor_squared
