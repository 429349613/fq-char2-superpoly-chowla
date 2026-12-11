import SuperPolyChar2.Part53MixedActualAssembly
import SuperPolyChar2.Part53GeneralPooledLimit
import SuperPolyChar2.Part53GeneralRoughPopulation
import SuperPolyChar2.Part53ActualBandResidual

/-! # Bounded-factor actual rough-ray bounds at a moving binary conductor -/
namespace SuperPolyChar2.Part53GeneralRoughRay
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part53RoughRayProducts Part53GeneralRoughPopulation Part53FixedRoughBinPrime
open Part53RaySeries Part53RayEuler Part53RayPrime Part53ActualBandResidual
open Part53RayPolynomial (rayValue)
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000

abbrev F := ZMod 2
attribute [local instance] fintypeMonicDegK

/-- The elementary ordered bound uses prime rows only in the *actual*
degree interval [z,n]. No statement about arbitrarily larger rows is needed. -/
theorem ordered_simplex_interval_bound {K : Type*} [Field K] [Fintype K]
    {r n z : ℕ} (v : K[X]→ℂ) {δ q : ℝ}
    (δ0 : 0≤δ) (q0 : 0≤q) (hz : 0<z)
    (bounds : ∀ d, z≤d → d≤n → ‖degreePrime v d‖≤δ*q^d/(d:ℝ)) :
    ‖∑ a∈degreeSimplex n z (r+1),∏ i,degreePrime v (a i)‖ ≤
      (n+1:ℝ)^r*(δ/(z:ℝ))^(r+1)*q^n := by
  have zpos : (0:ℝ)<z := by exact_mod_cast hz
  have row (d : Fin (r+1) → ℕ) (hd : d∈degreeSimplex n z (r+1)) :
      ‖∏ i,degreePrime v (d i)‖ ≤ (δ/(z:ℝ))^(r+1)*q^n := by
    obtain ⟨dz,hdn⟩ := mem_degreeSimplex.mp hd
    have dm (i : Fin (r+1)) : d i≤n := by rw [←hdn]; exact single_le_sum (fun j _=>Nat.zero_le (d j)) (mem_univ i)
    rw [norm_prod]
    calc
      _ ≤ ∏ i, (δ/(z:ℝ))*q^(d i) := by
        apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
        intro i _
        have ge : (z:ℝ)≤d i := by exact_mod_cast dz i
        rw [div_mul_eq_mul_div]
        exact (bounds (d i) (dz i) (dm i)).trans
          (div_le_div_of_nonneg_left (by positivity) zpos ge)
      _ = _ := by rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,prod_pow_eq_pow_sum,hdn]
  apply (norm_sum_le _ _).trans
  refine (sum_le_sum row).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have card : ((degreeSimplex n z (r+1)).card:ℝ)≤(n+1:ℝ)^r := by
    exact_mod_cast Part53RoughRayProducts.composition_card (degreeSimplex n z (r+1))
      (fun d h => (mem_degreeSimplex.mp h).2)
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right card
    (show 0≤(δ/(z:ℝ))^(r+1)*q^n by positivity)

private theorem ray_norm_le_one {M : F[X]} (hm : M.Monic) {k : ℕ} (chi : Ray M k→*ℂ)
    (P : F[X]) : ‖valueOnMonics (rayWeight M k chi) P‖≤1 := by
  by_cases pm : P.Monic
  · rw [valueOnMonics,dite_eq_left pm]
    exact norm_rayValue_le hm k chi P pm
  · simp [valueOnMonics,pm]

private theorem norm_signWeight_le_one (s : Population) (P : F[X]) :
    ‖signWeight s P‖≤1 := by
  cases s
  · simp [signWeight]
  · rw [signWeight,Complex.norm_intCast]
    exact_mod_cast abs_muK_le_one P
  · rw [signWeight,Complex.norm_intCast]
    exact_mod_cast Part34.abs_lamK_le_one P

private theorem norm_rowSign (s : Population) (r : ℕ) : ‖rowSign s r‖=1 := by
  cases s <;> simp [rowSign,norm_pow]

private theorem mem_rough_monic {n z : ℕ} {P : F[X]} (h : P∈roughMonics (K:=F) n z) :
    P.Monic ∧ P.natDegree=n := by
  have H : P∈(monics (K:=F) n) := (mem_filter.mp h).1
  simp only [monics,mem_image,mem_univ,true_and,Subtype.exists] at H
  obtain ⟨Q,hm,rfl⟩ := H
  exact hm

private theorem zero_factor_layer {n z : ℕ} (hn : 0<n) :
    (squarefreeLayer (K:=F) n z 0)=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro P hp
  obtain ⟨hR,_,c⟩ := mem_filter.mp hp
  obtain ⟨pm,pn⟩ := mem_rough_monic hR
  have nz := Multiset.card_eq_zero.mp c
  have eq := prod_normalizedFactors_monic pm
  rw [nz,Multiset.prod_zero] at eq
  have E : P.natDegree=0 := by rw [←eq,natDegree_one]
  omega

private theorem q_binary : qK F=2 := by decide

def repeatedBudget (n z : ℕ) : ℝ := (n+1:ℝ)*(2:ℝ)^(n-z)

def generalRoughBudget (B n z : ℕ) (δ : ℝ) : ℝ :=
  (∑ r∈range (B+1), if r=0 then 0 else (n+1:ℝ)^(r-1)*(δ/(z:ℝ))^r) +
  (B+2:ℝ)*(n+1:ℝ)*(1/2:ℝ)^z

/-- Per-factor-count cancellation on the actual squarefree population.
The ordered repeated-factor correction is divided by the same factorial
as the main ordered sum; no equality of multiplicities at repeats is used. -/
theorem squarefree_ray_layer_bound {M : F[X]} (hm : M.Monic) {k r n z : ℕ}
    (chi : Ray M k→*ℂ) {δ : ℝ} (δ0 : 0≤δ) (hz : 0<z)
    (prime : ∀ d, z≤d → d≤n →
      ‖degreePrime (valueOnMonics (rayWeight M k chi)) d‖≤δ*(2:ℝ)^d/(d:ℝ)) :
    ‖∑ P∈squarefreeLayer (K:=F) n z (r+1), valueOnMonics (rayWeight M k chi) P‖ ≤
      (n+1:ℝ)^r*(δ/(z:ℝ))^(r+1)*(2:ℝ)^n + repeatedBudget n z := by
  let v := valueOnMonics (rayWeight M k chi)
  let A := ∑ P∈squarefreeLayer (K:=F) n z (r+1), v P
  let B := ∑ d∈degreeSimplex n z (r+1), ∏ i,degreePrime v (d i)
  let C := ∑ t∈orderedRepeated n z (r+1),v (tupleProduct t)
  let f : ℝ := (r+1).factorial
  let G : ℝ := (n+1:ℝ)^r*(δ/(z:ℝ))^(r+1)*(2:ℝ)^n
  have hA : (r+1).factorial*A=B-C := actual_layer_simplex n z (r+1) (rayWeight M k chi)
  have hB : ‖B‖≤G := ordered_simplex_interval_bound v δ0 (by norm_num) hz prime
  have f1 : 1≤f := by
    change (1:ℝ)≤((r+1).factorial:ℝ)
    exact_mod_cast (show 1≤(r+1).factorial from Nat.factorial_pos _)
  have hC : ‖C‖≤f*repeatedBudget n z := by
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ _t∈orderedRepeated (K:=F) n z (r+1),(1:ℝ) :=
        sum_le_sum (fun t _ => ray_norm_le_one hm chi (tupleProduct t))
      _ ≤ _ := by
        simp only [sum_const,nsmul_eq_mul,mul_one]
        unfold f repeatedBudget
        exact_mod_cast (by simpa only [q_binary] using ordered_repeated_count_le (K:=F) n z (r+1))
  have h : f*‖A‖≤ G+f*repeatedBudget n z := by
    have H := norm_sub_le B C
    rw [←hA,norm_mul,Complex.norm_natCast] at H
    exact H.trans (add_le_add hB hC)
  change ‖A‖≤G+repeatedBudget n z
  have G0 : 0≤G := by dsimp [G]; positivity
  apply (le_of_mul_le_mul_left _ (show 0<f by linarith))
  calc
    f*‖A‖ ≤ G+f*repeatedBudget n z := h
    _ ≤ f*G+f*repeatedBudget n z := add_le_add (le_mul_of_one_le_left G0 f1) le_rfl
    _ = _ := by ring


/-- Uniform actual rough-ray cap for all three weights and every
fixed factor budget. In particular, choose B≥ceil u at z=⌊n/u⌋+1. -/
theorem general_rough_normalized_bound {M : F[X]} (hm : M.Monic) {k n z B : ℕ}
    (hn : 0<n) (hz : 0<z) (zn : z≤n) (layers : n/z≤B)
    (chi : Ray M k→*ℂ) (s : Population) {δ : ℝ} (δ0 : 0≤δ)
    (prime : ∀ d, z≤d → d≤n →
      ‖degreePrime (valueOnMonics (rayWeight M k chi)) d‖≤δ*(2:ℝ)^d/(d:ℝ)) :
    ‖((2:ℂ)^n)⁻¹*(∑ P∈roughMonics (K:=F) n z,
      signWeight s P*valueOnMonics (rayWeight M k chi) P)‖ ≤ generalRoughBudget B n z δ := by
  let v := valueOnMonics (rayWeight M k chi)
  let G (r : ℕ) : ℝ := if r=0 then 0 else (n+1:ℝ)^(r-1)*(δ/(z:ℝ))^r
  let R := repeatedBudget n z
  let P (r : ℕ) := rowSign s r * ∑ F∈squarefreeLayer n z r, v F
  let T := ∑ F∈roughRepeated n z,v F*signWeight s F
  have row (r : ℕ) : ‖P r‖≤G r*(2:ℝ)^n+R := by
    cases r with
    | zero =>
      dsimp [P,G]
      rw [zero_factor_layer hn,sum_empty,mul_zero,norm_zero]
      unfold R repeatedBudget
      positivity
    | succ r =>
      unfold P G
      rw [norm_mul,norm_rowSign,one_mul,ite_eq_right (Nat.succ_ne_zero r),Nat.succ_sub_one]
      exact squarefree_ray_layer_bound hm chi δ0 hz prime
  have tail : ‖T‖≤R := by
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ _F∈roughRepeated (K:=F) n z,(1:ℝ) := by
        apply sum_le_sum
        intro Y _
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_right (ray_norm_le_one hm chi Y) (norm_nonneg _)).trans
          (by simpa only [one_mul] using norm_signWeight_le_one s Y)
      _ ≤ _ := by
        simp only [sum_const,nsmul_eq_mul,mul_one]
        unfold R repeatedBudget
        exact_mod_cast (by simpa only [q_binary] using repeated_count_le (K:=F) n z)
  have g0 (r : ℕ) : 0≤G r := by unfold G; split <;> positivity
  have sub : range (n/z+1) ⊆ range (B+1) := fun t ht => mem_range.mpr ((mem_range.mp ht).trans_le (Nat.succ_le_succ layers))
  have hsum : ‖∑ r∈range (n/z+1),P r‖≤
      (∑ r∈range (B+1),G r)*(2:ℝ)^n+((B+1:ℕ):ℝ)*R := by
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ r∈range (B+1),‖P r‖ :=
        sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => norm_nonneg _)
      _ ≤ ∑ r∈range (B+1),(G r*(2:ℝ)^n+R) := sum_le_sum (fun r _=>row r)
      _ = _ := by rw [sum_add_distrib,←sum_mul,sum_const,card_range,nsmul_eq_mul]
  have hR : R/(2:ℝ)^n=(n+1:ℝ)*(1/2:ℝ)^z := by
    have split : (2:ℝ)^n=(2:ℝ)^(n-z)*(2:ℝ)^z := by rw [←pow_add,Nat.sub_add_cancel zn]
    rw [split]
    unfold R repeatedBudget
    rw [div_pow,one_pow]
    field_simp
  simp_rw [mul_comm (signWeight s _)]
  rw [pooled_factor_partition hz,norm_mul,norm_inv,norm_pow,Complex.norm_ofNat,←div_eq_inv_mul]
  change ‖(∑ r∈range (n/z+1),P r)+T‖/(2:ℝ)^n ≤ _
  refine div_le_div_of_nonneg_right ((norm_add_le ..).trans (add_le_add hsum tail)) (by positivity) |>.trans_eq ?_
  rw [add_div,add_div,mul_div_assoc ((B+1:ℕ):ℝ),hR]
  have n2 : (2:ℝ)^n≠0 := by positivity
  rw [mul_div_cancel_right₀ _ n2]
  simp only [generalRoughBudget,G,Nat.cast_add,Nat.cast_one]
  ring

/-- The logarithmic conductor input is precisely the already certified
nonexceptional reciprocal-root envelope. -/
theorem actual_general_nonexceptional_cap {M : F[X]} (hm : M.Monic) {k D n z B : ℕ}
    (D1 : 1≤D) (hn : 0<n) (hz : 0<z) (zn : z≤n) (layers : n/z≤B)
    (chi : Ray M k→*ℂ) (small : SmallRoots D chi) (s : Population) :
    ‖((2:ℂ)^n)⁻¹*(∑ P∈roughMonics (K:=F) n z,
      signWeight s P*valueOnMonics (rayWeight M k chi) P)‖ ≤
      generalRoughBudget B n z (factorError D z n) := by
  apply general_rough_normalized_bound hm hn hz zn layers chi s (factorError_nonneg D z n)
  intro d zd dn
  have h := factor_prime_cap hm D1 zd dn (hz.trans_le zd) chi small
  simpa only [degreePrime,show (2:ℝ)^d/(d:ℝ)*factorError D z n =
      factorError D z n*(2:ℝ)^d/(d:ℝ) by ring] using h


def roughWeightAt (s : Population) (n z : ℕ) (P : MonicDegK F n) : ℂ :=
  if Rough z P.val then ((2:ℂ)^n)⁻¹*signWeight s P.val else 0

private theorem mem_general_rough {K : Type*} [Field K] [Fintype K] {n z : ℕ} {P : K[X]} :
    P∈roughMonics (K:=K) n z ↔ P.Monic ∧ P.natDegree=n ∧ Rough z P := by
  simp [roughMonics,monics,MonicDegK,and_assoc]

private theorem pointVal {M : F[X]} {k n : ℕ} (chi : Ray M k→*ℂ) (P : MonicDegK F n) :
    (point M k n P).elim 0 chi=valueOnMonics (rayWeight M k chi) P.val := by
  obtain ⟨P,hm,rfl⟩ := P
  simp only [valueOnMonics,dite_eq_left hm,rayWeight,rayValue]

theorem weightedMode_roughAt_eq {M : F[X]} {k n z : ℕ} (chi : Ray M k→*ℂ) (s : Population) :
    weightedMode chi (roughWeightAt s n z)=((2:ℂ)^n)⁻¹*
      ∑ P∈roughMonics (K:=F) n z, signWeight s P*valueOnMonics (rayWeight M k chi) P := by
  unfold weightedMode roughWeightAt
  simp_rw [pointVal chi,ite_mul,zero_mul,mul_assoc]
  rw [←sum_filter,mul_sum]
  refine sum_bij (fun P _=>P.val) ?_ ?_ ?_ ?_
  · intro P hp
    exact mem_general_rough.mpr ⟨P.property.1,P.property.2,(mem_filter.mp hp).2⟩
  · intro P _ Q _ he
    exact Subtype.ext he
  · intro P hp
    obtain ⟨pm,pn,pr⟩ := mem_general_rough.mp hp
    exact ⟨⟨P,pm,pn⟩,mem_filter.mpr ⟨mem_univ _,pr⟩,rfl⟩
  · intro P _
    rfl

open Part53GeneralPooledLimit (strictCut strictCut_factor_cap)

theorem strictCut_le_degree {u : ℝ} (hu : 1<u) {n : ℕ} (hn : 0<n) :
    strictCut u n≤n := by
  have hx : (0:ℝ)<n := by exact_mod_cast hn
  have hu0 : 0<u := by linarith
  have e : (n:ℝ)/u<n := div_lt_self hx hu
  have h : (⌊(n:ℝ)/u⌋₊:ℝ)<(n:ℝ) :=
    (Nat.floor_le (show 0≤(n:ℝ)/u by positivity)).trans_lt e
  unfold strictCut
  exact Nat.succ_le_of_lt (by exact_mod_cast h)

/-- Actual ray denominator and strict real cutoff, with the certified
factor-count budget ⌈u⌉ and no separate repeat hypothesis. -/
theorem strict_real_nonexceptional_cap {M : F[X]} (hm : M.Monic) {u : ℝ} (hu : 1<u)
    {k D n : ℕ} (D1 : 1≤D) (hn : 0<n) (chi : Ray M k→*ℂ) (small : SmallRoots D chi)
    (s : Population) :
    ‖weightedMode chi (roughWeightAt s n (strictCut u n))‖ ≤
      generalRoughBudget ⌈u⌉₊ n (strictCut u n) (factorError D (strictCut u n) n) := by
  rw [weightedMode_roughAt_eq]
  exact actual_general_nonexceptional_cap hm D1 hn (Nat.succ_pos _) (strictCut_le_degree hu hn)
    (strictCut_factor_cap (by linarith) n) chi small s


/-- A scalar bound convenient for the logarithmic-conductor budget:
the repeat envelope is absorbed in the same exponential error. -/
theorem general_budget_nonexception_le {B D n z : ℕ} (hn : 0<n) (hz : 0<z)
    (small : factorError D z n≤1) :
    generalRoughBudget B n z (factorError D z n) ≤
      (((B+1:ℕ):ℝ)*(n+1:ℝ)^B + 2*(B+2:ℝ))*factorError D z n := by
  let δ := factorError D z n
  have δ0 : 0≤δ := factorError_nonneg D z n
  have z1 : (1:ℝ)≤z := by exact_mod_cast hz
  have x0 : 0≤δ/(z:ℝ) := by positivity
  have xd : δ/(z:ℝ)≤δ := div_le_self δ0 z1
  have x1 : δ/(z:ℝ)≤1 := xd.trans small
  have term (r : ℕ) (hr : r∈range (B+1)) :
      (if r=0 then 0 else (n+1:ℝ)^(r-1)*(δ/(z:ℝ))^r) ≤ (n+1:ℝ)^B*δ := by
    by_cases h : r=0
    · rw [ite_eq_left h]
      positivity
    · rw [ite_eq_right h]
      have rle := mem_range.mp hr
      have nd : (1:ℝ)≤(n+1:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) n]
      have hB : (n+1:ℝ)^(r-1)≤(n+1:ℝ)^B := pow_le_pow_right₀ nd (by omega)
      have xp := pow_le_pow_of_le_one x0 x1 (show 1≤r by omega)
      rw [pow_one] at xp
      exact mul_le_mul hB (xp.trans xd) (pow_nonneg x0 _) (by positivity)
  have hS := sum_le_sum term
  rw [sum_const,nsmul_eq_mul,card_range] at hS
  have pow : (1/2:ℝ)^z≤(Real.sqrt 2/2)^z := by
    apply pow_le_pow_left₀ (by norm_num)
    have hs : (1:ℝ)≤Real.sqrt 2 :=
      (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    linarith
  have r0 : (n:ℝ)*(Real.sqrt (2:ℝ)/2)^z≤δ := by
    by_cases D0 : D=0
    · simp [δ,factorError,D0]
    · have := factorError_nonneg D z n
      exact le_add_of_nonneg_left (by positivity : 0≤(D:ℝ)*Real.exp (-(z:ℝ)/(100000*(D:ℝ))))
  have n1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hR : (n+1:ℝ)*(1/2:ℝ)^z≤2*δ := by
    calc
      _ ≤ (2*(n:ℝ))*(Real.sqrt 2/2)^z :=
        mul_le_mul (by linarith) pow (by positivity) (by positivity)
      _ = 2*((n:ℝ)*(Real.sqrt 2/2)^z) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left r0 (by norm_num)
  unfold generalRoughBudget
  change (∑ r∈range (B+1), if r=0 then 0 else (n+1:ℝ)^(r-1)*(δ/(z:ℝ))^r)+
    (B+2:ℝ)*(n+1:ℝ)*(1/2:ℝ)^z ≤ _
  calc
    _ ≤ ((B+1:ℕ):ℝ)*((n+1:ℝ)^B*δ)+(B+2:ℝ)*(2*δ) := by
      rw [mul_assoc (B+2:ℝ)]
      exact add_le_add hS (mul_le_mul_of_nonneg_left hR (by positivity))
    _ = _ := by ring

/-- The trivial prime row bound also goes through the general all-layer cap. -/
theorem strict_real_trivial_cap {M : F[X]} (hm : M.Monic) {u : ℝ} (hu : 1<u)
    {k n : ℕ} (hn : 0<n) (chi : Ray M k→*ℂ) (s : Population) :
    ‖weightedMode chi (roughWeightAt s n (strictCut u n))‖ ≤
      generalRoughBudget ⌈u⌉₊ n (strictCut u n) 1 := by
  rw [weightedMode_roughAt_eq]
  apply general_rough_normalized_bound hm hn (Nat.succ_pos _) (strictCut_le_degree hu hn)
    (strictCut_factor_cap (by linarith) n) chi s (by norm_num)
  intro d dz _
  simpa only [degreePrime,one_mul] using
    (Part53MixedActualAssembly.prime_row_trivial hm (lt_of_lt_of_le (Nat.succ_pos _) dz) chi)


/-- Dividing by the rough cutoff in *each* prime row preserves the
one-factor 1/n scale even after counting all allowed degree vectors. -/
theorem budget_one_linear {B n z : ℕ} {u : ℝ} (hn : 0<n) (hz : 0<z)
    (hu : 1≤u) (hzlin : (n:ℝ)/(z:ℝ)≤u) :
    (n:ℝ)*generalRoughBudget B n z 1 ≤
      ((B+1:ℕ):ℝ)*(2*u)^B*u+(B+2:ℝ)*(n:ℝ)*(n+1:ℝ)*(1/2:ℝ)^z := by
  have n1 : (1:ℝ)≤n := by exact_mod_cast hn
  have zpos : (0:ℝ)<z := by exact_mod_cast hz
  let A : ℝ := (2*u)^B*u
  have term (r : ℕ) (hr : r∈range (B+1)) :
      (n:ℝ)*(if r=0 then 0 else (n+1:ℝ)^(r-1)*(1/(z:ℝ))^r)≤A := by
    by_cases h : r=0
    · simp only [h,ite_true,mul_zero]
      dsimp [A]
      positivity
    · rw [ite_eq_right h]
      have rB : r≤B := Nat.le_of_lt_succ (mem_range.mp hr)
      have hzz : (n+1:ℝ)/z≤2*u := by
        calc
          _ ≤ (2*(n:ℝ))/z := div_le_div_of_nonneg_right (by linarith) zpos.le
          _ = 2*((n:ℝ)/z) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hzlin (by norm_num)
      have a : (((n+1:ℝ)/z)^(r-1))≤(2*u)^B := by
        calc
          _ ≤ (2*u)^(r-1) := pow_le_pow_left₀ (by positivity) hzz _
          _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
      have equ :
          (n:ℝ)*((n+1:ℝ)^(r-1)*(1/(z:ℝ))^r) = (((n+1:ℝ)/z)^(r-1))*((n:ℝ)/z) := by
        have hpow : (1/(z:ℝ))^r=(1/(z:ℝ))^(r-1)*(1/(z:ℝ)) := by
          rw [←pow_succ,show r-1+1=r by omega]
        rw [hpow]
        simp only [div_pow,one_pow]
        ring
      rw [equ]
      exact mul_le_mul a hzlin (by positivity) (by positivity)
  have S := sum_le_sum term
  rw [←mul_sum,sum_const,card_range,nsmul_eq_mul] at S
  unfold generalRoughBudget
  rw [mul_add]
  calc
    _ ≤ ((B+1:ℕ):ℝ)*A + (n:ℝ)*((B+2:ℝ)*(n+1:ℝ)*(1/2:ℝ)^z) := add_le_add S le_rfl
    _ = _ := by unfold A; ring


open Filter
open scoped Topology

private theorem strict_linear {u : ℝ} (_hu : 0<u) (n : ℕ) :
    (1/u:ℝ)*(n:ℝ) ≤ (strictCut u n:ℝ) := by
  have h := Nat.lt_floor_add_one ((n:ℝ)/u)
  unfold strictCut
  push_cast
  linarith only [h,show (1/u:ℝ)*(n:ℝ)=(n:ℝ)/u by ring]

/-- Uniform actual rough amplitude at strict real u, on every ray and all
three populations. The exceptional reciprocal root need not be isolated
for this magnitude bound. -/
theorem strict_real_amplitude {u : ℝ} (hu : 1<u) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ n : ℕ in atTop, ∀ M : F[X], M.Monic →
      ∀ k (chi : Ray M k→*ℂ) (s : Population),
      ‖weightedMode chi (roughWeightAt s n (strictCut u n))‖ ≤ C/(n:ℝ) := by
  let B : ℕ := ⌈u⌉₊
  let z := strictCut u
  let C : ℝ := ((B+1:ℕ):ℝ)*(2*u)^B*u+1
  have up : 0<u := by linarith
  have δ := factorError_beats_powers (fun _=>1) z 1
    (show 0<(1/u:ℝ) by positivity)
    (Eventually.of_forall fun _ => le_rfl)
    (by
      filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
      have H : (1:ℝ)≤n := by exact_mod_cast hn
      exact Real.one_le_sqrt.mpr H)
    (Eventually.of_forall (strict_linear up))
  have major := δ.const_mul (2*(B+2:ℝ))
  simp only [mul_zero] at major
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),major.eventually_lt_const (by norm_num : (0:ℝ)<1)]
    with n hn hmajor M hm k chi s
  have zpos : 0<z n := Nat.succ_pos _
  have lin : (n:ℝ)/(z n:ℝ)≤u := by
    apply (div_le_iff₀ (by exact_mod_cast zpos : (0:ℝ)<z n)).mpr
    have E := strict_linear up n
    rw [show (1/u:ℝ)*(n:ℝ)=(n:ℝ)/u by ring] at E
    exact (div_le_iff₀ up).mp E |>.trans_eq (mul_comm _ _)
  have n1 : (1:ℝ)≤n := by exact_mod_cast hn
  have sf : (1/2:ℝ)^(z n)≤(Real.sqrt 2/2)^(z n) := by
    apply pow_le_pow_left₀ (by norm_num)
    have h := Real.one_le_sqrt.mpr (by norm_num : (1:ℝ)≤2)
    linarith
  have absrep : (n+1:ℝ)*(1/2:ℝ)^(z n)≤2*factorError 1 (z n) n := by
    calc
      _ ≤ (2*(n:ℝ))*(Real.sqrt 2/2)^(z n) :=
        mul_le_mul (by linarith) sf (by positivity) (by positivity)
      _ = 2*((n:ℝ)*(Real.sqrt 2/2)^(z n)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
        (by positivity : 0≤(1:ℝ)*Real.exp (-(z n:ℝ)/(100000*(1:ℝ))))) (by norm_num)
  have rep : (B+2:ℝ)*(n:ℝ)*(n+1:ℝ)*(1/2:ℝ)^(z n)≤1 := by
    calc
      _ = ((B+2:ℝ)*(n:ℝ))*((n+1:ℝ)*(1/2:ℝ)^(z n)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left absrep (by positivity)).trans ?_
    convert hmajor.le using 1
    simp only [pow_one]
    ring
  have amp := strict_real_trivial_cap hm hu hn chi s
  have main := budget_one_linear (B:=B) hn zpos hu.le lin
  apply (le_div_iff₀ (by exact_mod_cast hn : (0:ℝ)<n)).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left amp (by positivity)).trans
    (main.trans (by unfold C; linarith only [rep]))

end
end SuperPolyChar2.Part53GeneralRoughRay
#print axioms SuperPolyChar2.Part53GeneralRoughRay.squarefree_ray_layer_bound
#print axioms SuperPolyChar2.Part53GeneralRoughRay.actual_general_nonexceptional_cap
#print axioms SuperPolyChar2.Part53GeneralRoughRay.strict_real_nonexceptional_cap
#print axioms SuperPolyChar2.Part53GeneralRoughRay.strict_real_amplitude
