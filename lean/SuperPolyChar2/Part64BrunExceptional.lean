
import SuperPolyChar2.Part64BrunReindex

/-!
# Short-square restoration with unequal-degree monic layers

The shift into the larger layer is injective. The two signed correction
terms keep their exact gates; the right fourth moment is not silently
identified with the full right-layer moment.
-/
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter Part63 Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical Topology
noncomputable section
attribute [local instance] fintypeMonicDegK
variable {K : Type*} [Field K] [Fintype K]
  {n d e u y z : ℕ} {H : K[X]} {I : Finset K[X]}

private theorem gb_brun_image_le (hn : 1 ≤ n) (hm : H.Monic) (hH : H.natDegree=n)
    (f : K[X] → ℝ) (hf : ∀ F, 0 ≤ f F) :
    (∑ F : MonicDegK K (n-1), f (F.val+H)) ≤ ∑ G : MonicDegK K n, f G.val := by
  let φ (F : MonicDegK K (n-1)) : MonicDegK K n :=
    ⟨F.val+H,brun_short_complement hn hm hH F⟩
  have hi : Function.Injective φ := by
    intro F G he
    exact Subtype.ext (add_right_cancel (congrArg Subtype.val he))
  exact sum_le_sum_of_injOn φ hi.injOn (fun _ _ => mem_univ _)
    (fun _ _ => le_rfl) (fun F _ _ => hf F.val)

private theorem gb_brun_cross_cs {ι : Type*} (T : Finset ι)
    (a b : ι → ℝ) {A B C : ℝ} (hC : 0 ≤ C)
    (ha : (∑ i ∈ T, a i ^ 2) ≤ A) (hb : (∑ i ∈ T, b i ^ 2) ≤ B)
    (hw : A*B = C^2) :
    (∑ i ∈ T, a i*b i) ≤ C := by
  have ha' : 0 ≤ A := (sum_nonneg fun _ _ => sq_nonneg _).trans ha
  have hb' : 0 ≤ ∑ i ∈ T, b i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hc := (Finset.sum_mul_sq_le_sq_mul_sq T a b).trans
    ((mul_le_mul ha hb hb' ha').trans_eq hw)
  have h := Real.sqrt_le_sqrt hc
  rw [Real.sqrt_sq_eq_abs,Real.sqrt_sq hC] at h
  exact (le_abs_self _).trans h

set_option maxHeartbeats 700000 in
theorem goldbach_brun_bad_cross (hn : 1 ≤ n) (hm : H.Monic) (hH : H.natDegree=n)
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P) :
    (∑ F : MonicDegK K (n-1), if compactBrunGood I F.val ∧ compactBrunGood I (F.val+H)
      then 0 else compactBrunTau F.val * compactBrunTau (F.val+H)) ≤
      6 * ((n+1:ℕ):ℝ)^3 * (qK K:ℝ)^n * Real.sqrt (∑ P ∈ I,(compactBrunNorm P)^2) := by
  let a (F : K[X]) : ℝ := if compactBrunGood I F then 0 else compactBrunTau F
  let b (F : K[X]) : ℝ := compactBrunTau F
  let M : ℝ := ((n+1:ℕ):ℝ)^3 * (qK K:ℝ)^n
  let W : ℝ := ∑ P ∈ I,(compactBrunNorm P)^2
  have hW : 0 ≤ W := sum_nonneg fun _ _ => sq_nonneg _
  have hM : 0 ≤ M := by positivity
  have hq : (1:ℝ) ≤ qK K := by
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos : 0 < Fintype.card K))
  have he (k : ℕ) (hk : k ≤ n) : ((k+1:ℕ):ℝ)^3 * (qK K:ℝ)^k ≤ M := by
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hk) _)
      (pow_le_pow_right₀ hq hk) (by positivity) (by positivity)
  have hA (k : ℕ) (hk : k ≤ n) : (∑ F : MonicDegK K k, (a F.val)^2) ≤ 9*M*W := by
    have hh := compactBrun_bad_second_moment k hI
    refine (le_of_eq (sum_congr rfl ?_)).trans (hh.trans ?_)
    · intro F _
      unfold a
      split_ifs <;> simp
    · rw [mul_assoc 9]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (he k hk) (by norm_num)) hW
  have hB (k : ℕ) (hk : k ≤ n) : (∑ F : MonicDegK K k,(b F.val)^2) ≤ M :=
    (Part48e.divisor_second_moment k).trans (he k hk)
  have hAa := (gb_brun_image_le hn hm hH (fun F => (a F)^2) (fun _ => sq_nonneg _)).trans (hA n le_rfl)
  have hBb := (gb_brun_image_le hn hm hH (fun F => (b F)^2) (fun _ => sq_nonneg _)).trans (hB n le_rfl)
  have hleft := gb_brun_cross_cs (univ : Finset (MonicDegK K (n-1)))
    (fun F => a F.val) (fun F => b (F.val+H))
    (C:=3*M*Real.sqrt W) (by positivity) (hA _ (by omega)) hBb (by
      rw [mul_pow,Real.sq_sqrt hW]; ring)
  have hright := gb_brun_cross_cs (univ : Finset (MonicDegK K (n-1)))
    (fun F => b F.val) (fun F => a (F.val+H))
    (C:=3*M*Real.sqrt W) (by positivity) (hB _ (by omega)) hAa (by
      rw [mul_pow,Real.sq_sqrt hW]; ring)
  calc
    _ ≤ ∑ F : MonicDegK K (n-1), (a F.val * b (F.val+H) + b F.val * a (F.val+H)) := by
      apply sum_le_sum
      intro F _
      by_cases hF : compactBrunGood I F.val <;> by_cases hG : compactBrunGood I (F.val+H)
      · simp [a,b,hF,hG]
      · simp [a,b,hF,hG]
      · simp [a,b,hF,hG]
      · simp only [a,b,hF,hG,false_and,ite_false]
        exact le_add_of_nonneg_right (by positivity)
    _ ≤ _ := by
      rw [sum_add_distrib]
      exact (add_le_add hleft hright).trans_eq (by unfold M W; ring)

theorem goldbach_brun_restoration_le (hn : 1 ≤ n) (hm : H.Monic) (hH : H.natDegree=n)
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P) (R z i j : ℕ) :
    |∑ F : MonicDegK K (n-1), if IsCoprime H F.val then
      compactBrunCorrection I R z i j F.val (F.val+H) else 0| ≤
    (((4:ℝ)*((R*z+1:ℕ):ℝ)+2) * (compactBrunEnvelope n R)^4) *
      (6 * ((n+1:ℕ):ℝ)^3 * (qK K:ℝ)^n * Real.sqrt (∑ P ∈ I,(compactBrunNorm P)^2)) := by
  let C := ((4:ℝ)*((R*z+1:ℕ):ℝ)+2) * (compactBrunEnvelope n R)^4
  have hC : 0 ≤ C := by positivity
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (goldbach_brun_bad_cross hn hm hH hI) hC)
  rw [mul_sum]
  apply sum_le_sum
  intro F _
  have hF := F.property
  have hG := brun_short_complement hn hm hH F
  have ht := compactBrunCorrection_abs_le (R := R) (z := z) (i := i) (j := j)
    hI hF.1 hG.1 ((le_of_eq hF.2).trans (Nat.sub_le n 1)) hG.2.le
  by_cases hc : IsCoprime H F.val
  · rw [ite_eq_left hc]
    simpa only [mul_ite,mul_zero,C] using ht
  · rw [ite_eq_right hc,abs_zero]
    exact mul_nonneg hC (by split_ifs <;> positivity)
/-- Whole-cell correction is negligible even when multiplied by n⁴,
so this pays separately for every compact cell and its n² weight. -/
theorem gb_brun_restoration_scaled [CharP K 2] {n u i j : ℕ} {h : K[X]}
    (hm : h.Monic) (hd : h.natDegree=n) (hn : 1 ≤ n) (hu : 22 ≤ u) (hn2 : n ≤ 2^u) (hbudget : 30*u^7 ≤ n) :
    ((n+1:ℕ):ℝ)^4 * |∑ F : MonicDegK K (n-1), if IsCoprime h F.val then
      compactBrunCorrection (compactBrunBand K (30*u^4) (n/u^3)) (24*u) (n/u^3)
        i j F.val (F.val+h) else 0| / (qK K:ℝ)^n ≤ 36 / (2:ℝ)^u := by
  let R := 24*u
  let z := n/u^3
  let I := compactBrunBand K (30*u^4) z
  let N : ℝ := ((n+1:ℕ):ℝ)
  let Q : ℝ := (qK K:ℝ)^n
  let C := ((4:ℝ)*((R*z+1:ℕ):ℝ)+2) * (compactBrunEnvelope n R)^4
  let S := Real.sqrt (∑ P ∈ I,(compactBrunNorm P)^2)
  have hz : z ≤ n := Nat.div_le_self .. 
  have hR : R ≤ n := by
    have hu' : u ≤ u^7 := le_self_pow₀ (by omega : 1 ≤ u) (by decide)
    dsimp only [R]
    omega
  have hN : (1:ℝ) ≤ N := by dsimp [N]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hQ : 0 < Q := by dsimp [Q]; exact pow_pos (by exact_mod_cast Fintype.card_pos) n
  have hC : 0 ≤ C := by positivity
  have hRt : ((R*z+1:ℕ):ℝ) ≤ N^2 := by
    dsimp [N]
    exact_mod_cast (show R*z+1 ≤ (n+1)^2 from by
      have h1 := Nat.mul_le_mul hR hz
      nlinarith)
  have hEnv : compactBrunEnvelope n R ≤ N^(R+1) := by
    unfold compactBrunEnvelope N
    push_cast
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hR) (by positivity)
  have hone : 1 ≤ N^2 := one_le_pow₀ hN
  have hEnv0 : 0 ≤ compactBrunEnvelope n R := by unfold compactBrunEnvelope; positivity
  have hC' : C ≤ 6*N^2*(N^(R+1))^4 := by
    apply mul_le_mul (by linarith) (pow_le_pow_left₀ hEnv0 hEnv _)
      (by positivity) (by positivity)
  have hS : S ≤ N / (2:ℝ)^(15*u^4) := compactBrunBand_sqrt_mass hn hz
  have hI (P : K[X]) (hP : P ∈ I) : P.Monic ∧ Irreducible P :=
    ⟨(mem_compactBrunBand.mp hP).1,(mem_compactBrunBand.mp hP).2.1⟩
  have herr := goldbach_brun_restoration_le hn hm hd hI R z i j
  let t := 4+2+(R+1)*4+3+1
  have hN2 : N ≤ (2:ℝ)^(u+1) := by
    dsimp [N]
    have hlt : n+1 ≤ 2^(u+1) := by
      rw [pow_succ]
      have hp : 0 < 2^u := by positivity
      omega
    exact_mod_cast hlt
  have ht : t ≤ 110*u := by dsimp [t,R]; omega
  have ht' : (u+1)*t+u ≤ 15*u^4 := by
    have hu2 : 16 ≤ u^2 := Nat.pow_le_pow_left (by omega : 4 ≤ u) 2
    have hlin : u ≤ u^2 := le_self_pow₀ (by omega : 1 ≤ u) (by decide)
    have hU : (u+1)*t ≤ 220*u^2 := by
      exact (Nat.mul_le_mul (by omega : u+1 ≤ 2*u) ht).trans_eq (by ring)
    calc
      _ ≤ 221*u^2 := by omega
      _ ≤ (15*u^2)*u^2 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  calc
    _ ≤ (N^4 * (C * (6*N^3*Q*S))) / Q := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left herr (by positivity)) hQ.le
    _ = N^4 * C * (6*N^3*S) := by field_simp
    _ ≤ N^4 * (6*N^2*(N^(R+1))^4) * (6*N^3*(N/(2:ℝ)^(15*u^4))) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hC' (by positivity))
        (mul_le_mul_of_nonneg_left hS (by positivity)) (by positivity) (by positivity)
    _ = 36 * N^t / (2:ℝ)^(15*u^4) := by
      unfold t
      simp only [pow_add,pow_mul,pow_one]
      ring
    _ ≤ 36 * ((2:ℝ)^(u+1))^t / (2:ℝ)^(15*u^4) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hN2 _) (by norm_num)) (by positivity)
    _ ≤ _ := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      simp only [← pow_mul,mul_assoc,← pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) ht') (by norm_num)

/-- The entire square-heavy restoration is negligible, even before
restricting the cells to the thin seam. -/
private theorem gb_brun_restoration_uniform_large_denominator [CharP K 2] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ h : K[X], h.Monic → h.natDegree=n →
      ∀ T ⊆ ((range (n+1)) ×ˢ (range (n+1))),
        (n:ℝ)^2 * (∑ p ∈ T, |goldbachBrunRestoration n p.1 p.2 (Nat.clog 2 n)
          (30*(Nat.clog 2 n)^4) (n/(Nat.clog 2 n)^3) h / (qK K:ℝ)^n|) < ε := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1)).comp compactBrun_clog_atTop
  have ht' := ht.const_mul 36
  rw [mul_zero] at ht'
  filter_upwards [compactBrun_clog_budget, ht'.eventually (gt_mem_nhds hε)] with n H hsmall
  intro h hm hd T hT
  obtain ⟨hn,hu,hn2,hbud⟩ := H
  let u := Nat.clog 2 n
  let N := ((n+1:ℕ):ℝ)
  let q := (qK K:ℝ)^n
  have hN : 0 < N := by dsimp [N]; positivity
  have hq : 0 < q := pow_pos (by exact_mod_cast Fintype.card_pos) n
  have hsmall' : 36 / (2:ℝ)^u < ε := by simpa only [Function.comp_apply, one_div_pow,mul_one_div] using hsmall
  have hcard : (T.card:ℝ) ≤ N^2 := by
    dsimp only [N]
    exact_mod_cast (show T.card ≤ (n+1)^2 from (card_le_card hT).trans_eq (by simp [pow_two]))
  have hpoint (p : ℕ × ℕ) :
      |goldbachBrunRestoration n p.1 p.2 u (30*u^4) (n/u^3) h / q| ≤
        36 / ((2:ℝ)^u*N^4) := by
    have hs := gb_brun_restoration_scaled (i := p.1) (j := p.2) hm hd hn hu hn2 hbud
    rw [abs_div,abs_of_pos hq]
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ = (2:ℝ)^u * (N^4 * |goldbachBrunRestoration n p.1 p.2 u (30*u^4) (n/u^3) h| / q) := by ring
      _ ≤ (2:ℝ)^u * (36 / (2:ℝ)^u) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = 36 := by field_simp
  have hsum : (∑ p ∈ T, |goldbachBrunRestoration n p.1 p.2 u (30*u^4) (n/u^3) h / q|) ≤
      N^2 * (36 / ((2:ℝ)^u*N^4)) := by
    calc
      _ ≤ ∑ _ ∈ T, 36 / ((2:ℝ)^u*N^4) := sum_le_sum fun p _ => hpoint p
      _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hcard (by positivity)
  have hnle : (n:ℝ)^2 ≤ N^2 := by
    apply pow_le_pow_left₀ (by positivity)
    dsimp [N]
    exact_mod_cast Nat.le_succ n
  calc
    _ ≤ N^2 * (∑ p ∈ T, |goldbachBrunRestoration n p.1 p.2 u (30*u^4) (n/u^3) h / q|) :=
      mul_le_mul_of_nonneg_right hnle (sum_nonneg fun _ _ => abs_nonneg _)
    _ ≤ N^2 * (N^2 * (36 / ((2:ℝ)^u*N^4))) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 36 / (2:ℝ)^u := by field_simp
    _ < ε := hsmall'


/-- Same correction with the actual short sample denominator, q^(n−1).
Passing to q^n in the auxiliary moment costs a single constant q here. -/
theorem goldbach_brun_restoration_uniform [CharP K 2] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ h : K[X], h.Monic → h.natDegree=n →
      ∀ T ⊆ ((range (n+1)) ×ˢ (range (n+1))),
        (n:ℝ)^2 * (∑ p ∈ T, |goldbachBrunRestoration n p.1 p.2 (Nat.clog 2 n)
          (30*(Nat.clog 2 n)^4) (n/(Nat.clog 2 n)^3) h / (qK K:ℝ)^(n-1)|) < ε := by
  have hq : (0:ℝ) < qK K := by exact_mod_cast Fintype.card_pos
  filter_upwards [eventually_ge_atTop 1,
    gb_brun_restoration_uniform_large_denominator (K:=K) (div_pos hε hq)] with n hn hf
  intro h hm hd T hT
  let u := Nat.clog 2 n
  let f (p : ℕ × ℕ) := goldbachBrunRestoration n p.1 p.2 u (30*u^4) (n/u^3) h
  have ha := hf h hm hd T hT
  rw [lt_div_iff₀ hq] at ha
  change (n:ℝ)^2 * ∑ p ∈ T, |f p / (qK K:ℝ)^(n-1)| < ε
  have he (p : ℕ × ℕ) :
      |f p / (qK K:ℝ)^(n-1)| = |f p / (qK K:ℝ)^n| * (qK K:ℝ) := by
    rw [abs_div,abs_div,abs_of_pos (pow_pos hq _),abs_of_pos (pow_pos hq _)]
    have eqn : (qK K:ℝ)^n = (qK K:ℝ)^(n-1)*(qK K:ℝ) := by
      rw [← pow_succ,Nat.sub_add_cancel hn]
    rw [eqn]
    field_simp
  simp only [he,← sum_mul,← mul_assoc] at *
  exact ha

end
end SuperPolyChar2.Part64

#print axioms SuperPolyChar2.Part64.goldbach_brun_bad_cross
#print axioms SuperPolyChar2.Part64.goldbach_brun_restoration_le
#print axioms SuperPolyChar2.Part64.gb_brun_restoration_scaled
#print axioms SuperPolyChar2.Part64.goldbach_brun_restoration_uniform
