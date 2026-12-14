import SuperPolyChar2.Part63PrincipalRayCount
import SuperPolyChar2.Part63S85AxisCornerContract
import SuperPolyChar2.Part46l4FourierAP

/-! S68 §7(c): actual moving low-diagonal unit gate, expanded only
after the all-layer axis moment. The tail is estimated before adding
any CRT condition. No assumption bounds the degree or squarefull
part of h by H. -/
namespace SuperPolyChar2.Part63
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part29b Part36b1b
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeMonicDegK

theorem compactLow_divisors_normalize {h : K[X]} (he : h ≠ 0) :
    monicDivisorsK (normalize h) = monicDivisorsK h := by
  have hn := monic_normalize he
  ext R
  rw [mem_monicDivisorsK hn.ne_zero,mem_monicDivisorsK he]
  exact and_congr_right fun _ =>
    ⟨fun d => d.trans (associated_normalize h).symm.dvd,
      fun d => d.trans (associated_normalize h).dvd⟩

/-- Exact gate for nonmonic as well as monic, squarefull as well as
squarefree moving shifts. -/
theorem compactLow_unit_expand {h : K[X]} (he : h ≠ 0) (F : K[X]) :
    (if IsCoprime h F then (1:ℝ) else 0) =
      ∑ R ∈ monicDivisorsK h, if R ∣ F then (muK R:ℝ) else 0 := by
  have hn := monic_normalize he
  have hc : IsCoprime F (normalize h) ↔ IsCoprime h F :=
    ⟨fun g => (g.of_isCoprime_of_dvd_right (associated_normalize h).dvd).symm,
      fun g => g.symm.of_isCoprime_of_dvd_right (associated_normalize h).symm.dvd⟩
  simpa only [Part46l5.unit_mk_iff, hc,compactLow_divisors_normalize he] using
    principal_unit_expansion hn F

def compactLowSquarefreeTags (h : K[X]) : Finset K[X] :=
  (monicDivisorsK h).filter Squarefree

def compactLowShortTags (h : K[X]) (H : ℕ) : Finset K[X] :=
  (compactLowSquarefreeTags h).filter (fun R => R.natDegree ≤ H)

def compactLowLongTags (h : K[X]) (H : ℕ) : Finset K[X] :=
  (compactLowSquarefreeTags h).filter (fun R => H < R.natDegree)

def compactLowShortGate (h : K[X]) (H : ℕ) (F : K[X]) : ℝ :=
  ∑ R ∈ compactLowShortTags h H, if R ∣ F then (muK R:ℝ) else 0

def compactLowLongGate (h : K[X]) (H : ℕ) (F : K[X]) : ℝ :=
  ∑ R ∈ compactLowLongTags h H, if R ∣ F then (muK R:ℝ) else 0

theorem compactLow_real_gate_split {h : K[X]} (he : h ≠ 0) (H : ℕ) (F : K[X]) :
    (if IsCoprime h F then (1:ℝ) else 0) =
      compactLowShortGate h H F + compactLowLongGate h H F := by
  have hfil : compactLowLongTags h H =
      (compactLowSquarefreeTags h).filter (fun R => ¬ R.natDegree ≤ H) := by
    simp only [compactLowLongTags,not_le]
  unfold compactLowShortGate compactLowLongGate
  rw [hfil,compactLowShortTags,sum_filter_add_sum_filter_not,compactLow_unit_expand he]
  symm
  apply sum_subset (filter_subset ..)
  intro R _ hR
  by_cases hg : R ∣ F
  · have hsq : ¬ Squarefree R := fun hsq => hR (mem_filter.mpr ⟨‹_›,hsq⟩)
    simp [hg,muK_of_not_squarefree hsq]
  · simp [hg]

/-- Relative lower dimension is measured by min(a, deg R): a divisor
above the monic-box degree is still charged a complete q⁻ᵃ. -/
theorem compactLow_affine_count {a : ℕ} {R M b : K[X]}
    (hR : R.Monic) (hM : IsCoprime M R) :
    ((univ : Finset (MonicDegK K a)).filter (fun Z => R ∣ M*Z.val+b)).card ≤
      qK K^(a-min a R.natDegree) := by
  by_cases h : R.natDegree ≤ a
  · rw [min_eq_right h,Part33a.card_monicDegK_ap_dvd hR hM h]
  · rw [min_eq_left (by omega : a ≤ R.natDegree),Nat.sub_self,pow_zero]
    exact Part33a.card_monicDegK_ap_dvd_le_one hR hM (by omega)

/-- The low-diagonal witnesses exclude only divisors of DM. A short
gate tag is automatically prime-to-witness by its degree, even when
the witness itself divides h. -/
theorem compactLow_short_witness_coprime {P D M R h : K[X]} {S : Finset K[X]} {H : ℕ}
    (hP : P ∈ lowDiagonalWitnessSet S D M) (hp : Irreducible P) (hρ : H < P.natDegree)
    (h0 : h ≠ 0) (hR : R ∈ compactLowShortTags h H) :
    IsCoprime P R ∧ ¬ P ∣ D*M := by
  obtain ⟨hRs,hd⟩ := mem_filter.mp hR
  have hm := ((mem_monicDivisorsK h0).mp (mem_filter.mp hRs).1).1
  refine ⟨hp.coprime_iff_not_dvd.mpr ?_,(mem_lowDiagonalWitnessSet.mp hP).2⟩
  intro hdiv
  have hle := natDegree_le_of_dvd hdiv hm.ne_zero
  omega

/-- The long tags are restored at full Z-layer scale, with no factor
from enumerating residue classes of h. The chosen real weight W
can contain the two actual Möbius signs and the witness insertion. -/
theorem compactLow_long_gate_bound {a H : ℕ} {h M b : K[X]} (he : h ≠ 0)
    (hM : IsCoprime M h) (ha : H ≤ a) (W : MonicDegK K a → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hW : ∀ Z, |W Z| ≤ C) :
    (∑ Z : MonicDegK K a, |compactLowLongGate h H (M*Z.val+b) * W Z|) ≤
      C*((monicDivisorsK h).card:ℝ)*(qK K:ℝ)^(a-H) := by
  let T := compactLowLongTags h H
  let g (R : K[X]) (Z : MonicDegK K a) := (if R ∣ M*Z.val+b then (muK R:ℝ) else 0)*W Z
  have hTk : T ⊆ monicDivisorsK h :=
    (filter_subset ..).trans (filter_subset ..)
  calc
    _ ≤ ∑ Z : MonicDegK K a, ∑ R ∈ T, |g R Z| := by
      unfold compactLowLongGate
      simp only [sum_mul]
      exact sum_le_sum fun Z _ => abs_sum_le_sum_abs _ _
    _ = ∑ R ∈ T, ∑ Z : MonicDegK K a, |g R Z| := sum_comm
    _ ≤ ∑ _ ∈ T, C*(qK K:ℝ)^(a-H) := by
      apply sum_le_sum
      intro R hR
      obtain ⟨hm,hD⟩ := (mem_monicDivisorsK he).mp (hTk hR)
      have hdeg : H ≤ R.natDegree := le_of_lt (mem_filter.mp hR).2
      let U := (univ : Finset (MonicDegK K a)).filter (fun Z => R ∣ M*Z.val+b)
      have hu : (U.card:ℝ) ≤ (qK K:ℝ)^(a-H) := by
        exact_mod_cast (compactLow_affine_count (b := b) hm (hM.of_isCoprime_of_dvd_right hD)).trans
          (Nat.pow_le_pow_right (by have := Fintype.card_pos (α := K); exact this) (by omega))
      have hg : (∑ Z : MonicDegK K a, |g R Z|) =
          ∑ Z ∈ U, |(muK R:ℝ)*W Z| := by
        rw [show U = (univ : Finset (MonicDegK K a)).filter (fun Z => R ∣ M*Z.val+b) from rfl,
          sum_filter]
        apply sum_congr rfl
        intro Z _
        by_cases hZ : R ∣ M*Z.val+b <;> simp [g,hZ]
      rw [hg, mul_comm]
      calc
        _ ≤ ∑ _ ∈ U,C := by
          apply sum_le_sum
          intro Z _
          rw [abs_mul, ← one_mul C]
          exact mul_le_mul (by exact_mod_cast abs_muK_le_one R) (hW Z)
            (abs_nonneg _) (by norm_num)
        _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hu hC
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have hcard : (T.card:ℝ) ≤ ((monicDivisorsK h).card:ℝ) := by exact_mod_cast card_le_card hTk
      exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring)

theorem compactLow_weighted_gate_error {a H : ℕ} {h D M b : K[X]} (he : h ≠ 0)
    (hD : IsCoprime h D) (hM : IsCoprime M h) (ha : H ≤ a) (W : MonicDegK K a → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hW : ∀ Z, |W Z| ≤ C) :
    |∑ Z : MonicDegK K a, ((if IsCoprime h (D*(M*Z.val+b)) then W Z else 0) -
      compactLowShortGate h H (M*Z.val+b)*W Z)| / (qK K:ℝ)^a ≤
      C*((monicDivisorsK h).card:ℝ)/(qK K:ℝ)^H := by
  have hEq (Z : MonicDegK K a) : (if IsCoprime h (D*(M*Z.val+b)) then W Z else 0) -
      compactLowShortGate h H (M*Z.val+b)*W Z = compactLowLongGate h H (M*Z.val+b)*W Z := by
    have hc : IsCoprime h (D*(M*Z.val+b)) ↔ IsCoprime h (M*Z.val+b) :=
      ⟨fun g => g.of_isCoprime_of_dvd_right (dvd_mul_left _ _),hD.mul_right⟩
    rw [hc,← show (if IsCoprime h (M*Z.val+b) then 1 else 0) * W Z =
      (if IsCoprime h (M*Z.val+b) then W Z else 0) by split_ifs <;> simp,
      compactLow_real_gate_split he H]
    ring
  simp_rw [hEq]
  have hq : 0 < (qK K:ℝ) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  have h := (abs_sum_le_sum_abs _ _).trans (compactLow_long_gate_bound (b := b) he hM ha W hC hW)
  refine (div_le_div_of_nonneg_right h (by positivity)).trans_eq ?_
  have heq : (qK K:ℝ)^a = (qK K:ℝ)^(a-H)*(qK K:ℝ)^H := by
    rw [←pow_add,Nat.sub_add_cancel ha]
  rw [heq]
  field_simp

/-- Subexponential divisor bound for the actual moving shift, which
need not be monic. -/
theorem compactLow_shift_divisor_bound [CharP K 2] {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : K[X], h ≠ 0 →
      ((monicDivisorsK h).card:ℝ) ≤ C * (qK K:ℝ)^(η*(h.natDegree:ℝ)) := by
  obtain ⟨C,hC,h⟩ := tauK_le_const_mul_rpow (K := K) hη
  refine ⟨C,hC,fun f hf => ?_⟩
  simpa only [compactLow_divisors_normalize hf,natDegree_normalize] using
    h (normalize f) (monic_normalize hf)

/-- Absolute tail, uniform in every target of degree ≤ n. The
constant is independent of D,M,b,h and of the chosen actual weight. -/
theorem compactLow_weighted_gate_exp [CharP K 2] {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {n a H : ℕ} {h D M b : K[X]}, h ≠ 0 → h.natDegree ≤ n →
      IsCoprime h D → IsCoprime M h → H ≤ a → 2*η*n ≤ (H:ℝ) →
      ∀ (W : MonicDegK K a → ℝ) (B : ℝ), 0 ≤ B → (∀ Z, |W Z| ≤ B) →
        |∑ Z : MonicDegK K a, ((if IsCoprime h (D*(M*Z.val+b)) then W Z else 0) -
          compactLowShortGate h H (M*Z.val+b)*W Z)| / (qK K:ℝ)^a ≤
            C*B * (qK K:ℝ)^(-η*(n:ℝ)) := by
  obtain ⟨C,hC,ht⟩ := compactLow_shift_divisor_bound (K := K) hη
  refine ⟨C,hC,?_⟩
  intro n a H h D M b he hdeg hD hM ha hh W B hB hW
  have hq : 0 < (qK K:ℝ) := qK_cast_pos (K := K)
  have hq1 : 1 ≤ (qK K:ℝ) := (by norm_num : (1:ℝ) ≤ 2).trans (qK_cast_ge_two (K := K))
  calc
    _ ≤ B*((monicDivisorsK h).card:ℝ)/(qK K:ℝ)^H :=
      compactLow_weighted_gate_error he hD hM ha W hB hW
    _ ≤ B*(C*(qK K:ℝ)^(η*(h.natDegree:ℝ))) / (qK K:ℝ)^H :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (ht h he) hB) (by positivity)
    _ = C*B * (qK K:ℝ)^(η*(h.natDegree:ℝ)-H) := by
      rw [Real.rpow_sub hq,Real.rpow_natCast]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 ?_) (by positivity)
      have hn' : (h.natDegree:ℝ) ≤ n := by exact_mod_cast hdeg
      linarith [mul_le_mul_of_nonneg_left hn' hη.le]

/-- The S68 cutoff H=⌊.001n⌋ costs at most q^(-n/4000), before the
actual weight envelope. In particular no enumeration of all h-units
multiplies the non-exponential axis error. -/
theorem compactLow_weighted_gate_floor [CharP K 2] :
    ∃ C : ℝ, 0 < C ∧
    ∀ {n a : ℕ} {h D M b : K[X]}, 2000 ≤ n → h ≠ 0 → h.natDegree ≤ n →
      IsCoprime h D → IsCoprime M h → n/1000 ≤ a →
      ∀ (W : MonicDegK K a → ℝ) (B : ℝ), 0 ≤ B → (∀ Z, |W Z| ≤ B) →
        |∑ Z : MonicDegK K a, ((if IsCoprime h (D*(M*Z.val+b)) then W Z else 0) -
          compactLowShortGate h (n/1000) (M*Z.val+b)*W Z)| / (qK K:ℝ)^a ≤
            C*B * (qK K:ℝ)^(-(1/4000:ℝ)*(n:ℝ)) := by
  obtain ⟨C,hC,hE⟩ := compactLow_weighted_gate_exp (K := K)
    (by norm_num : (0:ℝ) < 1/4000)
  refine ⟨C,hC,?_⟩
  intro n a h D M b hn he hdeg hD hM ha W B hB hW
  have hh : (n:ℝ) ≤ 2000*((n/1000:ℕ):ℝ) :=
    by exact_mod_cast (show n ≤ 2000*(n/1000) by omega)
  exact hE he hdeg hD hM ha (by linarith) W B hB hW


/-- Over a squarefree finite residue ring in characteristic two the
Frobenius square and the unit affine shift give a permutation. Thus a
retained tag freezes exactly one class, even for a reducible tag. -/
theorem compactLow_square_affine_residue [CharP K 2] {R m b : K[X]}
    (hR : R.Monic) (hSq : Squarefree R) (hc : IsCoprime m R) :
    ∃ v : K[X], ∀ X : K[X], R ∣ m*X^2+b ↔ R ∣ X-v := by
  let _ : Fintype (AdjoinRoot R) := Part46l4.residueFintype hR
  have hs : Function.Injective (fun x : AdjoinRoot R => x^2) := by
    intro x y h
    obtain ⟨X,rfl⟩ := AdjoinRoot.mk_surjective x
    obtain ⟨Y,rfl⟩ := AdjoinRoot.mk_surjective y
    dsimp only at h
    have hch : X^2-Y^2 = (X-Y)^2 := by
      rw [CharTwo.sub_eq_add (X^2) (Y^2),CharTwo.sub_eq_add X Y,add_sq,
        show (2:K[X]) = 0 from CharP.cast_eq_zero _ 2,zero_mul,zero_mul,add_zero]
    have hdiv : R ∣ (X-Y)^2 := by
      apply AdjoinRoot.mk_eq_zero.mp
      rw [← hch,map_sub,map_pow,map_pow,h,sub_self]
    rw [← sub_eq_zero,← map_sub]
    exact AdjoinRoot.mk_eq_zero.mpr ((hSq.dvd_pow_iff_dvd (by decide)).mp hdiv)
  let f (x : AdjoinRoot R) := (AdjoinRoot.mk R m)*x^2 + AdjoinRoot.mk R b
  have hu := (Part46l4.unit_mk_iff R m).mpr hc
  have hcan : ((↑(hu.unit⁻¹)):AdjoinRoot R)*AdjoinRoot.mk R m = 1 := by
    calc
      _ = (↑(hu.unit⁻¹):AdjoinRoot R) * (↑hu.unit:AdjoinRoot R) :=
        congrArg ((↑(hu.unit⁻¹):AdjoinRoot R) * ·) hu.unit_spec.symm
      _ = 1 := by rw [← Units.val_mul,inv_mul_cancel,Units.val_one]
  have hf : Function.Injective f := by
    intro x y he
    apply hs
    change AdjoinRoot.mk R m * x^2 + AdjoinRoot.mk R b =
      AdjoinRoot.mk R m * y^2 + AdjoinRoot.mk R b at he
    have hxy := congrArg (fun z : AdjoinRoot R => ((↑(hu.unit⁻¹)):AdjoinRoot R)*z)
      (add_right_cancel he)
    simpa only [← mul_assoc,hcan,one_mul] using hxy
  obtain ⟨r,hr⟩ := Finite.injective_iff_surjective.mp hf 0
  obtain ⟨v,hrv⟩ := AdjoinRoot.mk_surjective r
  refine ⟨v,?_⟩
  intro X
  simp only [← AdjoinRoot.mk_eq_zero,map_add,map_mul,map_pow,map_sub,sub_eq_zero]
  change f (AdjoinRoot.mk R X) = 0 ↔ AdjoinRoot.mk R X = AdjoinRoot.mk R v
  rw [hrv,← hr]
  exact ⟨fun he => hf he,congrArg f⟩

/-- On a low-axis fibre Z=Z₀+πX² the short gate R is the only new fixed
residue. The whole moving target h never enters the frozen modulus. -/
theorem compactLow_short_tag_slice [CharP K 2] {H : ℕ} {h R M π b Z₀ : K[X]}
    (h0 : h ≠ 0) (hR : R ∈ compactLowShortTags h H)
    (hM : IsCoprime M h) (hπ : IsCoprime π h) :
    ∃ v : K[X], ∀ X : K[X], R ∣ M*(Z₀+π*X^2)+b ↔ R ∣ X-v := by
  obtain ⟨hR',_⟩ := mem_filter.mp hR
  obtain ⟨hdiv,hSq⟩ := mem_filter.mp hR'
  obtain ⟨hm,hd⟩ := (mem_monicDivisorsK h0).mp hdiv
  obtain ⟨v,hv⟩ := compactLow_square_affine_residue (b := M*Z₀+b) hm hSq
    ((hM.mul_left hπ).of_isCoprime_of_dvd_right hd)
  exact ⟨v,fun X => by rw [show M*(Z₀+π*X^2)+b = (M*π)*X^2+(M*Z₀+b) by ring,hv]⟩


end
end SuperPolyChar2.Part63
