import SuperPolyChar2.Part42oaFieldSparse
import SuperPolyChar2.Part42obPrimeScaling
import SuperPolyChar2.Part42o7WeightedQuarter
import SuperPolyChar2.Part44xFieldQuarter

/-! # Prime sampling on the quarter band in every finite field of characteristic two -/
namespace SuperPolyChar2.Part44o
open Polynomial Filter Char2Chowla.Part27a1 Part40f Part42o Part42u Part44x
open scoped Classical Topology
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
private def height (n A B : ℕ) (h : K[X]) : Prop :=
  (A+B=n ∧ h≠0 ∧ h.natDegree<A+B) ∨ (A+B+1=n ∧ h.natDegree=n)

private theorem weighted_wide {f : K[X]→ℤ} {ε : ℝ} (hqtr : FieldQuarter f ε) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ A B : ℕ, 1≤A → 1≤B → n≤20*B → (B:ℝ)≤(1/4-ε)*n →
    ∀ h : K[X], height n A B h → ∀ α β : K[X]→ℂ, (∀ x,‖α x‖≤1) → (∀ x,‖β x‖≤1) →
      ‖weightedPrimeMean f h A B α β‖ ≤ (qK K:ℝ)^(-c*n) := by
  obtain ⟨b,hb,Hw⟩ := hqtr
  have hq : 1<(qK K:ℝ) := by exact_mod_cast (Fintype.one_lt_card : 1<Fintype.card K)
  let u := min b (1/40)
  have hu : 0<u := lt_min hb (by norm_num)
  refine ⟨u/2,half_pos hu,?_⟩
  filter_upwards [Hw,Part41k.absorb_q_polynomial hq (half_lt_self hu) (by norm_num : 0<(8:ℝ)) 2]
    with n hw he A B hA hB hBn hband h hh α β ha' hb'
  have hsum : A+B≤n := by rcases hh with ⟨e,_,_⟩|⟨e,_⟩ <;> omega
  have hBr : (n:ℝ)≤20*B := by exact_mod_cast hBn
  have hUn : u*n ≤ B/2 := by
    have hh := mul_le_mul_of_nonneg_right (min_le_right b (1/40)) (Nat.cast_nonneg (α:=ℝ) n)
    dsimp [u];linarith
  have hd := Real.rpow_le_rpow_of_exponent_le hq.le (show -(B:ℝ)/2≤ -u*n by linarith)
  have hbnd := Real.rpow_le_rpow_of_exponent_le hq.le
    (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left b (1/40))) (Nat.cast_nonneg (α:=ℝ) n))
  have hx := hw A B hB hband h hh (restrictPrime α) (restrictPrime β) (restrict_norm α ha') (restrict_norm β hb')
  have hs := (weightedPrimeMean_full_cost f h A B α β hA hB).trans
    (mul_le_mul_of_nonneg_left (hx.trans (add_le_add hd hbnd)) (by positivity))
  have hn' : (A:ℝ)*B ≤ (n:ℝ)^2 := by
    rw [sq];exact mul_le_mul (by exact_mod_cast (show A≤n by omega)) (by exact_mod_cast (show B≤n by omega))
      (by positivity) (by positivity)
  have hscale := mul_le_mul_of_nonneg_right hn' (Real.rpow_nonneg (zero_lt_one.trans hq).le (-u*n))
  exact hs.trans ((show _≤8*(n:ℝ)^2*(qK K:ℝ)^(-u*n) by nlinarith only [hscale]).trans he)

def FieldWeightedSparse (f : K[X]→ℤ) (ε : ℝ) : Prop :=
  ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ A B : ℕ, 1≤A → 1≤B → (B:ℝ)≤(1/4-ε)*n →
    ∀ h : K[X], ((A+B=n ∧ h≠0 ∧ h.natDegree<A+B) ∨ (A+B+1=n ∧ h.natDegree=n)) →
    ∀ α β : K[X]→ℂ, (∀ x,‖α x‖≤1) → (∀ x,‖β x‖≤1) →
    ‖weightedPrimeMean f h A B α β‖ ≤
      2*(2*Real.sqrt ((A:ℝ)*B)/Real.sqrt ((qK K:ℝ)^B)+(qK K:ℝ)^(-c*n))

def FieldSparse (f : K[X]→ℤ) (ε : ℝ) : Prop :=
  ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ A B : ℕ, 1≤A → 1≤B → (B:ℝ)≤(1/4-ε)*n →
    ∀ h : K[X], ((A+B=n ∧ h≠0 ∧ h.natDegree<A+B) ∨ (A+B+1=n ∧ h.natDegree=n)) →
    |primePairMean f h A B| ≤ 2*Real.sqrt ((A:ℝ)*B)/Real.sqrt ((qK K:ℝ)^B)+(qK K:ℝ)^(-c*n)

omit [CharP K 2] in
private theorem qpower {a u : ℝ} (h : a≤u) (n : ℕ) :
    (qK K:ℝ)^(-u*n) ≤ (qK K:ℝ)^(-a*n) := by
  apply Real.rpow_le_rpow_of_exponent_le
  · exact_mod_cast (show 1≤Fintype.card K from Fintype.card_pos)
  · exact mul_le_mul_of_nonneg_right (neg_le_neg h) (Nat.cast_nonneg _)

/-- The upper target can have any nonzero leading coefficient. -/
theorem field_weighted_of_pairs {f : K[X]→ℤ} {C ε : ℝ} (hf : ∀ z,|f z|≤1)
    (hinv : ∀ s d p, f (scaleDegree s d p)=f p) (hC : 0<C)
    (hp : NarrowPairEstimateFor f C 40000) (hq : FieldQuarter f ε) : FieldWeightedSparse f ε := by
  obtain ⟨a,ha,Hn⟩ := field_weightedPrimeMean_narrow f hf hC hp
  obtain ⟨b,hb,Hw⟩ := weighted_wide hq
  refine ⟨min a b,lt_min ha hb,?_⟩
  filter_upwards [Hn,Hw] with n hn hw A B hA hB hband h hh α β hα hβ
  by_cases hs : 20*B≤n
  · apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add le_rfl (qpower (K:=K) (min_le_left a b) n)) (by norm_num : (0:ℝ)≤2))
    rcases hh with ⟨e,h₀,dh⟩ | ⟨e,dh⟩
    · exact hn A B hB hs h (Or.inl ⟨h₀,dh,e⟩) α β hα hβ
    · obtain ⟨s,hm,d⟩ := top_shift_monic (dh.trans e.symm)
      rw [← weightedPrimeMean_scale f hinv s h A B α β]
      exact hn A B hB hs _ (Or.inr ⟨hm,d.trans e,e⟩) _ _ (fun a => hα _) (fun a => hβ _)
  · have y := (hw A B hA hB (by omega) hband h hh α β hα hβ).trans (qpower (K:=K) (min_le_right a b) n)
    apply y.trans
    have hd : 0≤2*Real.sqrt ((A:ℝ)*B)/Real.sqrt ((qK K:ℝ)^B) := by positivity
    linarith only [hd,Real.rpow_nonneg (show (0:ℝ)≤qK K by positivity) (-(min a b)*(n:ℝ))]

theorem field_sparse_of_pairs {f : K[X]→ℤ} {C ε : ℝ} (hf : ∀ z,|f z|≤1)
    (hinv : ∀ s d p, f (scaleDegree s d p)=f p) (hC : 0<C)
    (hp : NarrowPairEstimateFor f C 40000) (hq : FieldQuarter f ε) : FieldSparse f ε := by
  obtain ⟨a,ha,Hn⟩ := field_primeKernelMean_sparse_of_pairs f hC hp
  obtain ⟨b,hb,Hw⟩ := weighted_wide hq
  refine ⟨min a b,lt_min ha hb,?_⟩
  filter_upwards [Hn,Hw] with n hn hw A B hA hB hband h hh
  by_cases hs : 20*B≤n
  · have take (H : K[X]) (hsh : lowOrUpper n A B H) := hn A B hB hs H hsh
      (fun p q => (f (q*p+H):ℝ)) (fun p q => by exact_mod_cast hf (q*p+H)) (fun _ _ => le_rfl)
    apply le_trans _ (add_le_add le_rfl (qpower (K:=K) (min_le_left a b) n))
    rcases hh with ⟨e,h₀,dh⟩ | ⟨e,dh⟩
    · exact take h (Or.inl ⟨h₀,dh,e⟩)
    · obtain ⟨s,hm,d⟩ := top_shift_monic (dh.trans e.symm)
      rw [← primePairMean_scale f hinv s h A B]
      exact take _ (Or.inr ⟨hm,d.trans e,e⟩)
  · have y := hw A B hA hB (by omega) hband h hh (fun _ => 1) (fun _ => 1) (fun _ => by simp) (fun _ => by simp)
    have he : (primePairMean f h A B:ℂ)=weightedPrimeMean f h A B (fun _ => 1) (fun _ => 1) := by
      simp only [primePairMean,weightedPrimeMean,one_mul,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_intCast,Complex.ofReal_mul,Complex.ofReal_natCast]
    rw [←he,Complex.norm_real,Real.norm_eq_abs] at y
    exact (y.trans (qpower (K:=K) (min_le_right a b) n)).trans (le_add_of_nonneg_left (by positivity))

theorem field_sparse_mobius {ε : ℝ} (hε : 0<ε) : FieldSparse (muK (K:=K)) ε :=
  field_sparse_of_pairs abs_muK_le_one mu_scaleDegree (by norm_num : (0:ℝ)<5300)
    (field_mobius_pairs 40000 (by decide)) (field_mobius_quarter hε)

theorem field_sparse_liouville {ε : ℝ} (hε : 0<ε) : FieldSparse (lambdaK (K:=K)) ε := by
  apply field_sparse_of_pairs _ lambda_scaleDegree (by norm_num : (0:ℝ)<5324)
    (Part42aa.narrow_liouville_pairs 40000 (by decide)) (field_liouville_quarter hε)
  intro z; unfold lambdaK;split_ifs <;> simp [abs_pow]

theorem field_weighted_sparse_mobius {ε : ℝ} (hε : 0<ε) : FieldWeightedSparse (muK (K:=K)) ε :=
  field_weighted_of_pairs abs_muK_le_one mu_scaleDegree (by norm_num : (0:ℝ)<5300)
    (field_mobius_pairs 40000 (by decide)) (field_mobius_quarter hε)

theorem field_weighted_sparse_liouville {ε : ℝ} (hε : 0<ε) : FieldWeightedSparse (lambdaK (K:=K)) ε := by
  apply field_weighted_of_pairs _ lambda_scaleDegree (by norm_num : (0:ℝ)<5324)
    (Part42aa.narrow_liouville_pairs 40000 (by decide)) (field_liouville_quarter hε)
  intro z;unfold lambdaK;split_ifs <;> simp [abs_pow]

def FieldPrimeLog (f : K[X]→ℤ) (ε τ : ℝ) : Prop :=
  ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ n : ℕ in atTop, ∀ A B : ℕ, 1≤A → 1≤B →
    (1+τ)*Real.log n ≤ Real.log (qK K:ℝ)*B → (B:ℝ)≤(1/4-ε)*n →
    ∀ h : K[X], ((A+B=n ∧ h≠0 ∧ h.natDegree<A+B) ∨ (A+B+1=n ∧ h.natDegree=n)) →
    let q := (qK K:ℝ)
    let D := C*q^(-(τ/(4*(1+τ)))*B)+q^(-c*n)
    |primePairMean f h A B|≤D ∧ ∀ α β : K[X]→ℂ, (∀ x,‖α x‖≤1) → (∀ x,‖β x‖≤1) →
      ‖weightedPrimeMean f h A B α β‖≤2*D

omit [CharP K 2] in
theorem field_log_of_sparse {f : K[X]→ℤ} {τ ε : ℝ} (hτ : 0<τ) (H : FieldSparse f ε)
    (Hw : FieldWeightedSparse f ε) : FieldPrimeLog f ε τ := by
  obtain ⟨u,hu,hr⟩ := H
  obtain ⟨v,hv,hw⟩ := Hw
  have hq : 1<(qK K:ℝ) := by exact_mod_cast (Fintype.one_lt_card : 1<Fintype.card K)
  let t := τ/(4*(1+τ))
  refine ⟨min u v,2/(t*Real.log (qK K:ℝ)),lt_min hu hv,by dsimp [t];positivity [Real.log_pos hq],?_⟩
  filter_upwards [hr,hw,eventually_ge_atTop 1] with n hr hw hn A B hA hB hlog hband h hh q D
  have hAn : A≤n := by rcases hh with ⟨eq,_,_⟩|⟨eq,_⟩ <;> omega
  have he := field_sampling_diagonal_log hq hτ hn hAn hB hlog
  constructor
  · exact (hr A B hA hB hband h hh).trans (add_le_add he (qpower (K:=K) (min_le_left u v) n))
  · intro α β ha hb
    exact (hw A B hA hB hband h hh α β ha hb).trans (mul_le_mul_of_nonneg_left
      (add_le_add he (qpower (K:=K) (min_le_right u v) n)) (by norm_num))

theorem field_prime_log_mobius {ε τ : ℝ} (hε : 0<ε) (hτ : 0<τ) : FieldPrimeLog (muK (K:=K)) ε τ :=
  field_log_of_sparse hτ (field_sparse_mobius hε) (field_weighted_sparse_mobius hε)

theorem field_prime_log_liouville {ε τ : ℝ} (hε : 0<ε) (hτ : 0<τ) : FieldPrimeLog (lambdaK (K:=K)) ε τ :=
  field_log_of_sparse hτ (field_sparse_liouville hε) (field_weighted_sparse_liouville hε)

end SuperPolyChar2.Part44o
