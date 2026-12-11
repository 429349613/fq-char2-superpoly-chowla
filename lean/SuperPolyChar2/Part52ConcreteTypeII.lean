import SuperPolyChar2.Part52TypeIIRowBridge
import SuperPolyChar2.Part52ConcreteTie
import SuperPolyChar2.Part52SignedAssembly

/-! # Summing both actual weighted Type II rows -/
namespace SuperPolyChar2.Part52ConcreteTypeII
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part46f Part49a Part52RealFractionalSieve Part52TypeIIRowBridge
open Part52ConcreteDivisors Part52ConcreteTie Part52DyadicCoefficients Part52DyadicBrackets
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]

set_option maxHeartbeats 1700000 in
theorem both [CharP K 2] (f : K[X]→ℤ) (h : K[X]) (n u b y z d R : ℕ)
    (nn : 0<n) (fit : b+y≤n) (sup : 4*(d+2)*z≤R) {t : ℝ} (t0 : 0≤t)
    (bound : ∀ j∈Ico u b,∀ α β : K[X]→ℂ,
      (∀ P, ‖α P‖≤1) → (∀ P, ‖β P‖≤1) →
      ‖Part40d.weightedShift f h (n-j) j α β‖≤t) :
    let w (F : K[X]) := (f (F+h):ℝ)*actual h z (deep d) (F+h)
    let E := (n:ℝ)^2*(((R:ℝ)+1)*(qK K:ℝ)^R)*t*(qK K:ℝ)^n
    |∑ j∈Ico u b,weightedPrimeSum w n j|≤E ∧ |markedShort w n u b y|≤E := by
  dsimp only
  let S := outModuli h z d
  let v := coeffOf (coeff h z (deep d))
  let w (F : K[X]) := (f (F+h):ℝ)*Part52WeightedTypeIExpansion.divisorWeight S v (F+h)
  have supp (c : K[X]) (hc : c∈S) : c.Monic ∧ IsCoprime (-h) c ∧ |v c|≤1 := by
    obtain ⟨m,cp,_,v⟩ := out_data h z d c hc
    obtain ⟨a,b,e⟩ := cp.symm
    exact ⟨m,⟨-a,b,by simpa only [neg_mul_neg] using e⟩,v⟩
  have C := card_moduli_le S R (fun M hM =>
    ⟨(out_data h z d M hM).1,(out_data h z d M hM).2.2.1.trans sup⟩)
  have C' : (S.card:ℝ)≤((R:ℝ)+1)*(qK K:ℝ)^R := by exact_mod_cast C
  have X (α : ℕ→K[X]→ℝ) (ha : ∀ j∈Ico u b,∀ a∈monics K (n-j), |α j a|≤n) :
      |∑ j∈Ico u b,shortLayer n j (α j) w|≤
        (n:ℝ)^2*(((R:ℝ)+1)*(qK K:ℝ)^R)*t*(qK K:ℝ)^n := by
    have N : ((Ico u b).card:ℝ)≤n := by
      rw [Nat.card_Ico]
      exact_mod_cast (show b-u≤n by omega)
    have P (j) (hj : j∈Ico u b) :=
      short_layer_bound f h (by have := (mem_Ico.mp hj).2; omega : j≤n)
        (α j) v S (by exact_mod_cast nn : (0:ℝ)<n) (ha j hj) supp (bound j hj)
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum P).trans
    simp only [sum_const,nsmul_eq_mul]
    calc
      _ ≤ (n:ℝ)*((((R:ℝ)+1)*(qK K:ℝ)^R)*t*((n:ℝ)*(qK K:ℝ)^n)) := by gcongr
      _ = _ := by ring
  simp only [out_expansion]
  change |∑ j∈Ico u b,weightedPrimeSum w n j|≤_ ∧ |markedShort w n u b y|≤_
  constructor
  · exact X cofactorWeight (fun j _ a _ => by
      have q := cofactorWeight_mem_unit j a
      rw [abs_of_nonneg q.1]
      exact q.2.trans (by exact_mod_cast nn))
  · have E : markedShort w n u b y = ∑ j∈Ico u b,shortLayer n j (markedCofactorWeight b y j) w := by
      unfold markedShort
      simp_rw [sum_comm (s:=monicIrredFinsetK K _) (t:=Ico u b)]
      rw [sum_comm]
      apply sum_congr rfl
      intro j hj
      apply marked_short_reindex
      exact (Nat.add_le_add_right (mem_Ico.mp hj).2.le y).trans fit
    rw [E]
    apply X
    intro j hj a ha
    have M := Part46h1.mem_monic_layer.mp ha
    exact marked_cofactor_bounded (M.2.trans_le (Nat.sub_le n j)) b y j


open Filter Part49c Part52SignedAssembly
open scoped Topology
variable [CharP K 2]

set_option maxHeartbeats 1800000 in
theorem rapid_rows (f : K[X]→ℤ) (H : Part45ah.GapThird f) {h : K[X]} (h0 : h≠0)
    : ∃ c : ℝ, 0<c ∧ ∀ (u b y z d R : ℕ→ℕ),
    ((∀ᶠ n in atTop, h.natDegree < n ∧ b n+y n≤n ∧ z n≤n ∧
      4*(d n+2)*z n≤R n ∧ R n≤n ∧ bvMargin (qK K) n≤n ∧
      n.sqrt≤n-3*b n ∧ 3*b n≤n ∧
      2*(R n+bvMargin (qK K) n)≤u n+1 ∧
      ((R n+bvMargin (qK K) n:ℕ):ℝ)≤c*(n-3*b n:ℕ)) →
      let w n (F : K[X]) := (f (F+h):ℝ)*actual h (z n) (deep (d n)) (F+h)
      Tendsto (fun n => |∑ j∈Ico (u n+1) (b n),weightedPrimeSum (w n) n j| * scale K (z n) n) atTop (𝓝 0) ∧
      Tendsto (fun n => |markedShort (w n) n (u n+1) (b n) (y n)| * scale K (z n) n) atTop (𝓝 0)) := by
  obtain ⟨c,cp,B⟩ := H
  refine ⟨c,cp,?_⟩
  intro u b y z d R geo
  let w (n : ℕ) (F : K[X]) := (f (F+h):ℝ)*actual h (z n) (deep (d n)) (F+h)
  let E₁ n := |∑ j∈Ico (u n+1) (b n),weightedPrimeSum (w n) n j|
  let E₂ n := |markedShort (w n) n (u n+1) (b n) (y n)|
  let Q : ℝ := qK K
  have q2 : 2≤qK K := Fintype.one_lt_card
  have Q1 : 1≤Q := by dsimp [Q]; exact_mod_cast (show 1≤qK K by omega)
  have Qp : 0<Q := by linarith
  have E : ∀ᶠ n in atTop, E₁ n≤Q^n/(n:ℝ)^5 ∧ E₂ n≤Q^n/(n:ℝ)^5 := by
    filter_upwards [B,geo,Part48h.polynomial_block_absorption q2,eventually_ge_atTop (1:ℕ)] with n H G pow nn
    obtain ⟨hh,fit,_,sup,Rn,Mn,sg,b3,short,long⟩ := G
    let M := bvMargin (qK K) n
    let R' := R n
    let t := 2*Q^(-((R'+M:ℕ):ℝ))
    have tp : 0≤t := by dsimp [t]; positivity
    have bil (j) (hj : j∈Ico (u n+1) (b n)) :=
      H (n-j) j (n-3*j) (by have := (mem_Ico.mp hj).2; omega)
        (by have := (mem_Ico.mp hj).1; omega) (by have := (mem_Ico.mp hj).2; omega)
        (by have := (mem_Ico.mp hj).2; omega) h (Or.inl ⟨h0,hh⟩)
    have at_t (j) (hj : j∈Ico (u n+1) (b n)) (α β) (ha : ∀ P, ‖α P‖≤1) (hb : ∀ P, ‖β P‖≤1) :
        ‖Part40d.weightedShift f h (n-j) j α β‖≤t := by
      have Sj : (2*(R'+M):ℕ)≤j := short.trans (mem_Ico.mp hj).1
      have Lj : n-3*b n≤n-3*j := by have := (mem_Ico.mp hj).2; omega
      have K₁ : -(j:ℝ)/2≤-((R'+M:ℕ):ℝ) := by
        have Sj' : ((2*(R'+M):ℕ):ℝ)≤j := by exact_mod_cast Sj
        push_cast at Sj' ⊢
        linarith
      have K₂ : -c*(n-3*j:ℕ)≤-((R'+M:ℕ):ℝ) := by
        have L' : ((n-3*b n:ℕ):ℝ)≤(n-3*j:ℕ) := by exact_mod_cast Lj
        linarith only [long,mul_le_mul_of_nonneg_left L' cp.le]
      exact (bil j hj α β ha hb).trans (by
        change Q^(-(j:ℝ)/2)+Q^(-c*(n-3*j:ℕ)) ≤ t
        dsimp [t]
        linarith only [Real.rpow_le_rpow_of_exponent_le Q1 K₁,
          Real.rpow_le_rpow_of_exponent_le Q1 K₂])
    have C := both f h n (u n+1) (b n) (y n) (z n) (d n) R' (by omega) fit sup tp at_t
    have p1 : (1:ℝ)≤n := by exact_mod_cast nn
    have eq : Q^R'*Q^(-((R'+M:ℕ):ℝ))*Q^n=Q^(n-M) := by
      rw [Real.rpow_neg Qp.le,Real.rpow_natCast,pow_add,
        show Q^n = Q^(n-M)*Q^M from by rw [←pow_add,Nat.sub_add_cancel Mn]]
      field_simp [Qp.ne']
    have U : (n:ℝ)^2*(((R':ℝ)+1)*Q^R')*t*Q^n≤Q^n/(n:ℝ)^5 := by
      dsimp [t]
      rw [show (n:ℝ)^2*(((R':ℝ)+1)*Q^R')*(2*Q^(-((R'+M:ℕ):ℝ)))*Q^n =
        2*(n:ℝ)^2*((R':ℝ)+1)*(Q^R'*Q^(-((R'+M:ℕ):ℝ))*Q^n) from by ring] 
      rw [eq]
      have Re : (R':ℝ)≤n := by exact_mod_cast Rn
      calc
        _ ≤ 28*(n:ℝ)^3*Q^(n-M) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          nlinarith only [mul_le_mul_of_nonneg_left (show (R':ℝ)+1≤2*n by linarith) (show 0≤(n:ℝ)^2 by positivity)]
        _ ≤ Q^n/(n:ℝ)^7 := pow
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ p1 (by decide : 5≤7))
    exact ⟨C.1.trans U,C.2.trans U⟩
  have zn := geo.mono fun _ G => G.2.2.1
  constructor
  · simpa only [E₁,scale,mul_div_assoc] using
      Part52TypeIPrimeScale.marked_power_to_rough E₁ z
        (Eventually.of_forall fun _ => abs_nonneg _) zn (E.mono fun _ V => V.1)
  · simpa only [E₂,scale,mul_div_assoc] using
      Part52TypeIPrimeScale.marked_power_to_rough E₂ z
        (Eventually.of_forall fun _ => abs_nonneg _) zn (E.mono fun _ V => V.2)

end SuperPolyChar2.Part52ConcreteTypeII
#print axioms SuperPolyChar2.Part52ConcreteTypeII.both

#print axioms SuperPolyChar2.Part52ConcreteTypeII.rapid_rows
