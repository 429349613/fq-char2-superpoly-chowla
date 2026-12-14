import SuperPolyChar2.Part64BrunReindex

/-!
# Fifth Brun branch, exact CRT on the shorter monic layer

The finite CRT and all four Euler factors are those of Part63. In the
unequal-degree setting the CRT layer has degree N=n−1 but the target has
degree n. Only the exceptional finite-prime mass tests the latter degree;
there is no higher-degree target in the modulus budget.
-/
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter Part63 Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical Topology
noncomputable section
attribute [local instance] fintypeMonicDegK
variable {K : Type*} [Field K] [Fintype K]

private theorem gb_brun_fifth_inner [CharP K 2] {D M h : K[X]} {n u y z : ℕ}
    (hD : D.Monic) (hM : M.Monic) (hc : IsCoprime D M) (hu : IsCoprime (D*M) h)
    (hh : h ≠ 0) (hsize : D.natDegree+M.natDegree+h.natDegree ≤ qK K ^ y)
    (hn : 1 ≤ n) (ht : n ≤ 2^u) (hy : 1 ≤ y) (hz : y ≤ z) (hzn : z ≤ n)
    (budget : D.natDegree + M.natDegree + 2*((24*u)*z) ≤ n) :
    |compactBrunFifthInner n u y z D M h| ≤
      (qK K:ℝ)^(n - (D.natDegree + M.natDegree)) * compactBrunInnerFactor y z n := by
  let I := compactBrunBand K y z
  have hi : I ⊆ smoothPrimesK K z := compactBrunBand_subset y z
  have hw := mul_ne_zero (mul_ne_zero hD.ne_zero hM.ne_zero) hh
  have hdw : (D*M*h).natDegree ≤ qK K ^ y := by
    rw [natDegree_mul (mul_ne_zero hD.ne_zero hM.ne_zero) hh, natDegree_mul hD.ne_zero hM.ne_zero]
    exact hsize
  have hem := compactBrun_inner_product hy hz hw hdw
  have hm := compactBrun_actual_tail I hD hM hc hu hn ht hzn hi budget
  rw [card_compactCRTLayer_coprime h hD hM hc (by omega), Nat.cast_pow] at hm
  unfold compactBrunFifthInner
  calc
    _ ≤ ∑ F ∈ compactCRTLayer n D M h,
        compactBrunWeight I (24*u) D F.val * compactBrunWeight I (24*u) M (F.val+h) := by
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro F _
      have hfac := mul_nonneg (compactBrunWeight_nonneg hi u hD F.val)
        (compactBrunWeight_nonneg hi u hM (F.val+h))
      rw [abs_mul,abs_of_nonneg hfac]
      apply mul_le_of_le_one_left hfac
      split
      · rw [abs_mul]
        have hf (A : K[X]) : |(muK A : ℝ)| ≤ 1 := by exact_mod_cast abs_muK_le_one A
        exact (mul_le_of_le_one_left (abs_nonneg _) (hf _)).trans (hf _)
      · simp
    _ ≤ _ := by
      rw [compactBrunInnerFactor,mul_add,add_comm]
      exact (sub_le_iff_le_add.mp (le_trans (le_abs_self _) hm)).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hem (by positivity)))


set_option maxHeartbeats 800000 in
theorem goldbach_brun_fifth_le [CharP K 2] {h : K[X]} {n i j u y z : ℕ}
    (hh : h ≠ 0) (hsize : i+j+h.natDegree ≤ qK K ^ y)
    (ht : n ≤ 2^u) (hy : 1 ≤ y) (hz : y ≤ z) (hi : z ≤ i) (hj : z ≤ j)
    (hbi : 2*((24*u)*z) ≤ i) (hbj : 2*((24*u)*z) ≤ j)
    (budget : i+j+2*((24*u)*z) ≤ n) :
    |compactBrunFifth n i j u y z h| ≤
      (qK K:ℝ)^n * (compactBrunOuterFactor y z i * compactBrunOuterFactor y z j *
        compactBrunInnerFactor y z n) := by
  let w := compactBrunWeight (compactBrunBand K y z) (24*u) 1
  have hp (F : K[X]) : 0 ≤ w F := compactBrunWeight_nonneg (compactBrunBand_subset y z) u monic_one F
  have hi' : i ≤ 2^u := by omega
  have hj' : j ≤ 2^u := by omega
  have hs : 0 ≤ compactBrunInnerFactor y z n := by unfold compactBrunInnerFactor; positivity
  let B := (qK K:ℝ)^(n - (i+j)) * compactBrunInnerFactor y z n
  have hb : 0 ≤ B := mul_nonneg (by positivity) hs
  unfold compactBrunFifth
  calc
    _ ≤ ∑ D : MonicDegK K i, ∑ M : MonicDegK K j, (w D.val * w M.val) * B := by
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro D _
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro M _
      have hw := mul_nonneg (hp D.val) (hp M.val)
      split
      · rename_i hcop
        rw [abs_mul,abs_of_nonneg hw]
        apply mul_le_mul_of_nonneg_left _ hw
        have hiD := D.property.2
        have hjM := M.property.2
        have hf := gb_brun_fifth_inner D.property.1 M.property.1 hcop.1 hcop.2 hh
          (by rwa [hiD,hjM]) (by omega) ht hy hz (by omega) (by omega)
        rw [hiD,hjM] at hf
        exact hf
      · rw [abs_zero]
        exact mul_nonneg hw hb
    _ = ((∑ D : MonicDegK K i, w D.val) * (∑ M : MonicDegK K j, w M.val)) * B := by
      rw [sum_mul_sum]
      simp only [sum_mul]
    _ ≤ (((qK K:ℝ)^i * compactBrunOuterFactor y z i) *
        ((qK K:ℝ)^j * compactBrunOuterFactor y z j)) * B := by
      apply mul_le_mul_of_nonneg_right _ hb
      exact mul_le_mul (compactBrun_outer_le hy hz hi hi' hbi) (compactBrun_outer_le hy hz hj hj' hbj)
        (sum_nonneg (fun _ _ => hp _)) (by unfold compactBrunOuterFactor; positivity)
    _ = _ := by
      dsimp [B]
      have he : (qK K:ℝ)^n = (qK K:ℝ)^i * (qK K:ℝ)^j * (qK K:ℝ)^(n - (i+j)) := by
        rw [← pow_add, ← pow_add, Nat.add_sub_of_le (show i+j ≤ n by omega)]
      have shuffle (a b c X Y Z : ℝ) : a*X*(b*Y)*(c*Z) = a*b*c*(X*Y*Z) := by ring
      rw [he]
      exact shuffle _ _ _ _ _ _


private theorem gb_brun_ratio {n u : ℕ} (hn : 1 ≤ n) (hu : 1 ≤ u) :
    ((30*u^4:ℕ):ℝ) / ((n/u^3+1:ℕ):ℝ) ≤ 30 * (u:ℝ)^7 / n := by
  have hd : (n:ℝ) ≤ (u:ℝ)^3 * ((n/u^3+1:ℕ):ℝ) := by
    exact_mod_cast (Nat.lt_mul_div_succ n (by positivity : 0 < u^3)).le
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [div_le_div_iff₀ (by positivity) hn']
  calc
    _ ≤ ((30*u^4:ℕ):ℝ) * ((u:ℝ)^3 * ((n/u^3+1:ℕ):ℝ)) :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    _ = _ := by push_cast; ring

set_option maxRecDepth 4000 in
private theorem gb_brun_outer_rate {n i u : ℕ} (hn : 1 ≤ n) (hu : 1 ≤ u) (hi : n ≤ 10*i) :
    compactBrunOuterFactor (30*u^4) (n/u^3) i ≤
      (30 * Real.exp 4 + 20 * Real.exp 33) * (u:ℝ)^7 / n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hi' : (1:ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
  have hu' : (1:ℝ) ≤ u := by exact_mod_cast hu
  have hl : (n:ℝ) ≤ 10*(i:ℝ)^63 := by
    calc
      _ ≤ 10*(i:ℝ) := by exact_mod_cast hi
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact le_self_pow₀ hi' (by decide)
  have he : 2 * Real.exp 33 / (i:ℝ)^63 ≤ 20 * Real.exp 33 * (u:ℝ)^7 / n := by
    apply (div_le_div_iff₀ (by positivity) hn').mpr
    have hle : (n:ℝ) ≤ (u:ℝ)^7 * (10*(i:ℝ)^63) :=
      hl.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hu'))
    calc
      _ ≤ 2 * Real.exp 33 * ((u:ℝ)^7 * (10*(i:ℝ)^63)) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
      _ = _ := by ring
  exact (add_le_add (mul_le_mul_of_nonneg_left (gb_brun_ratio hn hu) (Real.exp_pos 4).le) he).trans
    (le_of_eq (by ring))

set_option maxRecDepth 4000 in
private theorem gb_brun_inner_rate {n u : ℕ} (hn : 2 ≤ n) (hu : 1 ≤ u) :
    compactBrunInnerFactor (30*u^4) (n/u^3) (n-1) ≤
      (900 * Real.exp 9 + 8 * Real.exp 33) * (u:ℝ)^14 / (n:ℝ)^2 := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from by omega)
  have hu' : (1:ℝ) ≤ u := by exact_mod_cast hu
  let N := n-1
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from by dsimp only [N]; omega)
  have hln : (n:ℝ) ≤ 2*(N:ℝ) := by exact_mod_cast (show n ≤ 2*N from by dsimp only [N]; omega)
  have hpow : (n:ℝ)^2 ≤ 4*(N:ℝ)^63 := by
    exact (pow_le_pow_left₀ (by positivity) hln 2).trans
      ((le_of_eq (by ring : (2*(N:ℝ))^2 = 4*(N:ℝ)^2)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN (by decide)) (by norm_num)))
  have he : 2 * Real.exp 33 / (N:ℝ)^63 ≤ 8 * Real.exp 33 * (u:ℝ)^14 / (n:ℝ)^2 := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hle : (n:ℝ)^2 ≤ (u:ℝ)^14*(4*(N:ℝ)^63) :=
      hpow.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hu'))
    exact (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2*Real.exp 33)).trans_eq (by ring)
  exact (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (gb_brun_ratio (by omega) hu) 2) (Real.exp_pos 9).le) he).trans (le_of_eq (by ring))


def goldbachBrunFifthConstant : ℝ :=
  (30*Real.exp 4 + 20*Real.exp 33)^2 * (900*Real.exp 9 + 8*Real.exp 33)

set_option maxHeartbeats 900000 in
/-- The bound for one actual fifth cell is normalized by q^(n−1).
The modulus budget uses n−1; the prime-degree band uses n. -/
theorem goldbach_brun_fifth_rate [CharP K 2] {H : K[X]} {n d e u : ℕ}
    (hh : H ≠ 0) (hH : H.natDegree=n)
    (hn : 2 ≤ n) (hu : 1 ≤ u) (ht : n ≤ 2^u)
    (hi : n ≤ 10*d) (hj : n ≤ 10*e)
    (hz : 30*u^4 ≤ n/u^3)
    (hbi : 2*((24*u)*(n/u^3)) ≤ d) (hbj : 2*((24*u)*(n/u^3)) ≤ e)
    (budget : d+e+2*((24*u)*(n/u^3)) ≤ n-1) :
    |compactBrunFifth (n-1) d e u (30*u^4) (n/u^3) H / (qK K:ℝ)^(n-1)| ≤
      goldbachBrunFifthConstant*(u:ℝ)^28/(n:ℝ)^4 := by
  have hy : 1 ≤ 30*u^4 := by have : 1 ≤ u^4 := one_le_pow₀ hu; omega
  have hs : d+e+H.natDegree ≤ qK K ^ (30*u^4) := by
    have hu4 : u ≤ u^4 := le_self_pow₀ hu (by decide)
    calc
      _ ≤ 2*2^u := by omega
      _ = 2^(u+1) := (pow_succ' _ _).symm
      _ ≤ 2^(30*u^4) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := Nat.pow_le_pow_left two_le_qK _
  have hz' : n/u^3 ≤ 2*((24*u)*(n/u^3)) := by
    have h := Nat.mul_le_mul_right (n/u^3) (show 1 ≤ 24*u by omega)
    rw [one_mul] at h
    omega
  have hw := goldbach_brun_fifth_le hh hs (show n-1 ≤ 2^u by omega)
    hy hz (hz'.trans hbi) (hz'.trans hbj) hbi hbj budget
  have hq : (0:ℝ) < qK K := by exact_mod_cast Fintype.card_pos
  rw [abs_div,abs_of_pos (pow_pos hq _)]
  apply (div_le_iff₀ (pow_pos hq _)).mpr
  have hp (k : ℕ) : 0 ≤ compactBrunOuterFactor (30*u^4) (n/u^3) k := by
    unfold compactBrunOuterFactor
    positivity
  have ha := mul_le_mul (gb_brun_outer_rate (by omega) hu hi) (gb_brun_outer_rate (by omega) hu hj)
    (hp e) (by positivity)
  have hb := mul_le_mul ha (gb_brun_inner_rate hn hu)
    (by unfold compactBrunInnerFactor; positivity) (by positivity)
  apply hw.trans ((mul_le_mul_of_nonneg_left hb (pow_pos hq _).le).trans_eq _)
  unfold goldbachBrunFifthConstant
  ring

/-- The entire possible short-tag degree is sublinear uniformly, at the
larger degree n. This estimate will be used for both axes and the CRT. -/
theorem goldbach_brun_short_cost {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, (((24*Nat.clog 2 n)*(n/(Nat.clog 2 n)^3):ℕ):ℝ)+1 ≤ η*n := by
  obtain ⟨b,hb⟩ := exists_nat_gt (48/η)
  filter_upwards [compactBrun_clog_budget,compactBrun_clog_atTop.eventually
    (eventually_ge_atTop b),eventually_ge_atTop b] with n hn hb' hnb
  let u := Nat.clog 2 n
  let L := (24*u)*(n/u^3)
  have hu : 1 ≤ u := le_trans (by decide : 1 ≤ 22) hn.2.1
  have hb2 : (b:ℝ) ≤ (u:ℝ)^2 := by
    exact_mod_cast (show b ≤ u^2 from hb'.trans (le_self_pow₀ hu (by decide)))
  have h1 := (div_lt_iff₀ hη).mp (hb.trans_le hb2)
  have h2 := (div_lt_iff₀ hη).mp (hb.trans_le (Nat.cast_le.mpr hnb))
  have h0 : u^2 * L ≤ 24*n := by
    calc
      _ = 24*((n/u^3)*u^3) := by dsimp only [L]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)
  have hc : (u:ℝ)^2 * L ≤ 24*(n:ℝ) := by exact_mod_cast h0
  have hh : 48*(L:ℝ) ≤ 24*((n:ℝ)*η) := by
    calc
      _ ≤ ((u:ℝ)^2*η)*L := mul_le_mul_of_nonneg_right h1.le (by positivity)
      _ = (u:ℝ)^2*L*η := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hc hη.le).trans (le_of_eq (by ring))
  change (L:ℝ)+1 ≤ η*n
  linarith

set_option maxHeartbeats 900000 in
/-- The actual fifth row is summably negligible on the whole asymmetric seam. -/
theorem goldbach_brun_fifth_uniform [CharP K 2] {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ H : K[X], H.Monic → H.natDegree=n →
      ∀ S ⊆ goldbachThinSeam δ n,
        (n:ℝ)^2 * (∑ p ∈ S, |compactBrunFifth (n-1) p.1 p.2 (Nat.clog 2 n)
          (30*(Nat.clog 2 n)^4) (n/(Nat.clog 2 n)^3) H / (qK K:ℝ)^(n-1)|) < ε := by
  have ht := (compactBrun_clog_div 32).const_mul (26*goldbachBrunFifthConstant)
  rw [mul_zero] at ht
  filter_upwards [compactBrun_clog_budget, eventually_ge_atTop 2,
    goldbach_brun_short_cost (by positivity : 0 < δ/4),
    goldbach_brun_short_cost (by norm_num : 0 < (1/20:ℝ)),
    ht.eventually (gt_mem_nhds hε)] with n hn hn2 hδn htw hlim
  intro h hm hd S hS
  obtain ⟨hn,hu,ht',hy⟩ := hn
  let u := Nat.clog 2 n
  let z := n/u^3
  let L := (24*u)*z
  let f (p : ℕ × ℕ) := compactBrunFifth (n-1) p.1 p.2 u (30*u^4) z h / (qK K:ℝ)^(n-1)
  have hu' : 1 ≤ u := by omega
  have hz : 30*u^4 ≤ z := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < u^3)).mpr
    rwa [mul_assoc, ← pow_add]
  have hk : 10*(2*L) ≤ n := by
    exact_mod_cast (show (10:ℝ)*(2*(L:ℝ)) ≤ n by
      change (L:ℝ)+1 ≤ (1/20:ℝ)*n at htw
      linarith)
  have hcast : ((n-1:ℕ):ℝ)+1 = n := by rw [Nat.cast_sub hn]; push_cast; ring
  have hw (p : ℕ × ℕ) (hp : p ∈ S) := (mem_filter.mp (hS hp)).2
  have hd₀ (p : ℕ × ℕ) (hp : p ∈ S) : p.1 ≤ n := by
    exact (Nat.le_of_lt (mem_range.mp (mem_product.mp (mem_filter.mp (hS hp)).1).1))
  have hb (p : ℕ × ℕ) (hp : p ∈ S) : p.1+p.2+2*L ≤ n-1 := by
    obtain ⟨_,_,hi,hj,_,_⟩ := hw p hp
    change (L:ℝ)+1 ≤ δ/4*n at hδn
    exact_mod_cast (show (p.1:ℝ)+p.2+2*(L:ℝ) ≤ ((n-1:ℕ):ℝ) by
      linarith only [hi,hj,hcast,hδn,mul_nonneg hδ.le
        (Nat.cast_nonneg (α:=ℝ) (n-1)),mul_nonneg hδ.le (Nat.cast_nonneg (α:=ℝ) n)])
  have ha := compactBrun_seam_sum S hn hu' (fun p hp =>
    ⟨hd₀ p hp,(hw p hp).2.2.2.2⟩) f (C:=goldbachBrunFifthConstant)
    (by unfold goldbachBrunFifthConstant; positivity) (fun p hp => by
      obtain ⟨hi,hj,_,_,_,_⟩ := hw p hp
      exact goldbach_brun_fifth_rate hm.ne_zero hd hn2 hu' ht' hi hj hz
        (by change 2*L ≤ p.1; omega) (by change 2*L ≤ p.2; omega) (hb p hp))
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ha (sq_nonneg _)) ?_
  apply lt_of_eq_of_lt _ hlim
  have hn' : (0:ℝ) < n := by positivity
  dsimp only [u]
  field_simp

end
end SuperPolyChar2.Part64

#print axioms SuperPolyChar2.Part64.gb_brun_fifth_inner
#print axioms SuperPolyChar2.Part64.goldbach_brun_fifth_le
#print axioms SuperPolyChar2.Part64.goldbach_brun_fifth_rate
#print axioms SuperPolyChar2.Part64.goldbach_brun_short_cost
#print axioms SuperPolyChar2.Part64.goldbach_brun_fifth_uniform
