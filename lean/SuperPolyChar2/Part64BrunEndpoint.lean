import SuperPolyChar2.Part64BrunAxisLabels
import SuperPolyChar2.Part64BrunFifth
import SuperPolyChar2.Part64BrunExceptional
import SuperPolyChar2.Part64BrunSmooth

/-!
# Strong Goldbach signed box, routing and reassembly

This file completes the four-way Brun transfer once the two actual long
axes and low-diagonal estimate are supplied. The inputs refer to actual
oriented source sums, not cancellation conclusions hidden in tags.
-/
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter Part63 Part36b1b Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical Topology
noncomputable section
attribute [local instance] fintypeMonicDegK
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- The compact orientation where the short left multiplier has the
greater degree. The output is for the source with its actual μ sign. -/
def GoldbachBrunOnePower (K : Type*) [Field K] [Fintype K] [CharP K 2] : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ B : ℕ, ∃ η : ℝ, 0 < η ∧
    ∀ᶠ n : ℕ in atTop, ∀ H : K[X], H.Monic → H.natDegree=n →
      ∀ d e z : ℕ, e+6*(Nat.clog 2 n)^4 ≤ d →
        (d:ℝ) ≤ (1/2-δ)*((n-1:ℕ):ℝ) → d+e ≤ n-1 → (z:ℝ)+1 ≤ η*n →
      ∀ b : ℝ, GoldbachBrunOneShape n H d e z b →
        |b / (qK K:ℝ)^(n-1)| * (n:ℝ)^B ≤ 1

/-- The orientation where the long right multiplier has the greater
degree; its actual source includes the depth-one coefficient gate. -/
def GoldbachBrunTwoPower (K : Type*) [Field K] [Fintype K] [CharP K 2] : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ B : ℕ, ∃ η : ℝ, 0 < η ∧
    ∀ᶠ n : ℕ in atTop, ∀ H : K[X], H.Monic → H.natDegree=n →
      ∀ d e z : ℕ, d+6*(Nat.clog 2 n)^4 ≤ e →
        (e:ℝ) ≤ (1/2-δ)*(n:ℝ) → d+e ≤ n-1 → (z:ℝ)+1 ≤ η*n →
      ∀ b : ℝ, GoldbachBrunTwoShape n H d e z b →
        |b / (qK K:ℝ)^(n-1)| * (n:ℝ)^B ≤ 1

private theorem goldbach_brun_sum6 {S : Finset (ℕ × ℕ)} {n : ℕ} {ε : ℝ}
    (hS : S ⊆ (range (n+1)) ×ˢ (range (n+1)))
    (hn : 1 ≤ n) (hεn : 32 < ε*(n:ℝ)) (f : ℕ × ℕ → ℝ)
    (hf : ∀ p ∈ S, |f p| * (n:ℝ)^6 ≤ 8*n) :
    (n:ℝ)^2 * ∑ p ∈ S, |f p| < ε := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hc : (S.card:ℝ) ≤ 4*(n:ℝ)^2 := by
    have h := card_le_card hS
    rw [card_product,card_range] at h
    have hr : (S.card:ℝ) ≤ ((n:ℝ)+1)*((n:ℝ)+1) := by exact_mod_cast h
    exact hr.trans (by nlinarith)
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ (n:ℝ)^4)
  calc
    _ = (∑ p ∈ S, |f p|) * (n:ℝ)^6 := by ring
    _ ≤ ∑ _ ∈ S, (8:ℝ)*n := by rw [sum_mul]; exact sum_le_sum hf
    _ = (S.card:ℝ)*(8*n) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ 4*(n:ℝ)^2*(8*n) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = 32*(n:ℝ)^3 := by ring
    _ < ε*(n:ℝ)*(n:ℝ)^3 := mul_lt_mul_of_pos_right hεn (by positivity)
    _ = ε*(n:ℝ)^4 := by ring

set_option maxHeartbeats 1000000 in
private theorem goldbach_brun_four_row {δ : ℝ} {n d e u y z : ℕ} {H : K[X]}
    (hδ : 0 < δ) (hn : 2 ≤ n) (hm : H.Monic) (hH : H.natDegree=n)
    (hy : 30*u^4 ≤ y) (hfit : (24*u)*z ≤ min d e)
    (hδn : (((24*u)*z:ℕ):ℝ)+1 ≤ δ/4*n)
    (hd : (d:ℝ) ≤ (1/2-δ)*((n-1:ℕ):ℝ)) (he : (e:ℝ) ≤ (1/2-δ)*(n:ℝ))
    (hde : d ≤ e+6*u^4) (hed : e ≤ d+6*u^4)
    (hA₁ : ∀ d e : ℕ, ∀ b : ℝ, e+6*u^4 ≤ d → (d:ℝ) ≤ (1/2-δ/2)*((n-1:ℕ):ℝ) →
      d+e ≤ n-1 → GoldbachBrunOneShape n H d e ((24*u)*z) b →
        |b / (qK K:ℝ)^(n-1)| * (n:ℝ)^6 ≤ 1)
    (hA₂ : ∀ d e : ℕ, ∀ b : ℝ, d+6*u^4 ≤ e → (e:ℝ) ≤ (1/2-δ/2)*(n:ℝ) →
      d+e ≤ n-1 → GoldbachBrunTwoShape n H d e ((24*u)*z) b →
        |b / (qK K:ℝ)^(n-1)| * (n:ℝ)^6 ≤ 1) :
    |goldbachBrunFour n d e u y z H / (qK K:ℝ)^(n-1)| * (n:ℝ)^6 ≤ 8*n := by
  let I := compactBrunBand K y z
  let R := 24*u
  let qn := (qK K:ℝ)^(n-1)
  have hu0 : (0:ℝ) ≤ (n:ℝ) := by positivity
  have hN : ((n-1:ℕ):ℝ)+1=n := by rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
  have hpos : 0 ≤ δ*((n-1:ℕ):ℝ) := by positivity
  have hsum : d+e+2*(R*z) ≤ n-1 := by
    exact_mod_cast (show (d:ℝ)+e+2*((R*z:ℕ):ℝ) ≤ ((n-1:ℕ):ℝ) by
      change (((R*z):ℕ):ℝ)+1 ≤ δ/4*n at hδn
      linarith only [hδn,hd,he,hN,hpos,mul_nonneg hδ.le hu0])
  let T (k : ℕ) :=
    (goldbachGatedBracket n H (compactBrunDown I R d k) (compactBrunPlain e) +
     goldbachGatedBracket n H (compactBrunShort I R d) (compactBrunDown I R e k) +
     goldbachGatedBracket n H (compactBrunUp I R d k) (compactBrunShort I R e) +
     goldbachGatedBracket n H (compactBrunDouble I R d) (compactBrunUp I R e k))
  have hpoint (k : ℕ) : |T k/qn| * (n:ℝ)^6 ≤ 4 := by
    by_cases hk : (compactBrunTags I R k).Nonempty
    · obtain ⟨J,hJ⟩ := hk
      obtain ⟨hk₀,hk₁⟩ := compactBrun_tag_degree
        (fun P hP => And.intro (mem_compactBrunBand.mp hP).1 (mem_compactBrunBand.mp hP).2.2) hJ
      have hfit' : R*z ≤ min d e := hfit
      have hkL : (k:ℝ) ≤ δ/2*((n-1:ℕ):ℝ) := by
        have hkR : (k:ℝ) ≤ ((R*z:ℕ):ℝ) := Nat.cast_le.mpr hk₁
        have hN₂ : (n:ℝ) ≤ 2*((n-1:ℕ):ℝ) := by exact_mod_cast (show n ≤ 2*(n-1) by omega)
        have ht := mul_le_mul_of_nonneg_left hN₂ (by positivity : 0 ≤ δ/4)
        linarith only [hkR,hδn,ht]
      have hkR : (k:ℝ) ≤ δ/2*(n:ℝ) := by
        have hkz : (k:ℝ) ≤ ((R*z:ℕ):ℝ) := Nat.cast_le.mpr hk₁
        linarith only [hkz,hδn,mul_nonneg hδ.le hu0]
      have hEy (P : K[X]) (hP : P ∈ I) :
          P.Monic ∧ Irreducible P ∧ P.natDegree ≤ z := by
        obtain ⟨hp,hi,_,hz⟩ := mem_compactBrunBand.mp hP
        exact ⟨hp,hi,hz⟩
      obtain ⟨ha,hb,hc,hf⟩ := goldbach_brun_four_shapes (d:=d) (e:=e) (R:=R)
        (by omega) hm hH hEy hk₁ (by omega) (by omega)
      have h₁ := hA₂ _ _ _ (by omega) (by linarith) (by omega) ha
      have h₂ := hA₁ _ _ _ (by omega) (by linarith) (by omega) hb
      have h₃ := hA₁ _ _ _ (by omega) (by push_cast; linarith only [hd,hkL]) (by omega) hc
      have h₄ := hA₂ _ _ _ (by omega) (by push_cast; linarith only [he,hkR]) (by omega) hf
      have quad (a b c f : ℝ) (A : |a| * (n:ℝ)^6 ≤ 1) (B : |b| * (n:ℝ)^6 ≤ 1)
          (C : |c| * (n:ℝ)^6 ≤ 1) (D : |f| * (n:ℝ)^6 ≤ 1) :
          |a+b+c+f| * (n:ℝ)^6 ≤ 4 := by
        have ht : |a+b+c+f| ≤ |a|+|b|+|c|+|f| := by
          linarith only [abs_add_le a b,abs_add_le (a+b) c,abs_add_le (a+b+c) f]
        exact (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (n:ℝ)^6)).trans (by linarith)
      dsimp only [T]
      rw [add_div,add_div,add_div]
      exact quad _ _ _ _ h₁ h₂ h₃ h₄
    · have hz := not_nonempty_iff_eq_empty.mp hk
      simp [T,goldbachGatedBracket,movingGatedBracket,compactBrunUp,compactBrunDown,
        compactBrunRow,compactBrunTagsOn,hz]
  change |(∑ k ∈ range (R*z+1), T k)/qn| * (n:ℝ)^6 ≤ 8*n
  rw [sum_div]
  refine le_trans (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _)
    (by positivity : 0 ≤ (n:ℝ)^6)) ?_
  rw [sum_mul]
  refine (sum_le_sum (fun k _ => hpoint k)).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  exact_mod_cast (show (R*z+1)*4 ≤ 8*n by omega)

private theorem gb_brun_larger_square {n : ℕ} :
    ((range n) ×ˢ (range (n+1))) ⊆ ((range (n+1)) ×ˢ (range (n+1))) := by
  intro p hp
  obtain ⟨h₁,h₂⟩ := mem_product.mp hp
  exact mem_product.mpr ⟨mem_range.mpr ((mem_range.mp h₁).trans (Nat.lt_succ_self n)),h₂⟩

set_option maxHeartbeats 1000000 in
theorem goldbach_brun_four_uniform (HA₁ : GoldbachBrunOnePower K) (HA₂ : GoldbachBrunTwoPower K)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ H : K[X], H.Monic → H.natDegree=n →
      ∀ S ⊆ goldbachThinSeam δ n,
        (n:ℝ)^2*(∑ p ∈ S, |goldbachBrunFour n p.1 p.2 (Nat.clog 2 n)
          (30*(Nat.clog 2 n)^4) (n/(Nat.clog 2 n)^3) H / (qK K:ℝ)^(n-1)|) < ε := by
  obtain ⟨η₁,hη₁,hA₁⟩ := HA₁ (δ/2) (by positivity) 6
  obtain ⟨η₂,hη₂,hA₂⟩ := HA₂ (δ/2) (by positivity) 6
  obtain ⟨b,hb⟩ := exists_nat_gt (32/ε)
  filter_upwards [hA₁,hA₂,goldbach_brun_short_cost hη₁,goldbach_brun_short_cost hη₂,
    goldbach_brun_short_cost (by positivity : 0 < δ/4),
    goldbach_brun_short_cost (by norm_num : 0 < (1/10:ℝ)),
    eventually_ge_atTop 2,eventually_ge_atTop b] with n h₁ h₂ hc₁ hc₂ hδn h10 hn hb'
  intro H hm hH S hS
  have hεn : 32 < ε*(n:ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hε).mp (hb.trans_le (Nat.cast_le.mpr hb'))
  let u := Nat.clog 2 n
  let z := n/u^3
  let L := (24*u)*z
  have h10' : 10*L ≤ n := by
    exact_mod_cast (show (10:ℝ)*(L:ℝ) ≤ n by
      change (L:ℝ)+1 ≤ (1/10:ℝ)*n at h10
      linarith)
  refine goldbach_brun_sum6 ((hS.trans (filter_subset _ _)).trans gb_brun_larger_square)
    (by omega) hεn _ ?_
  intro p hp
  obtain ⟨hi,hj,hd,he,hde,hed⟩ := (mem_filter.mp (hS hp)).2
  have hg : L ≤ min p.1 p.2 := by omega
  exact goldbach_brun_four_row (u:=u) (z:=z) (y:=30*u^4) hδ hn hm hH le_rfl hg hδn hd he hde hed
    (fun d e b hgap hcap hsum hs => h₁ H hm hH d e L hgap hcap hsum hc₁ b hs)
    (fun d e b hgap hcap hsum hs => h₂ H hm hH d e L hgap hcap hsum hc₂ b hs)

set_option maxHeartbeats 900000 in
/-- The complete thin-seam transfer for the true unequal-degree
cofactor cells. No short-square or coprimality exception is omitted. -/
theorem goldbach_brun_thin_uniform (HA₁ : GoldbachBrunOnePower K) (HA₂ : GoldbachBrunTwoPower K)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ H : K[X], H.Monic → H.natDegree=n →
      ∀ S ⊆ goldbachThinSeam δ n,
        (n:ℝ)^2*(∑ p ∈ S, |goldbachCofactorCell n H p.1 p.2 / (qK K:ℝ)^(n-1)|) < ε := by
  have hε' : 0 < ε/3 := by positivity
  filter_upwards [goldbach_brun_fifth_uniform (K:=K) hδ hε',
    goldbach_brun_four_uniform HA₁ HA₂ hδ hε',
    goldbach_brun_restoration_uniform (K:=K) hε',
    goldbach_brun_short_cost (by norm_num : 0 < (1/10:ℝ)),
    eventually_ge_atTop 1] with n h5 h4 h0 hsmall hn
  intro H hm hd S hS
  have hsub := hS.trans (filter_subset _ _)
  have hF := h5 H hm hd S hS
  have hG := h4 H hm hd S hS
  have hC := h0 H hm hd S (hsub.trans gb_brun_larger_square)
  let u := Nat.clog 2 n
  let z := n/u^3
  let y := 30*u^4
  have h10 : 10*((24*u)*z) ≤ n := by
    exact_mod_cast (show (10:ℝ)*(((24*u)*z:ℕ):ℝ) ≤ n by
      dsimp only [z,u]
      linarith only [hsmall])
  have he (p : ℕ × ℕ) (hp : p ∈ S) :
      goldbachCofactorCell n H p.1 p.2 = compactBrunFifth (n-1) p.1 p.2 u y z H -
        goldbachBrunFour n p.1 p.2 u y z H + goldbachBrunRestoration n p.1 p.2 u y z H := by
    obtain ⟨hi,hj,_⟩ := (mem_filter.mp (hS hp)).2
    obtain ⟨hi',hj'⟩ := mem_product.mp (hsub hp)
    have hleft := mem_range.mp hi'
    exact goldbach_brun_reindex hn hm hd (by omega) (Nat.le_of_lt_succ (mem_range.mp hj')) (by omega)
  let qn := (qK K:ℝ)^(n-1)
  calc
    _ ≤ (n:ℝ)^2 * ∑ p ∈ S, (|compactBrunFifth (n-1) p.1 p.2 u y z H / qn| +
        |goldbachBrunFour n p.1 p.2 u y z H / qn| +
        |goldbachBrunRestoration n p.1 p.2 u y z H / qn|) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      refine sum_le_sum fun p hp => ?_
      rw [he p hp,add_div,sub_div]
      exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ < ε := by
      rw [sum_add_distrib,sum_add_distrib,mul_add,mul_add]
      exact (add_lt_add (add_lt_add hF hG) hC).trans_le (by linarith)

/-- Conversion from a uniform native source theorem. In particular the
norm is taken only after the original double Möbius signs are summed. -/
theorem goldbach_onePower_of_source
    (Hs : ∀ δ : ℝ, 0 < δ → ∀ B : ℕ, ∃ η : ℝ, 0 < η ∧
    ∀ᶠ n : ℕ in atTop, ∀ H : K[X], H.Monic → H.natDegree=n →
      ∀ d e z : ℕ, e+6*(Nat.clog 2 n)^4 ≤ d →
        (d:ℝ) ≤ (1/2-δ)*((n-1:ℕ):ℝ) → d+e ≤ n-1 → (z:ℝ)+1 ≤ η*n →
      ∀ (α β : K[X] → ℂ) (L : K[X] → Finset K[X]) (ξ : K[X] → K[X] → ℂ),
        BrunAxisWeights (n-1-d) d z α β L ξ →
          ‖axisOneSourceSum n H d e α β (compactAxisShortTag L ξ) /
            (qK K:ℂ)^(n-1)‖ * (n:ℝ)^B ≤ 1) :
    GoldbachBrunOnePower K := by
  intro δ hδ B
  obtain ⟨η,hη,hN⟩ := Hs δ hδ B
  refine ⟨η,hη,?_⟩
  filter_upwards [hN] with n hN
  intro H hm hd d e z hg hcap hsum hcost b hb
  obtain ⟨α,β,L,ξ,hw,hb⟩ := hb
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_div,
    Complex.ofReal_pow,Complex.ofReal_natCast,hb]
  exact hN H hm hd d e z hg hcap hsum hcost α β L ξ hw

theorem goldbach_twoPower_of_source
    (Hs : ∀ δ : ℝ, 0 < δ → ∀ B : ℕ, ∃ η : ℝ, 0 < η ∧
    ∀ᶠ n : ℕ in atTop, ∀ H : K[X], H.Monic → H.natDegree=n →
      ∀ d e z : ℕ, d+6*(Nat.clog 2 n)^4 ≤ e →
        (e:ℝ) ≤ (1/2-δ)*(n:ℝ) → d+e ≤ n-1 → (z:ℝ)+1 ≤ η*n →
      ∀ (α β : K[X] → ℂ) (L : K[X] → Finset K[X]) (ξ : K[X] → K[X] → ℂ),
        BrunAxisWeights (n-e) e z α β L ξ →
          ‖axisTwoSourceSum n H d e α β (compactAxisShortTag L ξ) /
            (qK K:ℂ)^(n-1)‖ * (n:ℝ)^B ≤ 1) :
    GoldbachBrunTwoPower K := by
  intro δ hδ B
  obtain ⟨η,hη,hN⟩ := Hs δ hδ B
  refine ⟨η,hη,?_⟩
  filter_upwards [hN] with n hN
  intro H hm hd d e z hg hcap hsum hcost b hb
  obtain ⟨α,β,L,ξ,hw,hb⟩ := hb
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_div,
    Complex.ofReal_pow,Complex.ofReal_natCast,hb]
  exact hN H hm hd d e z hg hcap hsum hcost α β L ξ hw

private theorem goldbach_box_index {n : ℕ} {δ : ℝ} : goldbachActiveBox δ n ⊆ range n ×ˢ range (n+1) :=
  filter_subset _ _

set_option maxHeartbeats 1000000 in
/-- Full signed box from the two actual long-axis bounds and the actual
low-box bound. The seam itself now has no independent analytic input. -/
theorem goldbach_signed_box_glue
    (A₁ : GoldbachBrunOnePower K) (A₂ : GoldbachBrunTwoPower K)
    (Alow : ∀ᶠ n : ℕ in atTop, ∀ H : K[X], H.Monic → H.natDegree=n →
      ∀ d e : ℕ, 100*d ≤ 11*n → 100*e ≤ 11*n →
        |goldbachCofactorCell n H d e / (qK K:ℝ)^(n-1)| * (n:ℝ)^5 ≤ 1) :
    GoldbachSignedBoxLimit K := by
  intro x hx ε hε
  have hx0 : 0 < x := by linarith
  let δ := 1/x
  have hδ : 0 < δ := by positivity
  have hε' : 0 < ε/4 := by positivity
  obtain ⟨η₁,hη₁,hA₁⟩ := A₁ δ hδ 5
  obtain ⟨η₂,hη₂,hA₂⟩ := A₂ δ hδ 5
  obtain ⟨b,hb⟩ := exists_nat_gt (18 / (ε/4))
  filter_upwards [hA₁,hA₂,Alow,goldbach_brun_thin_uniform A₁ A₂ hδ (by positivity : 0 < ε/36),
    goldbach_brun_short_cost hη₁,goldbach_brun_short_cost hη₂,goldbach_low_width_eventually,
    compactBrun_clog_budget,eventually_ge_atTop 2,eventually_ge_atTop b]
    with n h₁ h₂ hL hT hη₁n hη₂n hlow hlog hn hb'
  intro H hH
  obtain ⟨hm,hdeg,ha⟩ := hH
  have hH : Admissible n H := ⟨hm,hdeg,ha⟩
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs : 18/(n:ℝ) < ε/4 := by
    rw [div_lt_iff₀ hp,mul_comm]
    exact (div_lt_iff₀ hε').mp (hb.trans_le (Nat.cast_le.mpr hb'))
  have hZ : (0:ℝ) ≤ (((24*Nat.clog 2 n)*(n/(Nat.clog 2 n)^3):ℕ):ℝ) := by positivity
  have hz₁ : (0:ℝ)+1 ≤ η₁*n := by linarith only [hZ,hη₁n]
  have hz₂ : (0:ℝ)+1 ≤ η₂*n := by linarith only [hZ,hη₂n]
  have hN : ((n-1:ℕ):ℝ)+1=n := by rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
  have hu : 1 ≤ Nat.clog 2 n := (by decide : 1 ≤ 22).trans hlog.2.1
  have hug : 1 ≤ 6*(Nat.clog 2 n)^4 := by have ht : 1 ≤ (Nat.clog 2 n)^4 := one_le_pow₀ hu; omega
  have hR₁ : |goldbachBoxPiece x n H (goldbachBoxOne δ n)| < ε/4 := by
    apply lt_of_le_of_lt (goldbach_box_piece_power x (by omega) hH
      ((filter_subset _ _).trans goldbach_box_index) ?_) hs
    intro p hp'
    obtain ⟨hc,hg⟩ := goldbach_boxOne_mem hp'
    have hs : p.1+p.2 ≤ n-1 := by
      have he : (p.2:ℝ) ≤ (p.1:ℝ) := Nat.cast_le.mpr (by omega)
      exact_mod_cast (show (p.1:ℝ)+p.2 ≤ ((n-1:ℕ):ℝ) by
        linarith only [hc,he,mul_nonneg hδ.le (Nat.cast_nonneg (α:=ℝ) (n-1))])
    refine h₁ H hm hdeg p.1 p.2 0 hg hc hs hz₁ _ ?_
    rw [goldbach_cofactor_plain (d:=p.1) (e:=p.2) (by omega) hm hdeg (by omega) (by omega)]
    exact goldbach_brun_plain_one (by omega)
  have hR₂ : |goldbachBoxPiece x n H (goldbachBoxTwo δ n)| < ε/4 := by
    apply lt_of_le_of_lt (goldbach_box_piece_power x (by omega) hH
      ((filter_subset _ _).trans (sdiff_subset.trans goldbach_box_index)) ?_) hs
    intro p hp'
    obtain ⟨hc,hg⟩ := goldbach_boxTwo_mem hp'
    have hs : p.1+p.2 ≤ n-1 := by
      have he : (p.1:ℝ)+1 ≤ (p.2:ℝ) := by
        exact_mod_cast (show p.1+1 ≤ p.2 by omega)
      exact_mod_cast (show (p.1:ℝ)+p.2 ≤ ((n-1:ℕ):ℝ) by
        linarith only [hc,he,hN,mul_nonneg hδ.le hp.le])
    refine h₂ H hm hdeg p.1 p.2 0 hg hc hs hz₂ _ ?_
    rw [goldbach_cofactor_plain (d:=p.1) (e:=p.2) (by omega) hm hdeg (by omega) (by omega)]
    exact goldbach_brun_plain_two (by omega) hm hdeg (by omega)
  have hR₃ : |goldbachBoxPiece x n H (goldbachBoxThin δ n)| < ε/4 := by
    refine (goldbach_box_piece_le x hH _).trans_lt ?_
    have h := hT H hm hdeg (goldbachBoxThin δ n) inter_subset_right
    linarith only [h]
  have hR₄ : |goldbachBoxPiece x n H (goldbachBoxLow δ n)| < ε/4 := by
    have hsub : goldbachBoxLow δ n ⊆ range n ×ˢ range (n+1) :=
      sdiff_subset.trans (sdiff_subset.trans (sdiff_subset.trans goldbach_box_index))
    apply lt_of_le_of_lt (goldbach_box_piece_power x (by omega) hH hsub ?_) hs
    intro p hp'
    obtain ⟨hi,hj⟩ := goldbach_boxLow_mem hlow hp'
    exact hL H hm hdeg p.1 p.2 hi hj
  have hscale : 0 < scale n H := by
    unfold scale
    have hS := movingSingular_ge_ninth ha
    exact mul_pos (pow_pos (by exact_mod_cast Fintype.card_pos) _) (by linarith)
  rw [← abs_of_pos hscale,← abs_div,goldbach_box_split hx0 hn]
  have hsum (a b c d : ℝ) : |a+b+c+d| ≤ |a|+|b|+|c|+|d| := by
    linarith only [abs_add_le a b,abs_add_le (a+b) c,abs_add_le (a+b+c) d]
  exact (hsum _ _ _ _).trans_lt (by linarith only [hR₁,hR₂,hR₃,hR₄])

end
end SuperPolyChar2.Part64

#print axioms SuperPolyChar2.Part64.goldbach_brun_sum6
#print axioms SuperPolyChar2.Part64.goldbach_brun_four_row
#print axioms SuperPolyChar2.Part64.goldbach_brun_four_uniform
#print axioms SuperPolyChar2.Part64.goldbach_brun_thin_uniform
#print axioms SuperPolyChar2.Part64.goldbach_onePower_of_source
#print axioms SuperPolyChar2.Part64.goldbach_twoPower_of_source
#print axioms SuperPolyChar2.Part64.goldbach_signed_box_glue
