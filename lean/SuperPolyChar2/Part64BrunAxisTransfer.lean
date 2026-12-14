import SuperPolyChar2.Part64BrunEndpoint

/-!
# Exact transfer from the two internal axis scales

Orientation 1 chooses its truncation at m=n−2, but normalizes by q^(m+1).
Orientation 2 chooses its truncation at N=n−1 and normalizes by q^N.
All public n^-B statements follow by spending one extra internal power.
-/
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter Part63 Part34 Part32a Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical Topology
noncomputable section

theorem goldbach_axis_choose_J {δ : ℝ} (hδ : 0 < δ) :
    ∃ J : ℕ, 0 < J ∧ (68:ℝ) ≤ δ*J := by
  obtain ⟨J,hJ⟩ := exists_nat_ge (68/δ)
  refine ⟨J, ?_,?_⟩
  · exact_mod_cast (lt_of_lt_of_le (by positivity : (0:ℝ) < 68/δ) hJ)
  · simpa only [mul_comm] using (div_le_iff₀ hδ).mp hJ

/-- The one lost degree is explicitly included. In particular this does
not use a non-existent identity n−1=n in the width hypothesis. -/
theorem goldbach_axis_inner_margin {δ : ℝ} {m D J : ℕ}
    (hδ : 0 < δ) (hm : (1:ℝ) ≤ δ*m) (hJ : (68:ℝ) ≤ δ*J)
    (hd : (D:ℝ) ≤ (1/2-δ)*((m:ℝ)+1)) :
    2*D ≤ m ∧ 68*m ≤ J*(m-2*D) := by
  have h1 : (2:ℝ)*D ≤ (m:ℝ) := by linarith only [hd,hm,hδ]
  have h2 : 2*D ≤ m := by exact_mod_cast h1
  refine ⟨h2,?_⟩
  have h3 : δ*m ≤ ((m-2*D:ℕ):ℝ) := by
    rw [Nat.cast_sub h2]
    push_cast
    linarith only [hd,hm,hδ]
  exact_mod_cast (show (68:ℝ)*m ≤ (J:ℝ)*((m-2*D:ℕ):ℝ) from
    (mul_le_mul_of_nonneg_right hJ (by positivity)).trans
      ((by ring : δ*(J:ℝ)*(m:ℝ) = (J:ℝ)*(δ*(m:ℝ))).le.trans
        (mul_le_mul_of_nonneg_left h3 (by positivity))))

/-- Monotonicity is used only to transport degree separation. A large
square cutoff proved at the outer degree is not carried backwards. -/
theorem goldbach_axis_inner_gap {m n d e : ℕ} (hm : m ≤ n) (hn : 2 ≤ n)
    (hgap : e+6*(Nat.clog 2 n)^4 ≤ d) :
    e+6*(Nat.clog 2 m)^4 ≤ d ∧ 3*(Nat.clog 2 m)^2+e ≤ d := by
  have hcl := Nat.clog_mono_right 2 hm
  have hu : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by decide) hn
  have hp₄ := Nat.pow_le_pow_left hcl 4
  have hp₂ := (Nat.pow_le_pow_left hcl 2).trans (Nat.pow_le_pow_right hu (by decide : 2 ≤ 4))
  omega

/-- The tag budget commutes with the loss of at most half the outer
degree. R is the fixed schedule constant for the internal degree. -/
theorem goldbach_axis_label_budget {m n R D H z : ℕ}
    (hm : n ≤ 2*m) (hR : 0 < R) (hD : m ≤ R*D) (hH : 2*D ≤ H)
    (hz : (z:ℝ)+1 ≤ (1/(4*(R:ℝ)))*n) :
    2*z ≤ H := by
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have hmn : (n:ℝ) ≤ 2*((R:ℝ)*D) := by exact_mod_cast hm.trans (Nat.mul_le_mul_left 2 hD)
  have hZ : (4*(R:ℝ))*((z:ℝ)+1) ≤ n := by
    have he := mul_le_mul_of_nonneg_left hz (show 0 ≤ 4*(R:ℝ) by positivity)
    have hprod : (4*(R:ℝ))*(1/(4*(R:ℝ))*(n:ℝ)) = (n:ℝ) := by field_simp
    exact he.trans_eq hprod
  have hle : R*(2*z) ≤ R*D := by
    exact_mod_cast (show (R:ℝ)*(2*(z:ℝ)) ≤ (R:ℝ)*D by
      linarith only [hZ,hmn,hR'])
  exact ((Nat.mul_le_mul_left_iff hR).mp hle).trans (by omega)

theorem goldbach_axis_outer_power {m n B : ℕ} {x C : ℝ}
    (hn : 0 < n) (hm : n ≤ 2*m) (hx : 0 ≤ x)
    (ha : x*(m:ℝ)^(B+1) ≤ C) (hC : (2:ℝ)^(B+1)*C ≤ n) :
    x*(n:ℝ)^B ≤ 1 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  apply le_of_mul_le_mul_right _ hn'
  calc
    _ = x*(n:ℝ)^(B+1) := by rw [pow_succ,mul_assoc]
    _ ≤ x*(2*(m:ℝ))^(B+1) := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hm) _) hx
    _ = (2:ℝ)^(B+1)*(x*(m:ℝ)^(B+1)) := by rw [mul_pow]; ring
    _ ≤ (2:ℝ)^(B+1)*C := mul_le_mul_of_nonneg_left ha (by positivity)
    _ ≤ 1*(n:ℝ) := by simpa only [one_mul] using hC

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- Native Orientation 1 end signature. The large square truncation
in the upstream proof is at clog²(m), not the outer n. -/
def GoldbachAxisOneInner (K : Type*) [Field K] [Fintype K] [CharP K 2] : Prop :=
  ∀ J : ℕ, 0 < J → ∀ B : ℕ, ∃ η C : ℝ, 0 < η ∧
    ∀ᶠ m : ℕ in atTop, ∀ H : K[X], IsMonicOfDegree H (m+2) →
      ∀ d e z : ℕ, 3*(Nat.clog 2 m)^2+e ≤ d →
        68*m ≤ J*(m-2*d) → (z:ℝ)+1 ≤ η*m →
      ∀ (α β : K[X] → ℂ) (L : K[X] → Finset K[X]) (ξ : K[X] → K[X] → ℂ),
        BrunAxisWeights (m+1-d) d z α β L ξ →
          ‖axisOneSourceSum (m+2) H d e α β (compactAxisShortTag L ξ) /
            (qK K:ℂ)^(m+1)‖ * (m:ℝ)^B ≤ C

/-- Native Orientation 2 end signature. The fixed-M weight consumer
still sees the cap at the true larger degree N+1. -/
def GoldbachAxisTwoInner (K : Type*) [Field K] [Fintype K] [CharP K 2] : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ J : ℕ, 0 < J → ∀ B : ℕ, ∃ η C : ℝ, 0 < η ∧
    ∀ᶠ N : ℕ in atTop, ∀ H : K[X], IsMonicOfDegree H (N+1) →
      ∀ d e z : ℕ, 3*(Nat.clog 2 N)^2+d ≤ e →
        68*N ≤ J*(N-2*e) → (e:ℝ) ≤ (1/2-δ)*((N:ℝ)+1) →
        d+e ≤ N → (z:ℝ)+1 ≤ η*N →
      ∀ (α β : K[X] → ℂ) (L : K[X] → Finset K[X]) (ξ : K[X] → K[X] → ℂ),
        BrunAxisWeights (N+1-e) e z α β L ξ →
          ‖axisTwoSourceSum (N+1) H d e α β (compactAxisShortTag L ξ) /
            (qK K:ℂ)^N‖ * (N:ℝ)^B ≤ C

set_option maxHeartbeats 1000000 in
theorem goldbach_onePower_from_inner (A : GoldbachAxisOneInner K) : GoldbachBrunOnePower K := by
  apply goldbach_onePower_of_source
  intro δ hδ B
  obtain ⟨J,hJ,hJδ⟩ := goldbach_axis_choose_J hδ
  obtain ⟨η,C,hη,hA⟩ := A J hJ (B+1)
  obtain ⟨M,hM⟩ := eventually_atTop.mp hA
  obtain ⟨b,hb⟩ := exists_nat_ge (1/δ)
  obtain ⟨c,hc⟩ := exists_nat_ge ((2:ℝ)^(B+1)*C)
  refine ⟨η/2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (M+2),eventually_ge_atTop (b+2),
    eventually_ge_atTop 4,eventually_ge_atTop c] with n hMn hbn hn hcn
  intro H hm hH d e z hg hd _ hz α β L ξ hw
  let m := n-2
  have hmM : M ≤ m := by dsimp only [m]; omega
  have hmb : b ≤ m := by dsimp only [m]; omega
  have hm2 : n ≤ 2*m := by dsimp only [m]; omega
  have heq : m+2=n := by dsimp only [m]; omega
  have hN : m+1=n-1 := by omega
  have hN' : (m:ℝ)+1=((n-1:ℕ):ℝ) := by exact_mod_cast hN
  have hmb' : (1:ℝ) ≤ δ*m := by
    simpa only [mul_comm] using (div_le_iff₀ hδ).mp (hb.trans (Nat.cast_le.mpr hmb))
  have hd' : (d:ℝ) ≤ (1/2-δ)*((m:ℝ)+1) := by rwa [hN']
  have hg' := (goldbach_axis_inner_gap (show m ≤ n by dsimp only [m]; omega) (by omega) hg).2
  have hwidth := (goldbach_axis_inner_margin hδ hmb' hJδ hd').2
  have hhalf : (n:ℝ) ≤ 2*(m:ℝ) := by exact_mod_cast hm2
  have hz' : (z:ℝ)+1 ≤ η*m := by
    have h := mul_le_mul_of_nonneg_left hhalf (show 0 ≤ η/2 by positivity)
    linarith only [h,hz]
  have hx := hM m hmM H (show IsMonicOfDegree H (m+2) from ⟨hH.trans heq.symm,hm⟩)
    d e z hg' hwidth hz' α β L ξ (by rwa [hN])
  rw [heq,hN] at hx
  exact goldbach_axis_outer_power (by omega) hm2 (norm_nonneg _) hx (hc.trans (Nat.cast_le.mpr hcn))

set_option maxHeartbeats 1000000 in
theorem goldbach_twoPower_from_inner (A : GoldbachAxisTwoInner K) : GoldbachBrunTwoPower K := by
  apply goldbach_twoPower_of_source
  intro δ hδ B
  obtain ⟨J,hJ,hJδ⟩ := goldbach_axis_choose_J hδ
  obtain ⟨η,C,hη,hA⟩ := A δ hδ J hJ (B+1)
  obtain ⟨M,hM⟩ := eventually_atTop.mp hA
  obtain ⟨b,hb⟩ := exists_nat_ge (1/δ)
  obtain ⟨c,hc⟩ := exists_nat_ge ((2:ℝ)^(B+1)*C)
  refine ⟨η/2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (M+1),eventually_ge_atTop (b+1),
    eventually_ge_atTop 2,eventually_ge_atTop c] with n hMn hbn hn hcn
  intro H hm hH d e z hg he hsum hz α β L ξ hw
  let N := n-1
  have hNM : M ≤ N := by dsimp only [N]; omega
  have hNb : b ≤ N := by dsimp only [N]; omega
  have hN2 : n ≤ 2*N := by dsimp only [N]; omega
  have heq : N+1=n := by dsimp only [N]; omega
  have heq' : (N:ℝ)+1=n := by exact_mod_cast heq
  have hNb' : (1:ℝ) ≤ δ*N := by
    simpa only [mul_comm] using (div_le_iff₀ hδ).mp (hb.trans (Nat.cast_le.mpr hNb))
  have he' : (e:ℝ) ≤ (1/2-δ)*((N:ℝ)+1) := by rwa [heq']
  have hg' := (goldbach_axis_inner_gap (show N ≤ n by dsimp only [N]; omega) hn hg).2
  have hwidth := (goldbach_axis_inner_margin hδ hNb' hJδ he').2
  have hhalf : (n:ℝ) ≤ 2*(N:ℝ) := by exact_mod_cast hN2
  have hz' : (z:ℝ)+1 ≤ η*N := by
    have h := mul_le_mul_of_nonneg_left hhalf (show 0 ≤ η/2 by positivity)
    linarith only [h,hz]
  have hx := hM N hNM H (show IsMonicOfDegree H (N+1) from ⟨hH.trans heq.symm,hm⟩)
    d e z hg' hwidth he' hsum hz' α β L ξ (by rwa [heq])
  rw [heq] at hx
  exact goldbach_axis_outer_power (by omega) hN2 (norm_nonneg _) hx (hc.trans (Nat.cast_le.mpr hcn))

/-- Once the native analytic faces are proved there is no further
arithmetic parameter choice between them and the signed-box glue. -/
theorem goldbach_signed_box_of_inner (A : GoldbachAxisOneInner K) (B : GoldbachAxisTwoInner K)
    (L : ∀ᶠ n : ℕ in atTop, ∀ H : K[X], H.Monic → H.natDegree=n →
      ∀ d e : ℕ, 100*d ≤ 11*n → 100*e ≤ 11*n →
        |goldbachCofactorCell n H d e / (qK K:ℝ)^(n-1)| * (n:ℝ)^5 ≤ 1) :
    GoldbachSignedBoxLimit K :=
  goldbach_signed_box_glue (goldbach_onePower_from_inner A) (goldbach_twoPower_from_inner B) L

end
end SuperPolyChar2.Part64

#print axioms SuperPolyChar2.Part64.goldbach_axis_choose_J
#print axioms SuperPolyChar2.Part64.goldbach_axis_inner_margin
#print axioms SuperPolyChar2.Part64.goldbach_axis_inner_gap
#print axioms SuperPolyChar2.Part64.goldbach_axis_label_budget
#print axioms SuperPolyChar2.Part64.goldbach_axis_outer_power
#print axioms SuperPolyChar2.Part64.goldbach_onePower_from_inner
#print axioms SuperPolyChar2.Part64.goldbach_twoPower_from_inner
#print axioms SuperPolyChar2.Part64.goldbach_signed_box_of_inner
