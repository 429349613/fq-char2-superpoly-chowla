import SuperPolyChar2.Part62OuterStrip
import SuperPolyChar2.Part62OuterTriples
import SuperPolyChar2.Part62Schedule
import SuperPolyChar2.Part62Moments

/-!
# Conversion to the prime average

Only the signed pair estimate is multiplied by the full strip width.
Counting triples before the conversion saves one inverse power of the
degree in the relative error from the lower endpoint.
-/

namespace SuperPolyChar2.Part62

open Polynomial Finset Filter UniqueFactorizationMonoid
open Part46a Part46b Part46d Part46f Part46h1 Part47d Char2Chowla.Part27a1
open scoped Classical Topology
noncomputable section

private theorem square_budget {n : ℕ}
    (h : ((n:ℝ)+1)^3 ≤ (2:ℝ)^(n/2)) :
    (2:ℝ)^(n/2) * (n:ℝ)^3 ≤ (2:ℝ)^n := by
  calc
    _ ≤ (2:ℝ)^(n/2) * ((n:ℝ)+1)^3 := by gcongr; linarith
    _ ≤ (2:ℝ)^(n/2) * (2:ℝ)^(n/2) := by gcongr
    _ ≤ _ := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

private theorem main_budget {n u C X q w s : ℝ} (hn : 1 ≤ n)
    (hu : 1 ≤ u) (hC : 0 ≤ C) (hX : 0 ≤ X) (hqX : X ≤ 2*(n*q))
    (hw : w ≤ 4*u^4) (hs0 : 0 ≤ s) (hs : s*n^3 ≤ X) :
    X/n^4 + w*(C*X*u^11/n^3+s) ≤
      2*(1+4*(C+1))*u^15*q/n^2 := by
  have hn0 : 0 < n := by linarith
  have hu0 : 0 < u := by linarith
  have h0 : X/n^4 ≤ X*u^15/n^3 :=
    (div_le_div_of_nonneg_left hX (by positivity)
      (pow_le_pow_right₀ hn (show 3 ≤ 4 by decide))).trans
        (div_le_div_of_nonneg_right
          (le_mul_of_one_le_right hX (one_le_pow₀ hu)) (by positivity))
  have h1 : s ≤ X*u^11/n^3 :=
    (le_div_iff₀ (by positivity)).mpr (hs.trans (le_mul_of_one_le_right hX (one_le_pow₀ hu)))
  have h2 : C*X*u^11/n^3+s ≤ (C+1)*X*u^11/n^3 := by
    apply (add_le_add le_rfl h1).trans
    exact le_of_eq (by ring)
  calc
    _ ≤ X*u^15/n^3 + 4*u^4*((C+1)*X*u^11/n^3) :=
      add_le_add h0 (mul_le_mul hw h2 (by positivity) (by positivity))
    _ = (1+4*(C+1))*X*u^15/n^3 := by ring
    _ ≤ (1+4*(C+1))*(2*(n*q))*u^15/n^3 := by gcongr
    _ = _ := by field_simp

private theorem triple_budget {n u q T g : ℝ} (hn : 0 < n)
    (hu : 1 ≤ u) (hq : 0 < q) (hg0 : 0 ≤ g) (hg : g+1 ≤ 4*u^2)
    (ht : n^2 * T ≤ 128*(g+1)^2*q) :
    T ≤ 2048*u^15*q/n^2 := by
  have hu0 : 0 < u := by linarith
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm T]
  apply ht.trans
  calc
    _ ≤ 128*(4*u^2)^2*q := by gcongr
    _ = 2048*u^4*q := by ring
    _ ≤ _ := by
      have hp : u^4 ≤ u^15 := pow_le_pow_right₀ hu (by decide)
      gcongr

private theorem average_budget {n u C X q w s T g P : ℝ}
    (hn : 1 ≤ n) (hu : 1 ≤ u) (hC : 0 ≤ C) (hX : 0 ≤ X)
    (hq : 0 < q) (hqX : X ≤ 2*(n*q))
    (hw : w ≤ 4*u^4) (hs0 : 0 ≤ s) (hs : s*n^3 ≤ X)
    (hg0 : 0 ≤ g) (hg : g+1 ≤ 4*u^2) (ht : n^2 * T ≤ 128*(g+1)^2*q)
    (hP : |P| ≤ X/n^4 + w*(C*X*u^11/n^3+s) + 3*T) :
    |P/q| ≤ (2*(1+4*(C+1))+6144)*u^15/n^2 := by
  rw [abs_div, abs_of_pos hq]
  apply (div_le_iff₀ hq).mpr
  have hn0 : 0 < n := by linarith
  apply hP.trans
  apply (add_le_add (main_budget hn hu hC hX hqX hw hs0 hs)
    (mul_le_mul_of_nonneg_left (triple_budget hn0 hu hq hg0 hg ht) (by norm_num : (0:ℝ)≤3))).trans
  exact le_of_eq (by ring)

/-- The finite conversion to a prime mean with the exact strip width and
a quadratic cost in the excess degree above a triple product. -/
theorem outer_prime_at {n z y g : ℕ} {u C : ℝ} {f : Pol → ℤ}
    (hf : ∀ F, |(f F : ℝ)| ≤ 1)
    (hz : 1 ≤ z) (hzy : z ≤ y) (hn : n = 3*z+g) (h4 : n < 4*z)
    (h2 : 2*y < n) (h3 : n < 3*(y+1)) (hu : 1 ≤ u) (hC : 0 ≤ C)
    (hw : ((n/2-y : ℕ) : ℝ) ≤ 4*u^4) (hg : (g:ℝ)+1 ≤ 4*u^2)
    (hs : ((n:ℝ)+1)^3 ≤ (2:ℝ)^(n/2))
    (ho : |(sieveSum f shift n z y : ℝ)| ≤ (2:ℝ)^n / (n:ℝ)^4)
    (hp : ∀ m : ℕ, y < m → m ≤ n/2 →
      |shiftSum f n m pwgt pwgt| ≤ C*(2:ℝ)^n*u^11/(n:ℝ)^3) :
    |Part47h.primeMean f shift n| ≤ (2*(1+4*(C+1))+6144)*u^15/(n:ℝ)^2 := by
  have hn1 : 1 ≤ n := by omega
  have hqX : (2:ℝ)^n ≤ 2*((n:ℝ)*(Iq K n:ℝ)) := by
    exact_mod_cast (show 2^n ≤ 2*(n*Iq K n) by
      simpa only [show qK K = 2 by decide] using Iq_lower_bound (K:=K) hn1)
  have hq : 0 < (Iq K n:ℝ) := by
    by_contra! hnq
    have hnonpos := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) n) hnq
    linarith only [hnonpos, hqX, pow_pos (show (0:ℝ)<2 by norm_num) n]
  have ht : (n:ℝ)^2 * (orderedTriprimes K z g:ℝ) ≤ 128*((g:ℝ)+1)^2*(Iq K n:ℝ) := by
    exact_mod_cast ordered_triprime_quadratic K hz hn h4.le
  unfold Part47h.primeMean
  apply average_budget (by exact_mod_cast hn1) hu hC (by positivity) hq hqX hw
    (by positivity) (square_budget hs) (by positivity) hg ht
  exact (outer_prime_reduction hf hzy hn h4 h2 h3).trans
    (add_le_add (add_le_add ho (outer_strip_bound hf hp)) le_rfl)

/-- The two signed estimates, on the Buchstab sum and the balanced
ordered pairs, give the prime mean at the prescribed logarithmic rate. -/
theorem prime_of_outer (ho : OuterBound) (hp : PairBound) : PrimeBound := by
  obtain ⟨C,hC,pairs⟩ := hp
  refine ⟨2*(1+4*(C+1))+6144, by positivity, ?_⟩
  filter_upwards [range_data, exp_pay 3 1, ho, pairs] with n hr hs outer pair
  intro f hf
  have hshort := hr.short
  have hgap := hr.gap
  have hlo := hr.lower
  have htri := hr.triWidth
  have hzy := hr.third_le
  have hey := hr.edge_lt
  have hu : 1 ≤ lg n := le_trans (by decide) hr.logBig
  let g := n - 3*third n
  have hg : g+1 ≤ 4*(lg n)^2 := by
    change g+1 ≤ 4*cut n
    dsimp only [g]
    omega
  apply outer_prime_at (z:=third n) (y:=edge n) (g:=g) (sign_abs hf)
    (hshort.trans hr.side) hzy (by dsimp only [g]; omega) hr.trip (by omega) (by omega)
    (by exact_mod_cast hu) hC (by exact_mod_cast hr.width) (by exact_mod_cast hg)
    hs (outer f hf)
  exact fun m hlo hhi => pair f hf m ⟨hlo,hhi⟩

end
end SuperPolyChar2.Part62
