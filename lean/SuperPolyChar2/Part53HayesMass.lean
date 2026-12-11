import SuperPolyChar2.Part53HayesTriangular
import SuperPolyChar2.Part53ExceptionalGate

/-! # Counting the selected Hayes cosets and bounding their Fourier contribution -/
namespace SuperPolyChar2.Part53HayesMass
open Polynomial Finset Part53HayesUnits Part53HayesPhase
open scoped Classical
noncomputable section
variable {K : Type*} [Field K]

/-- Multiplying two square-zero tails is addition modulo the retained
digits. This is the actual high subgroup used in the Hayes expansion. -/
theorem high_squarezero (k b : ℕ) (hk : k+1≤b+b) (U V : K[X]) :
    AdjoinRoot.mk (powerMod (K:=K) k) ((1+X^b*U)*(1+X^b*V)) =
    AdjoinRoot.mk (powerMod (K:=K) k) (1+X^b*(U+V)) := by
  apply AdjoinRoot.mk_eq_mk.mpr
  have dd : (X:K[X])^(k+1) ∣ X^b*U*(X^b*V) := by
    have E : X^b*U*(X^b*V) = (X:K[X])^(b+b)*(U*V) := by rw [pow_add]; ring
    rw [E]
    exact (pow_dvd_pow X hk).trans (dvd_mul_right ..)
  rw [show (1+X^b*U)*(1+X^b*V)-(1+X^b*(U+V))=X^b*U*(X^b*V) by ring]
  exact dd

omit [Field K] in
/-- Once the low coordinates are fixed, projection onto the other
coordinates is injective even for an arbitrary subset of cosets. -/
theorem prefix_card [Fintype K] {b m : ℕ} (mb : m≤b)
    (S : Finset (Fin b → K))
    (same : ∀ x∈S, ∀ y∈S, ∀ i : Fin b, i.val<m → x i=y i) :
    S.card≤Fintype.card K^(b-m) := by
  classical
  let pick (x : S) (j : Fin (b-m)) : K := x.val ⟨j.val+m,by have := j.isLt; omega⟩
  have inj : Function.Injective pick := by
    intro x y he
    apply Subtype.ext
    funext i
    by_cases hi : i.val<m
    · exact same x x.property y y.property i hi
    · let j : Fin (b-m) := ⟨i.val-m,by have := i.isLt; omega⟩
      have jj : (⟨j.val+m,by have := j.isLt; omega⟩ : Fin b) = i :=
        Fin.ext (by dsimp [j]; omega)
      simpa only [pick,jj] using congrFun he j
  have H := Fintype.card_le_of_injective pick inj
  simpa using H

/-- If each matched coset contributes a normalized summand of size
at most one, the complete coefficient is bounded by the matched
coset fraction. This estimate is independent of coset-origin phases. -/
theorem cosine_bound {G : Type*} [Fintype G] [Nonempty G] (S : Finset G)
    (a : G → ℂ) (vanish : ∀ x∉S,a x=0) (unit : ∀ x∈S,‖a x‖≤1) :
    ‖(∑ x,a x)/(Fintype.card G:ℂ)‖ ≤ (S.card:ℝ)/(Fintype.card G:ℝ) := by
  classical
  rw [norm_div,Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [←sum_subset (s₁:=S) (s₂:=univ) (by simp) (fun x _ hx => vanish x hx)]
  exact (norm_sum_le _ _).trans (by simpa using sum_le_sum unit)

/-- For the polynomial representatives, matching all high-digit
statistics really forces the prefix-cardinality loss. -/
theorem high_match_card [Fintype K] {b k m : ℕ} (mb : m≤b) (mk : m≤k)
    (rep : (Fin b → K) → K[X]) (digits : ∀ x (i : Fin b), (rep x).coeff (i.val+1)=x i)
    (S : Finset (Fin b → K)) (beta : ℕ → K) (top : beta k≠0)
    (matched : ∀ x∈S, ∀ y∈S, ∀ i≤m, linearDigits k beta (rep x*X^(k-i)) =
        linearDigits k beta (rep y*X^(k-i))) :
    S.card≤Fintype.card K^(b-m) := by
  apply prefix_card mb S
  intro x hx y hy i hi
  have eq := Part53HayesTriangular.matched_prefix (rep x) (rep y) beta mk top
    (matched x hx y hy) (i.val+1) (by omega)
  simpa only [digits] using eq

/-- The output of the triangular count is a genuine normalized sup
bound for a Fourier coefficient after the orthogonality cut. -/
theorem high_match_amplitude [Fintype K] {b k m : ℕ} (mb : m≤b) (mk : m≤k)
    (rep : (Fin b → K) → K[X]) (digits : ∀ x (i : Fin b), (rep x).coeff (i.val+1)=x i)
    (S : Finset (Fin b → K)) (beta : ℕ → K) (top : beta k≠0)
    (matched : ∀ x∈S, ∀ y∈S, ∀ i≤m, linearDigits k beta (rep x*X^(k-i)) =
        linearDigits k beta (rep y*X^(k-i)))
    (a : (Fin b → K) → ℂ) (vanish : ∀ x∉S,a x=0) (unit : ∀ x∈S,‖a x‖≤1) :
    ‖(∑ x,a x)/(Fintype.card (Fin b → K):ℂ)‖ ≤
      ((Fintype.card K:ℝ)⁻¹)^m := by
  have amp := cosine_bound S a vanish unit
  have card := high_match_card mb mk rep digits S beta top matched
  let q : ℝ := Fintype.card K
  have qp : 0<q := by dsimp [q]; exact_mod_cast Fintype.card_pos (α:=K)
  have tot : (Fintype.card (Fin b → K):ℝ)=q^b := by simp [q]
  have cardR : (S.card:ℝ)≤q^(b-m) := by dsimp [q]; exact_mod_cast card
  calc
    _ ≤ (S.card:ℝ)/(Fintype.card (Fin b → K):ℝ) := amp
    _ ≤ q^(b-m)/q^b := by rw [tot]; exact div_le_div_of_nonneg_right cardR (by positivity)
    _ = _ := by
      change q^(b-m)/q^b=(q⁻¹)^m
      have Qb : q^b=q^(b-m)*q^m := by rw [←pow_add,Nat.sub_add_cancel mb]
      rw [inv_pow,Qb]
      field_simp [qp.ne']

end
end SuperPolyChar2.Part53HayesMass
#print axioms SuperPolyChar2.Part53HayesMass.high_squarezero
#print axioms SuperPolyChar2.Part53HayesMass.prefix_card
#print axioms SuperPolyChar2.Part53HayesMass.cosine_bound
#print axioms SuperPolyChar2.Part53HayesMass.high_match_amplitude
