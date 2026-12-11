import SuperPolyChar2.Part47aProgressionReduction

/-!
# Removing a sieve divisor from a marked progression

A modular inverse transports the progression after an imposed sieve
divisor has been removed. The Möbius weight acquires a coprimality
mask, whereas Liouville needs no additional mask.
-/

namespace SuperPolyChar2.Part52SieveDivision

open Polynomial Finset Char2Chowla.Part27a1 Part47a
open scoped Classical

variable {K : Type*} [Field K]
variable {c m h a F : K[X]}

/-- A progression with an imposed divisor is one CRT progression. -/
theorem crt_class (hc : IsCoprime c m) (ha : m ∣ c*a-h) :
    (m ∣ F-h) ∧ (c ∣ F) ↔ c*m ∣ F-c*a := by
  have hd : c ∣ c*a := dvd_mul_right c a
  have hm : (m ∣ F-h) ↔ m ∣ F-c*a := by
    constructor
    · intro hh
      convert dvd_sub hh ha using 1; ring
    · intro hh
      convert dvd_add hh ha using 1; ring
  constructor
  · rintro ⟨hh, hF⟩
    exact hc.mul_dvd (dvd_sub hF hd) (hm.mp hh)
  · intro hh
    exact ⟨hm.mpr ((dvd_mul_left m c).trans hh), by
      convert dvd_add ((dvd_mul_right c m).trans hh) hd using 1; ring⟩

/-- A residue (a) with (ca=h) modulo (m) exists and is unique
modulo (m). It is a unit residue whenever (h) is. -/
theorem inverse_residue (hc : IsCoprime c m) :
    ∃ a : K[X], (m ∣ c*a-h) ∧
      (IsCoprime h m → IsCoprime a m) ∧
      (∀ b : K[X], (m ∣ c*b-h) ↔ m ∣ b-a) := by
  obtain ⟨u, v, huv⟩ := hc
  have hu : m ∣ c*(u*h)-h := ⟨-v*h, by
    calc
      c*(u*h)-h = (u*c-1)*h := by ring
      _ = (-(v*m))*h := by rw [← huv]; ring
      _ = m*(-v*h) := by ring⟩
  have hc' : IsCoprime m c := ⟨v, u, by rwa [add_comm]⟩
  refine ⟨u*h, hu, ?_, ?_⟩
  · intro hh
    obtain ⟨k, hk⟩ := hu
    have he : c*(u*h) = h + m*k := by linear_combination hk
    exact ((he ▸ (hh.add_mul_left_left k) : IsCoprime (c*(u*h)) m)).of_mul_left_right
  · intro b
    rw [← hc'.dvd_mul_left_iff (z := b-u*h), mul_sub]
    constructor
    · intro hb
      convert dvd_sub hb hu using 1; ring
    · intro hb
      convert dvd_add hb hu using 1; ring

attribute [local instance] fintypeMonicDegK

variable [Fintype K]

/-- Removing a monic divisor of degree (r) reduces the exact degree by (r). -/
theorem progressionSum_divisor (cm : c.Monic) (hc : IsCoprime c m)
    (ha : m ∣ c*a-h) (N : ℕ) (f : K[X] → ℤ) :
    progressionSum (c.natDegree + N) m h (fun F => if c ∣ F then f F else 0) =
    progressionSum N m a (fun H => f (c*H)) := by
  classical
  rw [← progressionSum_common_factor cm]
  unfold progressionSum
  rw [← sum_filter]
  let S := (Finset.univ : Finset (Progression (c.natDegree + N) m h)).filter
    (fun G => c ∣ G.1.1)
  let j : Fintype {G : Progression (c.natDegree + N) m h // c ∣ G.1.1} :=
    Fintype.ofFinite _
  refine (Finset.sum_subtype (F := j) S (p := fun G : Progression (c.natDegree + N) m h =>
    c ∣ G.1.1) (by intro G; simp [S]) _).trans ?_
  let e : {G : Progression (c.natDegree + N) m h // c ∣ G.1.1} ≃
      Progression (c.natDegree + N) (c*m) (c*a) :=
    { toFun := fun G => ⟨G.1.1, (crt_class hc ha).mp ⟨G.1.2, G.2⟩⟩
      invFun := fun G => ⟨⟨G.1, ((crt_class hc ha).mpr G.2).1⟩,
        ((crt_class hc ha).mpr G.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact @Equiv.sum_comp _ _ _ j _ _ e (fun G => f G.1.1)

/-- Liouville scaling with the original coprimality mask retained. -/
theorem liouville_divisor (cm : c.Monic) (hc : IsCoprime c m)
    (ha : m ∣ c*a-h) (g : K[X]) (hg : IsCoprime g c) (N : ℕ) :
    progressionSum (c.natDegree + N) m h
      (fun F => if c ∣ F then if IsCoprime g F then lambdaK F else 0 else 0) =
      lambdaK c * progressionSum N m a (fun H => if IsCoprime g H then lambdaK H else 0) := by
  rw [progressionSum_divisor cm hc ha]
  simp only [progressionSum, Finset.mul_sum, IsCoprime.mul_right_iff, hg, true_and]
  apply sum_congr rfl
  intro H _
  split_ifs <;> simp [lambdaK_mul]

/-- Möbius scaling merges the original mask with the sieve divisor. -/
theorem mobius_divisor (cm : c.Monic) (hc : IsCoprime c m)
    (ha : m ∣ c*a-h) (g : K[X]) (hg : IsCoprime g c) (N : ℕ) :
    progressionSum (c.natDegree + N) m h
      (fun F => if c ∣ F then if IsCoprime g F then muK F else 0 else 0) =
      muK c * progressionSum N m a (fun H => if IsCoprime (g*c) H then muK H else 0) := by
  rw [progressionSum_divisor cm hc ha]
  simp only [progressionSum, Finset.mul_sum, IsCoprime.mul_right_iff,
    IsCoprime.mul_left_iff, hg, true_and]
  apply sum_congr rfl
  intro H _
  by_cases h1 : IsCoprime g H.1.1
  · by_cases h2 : IsCoprime c H.1.1
    · simp [h1, h2, muK_mul_coprime h2]
    · simp [h1, h2, muK_of_not_squarefree (fun hs => h2 (isRelPrime_iff_isCoprime.mp
        (squarefree_mul_iff.mp hs).1))]
  · simp [h1]

omit [Fintype K] in
/-- Removing a single fixed divisor preserves the Liouville weight up
to the fixed sign. For Mobius the remaining coprimality mask is
essential: repetitions at the forced places contribute zero. -/
theorem strip_fixed_factor (c H : K[X]) :
    lambdaK (c*H) = lambdaK c * lambdaK H ∧
    muK (c*H) = if IsCoprime c H then muK c * muK H else 0 := by
  refine ⟨lambdaK_mul _ _, ?_⟩
  by_cases hc : IsCoprime c H
  · rw [ite_eq_left hc, muK_mul_coprime hc]
  · rw [ite_eq_right hc]
    exact muK_of_not_squarefree (fun hs => hc (isRelPrime_iff_isCoprime.mp
      (squarefree_mul_iff.mp hs).1))

end SuperPolyChar2.Part52SieveDivision

#print axioms SuperPolyChar2.Part52SieveDivision.crt_class
#print axioms SuperPolyChar2.Part52SieveDivision.inverse_residue
#print axioms SuperPolyChar2.Part52SieveDivision.progressionSum_divisor
#print axioms SuperPolyChar2.Part52SieveDivision.liouville_divisor
#print axioms SuperPolyChar2.Part52SieveDivision.mobius_divisor
#print axioms SuperPolyChar2.Part52SieveDivision.strip_fixed_factor
