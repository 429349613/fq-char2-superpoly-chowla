import SuperPolyChar2.Part53HayesUnits

/-! # The last-digit eigenvalue of an additive Hayes phase -/
namespace SuperPolyChar2.Part53HayesPhase
open Polynomial Finset Part53HayesUnits
open scoped Classical
noncomputable section
variable {K : Type*} [Field K]

theorem coeff_eq_of_trunc {P Q : K[X]} {k : ℕ}
    (e : AdjoinRoot.mk (powerMod (K:=K) k) P=
        AdjoinRoot.mk (powerMod (K:=K) k) Q) {j : ℕ} (jk : j≤k) :
    P.coeff j=Q.coeff j := by
  have D : (X:K[X])^(k+1)∣P-Q := AdjoinRoot.mk_eq_mk.mp e
  have V := X_pow_dvd_iff.mp D j (by omega)
  rwa [coeff_sub,sub_eq_zero] at V

def linearDigits (k : ℕ) (b : ℕ→K) (P : K[X]) : K :=
  ∑ i∈range (k+1),b i*P.coeff i

theorem linearDigits_congr {P Q : K[X]} {k : ℕ} (b : ℕ→K)
    (e : AdjoinRoot.mk (powerMod (K:=K) k) P=
        AdjoinRoot.mk (powerMod (K:=K) k) Q) :
    linearDigits k b P=linearDigits k b Q := by
  apply sum_congr rfl
  intro i hi
  rw [coeff_eq_of_trunc e (Nat.le_of_lt_succ (mem_range.mp hi))]

/-- Translation by 1+c X^k changes no earlier retained digit and
changes the additive statistic by precisely its last coefficient. -/
theorem linearDigits_translate (k : ℕ) (b : ℕ→K) (P : K[X]) (c : K)
    (ones : P.coeff 0=1) :
    linearDigits k b (P*(1+X^k*C c)) =
      linearDigits k b P+b k*c := by
  unfold linearDigits
  simp only [sum_range_succ]
  rw [Part53HayesClasses.last_digit P c k ones]
  have E : (∑ i∈range k,b i*(P*(1+X^k*C c)).coeff i) =
      ∑ i∈range k,b i*P.coeff i := by
    apply sum_congr rfl
    intro i hi
    rw [Part53HayesClasses.earlier_digit P c (mem_range.mp hi)]
  rw [E,mul_add,add_assoc]

end
end SuperPolyChar2.Part53HayesPhase
#print axioms SuperPolyChar2.Part53HayesPhase.linearDigits_congr
#print axioms SuperPolyChar2.Part53HayesPhase.linearDigits_translate

