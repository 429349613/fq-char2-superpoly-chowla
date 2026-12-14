import SuperPolyChar2.Part64AxisOneMask
import SuperPolyChar2.Part64AxisOneCovariance

/-!
# The full unequal-degree axis weight

This uses the original unthinned prime axes, actual witness count and
full axis mask. No hypothesis is added on the top coefficient,
the squarepart of the moving target, or the distribution of the mask.
-/
namespace SuperPolyChar2.Part64
open Polynomial Finset Char2Chowla.Part27a1 Part32a Part63
open scoped Classical
noncomputable section
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {s Q h : K[X]} {J r k m l a d B : ℕ}
private theorem compact_Iq_pos (K : Type*) [Field K] [Fintype K] [CharP K 2]
    (hr : 0 < r) : 0 < (Iq K r : ℝ) := by
  have hi := Iq_lower_bound (K := K) hr
  have hq : 0 < qK K ^ r := pow_pos Fintype.card_pos _
  exact_mod_cast Nat.pos_of_ne_zero (fun he : Iq K r = 0 => by
    rw [he, Nat.mul_zero, Nat.mul_zero] at hi; omega)


private theorem compact_raw_cap (s Q h M : K[X]) (ρ : Fin J → ℕ)
    (hs : s.Monic) (hQ : Q.Monic)
    (he : IsMonicOfDegree (compactAxisLift (s^2*Q) h M).2
      (2*s.natDegree+Q.natDegree+a+1))
    (hk : r+a=2*k) (hρ : ∀ i, 0 < ρ i)
    (hB : ∀ i, (s.natDegree + Q.natDegree + k)/ρ i ≤ B)
    (π : K[X]) (hπ : π ∈ monicIrredFinsetK K r) (X : MonicDegK K a) :
    ‖compactAxisValue ρ s Q h M π (axisD π X.val)‖ ≤ (B:ℝ)^J := by
  obtain ⟨hp,hd,_⟩ := mem_monicIrredFinsetK.mp hπ
  have hπ' : IsMonicOfDegree π r := ⟨hd,hp⟩
  have hX : IsMonicOfDegree X.val a := ⟨X.property.2,X.property.1⟩
  have hu := axisOne_conductor_degree hs hQ hπ' he hk
    ⟨axisD π X.val,axisOne_projection_mem hπ' hX hk⟩
  exact compact_axis_divisor_mass hu hρ hB (s^2*Q)


set_option maxHeartbeats 800000 in
/-- Including the diagonal, π ∣ F, and every axis dividing D, M or h.
The denominator still uses the unrestricted number of primes Iq(K,r). -/
theorem axisOne_w_raw
    (row : AxisOneRows K r k m) (ρ : Fin J → ℕ)
    (hrow : ∀ Δ : degreeLT K r, Δ.val ≠ 0 → ∀ b i z,
      (row Δ b (i,z)).val = (row Δ b (i,0)).val + Δ.val*z.val)
    (hs : s.Monic) (hQ : Q.Monic) (hne : h ≠ 0)
    (hh : IsMonicOfDegree h (2*s.natDegree+Q.natDegree+l+a+1))
    (hr : 0 < r) (hm : r+2*m = a) (hk : r+a = 2*k)
    (hρ : ∀ i, 0 < ρ i)
    (hB : ∀ i, (s.natDegree + Q.natDegree + k)/ρ i ≤ B)
    (hp : 0 < compactWitnessDensity ρ (s^2*Q)) :
    let T := (2*(s^2*Q).natDegree+h.natDegree+l+a+1)/r
    compactWError ρ s Q h l a r * ((Iq K r:ℝ)^2*(compactWitnessDensity ρ (s^2*Q))^2) ≤
      (qK K:ℝ)^(2*m) * (∑ Δ, ∑ i ∈ axisOneCompactAllLabels s Q h l Δ,
        ‖axisOneCompactOriginalError s Q h row ρ Δ i‖^2) +
      (qK K:ℝ)^l * ((qK K:ℝ)^a * (Iq K r:ℝ) * (1+4*(T:ℝ)) * ((B:ℝ)^J+1)^2) := by
  intro T
  let D := s^2*Q
  let Z := compactAxisValue ρ s Q h
  let I := (Iq K r:ℝ)
  let p := compactWitnessDensity ρ D
  let G (M : K[X]) := compactGoodAxes D h M r
  let U := (qK K:ℝ)^a * I * (1+4*(T:ℝ)) * ((B:ℝ)^J+1)^2
  have hp' : ‖(p:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs,abs_of_pos hp]
    exact compact_axis_density_le_one ρ D
  have hrow' (M) (hM : M ∈ compactShortSide D h l) :
      (∑ X : MonicDegK K a,
        ‖compactAxisWeight ρ r s Q h (compactAxisLift D h M).2 X.val - 1‖^2) *
        (I^2*p^2) ≤
      (∑ π ∈ G M, ∑ τ ∈ (G M).erase π, compactOffDiag ρ s Q h a M π τ) + U := by
    obtain ⟨hM,hc,_⟩ := compactShortSide_mem.mp hM
    have hDd : IsMonicOfDegree D (2*s.natDegree+Q.natDegree) := by
      refine ⟨?_,(hs.pow 2).mul hQ⟩
      unfold D
      rw [(hs.pow 2).natDegree_mul hQ,natDegree_pow]
    have he := (axisOne_lift_stats hDd hM hc hh).2.2
    have he' : IsMonicOfDegree ((compactAxisLift D h M).2) (D.natDegree+a+1) := by
      rw [hDd.natDegree_eq]
      exact he
    have hbnd := axisOne_mask_second hDd.monic hM.monic hne he' hr
      (fun π X => Z M π (axisD π X.val)) hp' (by positivity : 0 ≤ (B:ℝ)^J)
      (compact_raw_cap s Q h M ρ hs hQ he hk hρ hB)
    dsimp only at hbnd
    rw [hM.natDegree_eq] at hbnd
    rw [sum_mul]
    refine le_trans (le_of_eq (sum_congr rfl fun X _ => ?_)) hbnd
    exact compact_axis_weight_center ρ s Q h M X.val hr hp
  unfold compactWError
  rw [sum_mul]
  refine (sum_le_sum hrow').trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  exact add_le_add (axisOne_covariance row ρ hrow hr hm hk s Q h l)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast compactShortSide_card D h l)
      (by unfold U I; positivity))

private theorem compact_w_divide {F I X Y p R L C E V : ℝ}
    (hf : 0 < F) (hi : 0 < I) (hR : 0 < R) (hl : 0 < L) (hp : 0 < p)
    (hX : X = F * R)
    (hx : V * (I^2*p^2) ≤ F*Y + L * (X*I*C*E)) :
    V / (X*L) ≤ Y/(I^2*R*L*p^2) + C*E/(I*p^2) := by
  subst X
  apply (div_le_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_right _ (show 0 < I^2*p^2 by positivity)
  refine hx.trans_eq ?_
  field_simp

/-- Cost of replacing 1 by W, averaged on the full short side and X₀.
No assumption on the size of the admissible side is needed. -/
theorem axisOne_w_finite
    (row : AxisOneRows K r k m) (ρ : Fin J → ℕ)
    (hrow : ∀ Δ : degreeLT K r, Δ.val ≠ 0 → ∀ b i z,
      (row Δ b (i,z)).val = (row Δ b (i,0)).val + Δ.val*z.val)
    (hs : s.Monic) (hQ : Q.Monic) (hne : h ≠ 0)
    (hh : IsMonicOfDegree h (2*s.natDegree+Q.natDegree+l+a+1))
    (hr : 0 < r) (hm : r+2*m = a) (hk : r+a = 2*k)
    (hρ : ∀ i, 0 < ρ i)
    (hB : ∀ i, (s.natDegree + Q.natDegree + k)/ρ i ≤ B)
    (hp : 0 < compactWitnessDensity ρ (s^2*Q)) :
    let T := (2*(s^2*Q).natDegree+h.natDegree+l+a+1)/r
    let p := compactWitnessDensity ρ (s^2*Q)
    compactWError ρ s Q h l a r / ((qK K:ℝ)^a * (qK K:ℝ)^l) ≤
      (∑ Δ, ∑ i ∈ axisOneCompactAllLabels s Q h l Δ, ‖axisOneCompactOriginalError s Q h row ρ Δ i‖^2) /
        ((Iq K r:ℝ)^2 * (qK K:ℝ)^r * (qK K:ℝ)^l * p^2) +
      (1+4*(T:ℝ)) * ((B:ℝ)^J+1)^2 / ((Iq K r:ℝ)*p^2) := by
  intro T p
  have hq : 0 < (qK K:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K))
  exact compact_w_divide (pow_pos hq _) (compact_Iq_pos K hr)
    (pow_pos hq _) (pow_pos hq _) hp
    (show (qK K:ℝ)^a = (qK K:ℝ)^(2*m) * (qK K:ℝ)^r by
      rw [← pow_add,show 2*m+r=a by omega])
    (axisOne_w_raw row ρ hrow hs hQ hne hh hr hm hk hρ hB hp)

private theorem compact_diag_decay {n A T : ℕ} {p : ℝ}
    (hr : 0 < r) (hrn : r ≤ n) (hn : 4 ≤ n) (hT : T ≤ 3*n)
    (hp : 1 ≤ p*(n:ℝ)^(2*J))
    (hpow : (n:ℝ)^(6*J+3+A) ≤ (qK K:ℝ)^r) :
    (1+4*(T:ℝ))*((n:ℝ)^J+1)^2 / ((Iq K r:ℝ)*p^2) ≤ 52/(n:ℝ)^A := by
  have hi := compact_Iq_pos K hr
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 := zero_lt_one.trans_le hn'
  have hq : 0 < (qK K:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K))
  have hp' : 0 < p := pos_of_mul_pos_left (zero_lt_one.trans_le hp) (by positivity)
  have hT' : (T:ℝ) ≤ 3*n := by exact_mod_cast hT
  have h₁ : 1+4*(T:ℝ) ≤ 13*(n:ℝ) := by linarith only [hn',hT']
  have h₂ : (n:ℝ)^J+1 ≤ 2*(n:ℝ)^J := by linarith [one_le_pow₀ (n:=J) hn']
  have h₃ : 1/p ≤ (n:ℝ)^(2*J) := (div_le_iff₀ hp').mpr (by rwa [mul_comm _ p])
  have h₄ : (qK K:ℝ)^r / (Iq K r:ℝ) ≤ (n:ℝ)^2 := by
    rw [div_le_iff₀ hi]
    have hi₀ := Iq_lower_bound (K:=K) hr
    have hle : 2*r ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul (by omega) hrn
    rw [← Nat.mul_assoc] at hi₀
    exact_mod_cast hi₀.trans (Nat.mul_le_mul_right _ hle)
  rw [div_le_div_iff₀ (mul_pos hi (pow_pos hp' _)) (pow_pos hn0 _)]
  apply le_of_mul_le_mul_right _ (show 0 < (1/p)^2*((qK K:ℝ)^r / Iq K r) by positivity)
  calc
    _ ≤ 13*(n:ℝ)*(2*(n:ℝ)^J)^2 * (n:ℝ)^A *
        (((n:ℝ)^(2*J))^2*(n:ℝ)^2) := by gcongr
    _ = 52*(n:ℝ)^(6*J+3+A) := by
      rw [show 6*J+3+A = J*2+1+A+(2*J)*2+2 by omega, pow_add,pow_add,pow_add,
        pow_add,pow_mul,pow_mul]
      ring
    _ ≤ 52*(qK K:ℝ)^r := mul_le_mul_of_nonneg_left hpow (by norm_num)
    _ = _ := by field_simp

set_option maxHeartbeats 2100000 in
/-- Uniform actual compact witness estimate, with both original masks
and the logarithmic square-part cutoff. The same r,k,m serve all shifts,
all admissible D, and all short moduli. This justifies the replacement
1 = W + (1−W); it does not estimate the signed W main term. -/
theorem axisOne_weight_uniform (H : HayesSqrtRoots K) (hJ : 0 < J) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ A : ℕ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ d l v : ℕ, l ≤ d → 68*n ≤ J*(n-2*d) → J*v ≤ n →
    let z := 16*n/J
    ∃ r k m : ℕ, z ≤ r ∧ z ≤ m ∧ k = r+m ∧ d+l+(n+1-d-l) = n+1 ∧
      r+2*m = n+1-d-l ∧ r+(n+1-d-l) = 2*k ∧
    let ρ := witnessDegree J (d+r+v)
    StrictMono ρ ∧ (∑ i, ρ i) = d+r+v ∧
      (∀ i, 0 < ρ i ∧ d+r+v < 2*(J*ρ i) ∧ 3*ρ i < m ∧ 2*ρ i < r) ∧
    ∀ (s Q h : K[X]), s.Monic → Q.Monic → Squarefree Q → IsCoprime Q h → h ≠ 0 →
      IsMonicOfDegree h (n+2) → Q.natDegree+2*s.natDegree = d →
      s.natDegree ≤ (Nat.clog 2 n)^2 →
    1 ≤ compactWitnessDensity ρ (s^2*Q) * (n:ℝ)^(2*J) ∧
    compactWError ρ s Q h l (n+1-d-l) r / ((qK K:ℝ)^(n+1-d-l)*(qK K:ℝ)^l) ≤
      C₁ / (n:ℝ)^A := by
  obtain ⟨C₁,hC,h⟩ := axisOneGoodUniform H hJ
  refine ⟨C₁+52,by positivity,?_⟩
  intro A
  obtain ⟨N,hN⟩ := h A
  refine ⟨max N (max (2^(10+J)) ((J*(16+J*J+J) + J*(16*(6*J+5+A)) + 6)^2)),?_⟩
  intro n hn d l v hl hd hv z
  obtain ⟨hn₀,hn'⟩ := max_le_iff.mp hn
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp hn'
  obtain ⟨r,k,m,hr,hm,hkr,ha,hrm,hk,hpos⟩ := hN n hn₀ d l v hl hd hv
  have hq : 2 ≤ qK K := Fintype.one_lt_card
  obtain ⟨hroom,hbig,hJn,hu,hlog,_,hv'⟩ := compact_axis_schedule (A:=A) hq hJ hn₂ hd hv
  have htn : d+r+v ≤ n := by omega
  have hmJ := Nat.mul_le_mul_left J hm
  have hrJ := Nat.mul_le_mul_left J hr
  obtain ⟨hmono,_,hsum,hdeg⟩ := longAxis_witnessDegrees_of_budget
    (J:=J) (t:=d+r+v) (m:=m) (r:=r) hJ (by omega) (by omega) (by omega)
  refine ⟨r,k,m,hr,hm,hkr,ha,hrm,hk,?_⟩
  intro ρ
  refine ⟨hmono,hsum,fun i => ⟨(hdeg i).1,(hdeg i).2.1,(hdeg i).2.2.2.1,(hdeg i).2.2.2.2.1⟩,?_⟩
  intro s Q h hs hQ hsq hc hne hh hD hsmall
  have hcut := compact_axis_square_cut (J:=J) hJ hn₁ hsmall (le_refl z)
  obtain ⟨row,hrow,hmain⟩ := hpos s Q h hs hQ hsq hc hh hD hcut
  have hdD : (s^2*Q).natDegree = d := by rw [(hs.pow 2).natDegree_mul hQ,natDegree_pow]; omega
  have hhh : IsMonicOfDegree h (2*s.natDegree+Q.natDegree+l+(n+1-d-l)+1) := by
    rwa [show 2*s.natDegree+Q.natDegree+l+(n+1-d-l)+1=n+2 by omega]
  have hB (i) : (s.natDegree + Q.natDegree + k)/ρ i ≤ n := (Nat.div_le_self _ _).trans (by omega)
  have hρ (i) : 0 < ρ i ∧ ρ i ≤ n ∧ 4*(s^2*Q).natDegree ≤ qK K ^ ρ i := by
    obtain ⟨hp,ht,_,hm',_⟩ := hdeg i
    have hsg := Nat.mul_le_mul_left n.sqrt (show J*2 ≤ 6*J+5+A by omega)
    rw [Nat.mul_comm J 2, Nat.mul_left_comm, Nat.mul_comm n.sqrt J] at hsg
    have hbig' : 2*n.sqrt ≤ ρ i := by
      apply Nat.le_of_mul_le_mul_left _ hJ
      rw [Nat.mul_left_comm]
      unfold ρ
      omega
    refine ⟨hp,by unfold ρ; omega,?_⟩
    refine le_trans ?_ (Nat.pow_le_pow_right (by omega) hbig')
    rw [Nat.mul_comm 2, pow_mul]
    exact (Nat.mul_le_mul (by omega : 4 ≤ n) (by omega : (s^2*Q).natDegree ≤ n)).trans
      ((sq n).symm.le.trans (Nat.pow_le_pow_left hu _))
  have hp := compact_axis_density_lower ((hs.pow 2).mul hQ).ne_zero (n:=n) (by omega) ρ hρ
  have hp' := pos_of_mul_pos_left (zero_lt_one.trans_le hp) (by positivity)
  have hadj := axisOne_w_finite row ρ (fun Δ hΔ => (hrow Δ hΔ).1) hs hQ hne hhh
    (by omega) hrm hk (fun i => (hρ i).1) hB hp'
  have hcost : (n:ℝ)^(6*J+3+A) ≤ (qK K:ℝ)^r := by
    have hb := Nat.mul_le_mul_left n.sqrt (show 6*J+3+A ≤ 6*J+5+A by omega)
    exact_mod_cast ((Nat.pow_le_pow_left hu (6*J+3+A)).trans (by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (show n.sqrt*(6*J+3+A) ≤ r by omega)))
  have hdg : h.natDegree = n+2 := hh.natDegree_eq
  have hr₂ : 2≤r := by omega
  have ht : (2*(s^2*Q).natDegree+h.natDegree+l+(n+1-d-l)+1)/r ≤ 3*n := by
    apply Nat.div_le_of_le_mul
    have hR := Nat.mul_le_mul_left (3*n) hr₂
    have hR' := Nat.mul_le_mul_right (3*n) hr₂
    omega
  exact ⟨hp,hadj.trans ((add_le_add hmain (compact_diag_decay (by omega) (by omega)
    (by omega) ht hp hcost)).trans_eq (add_div _ _ _).symm)⟩


end
end SuperPolyChar2.Part64
