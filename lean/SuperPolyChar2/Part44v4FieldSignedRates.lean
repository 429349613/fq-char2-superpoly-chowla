import SuperPolyChar2.Part42k0AxisCertificate
import SuperPolyChar2.Part42m2WitnessErrors

/-! # Exponential size of the signed local error throughout the quarter band -/
namespace SuperPolyChar2.Part44v
open Filter Char2Chowla.Part27a1
open scoped Topology
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- The constants apply to a whole family of projected degrees, shifts and
pairs of short slopes. The squarefull estimate uses the actual margin d-B. -/
theorem signed_error_eventually (S : ℕ) (hS : 40000≤S) :
    ∃ a : ℝ, 0<a ∧ ∀ᶠ n : ℕ in atTop, ∀ A B d r t J D : ℕ,
      A+B≤n → n≤A+B+1 → 4*B≤A+B → r≤n → d≤n → A+r≤2*d+1 →
      n≤2*S*r → r≤J → r≤t → D≤r+3*B+n →
      16*(5122*(qK K:ℝ)^(-(J:ℤ)))^((2048:ℝ)⁻¹) +
        ((d+B:ℕ):ℝ)^2*((D:ℝ)*((qK K:ℝ)^t)⁻¹ +
          2*(Part42m.squarefullError K d B r+((qK K:ℝ)^r)⁻¹)) ≤
        100*(n:ℝ)^3*(qK K:ℝ)^(-a*n) := by
  have qpos : 0<(qK K:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K))
  have qone : 1≤(qK K:ℝ) := by exact_mod_cast (show 1≤Fintype.card K from Fintype.card_pos)
  let a := 1/(8192*(S:ℝ))
  have hs : 0<(S:ℝ) := by exact_mod_cast (by omega : 0<S)
  have ha : 0<a := by dsimp only [a]; positivity
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Part42m.squarefull_quarter_rate (K:=K) (2*S) (by omega))
  refine ⟨a,ha,?_⟩
  filter_upwards [eventually_ge_atTop (N+2)] with n hn A B d r t J D hsum hsum' hband hrn hdn hpar hlin hJ ht hD
  let W := (qK K:ℝ)^(-a*n)
  have hW : 0≤W := Real.rpow_nonneg qpos.le _
  have hn1 : 1≤(n:ℝ) := by exact_mod_cast (by omega : 1≤n)
  have hlin' : (n:ℝ)≤2*(S:ℝ)*r := by exact_mod_cast hlin
  have har : a*(n:ℝ)≤(r:ℝ)/2048 := by
    dsimp only [a]
    field_simp
    linarith only [hlin',mul_nonneg hs.le (Nat.cast_nonneg (α:=ℝ) r)]
  have hs₀ := hN (A+B) (by omega) A B d r r rfl hband hpar (hsum.trans hlin)
  rw [max_eq_left (by omega : 16≤2*S)] at hs₀
  have he : Part42m.squarefullError K d B r≤W := by
    apply hs₀.trans (Real.rpow_le_rpow_of_exponent_le qone ?_)
    dsimp only [a]
    push_cast
    field_simp
    have hy : (n:ℝ)≤2*((A:ℝ)+B) := by exact_mod_cast (by omega : n≤2*(A+B))
    nlinarith only [hy,Nat.cast_nonneg (α:=ℝ) n]
  have powers (u : ℕ) (hu : r≤u) : ((qK K:ℝ)^u)⁻¹≤W := by
    rw [← one_div,Part41k.inv_nat_pow (qK K:ℝ) qpos]
    apply Real.rpow_le_rpow_of_exponent_le qone
    have hh : (r:ℝ)≤u := by exact_mod_cast hu
    linarith only [har,hh,Nat.cast_nonneg (α:=ℝ) r]
  have leaf : (5122*(qK K:ℝ)^(-(J:ℤ)))^((2048:ℝ)⁻¹) ≤ 2*W := by
    apply (Part42k.terminal_exp qpos J).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [show W=Real.exp (Real.log (qK K)*(-a*n)) by dsimp [W];rw [Real.rpow_def_of_pos qpos]]
    apply Real.exp_le_exp.mpr
    have hj : (r:ℝ)≤J := by exact_mod_cast hJ
    have hin : a*n≤(J:ℝ)/2048 := by linarith only [har,hj]
    have hl := mul_le_mul_of_nonneg_left hin (Real.log_nonneg qone)
    linarith only [hl]
  have hD' : (D:ℝ)≤5*(n:ℝ) := by exact_mod_cast (show D≤5*n by omega)
  have hm : ((d+B:ℕ):ℝ)≤2*(n:ℝ) := by exact_mod_cast (show d+B≤2*n by omega)
  have bad : (D:ℝ)*((qK K:ℝ)^t)⁻¹ + 2*(Part42m.squarefullError K d B r+((qK K:ℝ)^r)⁻¹) ≤ 9*n*W := by
    linarith only [mul_le_mul hD' (powers t ht) (by positivity) (by positivity),he,powers r (le_refl _),
      mul_le_mul_of_nonneg_right hn1 hW]
  have hpos : 0≤9*(n:ℝ)*W := by positivity
  have hh := (mul_le_mul_of_nonneg_left bad (sq_nonneg ((d+B:ℕ):ℝ))).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hm 2) hpos)
  have extra := mul_le_mul_of_nonneg_right (one_le_pow₀ hn1 (n:=3)) hW
  change _ ≤ 100*(n:ℝ)^3*W
  nlinarith only [leaf,hh,extra,mul_nonneg (pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 3) hW]

theorem lambda_signed_error_eventually (S : ℕ) (hS : 40000≤S) :
    ∃ a : ℝ, 0<a ∧ ∀ᶠ n : ℕ in atTop, ∀ A B d r t D : ℕ,
      A+B≤n → n≤A+B+1 → 4*B≤A+B → r≤n → d≤n → A+r≤2*d+1 →
      n≤2*S*r → r≤t → D≤r+3*B+n → r+(A+B+1)/2≤A →
      let j := r/100000
      let M := ((d+B:ℕ):ℝ)*((d+B:ℕ):ℝ)
      let η := (2*(qK K:ℝ)^j)^2*(2*Real.exp (-(Real.log (qK K))*(r:ℝ)/2048))
      let V := (D:ℝ)*((qK K:ℝ)^t)⁻¹+2*(Part42m.squarefullError K d B r+((qK K:ℝ)^r)⁻¹)
      4*M*(2*((qK K:ℝ)^j)⁻¹ + 2*(qK K:ℝ)^(((A+B+1)/2:ℕ):ℝ)/(qK K:ℝ)^A) + η*M + M*V ≤
        500*(n:ℝ)^3*(qK K:ℝ)^(-a*n) := by
  have qpos : 0<(qK K:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K))
  have qone : 1≤(qK K:ℝ) := by exact_mod_cast (show 1≤Fintype.card K from Fintype.card_pos)
  obtain ⟨a₀,ha₀,H₀⟩ := signed_error_eventually (K:=K) S hS
  let a := min a₀ (1/(400000*(S:ℝ)))
  have hs : 0<(S:ℝ) := by exact_mod_cast (by omega : 0<S)
  have ha : 0<a := lt_min ha₀ (by positivity)
  refine ⟨a,ha,?_⟩
  filter_upwards [H₀,eventually_ge_atTop (2*S*200000)] with n h₀ hlarge A B d r t D
    hsum hsum' hband hrn hdn hpar hlin ht hD hroom j M η V
  let W := (qK K:ℝ)^(-a*n)
  have hW : 0≤W := Real.rpow_nonneg qpos.le _
  have hnb : 1≤(n:ℝ) := by exact_mod_cast (by omega : 1≤n)
  have hnum := h₀ A B d r t r D hsum hsum' hband hrn hdn hpar hlin le_rfl ht hD
  have hbad : M*V ≤ 100*(n:ℝ)^3*W := by
    have cmp : (qK K:ℝ)^(-a₀*n)≤W := Real.rpow_le_rpow_of_exponent_le qone
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left ..)) (Nat.cast_nonneg _))
    have hle : M*V ≤ 16*(5122*(qK K:ℝ)^(-(r:ℤ)))^((2048:ℝ)⁻¹)+((d+B:ℕ):ℝ)^2*V := by
      rw [sq];exact le_add_of_nonneg_left (by positivity)
    exact hle.trans (hnum.trans (mul_le_mul_of_nonneg_left cmp (by positivity)))
  have hrl : 200000≤r := Nat.le_of_mul_le_mul_left (hlarge.trans hlin) (by omega)
  have hnj : r ≤ 200000*j := by dsimp [j];omega
  have hjb : 100000*j≤r := by dsimp [j];omega
  have hreal : (n:ℝ)≤2*S*r := by exact_mod_cast hlin
  have ha' : a*(n:ℝ) ≤ (r:ℝ)/200000 := by
    apply (mul_le_mul_of_nonneg_right (min_le_right a₀ _) (Nat.cast_nonneg n)).trans
    field_simp
    linarith
  have hnj' : a*(n:ℝ)≤j := by
    have h : (r:ℝ)≤200000*(j:ℝ) := by exact_mod_cast hnj
    linarith
  have hp : ((qK K:ℝ)^j)⁻¹≤W := by
    rw [← one_div,Part41k.inv_nat_pow (qK K:ℝ) qpos]
    exact Real.rpow_le_rpow_of_exponent_le qone (by linarith)
  let D₀ := (A+B+1)/2
  have hrat : (qK K:ℝ)^(D₀:ℝ)/(qK K:ℝ)^A≤W := by
    rw [←Real.rpow_natCast (qK K:ℝ) A,←Real.rpow_sub qpos]
    have h : (r:ℝ)+(D₀:ℝ)≤A := by exact_mod_cast hroom
    exact Real.rpow_le_rpow_of_exponent_le qone (by linarith [Nat.cast_nonneg (α:=ℝ) r])
  have hη : η≤8*W := by
    have eq : η=8*((qK K:ℝ)^(2*(j:ℝ)-(r:ℝ)/2048)) := by
      dsimp only [η]
      rw [show Real.exp (-(Real.log (qK K))*(r:ℝ)/2048)=(qK K:ℝ)^(-(r:ℝ)/2048) by
        rw [Real.rpow_def_of_pos qpos]; congr 1; ring,
        mul_pow,←pow_mul,←Real.rpow_natCast (qK K:ℝ) (j*2)]
      push_cast
      rw [show 2*(j:ℝ)-(r:ℝ)/2048=(j:ℝ)*2+(-(r:ℝ)/2048) by ring,
        Real.rpow_add qpos]
      ring
    rw [eq]
    have hj : 100000*(j:ℝ)≤r := by exact_mod_cast hjb
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le qone
      (by linarith [Nat.cast_nonneg (α:=ℝ) j])) (by norm_num)
  have hm : ((d+B:ℕ):ℝ)≤2*(n:ℝ) := by
    exact_mod_cast (show d+B≤2*n by omega)
  have hM : M≤4*(n:ℝ)^2 := by
    dsimp only [M]
    exact (mul_le_mul hm hm (by positivity) (by positivity)).trans_eq (by ring)
  have hM0 : 0≤M := by dsimp [M];positivity
  have htail : 2*((qK K:ℝ)^j)⁻¹+2*(qK K:ℝ)^(D₀:ℝ)/(qK K:ℝ)^A≤4*W := by
    rw [mul_div_assoc];linarith only [hp,hrat]
  have h₁ := (mul_le_mul_of_nonneg_left htail (by positivity : 0≤4*M)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM (by norm_num : (0:ℝ)≤4)) (by positivity))
  have h₂ := mul_le_mul hη hM hM0 (by positivity)
  have hpow : (n:ℝ)^2≤(n:ℝ)^3 := pow_le_pow_right₀ hnb (by decide)
  have hmon := mul_le_mul_of_nonneg_right hpow hW
  change 4*M*(2*_+2*(qK K:ℝ)^(D₀:ℝ)/(qK K:ℝ)^A)+η*M+M*V≤500*(n:ℝ)^3*W
  nlinarith only [h₁,h₂,hbad,hmon,mul_nonneg (pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 3) hW]

end SuperPolyChar2.Part44v
