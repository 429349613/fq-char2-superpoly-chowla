import SuperPolyChar2.Part42p3SignedError

/-! # Uniform exponential absorption of the marked Liouville head and tails -/
namespace SuperPolyChar2.Part42s
open Filter Char2Chowla.Part27a1
open scoped Topology
private abbrev F := ZMod 2

theorem lambda_signed_error_eventually (S : ℕ) (hS : 40000≤S) :
    ∃ a : ℝ, 0<a ∧ ∀ᶠ n : ℕ in atTop, ∀ A B d r t D : ℕ,
      A+B≤n → n≤A+B+1 → 4*B≤A+B → r≤n → d≤n → A+r≤2*d+1 →
      n≤2*S*r → r≤t → D≤r+3*B+n → r+(A+B+1)/2≤A →
      let j := r/100000
      let M := (((d+B)/t:ℕ):ℝ)*(((d+B)/t:ℕ):ℝ)
      let η := (2*(2:ℝ)^j)^2*(2*Real.exp (-(Real.log 2)*(r:ℝ)/2048))
      let V := ((D/t:ℕ):ℝ)*((2:ℝ)^t)⁻¹+2*(Part42m.squarefullError F d B r+((2:ℝ)^r)⁻¹)
      4*M*(2*((2:ℝ)^j)⁻¹ + 2*(2:ℝ)^(((A+B+1)/2:ℕ):ℝ)/(2:ℝ)^A) + η*M + M*V ≤
        500*(n:ℝ)^3*(2:ℝ)^(-a*n) := by
  obtain ⟨a₀,ha₀,H₀⟩ := Part42p.signed_error_eventually S hS
  let a := min a₀ (1/(400000*(S:ℝ)))
  have hs : 0<(S:ℝ) := by exact_mod_cast (by omega : 0<S)
  have ha : 0<a := lt_min ha₀ (by positivity)
  refine ⟨a,ha,?_⟩
  filter_upwards [H₀,eventually_ge_atTop (2*S*200000)] with n h₀ hlarge A B d r t D
    hsum hsum' hband hrn hdn hpar hlin ht hD hroom j M η V
  let W := (2:ℝ)^(-a*n)
  have hW : 0≤W := Real.rpow_nonneg (by norm_num) _
  have hnb : 1≤(n:ℝ) := by exact_mod_cast (by omega : 1≤n)
  have hnum := h₀ A B d r t r D hsum hsum' hband hrn hdn hpar hlin le_rfl ht hD
  have hbad : M*V ≤ 100*(n:ℝ)^3*W := by
    have cmp : (2:ℝ)^(-a₀*n)≤W := Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left ..)) (Nat.cast_nonneg _))
    have hle : M*V ≤ 16*(5122*(2:ℝ)^(-(r:ℤ)))^((2048:ℝ)⁻¹)+(((d+B)/t:ℕ):ℝ)^2*V := by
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
  have hp : ((2:ℝ)^j)⁻¹≤W := by
    rw [← one_div,Part41k.inv_nat_pow (2:ℝ) (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  let D₀ := (A+B+1)/2
  have hrat : (2:ℝ)^(D₀:ℝ)/(2:ℝ)^A≤W := by
    rw [←Real.rpow_natCast (2:ℝ) A,←Real.rpow_sub (by norm_num : (0:ℝ)<2)]
    have h : (r:ℝ)+(D₀:ℝ)≤A := by exact_mod_cast hroom
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) r])
  have hη : η≤8*W := by
    have eq : η=8*((2:ℝ)^(2*(j:ℝ)-(r:ℝ)/2048)) := by
      dsimp only [η]
      rw [show Real.exp (-(Real.log 2)*(r:ℝ)/2048)=(2:ℝ)^(-(r:ℝ)/2048) by
        rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]; congr 1; ring,
        mul_pow,←pow_mul,←Real.rpow_natCast (2:ℝ) (j*2)]
      push_cast
      rw [show 2*(j:ℝ)-(r:ℝ)/2048=(j:ℝ)*2+(-(r:ℝ)/2048) by ring,
        Real.rpow_add (by norm_num : (0:ℝ)<2)]
      ring
    rw [eq]
    have hj : 100000*(j:ℝ)≤r := by exact_mod_cast hjb
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith [Nat.cast_nonneg (α:=ℝ) j])) (by norm_num)
  have hm : (((d+B)/t:ℕ):ℝ)≤2*(n:ℝ) := by
    exact_mod_cast ((Nat.div_le_self (d+B) t).trans (show d+B≤2*n by omega))
  have hM : M≤4*(n:ℝ)^2 := by
    dsimp only [M]
    exact (mul_le_mul hm hm (by positivity) (by positivity)).trans_eq (by ring)
  have hM0 : 0≤M := by dsimp [M];positivity
  have htail : 2*((2:ℝ)^j)⁻¹+2*(2:ℝ)^(D₀:ℝ)/(2:ℝ)^A≤4*W := by
    rw [mul_div_assoc];linarith only [hp,hrat]
  have h₁ := (mul_le_mul_of_nonneg_left htail (by positivity : 0≤4*M)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM (by norm_num : (0:ℝ)≤4)) (by positivity))
  have h₂ := mul_le_mul hη hM hM0 (by positivity)
  have hpow : (n:ℝ)^2≤(n:ℝ)^3 := pow_le_pow_right₀ hnb (by decide)
  have hmon := mul_le_mul_of_nonneg_right hpow hW
  change 4*M*(2*_+2*(2:ℝ)^(D₀:ℝ)/(2:ℝ)^A)+η*M+M*V≤500*(n:ℝ)^3*W
  nlinarith only [h₁,h₂,hbad,hmon,mul_nonneg (pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 3) hW]

end SuperPolyChar2.Part42s
