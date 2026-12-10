import SuperPolyChar2.Part48dSmallConductor
import SuperPolyChar2.Part48eTotientCofactors
import SuperPolyChar2.Part49c2BonferroniModuli
import SuperPolyChar2.Part47kCharacterTypeI
import SuperPolyChar2.Part47jCharacterWeights

/-! # Signed small-modulus rows and the principal character at the mark

When the marked prime carries the principal local character, the class
modulo the small cofactor stays intact. Its nonunit residues cost no
additional conductor factor. Among terms in that class, divisibility by
the mark costs exactly one further congruence of the full mark degree.
-/
namespace SuperPolyChar2.Part48d2
open Finset Filter Polynomial Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part46f Part46j2 Part47a Part47e Part48d Part48e Part49c
open scoped Classical Topology
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK

omit [CharP K 2] in
private theorem class_eq (n : ℕ) (m h : K[X]) (f : K[X]→ℤ) :
    classSum f n m h 0 = progressionSum n m h f := by
  classical
  unfold classSum progressionSum
  simp only [monics,sum_image (fun a _ b _ eq => Subtype.ext eq),add_zero]
  rw [←sum_filter]
  exact Finset.sum_subtype _ (p:=fun a : MonicDegK K n => m∣a.1-h)
    (fun _ => by simp) (fun a => f a.1)

omit [CharP K 2] in
private theorem small_card (z k l : ℕ) : (smallModuli K z k l).card ≤ qK K^l := by
  classical
  calc _ ≤ (monics K l).card := card_le_card fun d hd => by
           obtain ⟨hm,_,dg,_⟩ := small_modulus_properties hd
           exact mem_image.mpr ⟨⟨d,hm,dg⟩,mem_univ _,rfl⟩
       _ = _ := by simp only [monics,card_image_of_injective _ Subtype.val_injective,
           card_univ,card_monicDegK]

omit [CharP K 2] in
private theorem prime_card (D : ℕ) :
    (monicIrredFinsetK K D).card ≤ qK K^D := by
  classical
  exact (card_filter_le ..).trans (card_image_le.trans_eq (by rw [card_univ,card_monicDegK]))

/-- True signed Bonferroni degree block for total mark-plus-cofactor
degree at most eleven thousandths of n; every shift is allowed. -/
theorem small_marked_block :
    ∀ᶠ n : ℕ in atTop, ∀ z k D l : ℕ, 1000*(D+l) ≤ 11*n → ∀ (h : K[X]) (f : K[X]→ℤ),
      (f=muK ∨ f=lambdaK) →
      |∑ P ∈ monicIrredFinsetK K D, ∑ d ∈ smallModuli K z k l,
        smallSign d * (progressionSum n (P*d) h f:ℝ)| ≤
          (qK K:ℝ)^n*(qK K:ℝ)^(-(n:ℝ)/500) := by
  classical
  filter_upwards [class_cancellation (K:=K) (δ:=13/1000) (by norm_num) (by norm_num)] with n H
  intro z k D l deg h f hf
  let q := (qK K:ℝ)
  let V := q^n*q^(-(13/1000:ℝ)*n)
  have hq := qK_cast_pos (K:=K)
  have v0 : 0≤V := by dsimp [V,q];positivity
  have row P (hp : P ∈ monicIrredFinsetK K D) d (hd : d∈smallModuli K z k l) :
      |smallSign d*(progressionSum n (P*d) h f:ℝ)| ≤ V := by
    rw [abs_mul,smallSign_abs,one_mul,←class_eq]
    exact H _ h ((mem_monicIrredFinsetK_iff.mp hp).1.mul (small_modulus_properties hd).1) f hf
  calc
    _ ≤ ∑ P ∈ monicIrredFinsetK K D, ∑ _d ∈ smallModuli K z k l, V :=
      (abs_sum_le_sum_abs ..).trans (sum_le_sum (fun P hp =>
        (abs_sum_le_sum_abs ..).trans (sum_le_sum (row P hp))))
    _ ≤ q^D*(q^l*V) := by
      simp only [sum_const,nsmul_eq_mul]
      exact mul_le_mul (by dsimp only [q];exact_mod_cast prime_card (K:=K) D)
        (mul_le_mul_of_nonneg_right (by dsimp only [q];exact_mod_cast small_card (K:=K) z k l) v0)
        (by positivity) (by dsimp [q];positivity)
    _ ≤ _ := by
      change q^D*(q^l*(q^n*q^(-(13/1000:ℝ)*n))) ≤ q^n*q^(-(n:ℝ)/500)
      rw [←mul_assoc,←pow_add,mul_left_comm,←Real.rpow_natCast q (D+l),←Real.rpow_add hq]
      have dm : 1000*((D:ℝ)+l) ≤ 11*n := by exact_mod_cast deg
      apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
        (by linarith [qK_cast_ge_two (K:=K)]) ?_) (by positivity)
      push_cast;linarith

omit [CharP K 2] in
/-- Count the eliminated terms before taking absolute values. Multiplication
by P identifies them with one ordinary progression in degree n-D. -/
theorem prime_and_class_count {P d h : K[X]} {n : ℕ} (hp : P.Monic) (hd : d.Monic)
    (cop : IsCoprime d P) (fit : P.natDegree+d.natDegree≤n) :
    ((monics K n).filter fun F => P∣F ∧ d∣F-h).card =
      qK K^(n-P.natDegree-d.natDegree) := by
  classical
  let layer := (univ : Finset (MonicDegK K (n-P.natDegree))).filter
    (fun G => d∣P*G.1 + -h)
  have eqn : ((monics K n).filter fun F => P∣F ∧ d∣F-h)=layer.image (fun G => P*G.1) := by
    ext F
    constructor
    · intro H
      obtain ⟨mf,⟨G,rfl⟩,mark⟩ := mem_filter.mp H
      obtain ⟨a,_,ea⟩ := mem_image.mp mf
      have mon := ea ▸ a.2.1
      have deg := ea ▸ a.2.2
      have mg := hp.of_mul_monic_left mon
      rw [hp.natDegree_mul mg] at deg
      exact mem_image.mpr ⟨⟨G,mg,by omega⟩,mem_filter.mpr ⟨mem_univ _,by
        simpa only [sub_eq_add_neg] using mark⟩,rfl⟩
    · intro H
      obtain ⟨G,hG,rfl⟩ := mem_image.mp H
      apply mem_filter.mpr
      refine ⟨mem_image.mpr ⟨⟨P*G.1,hp.mul G.2.1,?_⟩,mem_univ _,rfl⟩,dvd_mul_right _ _,?_⟩
      · rw [hp.natDegree_mul G.2.1,G.2.2];omega
      · simpa only [sub_eq_add_neg] using (mem_filter.mp hG).2
  rw [eqn,card_image_of_injective _ (fun _ _ e => Subtype.ext (mul_left_cancel₀ hp.ne_zero e))]
  exact Part34.card_monicDegK_ap_dvd_eq hd cop (by omega)

/-- The principal character at the large prime, before its totient
normalization. All local characters on the cofactor have been summed back
to the progression itself; the shift may be a nonunit modulo d. -/
noncomputable def principalRow (f : K[X]→ℤ) (n : ℕ) (P d h : K[X]) : ℝ :=
  ∑ F ∈ monics K n, if d∣F-h ∧ ¬P∣F then (f F:ℝ) else 0

omit [CharP K 2] in
private theorem principal_row_bound {n : ℕ} {P d h : K[X]} (f : K[X]→ℤ)
    (hf : ∀ x, |f x|≤1) (hp : P.Monic) (hd : d.Monic) (cop : IsCoprime d P)
    (fit : P.natDegree+d.natDegree≤n) {V : ℝ} (classBd : |(classSum f n d h 0:ℝ)|≤V) :
    |principalRow f n P d h| ≤ V+(qK K:ℝ)^(n-P.natDegree-d.natDegree) := by
  classical
  let bad := ∑ F ∈ monics K n, if P∣F ∧ d∣F-h then (f F:ℝ) else 0
  have dec : principalRow f n P d h + bad = (classSum f n d h 0:ℝ) := by
    simp only [principalRow,bad,classSum,Int.cast_sum,Int.cast_ite,Int.cast_zero,add_zero,
      ←sum_add_distrib]
    apply sum_congr rfl
    intro F _
    by_cases a : P∣F <;> by_cases b : d∣F-h <;>simp [a,b]
  have rem : |bad| ≤ (qK K:ℝ)^(n-P.natDegree-d.natDegree) := by
    apply (abs_sum_le_sum_abs ..).trans
    calc _ ≤ ∑ F ∈ monics K n, if P∣F ∧ d∣F-h then (1:ℝ) else 0 :=
               sum_le_sum fun F _ => by split_ifs <;> first | exact_mod_cast hf F | simp
         _ = _ := by rw [sum_boole,prime_and_class_count hp hd cop fit];push_cast;rfl
  rw [show principalRow f n P d h=(classSum f n d h 0:ℝ)-bad by linarith only [dec]]
  exact (abs_sub ..).trans (add_le_add classBd rem)

omit [CharP K 2] in
private theorem small_coprime {z k l D : ℕ} (hz : 0<z) (mark : z≤D)
    {P d : K[X]} (hp : P∈monicIrredFinsetK K D) (hd : d∈smallModuli K z k l) :
    IsCoprime d P := by
  obtain ⟨mp,ip,dp⟩ := mem_monicIrredFinsetK_iff.mp hp
  obtain ⟨md,_,_,_,small⟩ := small_modulus_properties hd
  apply IsCoprime.symm
  apply ip.coprime_iff_not_dvd.mpr
  intro div
  have H := small P ((mem_irredSuppK_iff md.ne_zero).mpr ⟨mp,ip,div⟩)
  omega

/-- Finite principal-mark bound, independent of the prime-mark and shift
sharing factors with the small modulus. The cutoff assumption guarantees
that the marked prime and the small modulus are coprime. -/
theorem principal_mark_block :
    ∀ᶠ n : ℕ in atTop, ∀ z k D l : ℕ, 0<z → z≤D → D+l≤n →
      ∀ (h : K[X]) (f : K[X]→ℤ), (f=muK ∨ f=lambdaK) →
      |∑ P ∈ monicIrredFinsetK K D, ∑ d ∈ smallModuli K z k l,
        smallSign d * principalRow f n P d h/(residueUnitCount P:ℝ)| ≤
        (2/(D:ℝ))*((qK K:ℝ)^l*((qK K:ℝ)^n*(qK K:ℝ)^(-(13/1000:ℝ)*n)) +
          (qK K:ℝ)^(n-D)) := by
  classical
  filter_upwards [class_cancellation (K:=K) (δ:=13/1000) (by norm_num) (by norm_num)] with n H
  intro z k D l hz zd fit h f hf
  have absF : ∀ x, |f x|≤1 := by
    rcases hf with rfl|rfl
    · exact abs_muK_le_one
    · exact Part34.abs_lamK_le_one
  let q := (qK K:ℝ)
  let V := q^n*q^(-(13/1000:ℝ)*n)
  have W0 : 0≤ V+q^(n-D-l) := by dsimp [V,q];positivity
  let T := q^l*V+q^(n-D)
  have T0 : 0≤T := by dsimp [T,V,q];positivity
  have pst (P) (hp : P∈monicIrredFinsetK K D) :
      ∑ d ∈ smallModuli K z k l, |smallSign d*principalRow f n P d h/(residueUnitCount P:ℝ)| ≤
        ((residueUnitCount P:ℝ))⁻¹*T := by
    obtain ⟨pm,_,pd⟩ := mem_monicIrredFinsetK_iff.mp hp
    let F := (residueUnitCount P:ℝ)
    have cap (d) (hd : d∈smallModuli K z k l) :
        |smallSign d*principalRow f n P d h/(residueUnitCount P:ℝ)| ≤ F⁻¹*(V+q^(n-D-l)) := by
      obtain ⟨dm,_,dd,_⟩ := small_modulus_properties hd
      have row := principal_row_bound (h:=h) f absF pm dm (small_coprime hz zd hp hd)
        (by omega) (H d h dm f hf)
      rw [abs_div,abs_mul,smallSign_abs,one_mul,
        show |(residueUnitCount P:ℝ)|=(residueUnitCount P:ℝ) from abs_of_nonneg (Nat.cast_nonneg _)]
      rw [pd,dd] at row
      exact (div_le_div_of_nonneg_right row (Nat.cast_nonneg _)).trans_eq (by dsimp [F,V,q];ring)
    apply (sum_le_sum cap).trans
    rw [sum_const,nsmul_eq_mul]
    have ds : ((smallModuli K z k l).card:ℝ)≤q^l := by dsimp only [q];exact_mod_cast small_card (K:=K) z k l
    calc _ ≤ q^l*(F⁻¹*(V+q^(n-D-l))) :=
               mul_le_mul_of_nonneg_right ds (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) W0)
         _ = _ := by
           have eqn : q^l*q^(n-D-l)=q^(n-D) := by rw [←pow_add];congr 1;omega
           dsimp only [T,F];linear_combination (residueUnitCount P:ℝ)⁻¹*eqn
  apply (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun P hp =>
    (abs_sum_le_sum_abs ..).trans (pst P hp))).trans ?_)
  rw [←sum_mul]
  exact mul_le_mul_of_nonneg_right (prime_totient_layer (K:=K) (by omega : 0<D)) T0

open Part47c Part47j Part47k

/-- The principal-at-P Fourier block, for each fixed character of the
small modulus m. The P-divisible terms are charged before any sum over
small conductors. This form also accepts characters inflated by extra
coprimality masks. -/
theorem principal_mark_character_block :
    ∀ᶠ N : ℕ in atTop, ∀ {D : ℕ}, 0<D → D≤N → ∀ {m : K[X]}, m.Monic →
      ∀ ψ : PolynomialCharacter m, ∀ χ : (P : ↥(monicIrredFinsetK K D)) → PolynomialCharacter P.1,
      (∀ P, (χ P).IsPrincipal) → ∀ f : K[X]→ℤ, (f=muK ∨ f=lambdaK) →
      (∑ P : ↥(monicIrredFinsetK K D), ‖weightedCoeff (productCharacter (χ P) ψ) f N‖ /
        (residueUnitCount P.1:ℝ)) ≤ (2/(D:ℝ))*((qK K:ℝ)^m.natDegree *
          ((qK K:ℝ)^N*(qK K:ℝ)^(-(13/1000:ℝ)*N)) + (qK K:ℝ)^(N-D)) := by
  classical
  filter_upwards [periodic_cancellation (K:=K) (δ:=13/1000) (by norm_num) (by norm_num)] with N H
  intro D hD fit m hm ψ χ principal f hf
  have absF : ∀ x, |f x|≤1 := by
    rcases hf with rfl|rfl
    · exact abs_muK_le_one
    · exact Part34.abs_lamK_le_one
  have charBd (G : K[X]) : ‖ψ.value G‖≤1 := by rw [ψ.norm_eq];split_ifs <;>norm_num
  let w (F : MonicDegK K N) := ψ.value F.1*(f F.1:ℂ)
  let V := (qK K:ℝ)^m.natDegree*((qK K:ℝ)^N*(qK K:ℝ)^(-(13/1000:ℝ)*N))
  let bad (P : K[X]) : ℂ := ∑ F : MonicDegK K N, if P∣F.1 then w F else 0
  have oneNorm (F : MonicDegK K N) : ‖w F‖≤1 := by
    change ‖ψ.value F.1*(f F.1:ℂ)‖≤1
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (charBd _)).trans (by exact_mod_cast absF _)
  have main : ‖∑ F,w F‖≤ V := H m hm _ charBd ψ.periodic f hf
  have bound (P : ↥(monicIrredFinsetK K D)) :
      ‖weightedCoeff (productCharacter (χ P) ψ) f N‖ ≤ V+‖bad P.1‖ := by
    have ip := (mem_monicIrredFinsetK_iff.mp P.2).2.1
    have eqn : weightedCoeff (productCharacter (χ P) ψ) f N+bad P.1=∑ F,w F := by
      simp only [weightedCoeff,monics,sum_image (fun a _ b _ he => Subtype.ext he),bad,←sum_add_distrib]
      apply sum_congr rfl
      intro F _
      change (χ P).value F.1*ψ.value F.1*(f F.1:ℂ) +
        (if P.1∣F.1 then w F else 0)=w F
      by_cases dv : P.1∣F.1
      · have notcop : ¬IsCoprime F.1 P.1 := fun cp => ip.coprime_iff_not_dvd.mp cp.symm dv
        have zero : (χ P).value F.1=0 := norm_eq_zero.mp (by rw [(χ P).norm_eq,ite_eq_right notcop])
        simp [dv,zero]
      · have cp := (ip.coprime_iff_not_dvd.mpr dv).symm
        simp [dv,principal P _ cp,w]
    rw [show weightedCoeff (productCharacter (χ P) ψ) f N=(∑ F,w F)-bad P.1 by
      linear_combination eqn]
    exact (norm_sub_le ..).trans (by linarith only [main])
  have err := prime_multiple_error (K:=K) hD fit (fun _ => w) (fun _ => oneNorm)
  have price := prime_totient_layer (K:=K) hD
  have cap := sum_le_sum (s:=univ) (fun (P : ↥(monicIrredFinsetK K D)) _ =>
    div_le_div_of_nonneg_right (bound P) (Nat.cast_nonneg (residueUnitCount P.1) : (0:ℝ)≤_))
  apply cap.trans
  rw [sum_coe_sort (monicIrredFinsetK K D) (fun P => (V+‖bad P‖)/(residueUnitCount P:ℝ))]
  simp only [add_div,sum_add_distrib]
  rw [show (∑ P∈monicIrredFinsetK K D,V/(residueUnitCount P:ℝ)) =
    V*(∑ P∈monicIrredFinsetK K D,(residueUnitCount P:ℝ)⁻¹) by simp only [div_eq_mul_inv,mul_sum]]
  have err' : (∑ P ∈ monicIrredFinsetK K D, ‖bad P‖/(residueUnitCount P:ℝ)) ≤
      (2/(D:ℝ))*(qK K:ℝ)^(N-D) := err
  calc
    _ ≤ V*(2/(D:ℝ)) + (2/(D:ℝ))*(qK K:ℝ)^(N-D) :=
      add_le_add (mul_le_mul_of_nonneg_left price (by dsimp [V];positivity)) err'
    _ = _ := by change V*(2/(D:ℝ))+(2/(D:ℝ))*(qK K:ℝ)^(N-D) = (2/(D:ℝ))*(V+_);ring

end SuperPolyChar2.Part48d2
