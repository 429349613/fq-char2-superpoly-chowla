import SuperPolyChar2.Part49a2SieveSeparation

/-! # Fractional prime transfer for real weights of bounded size -/
namespace SuperPolyChar2.Part52RealFractionalSieve
open Polynomial Finset UniqueFactorizationMonoid
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part46a Part46f Part46g Part46h1 Part49a
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]

noncomputable def roughRow (w : K[X]→ℝ) (n z : ℕ) : ℝ :=
  ∑ F∈monics K n, (roughIndicator z F:ℝ)*w F

noncomputable def markedRow (w : K[X]→ℝ) (n u z y : ℕ) : ℝ :=
  ∑ k∈Icc z y,∑ P∈monicIrredFinsetK K k,roughRow (fun F => w (P*F)) (n-k) u

noncomputable def sieveRow (w : K[X]→ℝ) (n z y : ℕ) : ℝ :=
  ∑ F∈monics K n, (weight z y F:ℝ)*w F

omit [Fintype K] in
private theorem band_mul_quot {z y : ℕ} {F P : K[X]} (fm : F.Monic) (hP : P∈band z y F) :
    P*(F/P)=F := by
  obtain ⟨hi,_,b,he⟩ := (Polynomial.mem_normalizedFactors_iff fm.ne_zero).mp
    (Multiset.mem_toFinset.mp (mem_filter.mp hP).1)
  rw [he,mul_div_cancel_left₀ b hi.ne_zero]

theorem sieve_split (w : K[X]→ℝ) {n z y : ℕ} (hy : y≤n) :
    sieveRow w n z y=roughRow w n z-markedRow w n z z y := by
  unfold sieveRow markedRow roughRow
  rw [←marked_swap (fun P F => (roughIndicator z F:ℝ)*w (P*F)) hy,←sum_sub_distrib]
  apply sum_congr rfl
  intro F hF
  rw [weight_eq_difference (mem_monic_layer.mp hF).1.ne_zero,Int.cast_sub,sub_mul]
  congr 1
  have E : (((band z y F).filter (fun P => Rough z (F/P))).card:ℝ)*w F =
      ∑ _P∈(band z y F).filter (fun P => Rough z (F/P)),w F := by simp [nsmul_eq_mul]
  norm_cast
  rw [E,sum_filter]
  apply sum_congr rfl
  intro P hp
  rw [band_mul_quot (mem_monic_layer.mp hF).1 hp]
  unfold roughIndicator
  split_ifs <;> simp [mul_comm]

variable [CharP K 2]

/-- The real fractional least-factor step is homogeneous in its weight.
The bound is therefore available for the large upper sieve envelope. -/
theorem rough_row_replacement (w : K[X]→ℝ) {M : ℝ} (Mp : 0<M)
    (wM : ∀ F, |w F|≤M) {n u z : ℕ} (uz : u≤z) (zn : z≤n) :
    |roughRow w n u-roughRow w n z-∑ d∈Ico u z,weightedPrimeSum w n d| ≤
      M*((qK K:ℝ)^n*squareTail K u) := by
  let v (F : K[X]) := w F/M
  have v1 (F : K[X]) : |v F|≤1 := by
    unfold v
    rw [abs_div,abs_of_pos Mp]
    exact (div_le_one Mp).mpr (wM F)
  have H := weighted_rough_levels v v1 uz zn
  let A (w : K[X]→ℝ) :=
    (∑ F∈monics K n, (((roughIndicator u F:ℝ)-roughIndicator z F)*w F))-
      ∑ d∈Ico u z,weightedPrimeSum w n d
  have E : A w=M*A v := by
    unfold A weightedPrimeSum v
    simp only [mul_sub,mul_sum]
    congr 1
    · exact sum_congr rfl (fun F _ => by field_simp [Mp.ne'])
    · apply sum_congr rfl
      intro d _
      apply sum_congr rfl
      intro P _
      exact sum_congr rfl (fun F _ => by field_simp [Mp.ne'])
  have eq : roughRow w n u-roughRow w n z-∑ d∈Ico u z,weightedPrimeSum w n d=A w := by
    simp only [roughRow,A,sub_mul,sum_sub_distrib]
  rw [eq,E,abs_mul,abs_of_pos Mp]
  exact mul_le_mul_of_nonneg_left H Mp.le

noncomputable def markedShort (w : K[X]→ℝ) (n u z y : ℕ) : ℝ :=
  ∑ k∈Icc z y,∑ P∈monicIrredFinsetK K k,
    ∑ d∈Ico u z,weightedPrimeSum (fun F => w (P*F)) (n-k) d

/-- Real four-term sieve separation, with a harmless factor for the
number of long-mark degrees. The error comes only from large square
ties. -/
theorem real_fractional_sieve (w : K[X]→ℝ) {M : ℝ} (Mp : 0<M)
    (wM : ∀ F, |w F|≤M) {n u z y : ℕ} (uz : u≤z) (hz : 0<z) (fit : z+y≤n) :
    |sieveRow w n z y -
      (roughRow w n u-markedRow w n u z y-
        ∑ d∈Ico u z,weightedPrimeSum w n d+markedShort w n u z y)| ≤
    (1+((Icc z y).card:ℝ))*(M*((qK K:ℝ)^n*squareTail K u)) := by
  let q : ℝ := qK K
  have qp : 0<q := qK_cast_pos
  have q1 : 1<q := by dsimp [q]; linarith [qK_cast_ge_two (K:=K)]
  have tail0 : 0≤squareTail K u := by
    unfold squareTail
    exact div_nonneg (by positivity) (sub_nonneg.mpr ((inv_lt_one₀ qp).mpr q1).le)
  let E (k : ℕ) (P : K[X]) :=
    roughRow (fun F => w (P*F)) (n-k) u-roughRow (fun F => w (P*F)) (n-k) z-
      ∑ d∈Ico u z,weightedPrimeSum (fun F => w (P*F)) (n-k) d
  have marked : |∑ k∈Icc z y,∑ P∈monicIrredFinsetK K k,E k P| ≤
      ((Icc z y).card:ℝ)*(M*(q^n*squareTail K u)) := by
    apply (abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ _k∈Icc z y,M*(q^n*squareTail K u) := by
        apply sum_le_sum
        intro k hk
        have klo := (mem_Icc.mp hk).1
        have khi := (mem_Icc.mp hk).2
        have kn : k≤n := by omega
        have kpos : 0<k := by omega
        have I0 : 0≤(Iq K k:ℝ) := by positivity
        have C : (Iq K k:ℝ)≤q^k := by
          have cc : (k:ℝ)*(Iq K k:ℝ)≤q^k := by
            dsimp [q]; exact_mod_cast Iq_upper_bound (K:=K) kpos
          have b : (Iq K k:ℝ)≤(k:ℝ)*(Iq K k:ℝ) := by
            simpa only [one_mul] using
              mul_le_mul_of_nonneg_right (show (1:ℝ)≤k by exact_mod_cast kpos) I0
          exact b.trans cc
        apply (abs_sum_le_sum_abs ..).trans
        calc
          _ ≤ ∑ _P∈monicIrredFinsetK K k,M*(q^(n-k)*squareTail K u) := by
            apply sum_le_sum
            intro P _
            exact rough_row_replacement (fun F => w (P*F)) Mp (fun F => wM (P*F)) uz (by omega)
          _ = (Iq K k:ℝ)*(M*(q^(n-k)*squareTail K u)) := by simp [Iq,nsmul_eq_mul]
          _ ≤ q^k*(M*(q^(n-k)*squareTail K u)) :=
            mul_le_mul_of_nonneg_right C (mul_nonneg Mp.le (mul_nonneg (pow_nonneg qp.le _) tail0))
          _ = _ := by rw [show q^n=q^k*q^(n-k) by rw [←pow_add,Nat.add_sub_of_le kn]]; ring
      _ = _ := by simp [nsmul_eq_mul]
  have base := rough_row_replacement w Mp wM uz (by omega : z≤n)
  rw [sieve_split w (by omega : y≤n)]
  have m : (∑ k∈Icc z y,∑ P∈monicIrredFinsetK K k,E k P) =
      markedRow w n u z y-markedRow w n z z y-markedShort w n u z y := by
    simp only [E,sum_sub_distrib,markedRow,markedShort]
  rw [m] at marked
  have eq : roughRow w n z-markedRow w n z z y -
      (roughRow w n u-markedRow w n u z y-
        ∑ d∈Ico u z,weightedPrimeSum w n d+markedShort w n u z y) =
      (markedRow w n u z y-markedRow w n z z y-markedShort w n u z y) -
      (roughRow w n u-roughRow w n z-∑ d∈Ico u z,weightedPrimeSum w n d) := by ring
  rw [eq]
  exact (abs_sub ..).trans ((add_le_add marked base).trans_eq (by ring))

omit [CharP K 2] in
/-- The finite prime-to-sieve identity is valid for the actual real
weight, including a rough-sieve envelope and a fixed class indicator. -/
theorem real_prime_reduction (w : K[X]→ℝ) {n z y : ℕ}
    (hz : z≤y) (hy : y<n) (hn : n<3*(y+1)) :
    (∑ P∈monicIrredFinsetK K n,w P) =
      sieveRow w n z y+2*(∑ F∈fullTriprimes K n z y,w F)-
      (∑ F∈Part46d.stripPolynomials K n y,w F)+
      (∑ F∈monics K n,(remainder z y F:ℝ)*w F) := by
  have he : (monics K n).filter Irreducible=monicIrredFinsetK K n := rfl
  have hs : (monics K n).filter (Strip y)=Part46d.stripPolynomials K n y := by
    ext F
    simp only [mem_filter,mem_monic_layer,Part46d.mem_stripPolynomials,and_assoc]
  rw [←he,←hs,fullTriprimes,sieveRow,sum_filter,sum_filter,sum_filter,
    mul_sum,←sum_add_distrib,←sum_sub_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro F hF
  have hdeg := (mem_monic_layer.mp hF).2
  have H := buchstab_pointwise hz (hdeg ▸ hy) (hdeg ▸ hn)
  have J := congrArg (fun t : ℤ => (t:ℝ)) H
  split_ifs at J ⊢ <;> push_cast at J <;> nlinarith only [congrArg (fun t : ℝ => t*w F) J]

end SuperPolyChar2.Part52RealFractionalSieve
#print axioms SuperPolyChar2.Part52RealFractionalSieve.sieve_split
#print axioms SuperPolyChar2.Part52RealFractionalSieve.rough_row_replacement

#print axioms SuperPolyChar2.Part52RealFractionalSieve.real_fractional_sieve

#print axioms SuperPolyChar2.Part52RealFractionalSieve.real_prime_reduction
