import SuperPolyChar2.Part54CStripFourier

/-! # Exact affine-box Fourier amplitude and rescaled support -/
namespace SuperPolyChar2.Part54CStripAffine
open Finset
open scoped Classical
noncomputable section

variable {R : Type*} [CommRing R]

def annihilates (S : AddSubgroup R) (ψ : R → ℝ) (k : R) : Prop :=
  ∀ x : S, ψ (k*(x:R))=1

def affineSum (S : AddSubgroup R) [Fintype S] (ψ : R → ℝ) (b h k : R) : ℝ :=
  ∑ x : S, ψ (k*(b+h*(x:R)))

theorem subgroup_sum (S : AddSubgroup R) [Fintype S] (ψ : R → ℝ)
    (add : ∀ x y, ψ (x+y)=ψ x*ψ y) (k : R) :
    (∑ x : S, ψ (k*(x:R))) = if annihilates S ψ k then (Fintype.card S:ℝ) else 0 := by
  by_cases h : annihilates S ψ k
  · rw [ite_eq_left h]
    exact (sum_congr rfl (fun x _ => h x)).trans (by simp)
  · rw [ite_eq_right h]
    have h' : ∃ z : S, ψ (k*(z:R)) ≠ 1 := by
      simpa only [annihilates,not_forall] using h
    obtain ⟨z,hz⟩ := h'
    have reindex : (∑ x : S, ψ (k*((x+z:S):R))) = ∑ x : S, ψ (k*(x:R)) :=
      Fintype.sum_equiv (Equiv.addRight z) _ _ (fun _ => rfl)
    simp only [AddSubgroup.coe_add,mul_add,add,←sum_mul] at reindex
    have E : (∑ x : S, ψ (k*(x:R))) * (ψ (k*(z:R))-1) = 0 := by
      rw [mul_sub,reindex,mul_one,sub_self]
    exact (mul_eq_zero.mp E).resolve_right (sub_ne_zero.mpr hz)

theorem affine_sum (S : AddSubgroup R) [Fintype S] (ψ : R → ℝ)
    (add : ∀ x y, ψ (x+y)=ψ x*ψ y) (b h k : R) :
    affineSum S ψ b h k =
      if annihilates S ψ (k*h) then (Fintype.card S:ℝ)*ψ (k*b) else 0 := by
  unfold affineSum
  simp_rw [mul_add,←mul_assoc,add,←mul_sum]
  rw [subgroup_sum S ψ add]
  split <;> simp [mul_comm]

theorem affine_abs (S : AddSubgroup R) [Fintype S] (ψ : R → ℝ)
    (add : ∀ x y, ψ (x+y)=ψ x*ψ y) (sign : ∀ x, |ψ x|=1) (b h k : R) :
    |affineSum S ψ b h k| =
      if annihilates S ψ (k*h) then (Fintype.card S:ℝ) else 0 := by
  rw [affine_sum S ψ add]
  split <;> simp [abs_mul,sign]

/-- If h is a unit, the affine frequency support is exactly a permutation
of the unscaled dual subgroup. -/
theorem affine_abs_unscale (S : AddSubgroup R) [Fintype S] (ψ : R → ℝ)
    (add : ∀ x y, ψ (x+y)=ψ x*ψ y) (sign : ∀ x, |ψ x|=1) (b k : R) (h : Rˣ) :
    |affineSum S ψ b (h:R) (k*(↑h⁻¹:R))| =
      if annihilates S ψ k then (Fintype.card S:ℝ) else 0 := by
  rw [affine_abs S ψ add sign,mul_assoc,←Units.val_mul,inv_mul_cancel,Units.val_one,mul_one]

variable [Fintype R]

def affineImage (S : AddSubgroup R) [Fintype S] (b : R) (h : Rˣ) : Finset R :=
  (univ : Finset S).image (fun x : S => b+(h:R)*(x:R))

/-- The actual set indicator's Fourier transform is the subgroup sum:
unit scaling and translation do not duplicate any residue. -/
theorem transform_indicator (S : AddSubgroup R) [Fintype S]
    (ψ : R → ℝ) (b k : R) (h : Rˣ) :
    Part54CStripFourier.transform ψ (fun y => if y ∈ affineImage S b h then 1 else 0) k =
      affineSum S ψ b (h:R) k := by
  unfold Part54CStripFourier.transform affineSum
  simp_rw [ite_mul,one_mul,zero_mul]
  rw [←sum_filter]
  have E : (univ : Finset R).filter (fun y => y ∈ affineImage S b h) =
      affineImage S b h := by ext; simp
  rw [E]
  unfold affineImage
  rw [sum_image]
  intro x _ y _ hxy
  apply Subtype.ext
  exact (Units.mul_right_inj h).mp (add_left_cancel hxy)

theorem transform_indicator_abs (S : AddSubgroup R) [Fintype S]
    (ψ : R → ℝ) (add : ∀ x y, ψ (x+y)=ψ x*ψ y) (sign : ∀ x, |ψ x|=1)
    (b k : R) (h : Rˣ) :
    |Part54CStripFourier.transform ψ (fun y => if y ∈ affineImage S b h then 1 else 0) k| =
      if annihilates S ψ (k*(h:R)) then (Fintype.card S:ℝ) else 0 := by
  rw [transform_indicator,affine_abs S ψ add sign]

omit [Fintype R] in
/-- If r denotes h*k modulo c and h is coprime to c, every divisor
of c divides r iff it divides k. In particular simultaneous-divisor rows
are unchanged after independent unit scalings of their two frequencies. -/
theorem divisor_iff_scaled {c h k r d : R}
    (hc : IsCoprime h c) (hd : d ∣ c) (hr : c ∣ r-h*k) :
    d ∣ r ↔ d ∣ k := by
  obtain ⟨p,q,E⟩ := hc
  have H := hd.trans hr
  constructor
  · intro D
    have C : d ∣ p*r - p*(r-h*k) + q*c*k :=
      dvd_add (dvd_sub (dvd_mul_of_dvd_right D _) (dvd_mul_of_dvd_right H _))
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _)
    have F : p*r - p*(r-h*k) + q*c*k=k := by
      calc
        _ = (p*h+q*c)*k := by ring
        _ = k := by rw [E,one_mul]
    rwa [F] at C
  · intro D
    have C := dvd_add H (dvd_mul_of_dvd_right D h)
    simpa only [sub_add_cancel] using C


end
end SuperPolyChar2.Part54CStripAffine
#print axioms SuperPolyChar2.Part54CStripAffine.affine_abs_unscale

#print axioms SuperPolyChar2.Part54CStripAffine.transform_indicator_abs
#print axioms SuperPolyChar2.Part54CStripAffine.divisor_iff_scaled
