import SuperPolyChar2.Part58BExceptionDifferential
import SuperPolyChar2.Part58BExceptionWronskian

/-! # Differences of right cofactors at fixed b,c,P

Subtracting the cross identities gives an exact polynomial equation
before reduction modulo the square. No assumption on P dividing b is needed.
-/
namespace SuperPolyChar2.Part58BExceptionDifferential
open Polynomial Finset Char2Chowla.Part27a1 Part58BExceptionWronskian
open scoped Classical
noncomputable section
attribute [local instance] fintypeDegreeLTK

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
variable {a a₀ b c d d₀ h g B w P : K[X]}

omit [Fintype K] [CharP K 2] in
/-- Bézout determines the step B = b/g. -/
theorem difference_step (hb : b ≠ 0) (hg : g = EuclideanDomain.gcd b c)
    (hB : b = g * B) (ha : a*b+h=c*d) (h₀ : a₀*b+h=c*d₀) :
    B ∣ d - d₀ := by
  have hg0 : g ≠ 0 := left_ne_zero_of_mul (hB ▸ hb : g * B ≠ 0)
  let u := EuclideanDomain.gcdA b c
  let v := EuclideanDomain.gcdB b c
  have hz : g = b*u + c*v := hg.trans (EuclideanDomain.gcd_eq_gcd_ab b c)
  refine ⟨u*(d-d₀) + v*(a-a₀), ?_⟩
  apply mul_left_cancel₀ hg0
  rw [← mul_assoc g B, ← hB, hz]
  linear_combination v * (h₀ - ha)

/-- Exact cross identity after canceling B in the domain. -/
theorem difference_cross (hb : b ≠ 0) (hB : b = g * B)
    (ha : a*b+h=c*d) (h₀ : a₀*b+h=c*d₀) (hw : d - d₀ = B*w) :
    w * W b c - W (g*h) w = -(g * (W d a - W d₀ a₀)) := by
  have hn : B ≠ 0 := right_ne_zero_of_mul (hB ▸ hb : g * B ≠ 0)
  have hd : W (b*d) h - W (b*d₀) h = B * W (g*h) w := by
    rw [← W_sq_mul, W, W, W, CharTwo.sub_eq_add, ← split1K_add]
    congr 1
    rw [hB]
    have hw' : d + d₀ = B*w := by rwa [CharTwo.sub_eq_add] at hw
    linear_combination (g*B*h) * hw'
  apply mul_left_cancel₀ hn
  have he : b * (W d a - W d₀ a₀) + (d-d₀)*W b c = B * W (g*h) w := by
    linear_combination W_balance ha - W_balance h₀ + hd
  rw [hw] at he
  have he' : (g*B) * (W d a - W d₀ a₀) + B*w*W b c = B * W (g*h) w := by
    rwa [← hB]
  linear_combination he'

variable {j : ℕ}

/-- Binary row with fixed left cofactor b, right factor c, and prime P. -/
def squareRow (j : ℕ) (b c h P : K[X]) : Finset K[X] :=
  (layer K true j).filter (fun d => ∃ a, a*b+h=c*d ∧ P^2 ∣ W d a)

/-- One injection per nonempty row. The base solution is included as w=0. -/
theorem row_to_kernel (hb : b ≠ 0) (hh : h ≠ 0) (hdeg : h.natDegree ≤ 2)
    (hg : g = EuclideanDomain.gcd b c) (hB : b = g * B)
    (h₀ : d₀ ∈ squareRow j b c h P) :
    g ∣ h ∧ ∃ r : K[X] → degreeLT K (j - b.natDegree + 2),
      Set.InjOn r ↑(squareRow j b c h P) ∧
      ∀ d ∈ squareRow j b c h P, d - d₀ = B*(r d).val ∧
        P^2 ∣ (r d).val * W b c - W (g*h) (r d).val := by
  obtain ⟨hd₀, a₀, ha₀, hp₀⟩ := mem_filter.mp h₀
  have hgc : g ∣ c := hg.symm ▸ EuclideanDomain.gcd_dvd_right b c
  have hgh : g ∣ h := by
    apply (dvd_add_right (dvd_mul_of_dvd_right (show g ∣ b from ⟨B, hB⟩) a₀)).mp
    rw [ha₀]
    exact dvd_mul_of_dvd_left hgc d₀
  have hgd := (natDegree_le_of_dvd hgh hh).trans hdeg
  have hbn : g*B ≠ 0 := hB ▸ hb
  have hn := right_ne_zero_of_mul hbn
  have hbd : b.natDegree = g.natDegree + B.natDegree := by
    rw [hB, natDegree_mul (left_ne_zero_of_mul hbn) hn]
  have ex : ∀ d ∈ squareRow j b c h P, ∃ r : degreeLT K (j - b.natDegree + 2),
      d - d₀ = B*r.val ∧ P^2 ∣ r.val * W b c - W (g*h) r.val := by
    intro d hd
    obtain ⟨hd, a, ha, hp⟩ := mem_filter.mp hd
    obtain ⟨w, hw⟩ := difference_step hb hg hB ha ha₀
    have hbox : w ∈ degreeLT K (j - b.natDegree + 2) := by
      by_cases hw0 : w = 0
      · rw [hw0]
        exact zero_mem _
      have hlt := diff_mem_low hd hd₀
      rw [hw] at hlt
      have hnat := natDegree_lt_of_mem_degreeLTK hlt (mul_ne_zero hn hw0)
      rw [natDegree_mul hn hw0] at hnat
      exact mem_degreeLTK_of_natDegree_lt (by omega)
    refine ⟨⟨w,hbox⟩, hw, ?_⟩
    change P^2 ∣ w * W b c - W (g*h) w
    rw [difference_cross hb hB ha ha₀ hw]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right (dvd_sub hp hp₀) g)
  choose! r hr hres using ex
  refine ⟨hgh, r, ?_, fun d hd => ⟨hr d hd, hres d hd⟩⟩
  intro d hd e he hde
  exact sub_left_inj.mp (show d - d₀ = e - d₀ by rw [hr d hd, hr e he, hde])

private abbrev polyGcd {F : Type*} [Field F] (b c : F[X]) := EuclideanDomain.gcd b c

private theorem polyGcd_dvd {F : Type*} [Field F] (b c : F[X]) : polyGcd b c ∣ b :=
  EuclideanDomain.gcd_dvd_left b c

local notation "𝔽" => ZMod 2

/-- The actual d-row estimate for a prime of degree larger than the shift. -/
theorem binary_row_bound {b c h P : 𝔽[X]} (hb : b ≠ 0)
    (hh : h ≠ 0) (hdeg : h.natDegree ≤ 2) (hp : Irreducible P)
    (hm : P.Monic) (hl : h.natDegree < P.natDegree) (j : ℕ) :
    let v := j - b.natDegree
    (squareRow j b c h P).card ≤
      if P ∣ W b c then 2 ^ (v - min P.natDegree (v/2) + 3)
      else 2 ^ (v - min v (2*P.natDegree) + v/4 + 5) := by
  let g := polyGcd b c
  obtain ⟨B, hB⟩ := polyGcd_dvd b c
  intro v
  rcases (squareRow j b c h P).eq_empty_or_nonempty with he | ⟨d₀, hd₀⟩
  · rw [he, card_empty]
    exact Nat.zero_le _
  obtain ⟨hg, r, hi, hr⟩ := row_to_kernel hb hh hdeg (g := g) (c := c) (by rfl) hB hd₀
  have hph : ¬ P ∣ h := fun hdiv => hl.not_ge (natDegree_le_of_dvd hdiv hh)
  have hpgh : ¬ P ∣ g*h := fun hdiv =>
    hph (((hp.prime.dvd_or_dvd hdiv).resolve_right hph).trans hg)
  have hgh : (g*h).natDegree ≤ 4 := natDegree_mul_le.trans (by
    have hgd := natDegree_le_of_dvd hg hh
    omega)
  rw [← card_image_of_injOn hi]
  apply binary_cost (v := v) (Q := W b c) hp hm hpgh le_rfl hgh
  intro u hu
  obtain ⟨d, hd, rfl⟩ := mem_image.mp hu
  exact (hr d hd).2


/-- Summing over c pays for P dividing the second Wronskian. The
square part u² of b is unrestricted except for P not dividing u. -/
theorem binary_c_sum {u M h P : 𝔽[X]} {A : ℕ}
    (hu : ¬ P ∣ u) (hM : M.Monic) (hs : Squarefree M) (hA : M.natDegree ≤ A)
    (hh : h ≠ 0) (hdeg : h.natDegree ≤ 2) (hp : Irreducible P)
    (hm : P.Monic) (hl : h.natDegree < P.natDegree) (j : ℕ) :
    let v := j - (u^2*M).natDegree
    ∑ c ∈ layer 𝔽 true A, (squareRow j (u^2*M) c h P).card ≤
      2 ^ (A + (v - min v (2*P.natDegree) + v/4 + 5)) +
      2 ^ (A - min P.natDegree ((A + M.natDegree)/2) +
        (v - min P.natDegree (v/2) + 3)) := by
  intro v
  have hu0 : u ≠ 0 := fun h => hu (by rw [h]; exact dvd_zero _)
  let U := 2 ^ (v - min v (2*P.natDegree) + v/4 + 5)
  let D := 2 ^ (v - min P.natDegree (v/2) + 3)
  let C := layer 𝔽 true A
  have hcount : (C.filter (fun c => P ∣ W M c)).card ≤
      2 ^ (A - min P.natDegree ((A+M.natDegree)/2)) := by
    simpa only [C, add_zero] using W_binary_residue_le hM hs hA hm 0
  have hb := mul_ne_zero (pow_ne_zero 2 hu0) hM.ne_zero
  calc
    _ ≤ ∑ c ∈ C, (U + if P ∣ W M c then D else 0) := by
      apply sum_le_sum
      intro c _
      apply (binary_row_bound (c := c) hb hh hdeg hp hm hl j).trans
      rw [W_sq_mul, hp.prime.dvd_mul, or_iff_right hu]
      split
      · exact Nat.le_add_left _ _
      · exact Nat.le_add_right _ _
    _ = 2^A*U + (C.filter (fun c => P ∣ W M c)).card*D := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
      rw [show C.card = 2^A by simp [C, card_layer, qK]]
    _ ≤ _ := by
      rw [pow_add (2 : ℕ) A, pow_add (2 : ℕ) (A - min P.natDegree ((A+M.natDegree)/2))]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right D hcount) _

/-- The complete prime/square-part indexing set in a fixed degree stratum.
Writing b=u² M with M squarefree costs e bits when deg u=e. -/
def rowIndices (i x e : ℕ) : Finset (𝔽[X] × 𝔽[X] × 𝔽[X]) :=
  (layer 𝔽 true x ×ˢ layer 𝔽 true e ×ˢ layer 𝔽 true (i-2*e)).filter
    (fun p => Irreducible p.1 ∧ ¬ p.1 ∣ p.2.1 ∧ Squarefree p.2.2)

def blockCount (h : 𝔽[X]) (n i j x e : ℕ) : ℕ :=
  ∑ p ∈ rowIndices i x e, ∑ c ∈ layer 𝔽 true (n-j),
    (squareRow j (p.2.1^2 * p.2.2) c h p.1).card

/-- Both exponents of the differentiated-kernel estimate, including the
prime count and the complete nonunit penalty. The two factors on the
right are absolute counts, before normalization by 2^n. -/
theorem binary_block_bound {h : 𝔽[X]} {n i j x e : ℕ}
    (hh : h ≠ 0) (hdeg : h.natDegree ≤ 2) (hl : h.natDegree < x)
    (hij : i ≤ j) (hn : i+j ≤ n) (he : 2*e ≤ i) :
    let v := j-i
    blockCount h n i j x e ≤
      2^(n+x - min v (2*x) + v/4 + 5) +
      2^(n+x - min x ((n-v)/2) - min x (v/2) + 3) := by
  intro v
  let U := n-j + (v - min v (2*x) + v/4 + 5)
  let D := n-j - min x ((n-j + (i-2*e))/2) + (v - min x (v/2) + 3)
  have hcard : (rowIndices i x e).card ≤ 2^(x+e+(i-2*e)) := by
    unfold rowIndices
    apply (card_filter_le _ _).trans
    simp only [card_product, card_layer, show qK 𝔽 = 2 by decide, pow_add, mul_assoc, le_refl]
  have hbound : blockCount h n i j x e ≤ (rowIndices i x e).card * (2^U + 2^D) := by
    rw [← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    rintro ⟨P,u,M⟩ hp
    obtain ⟨hmem, hir, hpu, hsf⟩ := mem_filter.mp hp
    obtain ⟨hP, huM⟩ := mem_product.mp hmem
    obtain ⟨hu, hM⟩ := mem_product.mp huM
    obtain ⟨hpm, hpx⟩ := mem_top.mp hP
    obtain ⟨hum, hue⟩ := mem_top.mp hu
    obtain ⟨hmm, hmi⟩ := mem_top.mp hM
    have hb : (u^2 * M).natDegree = i := by
      rw [natDegree_mul (pow_ne_zero _ hum.ne_zero) hmm.ne_zero, hum.natDegree_pow, hue, hmi]
      omega
    have hbnd := binary_c_sum (A := n-j) hpu hmm hsf (by omega) hh hdeg hir hpm (by omega) j
    simpa only [hb,hmi,hpx,U,D,v] using hbnd
  apply (hbound.trans (Nat.mul_le_mul_right _ hcard)).trans
  rw [mul_add, ← pow_add, ← pow_add]
  apply Nat.add_le_add
  · apply Nat.pow_le_pow_right (by decide)
    unfold U v
    omega
  · apply Nat.pow_le_pow_right (by decide)
    unfold D v
    omega

#print axioms binary_block_bound

#print axioms binary_c_sum
#print axioms difference_cross
#print axioms row_to_kernel
#print axioms binary_row_bound
end
end SuperPolyChar2.Part58BExceptionDifferential
