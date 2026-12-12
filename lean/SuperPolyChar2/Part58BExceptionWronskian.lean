import SuperPolyChar2.Part33aSelberg1DApModQ

/-!
# Part 58B: the Wronskian distribution in characteristic two

For squarefree monic M of degree t and A ≥ t we count every fibre exactly,
including A=t, both parities of A+t and the zero polynomial. All results
hold over every finite field of characteristic two. The map is additive
(in general Frobenius-semilinear), and hence binary-linear.
-/

namespace SuperPolyChar2.Part58BExceptionWronskian

open Polynomial Finset Char2Chowla.Part27a1 SuperPolyChar2.Part33a
open scoped Classical
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK

noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- W(M,f) is the square root of the derivative of Mf. -/
def W (M f : K[X]) : K[X] := split1K (M * f)

theorem W_sq (M f : K[X]) : W M f ^ 2 = derivative (M * f) :=
  (derivative_eq_split1K_sq _).symm

theorem W_add (M f g : K[X]) : W M (f + g) = W M f + W M g := by
  simp only [W, mul_add, split1K_add]

theorem W_sq_mul (g M f : K[X]) : W (g ^ 2 * M) f = g * W M f := by
  unfold W
  rw [mul_assoc, frobenius_split_exists_K (M * f), mul_add, ← mul_pow,
    ← mul_assoc (g ^ 2) X, mul_comm (g ^ 2) X, mul_assoc, ← mul_pow, split1K_frob]
  rw [split1K_frob]

theorem W_kernel {M f : K[X]} (hs : Squarefree M) :
    W M f = 0 ↔ ∃ z : K[X], f = M * z ^ 2 := by
  constructor
  · intro h
    have hsq := frobenius_split_exists_K (M * f)
    unfold W at h
    rw [h, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at hsq
    have hd : M ∣ (split0K (M * f)) ^ 2 := ⟨f, hsq.symm⟩
    obtain ⟨z, hz⟩ := (hs.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp hd
    refine ⟨z, mul_left_cancel₀ hs.ne_zero ?_⟩
    rw [hsq, hz]; ring
  · rintro ⟨z, rfl⟩
    rw [W, ← mul_assoc, ← sq, ← mul_pow]
    simpa using (split1K_frob (M * z) 0)


theorem W_C_mul (M f : K[X]) (c : K) :
    W M (C c * f) = C (sqrtK c) * W M f := by
  rw [W, mul_left_comm, split1K_C_mul, W]

/-- The kernel on the difference space, with its exact degree cutoff.
Membership in degreeLT handles the zero vector even for A = deg M. -/
theorem W_kernel_degreeLT {M f : K[X]} {A : ℕ} (hs : Squarefree M)
    (hf : f ∈ degreeLT K A) :
    W M f = 0 ↔ ∃ z : degreeLT K (A - (A + M.natDegree) / 2), f = M * z.val ^ 2 := by
  rw [W_kernel hs]
  constructor
  · rintro ⟨z, rfl⟩
    by_cases hz : z = 0
    · exact ⟨⟨z, hz.symm ▸ (degreeLT K _).zero_mem⟩, rfl⟩
    have h := natDegree_lt_of_mem_degreeLTK hf (mul_ne_zero hs.ne_zero (pow_ne_zero 2 hz))
    rw [natDegree_mul hs.ne_zero (pow_ne_zero 2 hz), natDegree_pow] at h
    exact ⟨⟨z, mem_degreeLTK_of_natDegree_lt (by omega)⟩, rfl⟩
  · rintro ⟨z, h⟩
    exact ⟨z.val, h⟩

/-- False: degree < A; true: monic degree A. -/
def layer (K : Type*) [Field K] [Fintype K] (top : Bool) (A : ℕ) : Finset K[X] :=
  if top then
    (univ : Finset (MonicDegK K A)).map ⟨Subtype.val, Subtype.val_injective⟩
  else
    (univ : Finset (degreeLT K A)).map ⟨Subtype.val, Subtype.val_injective⟩

omit [CharP K 2] in
theorem mem_low {A : ℕ} {f : K[X]} : f ∈ layer K false A ↔ f ∈ degreeLT K A := by
  simp [layer]

omit [CharP K 2] in
theorem mem_top {A : ℕ} {f : K[X]} :
    f ∈ layer K true A ↔ f.Monic ∧ f.natDegree = A := by
  simp [layer, MonicDegK]

omit [CharP K 2] in
theorem card_layer (b : Bool) (A : ℕ) : (layer K b A).card = qK K ^ A := by
  cases b <;> simp [layer, card_monicDegK, card_degreeLTK]

omit [CharP K 2] in
theorem diff_mem_low {A : ℕ} {b : Bool} {f g : K[X]}
    (hf : f ∈ layer K b A) (hg : g ∈ layer K b A) :
    f - g ∈ degreeLT K A := by
  cases b with
  | false => exact (degreeLT K A).sub_mem (mem_low.mp hf) (mem_low.mp hg)
  | true =>
    obtain ⟨hm, hd⟩ := mem_top.mp hf
    obtain ⟨hn, he⟩ := mem_top.mp hg
    rw [mem_degreeLT, degree_lt_iff_coeff_zero]
    intro j hj
    rw [coeff_sub]
    rcases eq_or_lt_of_le hj with rfl | hl
    · have h := hm.coeff_natDegree
      have h' := hn.coeff_natDegree
      rw [hd] at h
      rw [he] at h'
      rw [h, h', sub_self]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < j),
        coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < j), sub_zero]

/-- The output keeps the leading one exactly in odd total degree. -/
def outputTop (b : Bool) (N : ℕ) : Bool := b && decide (N % 2 = 1)

private theorem split_low {F : K[X]} {k : ℕ}
    (h : ∀ j : ℕ, k ≤ j → F.natDegree < 2 * j + 1) :
    split1K F ∈ layer K false k := by
  rw [mem_low, mem_degreeLT, degree_lt_iff_coeff_zero]
  intro j hj
  rw [coeff_split1K, coeff_eq_zero_of_natDegree_lt (h j hj), map_zero]

theorem W_mem {M f : K[X]} {A : ℕ} {b : Bool} (hm : M.Monic)
    (hf : f ∈ layer K b A) :
    W M f ∈ layer K (outputTop b (A + M.natDegree)) ((A + M.natDegree) / 2) := by
  unfold W
  cases b with
  | false =>
    by_cases hf0 : f = 0
    · rw [hf0, mul_zero, split1K_zero]
      exact mem_low.mpr (degreeLT K _).zero_mem
    have ha := natDegree_lt_of_mem_degreeLTK (mem_low.mp hf) hf0
    apply split_low
    intro j hj
    rw [natDegree_mul hm.ne_zero hf0]
    omega
  | true =>
    obtain ⟨hfm, hfd⟩ := mem_top.mp hf
    have hd := hm.natDegree_mul hfm
    rw [hfd] at hd
    by_cases hp : (A + M.natDegree) % 2 = 1
    · simp only [outputTop, hp, decide_true, Bool.and_self, mem_top]
      let k := (A + M.natDegree) / 2
      have hl : (split1K (M * f)).coeff k = 1 := by
        rw [coeff_split1K, show 2 * k + 1 = (M * f).natDegree by unfold k; omega,
          (hm.mul hfm).coeff_natDegree, map_one]
      have hu : (split1K (M * f)).natDegree ≤ k := by
        apply natDegree_le_iff_coeff_eq_zero.mpr
        intro j hj
        rw [coeff_split1K, coeff_eq_zero_of_natDegree_lt (by unfold k at hj; omega), map_zero]
      refine ⟨monic_of_natDegree_le_of_coeff_eq_one k hu hl, hu.antisymm ?_⟩
      exact le_natDegree_of_ne_zero (hl ▸ one_ne_zero)
    · simp only [outputTop, hp, decide_false, Bool.and_false]
      apply split_low
      intro j hj
      omega


theorem W_fibre_le {M : K[X]} (hs : Squarefree M) (A : ℕ) (b : Bool) (y : K[X]) :
    ((layer K b A).filter (fun f => W M f = y)).card ≤ qK K ^ (A - (A + M.natDegree) / 2) := by
  let F := (layer K b A).filter (fun f => W M f = y)
  by_cases hF : F.Nonempty
  · obtain ⟨g, hg⟩ := hF
    obtain ⟨hg', hgy⟩ := mem_filter.mp hg
    let Z := degreeLT K (A - (A + M.natDegree) / 2)
    have hsub : F ⊆ (univ : Finset Z).image (fun z => g + M * z.val ^ 2) := by
      intro f hf
      obtain ⟨hf', hfy⟩ := mem_filter.mp hf
      have hw : W M (f - g) = 0 := by
        rw [sub_eq_add_polyK, W_add, hfy, hgy, add_self_polyK]
      obtain ⟨z, hz⟩ := (W_kernel_degreeLT hs (diff_mem_low hf' hg')).mp hw
      exact mem_image.mpr ⟨z, mem_univ _, by rw [← hz]; ring⟩
    exact (card_le_card hsub).trans (card_image_le.trans (by
      rw [card_univ]; exact (card_degreeLTK _).le))
  · change F.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp hF, card_empty]
    exact Nat.zero_le _

/-- Uniformity on the whole target layer. This includes rank floor((A+t)/2)
on differences and the exact affine image for monic inputs. -/
theorem W_fibre_card {M : K[X]} {A : ℕ} (hm : M.Monic) (hs : Squarefree M)
    (ha : M.natDegree ≤ A) (b : Bool) {y : K[X]}
    (hy : y ∈ layer K (outputTop b (A + M.natDegree)) ((A + M.natDegree) / 2)) :
    ((layer K b A).filter (fun f => W M f = y)).card = qK K ^ (A - (A + M.natDegree) / 2) := by
  let k := (A + M.natDegree) / 2
  let S := layer K b A
  let T := layer K (outputTop b (A + M.natDegree)) k
  have hmap : ∀ f ∈ S, W M f ∈ T := fun _ hf => W_mem hm hf
  have hle : ∀ w ∈ T, (S.filter (fun f => W M f = w)).card ≤ qK K ^ (A - k) :=
    fun w _ => W_fibre_le hs A b w
  refine (sum_eq_sum_iff_of_le hle).mp ?_ y hy
  rw [← card_eq_sum_card_fiberwise hmap, sum_const, smul_eq_mul]
  unfold S T
  rw [card_layer, card_layer, ← pow_add, Nat.add_sub_of_le (by unfold k; omega : k ≤ A)]

/-- Exact lifting of an arbitrary event on W to the original layer. -/
theorem W_event_card {M : K[X]} {A : ℕ} (hm : M.Monic) (hs : Squarefree M)
    (ha : M.natDegree ≤ A) (b : Bool) (P : K[X] → Prop) [DecidablePred P] :
    ((layer K b A).filter (fun f => P (W M f))).card =
      ((layer K (outputTop b (A + M.natDegree)) ((A + M.natDegree) / 2)).filter P).card *
        qK K ^ (A - (A + M.natDegree) / 2) := by
  let T := layer K (outputTop b (A + M.natDegree)) ((A + M.natDegree) / 2)
  let S := (layer K b A).filter (fun f => P (W M f))
  have hmap : ∀ f ∈ S, W M f ∈ T.filter P := by
    intro f hf
    obtain ⟨hf, hp⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨W_mem hm hf, hp⟩
  change S.card = (T.filter P).card * _
  rw [card_eq_sum_card_fiberwise hmap, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun w hw => ?_
  obtain ⟨hw', hp⟩ := mem_filter.mp hw
  rw [← W_fibre_card hm hs ha b hw']
  congr 1
  ext f
  simp only [S, mem_filter]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.symm ▸ hp⟩, h.2⟩⟩

omit [CharP K 2] in
theorem layer_residue_le {U : K[X]} (hu : U.Monic) (C : K[X]) (b : Bool) (k : ℕ) :
    ((layer K b k).filter (fun y => U ∣ y + C)).card ≤ qK K ^ (k - U.natDegree) := by
  have hc : IsCoprime (1 : K[X]) U := isCoprime_one_left
  cases b with
  | false =>
    simp only [layer, Bool.false_eq_true, ite_false, filter_map, card_map]
    by_cases h : U.natDegree ≤ k
    · simpa [Function.comp] using (card_degreeLTK_ap_dvd (C := C) hu hc h).le
    · simpa [Function.comp, Nat.sub_eq_zero_of_le (le_of_not_ge h)] using
        card_degreeLTK_ap_dvd_le_one (C := C) hu hc (le_of_not_ge h)
  | true =>
    simp only [layer, ite_true, filter_map, card_map]
    by_cases h : U.natDegree ≤ k
    · simpa [Function.comp] using (card_monicDegK_ap_dvd (C := C) hu hc h).le
    · simpa [Function.comp, Nat.sub_eq_zero_of_le (le_of_not_ge h)] using
        card_monicDegK_ap_dvd_le_one (C := C) hu hc (le_of_not_ge h)

/-- A prescribed residue costs at least min(deg U,k) field coordinates. -/
theorem W_residue_le {M U : K[X]} {A : ℕ} (hm : M.Monic) (hs : Squarefree M)
    (ha : M.natDegree ≤ A) (hu : U.Monic) (b : Bool) (C : K[X]) :
    ((layer K b A).filter (fun f => U ∣ W M f + C)).card ≤
      qK K ^ (A - min U.natDegree ((A + M.natDegree) / 2)) := by
  rw [W_event_card hm hs ha b (fun y => U ∣ y + C)]
  refine (Nat.mul_le_mul_right _ (layer_residue_le hu C _ _)).trans ?_
  rw [← pow_add]
  exact le_of_eq (congrArg ((qK K) ^ ·) (by omega))

/-- Exact image, not merely an upper bound on the number of outputs. -/
theorem W_image {M : K[X]} {A : ℕ} (hm : M.Monic) (hs : Squarefree M)
    (ha : M.natDegree ≤ A) (b : Bool) :
    (layer K b A).image (W M) =
      layer K (outputTop b (A + M.natDegree)) ((A + M.natDegree) / 2) := by
  ext y
  constructor
  · intro hy
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hy
    exact W_mem hm hf
  · intro hy
    have hp : 0 < ((layer K b A).filter (fun f => W M f = y)).card := by
      rw [W_fibre_card hm hs ha b hy]
      exact pow_pos qK_pos _
    obtain ⟨f, hf⟩ := card_pos.mp hp
    exact mem_image.mpr ⟨f, mem_filter.mp hf⟩

theorem W_surj_low {M : K[X]} {A : ℕ} (hm : M.Monic) (hs : Squarefree M)
    (ha : M.natDegree ≤ A) {y : K[X]} (hy : y ∈ degreeLT K ((A + M.natDegree) / 2)) :
    ∃ f ∈ degreeLT K A, W M f = y := by
  have hi : y ∈ (layer K false A).image (W M) := by
    rw [W_image hm hs ha false]
    exact mem_low.mpr hy
  obtain ⟨f, hf, h⟩ := mem_image.mp hi
  exact ⟨f, mem_low.mp hf, h⟩

/-- Variation in the common parameter of a progression. -/
theorem W_progression (d a u : K[X]) :
    W d (a + d * u) = W d a + d * split1K u := by
  have h := W_sq_mul d 1 u
  simp only [W, mul_one, one_mul] at h
  rw [W_add, W, W, ← mul_assoc, ← sq, h]

/-- Coupling of the two Wronskians on the shifted product locus. -/
theorem W_balance {a b c d h : K[X]} (he : a * b + h = c * d) :
    b * W d a + d * W b c = W (b * d) h := by
  have ht : h = a * b + c * d := by
    rw [← he, ← add_assoc, add_self_polyK, zero_add]
  rw [← W_sq_mul, ← W_sq_mul, W, W, W, ← split1K_add, ht]
  congr 1
  ring

section Binary

local notation "𝔽" => ZMod 2

/-- The binary linear map on differences underlying the monic affine map. -/
def WLinear {M : 𝔽[X]} (hm : M.Monic) (A : ℕ) :
    degreeLT 𝔽 A →ₗ[𝔽] degreeLT 𝔽 ((A + M.natDegree) / 2) where
  toFun f := ⟨W M f.val, mem_low.mp (W_mem hm (mem_low.mpr f.property))⟩
  map_add' f g := Subtype.ext (W_add _ _ _)
  map_smul' c f := by
    apply Subtype.ext
    change W M (c • f.val) = c • W M f.val
    rcases (by decide : ∀ x : 𝔽, x = 0 ∨ x = 1) c with rfl | rfl <;> simp [W]

theorem WLinear_surjective {M : 𝔽[X]} {A : ℕ} (hm : M.Monic) (hs : Squarefree M)
    (ha : M.natDegree ≤ A) : Function.Surjective (WLinear hm A) := by
  intro y
  obtain ⟨f, hf, h⟩ := W_surj_low hm hs ha y.property
  exact ⟨⟨f, hf⟩, Subtype.ext h⟩

theorem WLinear_rank {M : 𝔽[X]} {A : ℕ} (hm : M.Monic) (hs : Squarefree M)
    (ha : M.natDegree ≤ A) :
    Module.finrank 𝔽 (LinearMap.range (WLinear hm A)) = (A + M.natDegree) / 2 := by
  rw [LinearMap.range_eq_top.mpr (WLinear_surjective hm hs ha), finrank_top,
    (degreeLTEquiv 𝔽 _).finrank_eq, Module.finrank_pi, Fintype.card_fin]

theorem W_binary_residue_le {M U : 𝔽[X]} {A : ℕ} (hm : M.Monic) (hs : Squarefree M)
    (ha : M.natDegree ≤ A) (hu : U.Monic) (C : 𝔽[X]) :
    ((layer 𝔽 true A).filter (fun f => U ∣ W M f + C)).card ≤
      2 ^ (A - min U.natDegree ((A + M.natDegree) / 2)) := by
  simpa [qK, ZMod.card] using W_residue_le hm hs ha hu true C

end Binary
end
end SuperPolyChar2.Part58BExceptionWronskian
