import SuperPolyChar2.Part55OrdinaryCalibrationTables
import SuperPolyChar2.Part55OrdinaryRITransitions

/-! # Exact list transfer from the unshifted calibration to h=1 windows -/
namespace SuperPolyChar2.Part55OrdinaryCalibrationWindow
open Finset Polynomial Part47e Char2Chowla.Part27a1
open Part55SwitchProfile Part55SwitchSieveAssembly
open Part55OrdinaryRIWindows Part55OrdinaryRITransitions
open scoped Classical
noncomputable section

/-- Filtering a retained actual label preserves its following suffix,
not merely the degree cohorts of that suffix. -/
theorem after_filter {α : Type*} (f : α→Bool) {p : α} (hp : f p=true) (L : List α) :
    after p (L.filter f)=(after p L).filter f := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    by_cases h : p=a
    · subst a
      simp [after,hp]
    · by_cases t : f a=true
      · simp [after,h,t,ih]
      · have tf : f a=false := Bool.eq_false_iff.mpr t
        simp [after,h,tf,ih]

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

def IsAllWindow (z : ℕ) (L : List K[X]) : Prop :=
  allPlaces K z ⊆ L.toFinset ∧ L.toFinset ⊆ allPlaces K (z+1)

def keep (p : K[X]) : Bool := decide (1<residueUnitCount p)

theorem start_window (z : ℕ) : IsAllWindow z (Part55OrdinaryCalibrationTables.places K z) := by
  constructor
  · intro p hp
    exact List.mem_toFinset.mpr (Part55OrdinaryCalibrationTables.places_mem.mpr (mem_allPlaces.mp hp))
  · intro p hp
    obtain ⟨m,i,d⟩ := Part55OrdinaryCalibrationTables.places_mem.mp (List.mem_toFinset.mp hp)
    exact mem_allPlaces.mpr ⟨m,i,by omega⟩

private theorem mem_shift_one {p : K[X]} {z : ℕ} :
    p ∈ sievePlaces z (1:K[X]) ↔ p ∈ allPlaces K z ∧ keep p=true := by
  rw [sievePlaces_filter,mem_filter,keep,decide_eq_true_eq]
  constructor
  · exact fun h=>⟨h.1,h.2.2⟩
  · rintro ⟨h,k⟩
    exact ⟨h,fun hd => (mem_allPlaces.mp h).2.1.not_isUnit (isUnit_iff_dvd_one.mpr hd), k⟩

theorem filter_window {z : ℕ} {L : List K[X]} (H : IsAllWindow z L) :
    IsEulerWindow (1:K[X]) z (L.filter keep) := by
  constructor
  · intro p hp
    obtain ⟨ha,hk⟩ := mem_shift_one.mp hp
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_toFinset.mp (H.1 ha),hk⟩)
  · intro p hp
    obtain ⟨ha,hk⟩ := List.mem_filter.mp (List.mem_toFinset.mp hp)
    exact mem_shift_one.mpr ⟨H.2 (List.mem_toFinset.mpr ha),hk⟩

theorem tail_window {z : ℕ} {H L : List K[X]} {p : K[X]}
    (is : IsAllWindow z (H++p::L))
    (sort : (H++p::L).Pairwise (fun x y=>y.natDegree≤x.natDegree)) :
    p.natDegree≤z ∧ IsAllWindow p.natDegree L := by
  have pm : p∈allPlaces K (z+1) :=
    is.2 (List.mem_toFinset.mpr (List.mem_append_right H (by simp)))
  have le : p.natDegree≤z := by have d := (mem_allPlaces.mp pm).2.2; omega
  obtain ⟨_,sortL,sortH⟩ := List.pairwise_append.mp sort
  refine ⟨le,?_,?_⟩
  · intro q hq
    obtain ⟨m,i,d⟩ := mem_allPlaces.mp hq
    have zq : q ∈ allPlaces K z := mem_allPlaces.mpr ⟨m,i,d.trans_le le⟩
    have M := List.mem_toFinset.mp (is.1 zq)
    rw [List.mem_append,List.mem_cons] at M
    rcases M with hH | e | hL
    · exact (d.not_ge (sortH q hH p (by simp))).elim
    · subst q
      exact (lt_irrefl _ d).elim
    · exact List.mem_toFinset.mpr hL
  · intro q hq
    have hL := List.mem_toFinset.mp hq
    have Hq := is.2 (List.mem_toFinset.mpr (List.mem_append_right H (List.mem_cons_of_mem p hL)))
    obtain ⟨m,i,_⟩ := mem_allPlaces.mp Hq
    exact mem_allPlaces.mpr ⟨m,i,by have z := (List.pairwise_cons.mp sortL).1 q hL; omega⟩

omit [CharP K 2] in
theorem keep_high {p : K[X]} (pm : p.Monic) (pi : Irreducible p) (high : 2≤p.natDegree) :
    keep p=true := by
  rw [keep,decide_eq_true_eq]
  have E := Part48e.totient_prime_power pm pi (e:=1) (by decide)
  simp only [pow_one,one_mul,Nat.sub_self,pow_zero] at E
  rw [E]
  have q : 2≤qK K := Fintype.one_lt_card
  have B := (Nat.pow_le_pow_left q p.natDegree)
  have C := Nat.pow_le_pow_right (n:=2) (by decide : 0<2) high
  norm_num at C
  omega

/-- Actual high choice is retained; the projected following list has the
correct shifted Euler window even with partial highest-degree cohorts. -/
theorem high_child {z : ℕ} {P : List K[X]} {p : K[X]} (W : IsAllWindow z P)
    (sort : P.Pairwise (fun x y=>y.natDegree≤x.natDegree))
    (hp : p∈P) (high : 2≤p.natDegree) :
    p∈P.filter keep ∧ p.natDegree≤z ∧
      IsAllWindow p.natDegree (after p P) ∧
      IsEulerWindow (1:K[X]) p.natDegree (after p (P.filter keep)) := by
  obtain ⟨m,i,_⟩ := mem_allPlaces.mp (W.2 (List.mem_toFinset.mpr hp))
  have h := keep_high m i high
  obtain ⟨H,E⟩ := after_exists hp
  have S : (H++p::after p P).Pairwise (fun x y=>y.natDegree≤x.natDegree) := E ▸ sort
  have WT : IsAllWindow z (H++p::after p P) := E ▸ W
  obtain ⟨d,t⟩ := tail_window WT S
  refine ⟨List.mem_filter.mpr ⟨hp,h⟩,d,t,?_⟩
  rw [after_filter keep h]
  exact filter_window t

/-- The prefix consumed by a high choice is identical under the
unshifted-to-shifted projection; only the later suffix may change. -/
theorem prefix_preserved {z : ℕ} {H L : List K[X]} {p : K[X]}
    (W : IsAllWindow z (H++p::L))
    (sort : (H++p::L).Pairwise (fun q r=>r.natDegree≤q.natDegree))
    (high : 2≤p.natDegree) :
    (H++p::L).filter keep = H++p::L.filter keep := by
  have Hp := List.pairwise_append.mp sort
  have keep_mem (q : K[X]) (hq : q∈H++p::L) (hq' : 2≤q.natDegree) : keep q=true := by
    obtain ⟨m,i,_⟩ := mem_allPlaces.mp (W.2 (List.mem_toFinset.mpr hq))
    exact keep_high m i hq'
  have kh : H.filter keep=H := by
    apply List.filter_eq_self.mpr
    intro q hq
    exact keep_mem q (List.mem_append_left _ hq) (high.trans (Hp.2.2 q hq p (by simp)))
  have kp : keep p=true := keep_mem p (List.mem_append_right H (by simp)) high
  simp only [List.filter_append,List.filter_cons,kp,ite_eq_left trivial,kh]

omit [CharP K 2] in
theorem density_le_on_retained {p : K[X]} (pm : p.Monic) (pi : Irreducible p)
    (h : keep p=true) : residueRecip p≤localDensity p := by
  rw [keep,decide_eq_true_eq] at h
  have E := Part48e.totient_prime_power pm pi (e:=1) (by decide)
  simp only [pow_one,one_mul,Nat.sub_self,pow_zero] at E
  have Hp : (0:ℝ)<residueUnitCount p := by exact_mod_cast (show 0<residueUnitCount p by omega)
  have H : residueUnitCount p≤qK K^p.natDegree := by rw [E]; exact Nat.sub_le _ _
  exact inv_anti₀ Hp (by exact_mod_cast H)
end
end SuperPolyChar2.Part55OrdinaryCalibrationWindow
#print axioms SuperPolyChar2.Part55OrdinaryCalibrationWindow.high_child

#print axioms SuperPolyChar2.Part55OrdinaryCalibrationWindow.prefix_preserved

