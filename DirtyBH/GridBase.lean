module

public import DirtyBH.Geometry
public import DirtyBH.Model

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Scale

open HC Wire ProbabilityTheory

variable {L : ℕ}

theorem circ_self (i : Fin L) : circ i i = 0 := by simp [circ]

theorem circ_sym (i j : Fin L) : circ i j = circ j i := by
  unfold circ; rw [Nat.add_comm]

set_option maxHeartbeats 800000 in
theorem circ_tri (i j k : Fin L) : circ i k ≤ circ i j + circ j k := by
  dsimp only [circ]
  omega

def offset (i j : Fin L) : ℤ :=
  let z := (j.val:ℤ) - i.val
  if L < 2*z then z - L else if 2*z < -(L:ℤ) then z + L else z

theorem offset_len (i j : Fin L) : (offset i j).natAbs = circ i j := by
  dsimp only [offset,circ]
  split_ifs <;> omega

theorem offset_inj (i : Fin L) : Function.Injective (offset i) := by
  intro j k h
  apply Fin.ext
  dsimp only [offset] at h
  split_ifs at h <;> omega


theorem offset_neg (i j : Fin L) : offset j i = - offset i j := by
  dsimp only [offset]
  split_ifs <;> omega

set_option maxHeartbeats 1600000 in
theorem offset_step (x i j : Fin L) :
    circ x j ≤ (offset x i + offset i j).natAbs := by
  dsimp only [offset,circ]
  split_ifs <;> omega

theorem circ_diff (x i j : Fin L) :
    circ i j ≤ (offset x i - offset x j).natAbs := by
  have h := offset_step i x j
  rw [offset_neg x i] at h
  omega

def disp (x y : Torus L) : Site := (offset x.1 y.1,offset x.2 y.2)

theorem disp_inj (x : Torus L) : Function.Injective (disp x) :=
  fun _ _ h => Prod.ext (offset_inj _ (congrArg Prod.fst h)) (offset_inj _ (congrArg Prod.snd h))

def frame (l : ℕ) := (Finset.Ioo (-(l:ℤ)) (l:ℤ)) ×ˢ (Finset.Ioo (-(l:ℤ)) (l:ℤ))
def spokes : Finset Site := {(1,0),(-1,0),(0,1),(0,-1)}

theorem spokes_spec (z : Site) : z ∈ spokes ↔ z.1.natAbs + z.2.natAbs = 1 := by
  rcases z with ⟨x,y⟩
  simp [spokes]
  omega

theorem frame_mem {l : ℕ} (z : Site) :
    z ∈ frame l ↔ max z.1.natAbs z.2.natAbs < l := by
  simp only [frame,mem_product,mem_Ioo]
  omega

theorem frame_bound (l : ℕ) : (frame l).card ≤ cap l := by
  rw [frame,card_product,Int.card_Ioo]
  have h : ((l:ℤ) - -l - 1).toNat ≤ 2*l := by omega
  exact (Nat.mul_le_mul h h).trans_eq (by unfold cap; ring)

theorem torus_size (i : Torus L) (l : ℕ) : (ball radius i l).card ≤ cap l := by
  refine le_trans (card_le_card_of_injOn (disp i) ?_ (disp_inj i).injOn) (frame_bound l)
  intro j hj
  rw [Finset.mem_coe,frame_mem,disp,offset_len,offset_len]
  exact (mem_ball (x := i) (d := radius) (y := j) (l := l)).mp hj

theorem torus_tri (x y z : Torus L) : radius x z ≤ radius x y + radius y z := by
  have a := circ_tri x.1 y.1 z.1
  have b := circ_tri x.2 y.2 z.2
  unfold radius
  omega

theorem degree {I : Type} [Fintype I] (u : I → Site)
    (hu : Function.Injective u) {t : ℝ} (ht : 0 ≤ t) (f : I → ℝ)
    (hf : ∀ j, f j = if u j ∈ spokes then t else 0) :
    ∑ j, f j ≤ 4*t := by
  have h : (univ.filter fun j => u j ∈ spokes).card ≤ spokes.card :=
    card_le_card_of_injOn u (fun _ hj => (mem_filter.mp hj).2) hu.injOn
  simp_rw [hf]
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  rw [show spokes.card = 4 by decide] at h
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) ht

theorem torus {t : ℝ} (ht : 0 ≤ t) : Layout (radius (L := L)) (bond t) t where
  self x := by simp [radius,circ_self]
  sym x y := by rw [radius,radius,circ_sym x.1,circ_sym x.2]
  tri := torus_tri
  size i l _ := torus_size i l
  nn _ _ := by unfold bond; split; exact ht; exact le_rfl
  symm x y := by rw [bond,bond,circ_sym x.1,circ_sym x.2]
  edge i j h := by
    unfold bond at h
    unfold radius
    split at h
    · omega
    · exact (h rfl).elim
  diag i := by simp [bond,circ_self]
  single i j := by unfold bond; split; exact le_rfl; exact ht
  charts x := by
    refine ⟨disp x,?_,?_,?_⟩
    · intro i
      simp only [radius,disp,offset_len]
    · intro i j
      exact max_le_max (circ_diff x.1 i.1 j.1) (circ_diff x.2 i.2 j.2)
    · intro i
      refine ⟨disp i,disp_inj i,fun j hj => ?_⟩
      simp only [disp,offset_len]
      refine ⟨?_,offset_step _ _ _,offset_step _ _ _⟩
      unfold bond at hj
      split at hj
      · assumption
      · contradiction
  weight j := degree (disp j) (disp_inj j) ht _ fun i => by
    simp [spokes_spec,disp,offset_len,bond,circ_sym j.1,circ_sym j.2]

theorem plane (D : Finset Site) {t : ℝ} (ht : 0 ≤ t) :
    Layout (sub gridDist D) (sub (gridBond t) D) t where
  self x := by simp [sub,gridDist]
  sym x y := by unfold sub gridDist; omega
  tri x y z := by unfold sub gridDist; omega
  size i l _ := by
    refine le_trans (card_le_card_of_injOn (fun j : D => j.val - i.val) ?_
      (fun _ _ _ _ h => Subtype.ext (sub_left_inj.mp h))) (frame_bound l)
    intro j hj
    have h := (mem_ball (d := sub gridDist D) (x := i) (y := j) (l := l)).mp hj
    unfold sub gridDist at h
    simp only [Finset.mem_coe,frame_mem,Prod.fst_sub,Prod.snd_sub]
    omega
  nn i j := by unfold sub gridBond; split; exact ht; exact le_rfl
  symm i j := by
    unfold sub gridBond
    split_ifs <;> first | rfl | omega
  edge i j h := by
    unfold sub gridBond at h
    unfold sub gridDist
    split at h
    · omega
    · exact (h rfl).elim
  diag i := by simp [sub,gridBond]
  single i j := by unfold sub gridBond; split; exact le_rfl; exact ht
  charts x := by
    refine ⟨fun i => i.val - x.val,?_,?_,?_⟩
    · intro i
      dsimp only [sub,gridDist,Prod.fst_sub,Prod.snd_sub]
      omega
    · intro i j
      dsimp only [sub,gridDist,Prod.fst_sub,Prod.snd_sub]
      omega
    · intro i
      refine ⟨fun j => j.val - i.val,fun _ _ h => Subtype.ext (sub_left_inj.mp h),fun j hj => ?_⟩
      dsimp only [Prod.fst_sub,Prod.snd_sub]
      unfold sub gridBond at hj
      split at hj
      · omega
      · contradiction
  weight j := degree (fun i : D => i.val - j.val)
    (fun _ _ h => Subtype.ext (sub_left_inj.mp h)) ht _ fun i => by
      simp [sub,gridBond,spokes_spec]

end DirtyBH.Scale
