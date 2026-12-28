module

public import DirtyBH.Link

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Optics

open HC Wire Scale Pressure
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {L : ℕ}


theorem dir_val (a : Bool) (i j : Torus L) : direction a i j = (offset (axis a j) (axis a i):ℝ) := by
  norm_num [direction,offset]

theorem dir_abs (a : Bool) (i j : Torus L) :
    |direction a i j| = (circ (axis a j) (axis a i):ℝ) := by
  rw [dir_val,← offset_len,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]

theorem dir_le (a : Bool) (i j : Torus L) : |direction a i j| ≤ (radius j i:ℝ) := by
  rw [dir_abs]
  apply Nat.cast_le.mpr
  cases a
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem dir_side (a : Bool) (i j : Torus L) : |direction a i j| ≤ (L:ℝ) := by
  rw [dir_abs]
  apply Nat.cast_le.mpr
  dsimp [circ]
  omega

theorem offset_flip (i j : Fin L) : offset i j = -offset j i := by
  dsimp only [offset]
  split_ifs <;> omega

theorem dir_skew (a : Bool) (i j : Torus L) : direction a i j = -direction a j i := by
  rw [dir_val,dir_val,offset_flip,Int.cast_neg]

theorem dir_zero (a : Bool) (i : Torus L) : direction a i i = 0 := by
  linarith [dir_skew a i i]

theorem dir_edge (a : Bool) (i j : Torus L) (h : bond t i j ≠ 0) :
    |direction a i j| ≤ 1 := by
  have hh : radius j i ≤ 1 := by
    unfold bond at h
    rw [radius,circ_sym j.1,circ_sym j.2]
    split at h
    · omega
    · contradiction
  exact (dir_le a i j).trans (by exact_mod_cast hh)

theorem dir_perp (a : Bool) (i j : Torus L) (h : bond t i j ≠ 0)
    (ha : direction a i j ≠ 0) : axis (!a) i = axis (!a) j := by
  have hn : circ (axis a i) (axis a j) ≠ 0 := by
    intro hx
    apply ha
    rw [← abs_eq_zero,dir_abs,circ_sym,hx,Nat.cast_zero]
  have he : circ i.1 j.1 + circ i.2 j.2 = 1 := by
    unfold bond at h
    split at h
    · assumption
    · contradiction
  apply Fin.ext
  cases a <;> simp only [axis,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,circ] at * <;>
    omega

set_option maxHeartbeats 800000 in
theorem offset_sub (x i j : Fin L) (hi : 4*circ x i < L) (hj : 4*circ x j < L) :
    offset x i - offset x j = offset j i := by
  dsimp only [offset,circ] at *
  split_ifs <;> omega

def gauge (a : Bool) (x i : Torus L) := direction a i x

theorem gauge_at (a : Bool) (k l : Torus L) : grad (gauge a k) k l = direction a k l := by
  rw [grad,gauge,gauge,dir_zero,zero_sub,← dir_skew]

theorem gauge_near (a : Bool) (x i j : Torus L)
    (hi : 4 * radius x i < L) (hj : 4 * radius x j < L) :
    grad (gauge a x) i j = direction a i j := by
  rw [grad,gauge,gauge,dir_val,dir_val,dir_val,← Int.cast_sub]
  apply congrArg _
  apply offset_sub <;> cases a <;> dsimp [axis,radius] at * <;> omega

def probe (a : Bool) (p : ℝ) (k i j : Torus L) :=
  direction a i j * Real.cos (p * direction (!a) i k)

theorem probe_skew (t : ℝ) (a : Bool) (p : ℝ) (k i j : Torus L) :
    bond t i j * probe a p k i j = -(bond t j i * probe a p k j i) := by
  have he : bond t j i = bond t i j := by rw [bond,bond,circ_sym j.1,circ_sym j.2]
  rw [he,probe,probe,dir_skew a j i]
  by_cases h : bond t i j = 0
  · simp [h]
  by_cases ha : direction a i j = 0
  · simp [ha]
  rw [dir_val (!a),dir_val (!a),dir_perp a i j h ha]
  ring

theorem grad_skew (t : ℝ) (f : Torus L → ℝ) (i j : Torus L) :
    bond t i j * grad f i j = -(bond t j i * grad f j i) := by
  rw [bond,bond,circ_sym j.1,circ_sym j.2,grad,grad]
  ring

end DirtyBH.Optics
