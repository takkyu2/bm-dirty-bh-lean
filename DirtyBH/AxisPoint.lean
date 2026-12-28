module

public import DirtyBH.CellMap

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {n k m R A L : ℕ} {x : Patch n} {a : Bool} {τ : ℝ}

def axisSite (a : Bool) (j : ℕ) : Site := if a then (0,j) else (j,0)
def axisPoint (a : Bool) (n j : ℕ) : Patch n := Optics.placeAt n (axisSite a j)

theorem axis_val {j : ℕ} (hj : j < len n) (a : Bool) :
    (axisPoint a n j).val = axisSite a j :=
  Optics.placeAt_val (by cases a <;> simp [frame_mem,axisSite,hj]) le_rfl

theorem axis_rad {j : ℕ} (hj : j < len n) (a : Bool) :
    localD n (root n) (axisPoint a n j) = j := by
  rw [root_rad,axis_val hj]
  cases a <;> simp [axisSite]

theorem axis_zero (a : Bool) (n : ℕ) : axisPoint a n 0 = root n := by
  apply Subtype.ext
  rw [axis_val (len_pos n)]
  cases a <;> simp [axisSite,root]

theorem axis_hop {j : ℕ} (hj : j+1 < len n) (a : Bool) (t : ℝ) :
    axisPoint a n j ≠ axisPoint a n (j+1) ∧
      localJ t n (axisPoint a n (j+1)) (axisPoint a n j) = t := by
  have hi : j < len n := by omega
  constructor
  · intro he
    have hx := axis_rad hi a
    rw [he,axis_rad hj] at hx
    omega
  simp only [localJ,Scale.sub,gridBond,axis_val hi,axis_val hj]
  cases a <;> simp [axisSite]

theorem len_mono (n : ℕ) : len n ≤ len (n+1) := by
  rw [len_succ]; omega

theorem lever_range {j : ℕ} (a : Bool) (hj : j+2*A < len n)
    (i : Patch (n+1)) (hi : localD _ (axisPoint a _ j) i < 2*A) :
    (j:ℝ)-2*A ≤ lever a n i ∧ lever a n i ≤ (j:ℝ)+2*A := by
  have hj' : j < len (n+1) := lt_of_lt_of_le (by omega : j < len n) (len_mono n)
  have he : i.val ∈ frame (len n) := by
    rw [frame_mem]
    have hh := (patch_g (show (0:ℝ) < 1 by norm_num) (n+1)).tri (root _)
      (axisPoint a _ j) i
    rw [axis_rad hj',root_rad] at hh
    omega
  rw [lever,ite_eq_left he,sub_le_iff_le_add]
  simp only [localD,Scale.sub,gridDist,axis_val hj'] at hi
  cases a <;> simp only [axisSite,Optics.lin,Bool.false_eq_true,ite_false,ite_true] at hi ⊢ <;>
    constructor <;> norm_cast <;> omega

end DirtyBH.Res
