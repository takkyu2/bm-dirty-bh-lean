module

public import DirtyBH.Reach

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

open Band
variable {n : ℕ}

def lever (a : Bool) (n : ℕ) (i : Patch (n+1)) : ℝ :=
  if i.val ∈ frame (len n) then Optics.lin a i.val else 0

theorem lever_position (a : Bool) (n : ℕ) : chargeTest (lever a n) = position a n := by
  funext m
  let f := fun i : Site => Optics.lin a i * pop m (Optics.placeAt (n+1) i)
  have hsub : frame (len n) ⊆ frame (len (n+1)) := by
    intro x hx
    exact (frame_mem _).mpr (((frame_mem _).mp hx).trans_le
      (Nat.pow_le_pow_right (by decide : 16 > 0) (Nat.le_succ n)))
  calc
    _ = ∑ i ∈ (frame (len (n+1))).attach, if i.val ∈ frame (len n) then f i.val else 0 := by
      unfold chargeTest
      change (∑ i ∈ (frame (len (n+1))).attach, lever a n i * pop m i) = _
      refine sum_congr rfl fun i _ => ?_
      have he : Optics.placeAt (n+1) i.val = i :=
        Subtype.ext (Optics.placeAt_val i.property le_rfl)
      simp [lever,f,he,ite_mul]
    _ = ∑ i ∈ frame (len (n+1)), if i ∈ frame (len n) then f i else 0 :=
      sum_attach _ (fun i => if i ∈ frame (len n) then f i else 0)
    _ = _ := by
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hsub]
      rfl

end DirtyBH.Res
