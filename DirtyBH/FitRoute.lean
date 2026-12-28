module

public import DirtyBH.LineFit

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
variable {f : Fit n R L A k}

theorem local_hop_le (ht : 0 < t) (n : ℕ) (i j : Patch n) : localJ t n i j ≤ t := by
  unfold localJ Scale.sub gridBond
  split <;> linarith

theorem Fit.grounds (f : Fit n R L A k) (a : Bool) (ht : 0 < t)
    (hk : WideCore t τ k) (hτ : 0 < τ) :
    Grounds (patch_g ht _) (rowCells a n R L A) (rowBuffer a n R L A)
      (points a n R L) τ A (2*k) (cap (k+1)) := by
  have g := patch_g ht (n+1)
  let p := points a n R L
  have he := (f.onRay a).apart g
  refine ⟨he.cut g f.short,local_hop_le ht _,?_,?_,?_⟩
  · intro i y hy
    have hh : localD _ (p i) y < 2*A := mem_ball.mp hy
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_ball.mpr (by change localD _ (p i) y < 3*A; omega)⟩
  · intro y hy
    obtain ⟨i,_,hi⟩ := collar_ring g hy
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_ball.mpr hi⟩
  intro i
  have hp : localD _ (root _) (p i)+k < len (n+1) := by
    rw [show localD _ (root _) (p i) = _ from f.onRay a i]
    have := f.room i
    have := len_mono n
    have := f.thick
    omega
  have hc := (cell_map (p i) t f.thick hp).chamber hk hτ
  refine ⟨_,_,hc,?_⟩
  intro j hj
  have hh : localD _ (p i) j.val < k+1 :=
    (relative_radius (p i) j).mp (in_square.mp hj)
  exact he.interior g f.short (i := i) (lt_of_lt_of_le hh f.thick)

def Fit.route (f : Fit n (len m) L A k) (a : Bool) (ht : 0 < t)
    (hk : WideCore t τ k) (hτ : 0 < τ) :
    Route (patch_g ht _) (axisPoint a (n+1)) (lever a n) (rowCells a n (len m) L A)
      (rowBuffer a n (len m) L A) (root _) τ A (2*k) (cap (k+1)) (8*len m) m where
  grounds := f.grounds a ht hk hτ
  start := axis_zero _ _
  positive := f.pos
  bonds := fun _ hi => axis_hop (lt_of_le_of_lt hi f.space) _ _
  positions := f.positions a
  radius := circle (len m)
  wide := by simp [circle,len_pos m]
  space := circle_lt (len_pos m)
  reach := by
    intro j hj
    rw [axis_rad f.space]
    exact circle_le hj
  clear := fun j _ _ hz _ hy =>
    (f.onRay a).annulus (patch_g ht _) f.short j hz hy

end DirtyBH.Res
