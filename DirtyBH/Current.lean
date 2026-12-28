module

public import DirtyBH.Twist

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory

namespace DirtyBH

variable {L : ℕ}

/-- Thermal diamagnetic term, per site. -/
def dia (t μ β : ℝ) (a : Bool) (v : Torus L → ℝ) :=
  contact (periodic t μ v) β (bond t) (direction a) (direction a) / (L:ℝ)^2

/-- Correlation of two copies of the *total* parallel Peierls current per area.
The minus sign accounts for the two factors of -i. -/
def current (t μ β u : ℝ) (a : Bool) (v : Torus L → ℝ) :=
  let X := flow (bond (L := L) t) (direction a)
  (-paired (periodic t μ v) β u X X) / (L:ℝ)^2

end DirtyBH
