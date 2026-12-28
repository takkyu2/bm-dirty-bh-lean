module

public import DirtyBH.Peierls

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory

namespace DirtyBH

variable {L : ℕ}

def axis (a : Bool) (x : Torus L) : Fin L := if a then x.2 else x.1

/-- The displacement from j to i on the selected axis. Only edges enter flow. -/
def direction (a : Bool) (i j : Torus L) : ℝ :=
  let z := ((axis a i).val:ℤ) - (axis a j).val
  ((if L < (1+1)*z then z - L else if (1+1)*z < -(L:ℤ) then z + L else z : ℤ):ℝ)

def twist (t μ β : ℝ) (a : Bool) (ω : Site → ℝ) (L : ℕ) :=
  freePhase (periodic t μ (window L ω)) (bond t)
    (fun i j => direction a i j / L) β

def helicity (t μ β : ℝ) (a : Bool) (ω : Site → ℝ) (L : ℕ) :=
  deriv (deriv (twist t μ β a ω L)) 0

/-- The transverse plane-wave probe, with shortest periodic displacement. -/
def transverse (t μ β : ℝ) (a : Bool) (p : ℝ) (ω : Site → ℝ) (L : ℕ) :=
  let H := periodic t μ (window L ω)
  let D := direction (L := L) a
  (contact H β (bond t) D D +
   ∫ u in (0:ℝ)..β, ∑ k, ∑ l, bond t k l * D k l *
    paired H β u (flow (bond t) (fun i j => D i j * Real.cos (p * direction (!a) i k))) (hop k l))
    / (L:ℝ)^2

end DirtyBH
