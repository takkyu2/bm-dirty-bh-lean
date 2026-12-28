module

public import DirtyBH.Statement

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory

namespace DirtyBH

abbrev Site := ℤ × ℤ
abbrev Torus (L : ℕ) := Fin L × Fin L

def law (W : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (2*W))⁻¹ • volume.restrict (Set.Icc (-W) W)

def sample (I : Type) [Fintype I] (W : ℝ) := Measure.pi (fun _ : I => law W)

/-- Shortest distance on the discrete circle. -/
def circ {L : ℕ} (x y : Fin L) :=
  let h := (x.val - y.val) + (y.val - x.val)
  min h (L - h)

def radius {L : ℕ} (x y : Torus L) := max (circ x.1 y.1) (circ x.2 y.2)

/-- For L at least three each ordered nearest-neighbour transfer occurs once. -/
def bond {L : ℕ} (t : ℝ) (x y : Torus L) :=
  if circ x.1 y.1 + circ x.2 y.2 = 1 then t else 0

def gridDist (x y : Site) := max (x.1-y.1).natAbs (x.2-y.2).natAbs

def gridBond (t : ℝ) (x y : Site) :=
  if (x.1-y.1).natAbs + (x.2-y.2).natAbs = 1 then t else 0

def periodic {L : ℕ} (t μ : ℝ) (v : Torus L → ℝ) := ham v μ (bond t)

def latticeBox (D : Finset Site) (t μ : ℝ) (v : D → ℝ) :=
  ham v μ (fun x y => gridBond t x y)

end DirtyBH
