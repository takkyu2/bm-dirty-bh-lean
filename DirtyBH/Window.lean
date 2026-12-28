module

public import DirtyBH.Lehmann

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory

namespace DirtyBH

/-- Positive-frequency part of the conductivity, in physical energy units. -/
def optical (R : Measure ℝ) : Measure ℝ :=
  R.withDensity (fun E => ENNReal.ofReal (Real.pi/E))

/-- Open frequency window. The scale r is in units of W. -/
def band (W a b : ℝ) (R : Measure ℝ) (r : ℝ) :=
  (optical R).real (Set.Ioo (a*W*r) (b*W*r))

def conductivity (W a b : ℝ) (R : Measure ℝ) (r : ℝ) :=
  band W a b R r / ((b-a)*W*r)

end DirtyBH
