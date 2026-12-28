module

public import DirtyBH.Model

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory

namespace DirtyBH

def quenched (W : ℝ) : Measure (Site → ℝ) := Measure.infinitePi (fun _ => law W)

def place {L : ℕ} (i : Torus L) : Site := (i.1.val, i.2.val)
def window (L : ℕ) (ω : Site → ℝ) : Torus L → ℝ := ω ∘ place

def oneBody {I : Type} [Fintype I] [DecidableEq I] (H : Mat I) (β : ℝ) : Matrix I I ℝ :=
  fun x y => Matrix.trace (heat H β * hop x y) / part H β

def sampleBody (t μ β : ℝ) (ω : Site → ℝ) (L : ℕ) :=
  oneBody (periodic t μ (window L ω)) β

end DirtyBH
