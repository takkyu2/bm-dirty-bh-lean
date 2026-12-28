module

public import DirtyBH.Thermodynamics

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory

namespace DirtyBH

/-- False is particle addition and true is removal, in the same thermal state. -/
def chargedL (t μ β u : ℝ) (b : Bool) (ω : Site → ℝ) (L : ℕ) :=
  (∑ x, green (periodic t μ (window L ω)) β (if b then β-u else u) x x) / (L:ℝ)^2

def typical (W : ℝ) (p : (Site → ℝ) → Prop) : Prop :=
  (quenched W) {ω | ¬p ω} = 0

def chargedSpectrum (W t μ : ℝ) (b : Bool) (A : Measure ℝ) : Prop :=
  IsFiniteMeasure A ∧ (∀ᵐ E ∂A, 0 ≤ E) ∧ ∃ c : ℝ → ℝ → ℝ,
    (∀ u ≥ 0, ∀ β ≥ u, typical W fun ω =>
      Tendsto (chargedL t μ β u b ω) atTop (𝓝 (c β u))) ∧
    ∀ u ≥ 0, Tendsto (fun β => c β u) atTop (𝓝 (∫ E, Real.exp (-E*u) ∂A))

end DirtyBH
