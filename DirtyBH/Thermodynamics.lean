module

public import DirtyBH.States

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory

namespace DirtyBH

def pressureL (t β : ℝ) (ω : Site → ℝ) (L : ℕ) (μ : ℝ) :=
  Real.log (part (periodic t μ (window L ω)) β) / β / (L:ℝ)^2

def occupationL (t β : ℝ) (ω : Site → ℝ) (L : ℕ) (μ : ℝ) :=
  (∑ x, sampleBody t μ β ω L x x) / (L:ℝ)^2

/-- Volume first at each positive inverse temperature, then cooling. -/
def thermodynamic (W t : ℝ) (P n : ℝ → ℝ) : Prop :=
  ∃ p m : ℝ → ℝ → ℝ, (∀ β > 0, ∀ᵐ ω ∂quenched W, ∀ μ,
    Tendsto (fun L => pressureL t β ω L μ) atTop (𝓝 (p β μ)) ∧
    Tendsto (fun L => occupationL t β ω L μ) atTop (𝓝 (m β μ))) ∧
    (∀ β > 0, ∀ μ, HasDerivAt (p β) (m β μ) μ) ∧
    ∀ μ, Tendsto (fun β => p β μ) atTop (𝓝 (P μ)) ∧
      Tendsto (fun β => m β μ) atTop (𝓝 (n μ))

def curvature (P : ℝ → ℝ) (μ ρ s h : ℝ) :=
  (1+1) / h^2 * (P (μ+s*h) - P μ - s*ρ*h)

end DirtyBH
