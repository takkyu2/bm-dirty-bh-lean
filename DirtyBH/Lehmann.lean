module

public import DirtyBH.Current

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory
open scoped Matrix

namespace DirtyBH

variable {L : ℕ}

/-- Both signs of the energy, including exactly degenerate transitions.
U is a real orthogonal matrix in the full occupation basis. -/
def currentLines (t μ β : ℝ) (a : Bool) (v : Torus L → ℝ) (A : Measure ℝ) : Prop :=
  let H := periodic t μ v
  ∃ (U : (Mat (Torus L))ˣ) (e : Conf (Torus L) → ℝ),
    H = ↑U * Matrix.diagonal e * ↑U⁻¹ ∧ ↑U⁻¹ = (U.val)ᵀ ∧
    let Y := (↑U⁻¹ : Mat (Torus L)) * flow (bond (L := L) t) (direction a) * U.val
    A = ∑ i, ∑ j, (Measure.dirac (e j - e i)).withDensity (fun _ =>
      ENNReal.ofReal (Real.exp (-β * e i) * (Y i j)^2 / part H β / (L:ℝ)^2))

def kernelJ (ν E : ℝ) := E / (E^2 + ν^2)

def matsubara (k : ℝ) (A : Measure ℝ) (ν : ℝ) :=
  k - (1+1) * ∫ E, kernelJ ν E ∂A

/-- Volume first, then cooling. No frequency limit is taken here. -/
def transport (W t μ : ℝ) (a : Bool) (K : ℝ) (R : Measure ℝ) : Prop :=
  IsFiniteMeasure R ∧ (∀ᵐ E ∂R, 0 ≤ E) ∧
  ∃ (k : ℝ → ℝ) (S : ℝ → Measure ℝ),
    (∀ β > 0, IsFiniteMeasure (S β) ∧
      (∀ u ∈ Set.Icc 0 β, Integrable (fun E => Real.exp (-E*u)) (S β)) ∧
      typical W fun ω => ∃ A : ℕ → Measure ℝ,
        (∀ L, currentLines t μ β a (window L ω) (A L)) ∧
        Tendsto (fun L => dia t μ β a (window L ω)) atTop (𝓝 (k β)) ∧
        (∀ u ∈ Set.Ioo 0 β, Tendsto (fun L => current t μ β u a (window L ω))
          atTop (𝓝 (∫ E, Real.exp (-E*u) ∂S β))) ∧
        ∀ ν > 0, Tendsto (fun L => matsubara (dia t μ β a (window L ω)) (A L) ν)
          atTop (𝓝 (matsubara (k β) (S β) ν))) ∧
    Tendsto k atTop (𝓝 K) ∧
    (∀ u > 0, Tendsto (fun β => ∫ E, Real.exp (-E*u) ∂S β)
      atTop (𝓝 (∫ E, Real.exp (-E*u) ∂R))) ∧
    ∀ ν > 0, Tendsto (fun β => matsubara (k β) (S β) ν) atTop (𝓝 (matsubara K R ν))

end DirtyBH
