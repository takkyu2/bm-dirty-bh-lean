module

public import DirtyBH.Spectra

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory

namespace DirtyBH

variable {I : Type} [Fintype I] [DecidableEq I]

def complexify {α : Type} [Fintype α] [DecidableEq α] :
    Matrix α α ℝ →+* Matrix α α ℂ := Complex.ofRealHom.mapMatrix

/-- Perturb H by the directed Peierls factor exp(i θ Aᵢⱼ) in each hopping term. -/
def phased (H : Mat I) (J A : I → I → ℝ) (θ : ℝ) :=
  complexify H + ∑ i, ∑ j,
    ((J i j:ℂ) * (1 - Complex.exp (θ * (A i j:ℂ) * Complex.I))) • complexify (hop i j)

def freePhase (H : Mat I) (J A : I → I → ℝ) (β θ : ℝ) :=
  -Real.log (Matrix.trace (NormedSpace.exp ((-β) • phased H J A θ))).re / β

/-- The physical first derivative is -i times this real skew matrix. -/
def flow (J A : I → I → ℝ) := ∑ i, ∑ j, (J i j * A i j) • hop i j

def contact (H : Mat I) (β : ℝ) (J A B : I → I → ℝ) :=
  Matrix.trace (heat H β * flow J (A*B)) / part H β

def paired (H : Mat I) (β u : ℝ) (X Y : Mat I) :=
  Matrix.trace (heat H (β-u) * X * heat H u * Y) / part H β

def static (H : Mat I) (β : ℝ) (J A B : I → I → ℝ) :=
  contact H β J A B + ∫ u in (0:ℝ)..β, paired H β u (flow J A) (flow J B)

end DirtyBH
