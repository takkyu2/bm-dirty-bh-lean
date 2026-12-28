module

public import Mathlib

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory
open scoped Matrix MatrixOrder BigOperators

namespace DirtyBH

/-- The full grand-canonical basis. True denotes the occupied site. -/
abbrev Conf (I : Type) := I → Bool
abbrev Mat (I : Type) := Matrix (Conf I) (Conf I) ℝ

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Hard-core lowering at a single site. -/
def lower (i : I) : Mat I := fun m n =>
  if m i = false ∧ n = Function.update m i true then 1 else 0

def pop (m : Conf I) (i : I) : ℝ := if m i then 1 else 0

/-- The diagonal energy in a given configuration. -/
def diagE (v : I → ℝ) (μ : ℝ) (m : Conf I) := ∑ i, (v i - μ) * pop m i

/-- Simultaneous particle-hole transformation on every site. -/
def holes (m : Conf I) : Conf I := fun i => !(m i)

/-- In the row convention j is the source and i the target. -/
def hop (i j : I) : Mat I := (lower i)ᵀ * lower j

/-- J is the directed amplitude, the two orientations each occur once. -/
def ham (v : I → ℝ) (μ : ℝ) (J : I → I → ℝ) : Mat I :=
  Matrix.diagonal (diagE v μ) - ∑ i, ∑ j, J i j • hop i j

def restrictJ (D : Finset I) (J : I → I → ℝ) (i j : I) :=
  if i ∈ D ∧ j ∈ D then J i j else 0

def heat (H : Mat I) (u : ℝ) := NormedSpace.exp ((-u) • H)

def part (H : Mat I) (β : ℝ) := Matrix.trace (heat H β)

/-- The trace starts at the creation on x. The arc to the removal on y has length u. -/
def rawG (H : Mat I) (β u : ℝ) (x y : I) :=
  Matrix.trace (heat H (β-u) * lower y * heat H u * (lower x)ᵀ)

def green (H : Mat I) (β u : ℝ) (x y : I) := rawG H β u x y / part H β

def susc (H : Mat I) (β : ℝ) (x y : I) := ∫ u in (0:ℝ)..β, green H β u x y

end DirtyBH
