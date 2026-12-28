module

public import DirtyBH.Window

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory

namespace DirtyBH

def probeSquare (n : ℕ) : Finset Site :=
  let m := ((16^n : ℕ):ℤ)
  (Finset.Ioo (-m) m) ×ˢ (Finset.Ioo (-m) m)

abbrev ProbeBox (n : ℕ) := ↥(probeSquare n)

def inProbe (n : ℕ) (i : Site) : ProbeBox n :=
  if h : i ∈ probeSquare n then ⟨i,h⟩ else ⟨0,by simp [probeSquare]⟩

/-- Central density tested against the coordinate-weighted density in an inner square.
All correlations are limits of grand-canonical traces in the outer square. -/
def boxProbe {k : ℕ} (g : Fin k → ℝ × ℝ) (t μ : ℝ) (a : Bool)
    (n : ℕ) (v : ProbeBox (n+1) → ℝ) :=
  let H := latticeBox (probeSquare (n+1)) t μ v
  let N := fun i => hop (inProbe (n+1) i) (inProbe (n+1) i)
  ∑ i ∈ probeSquare n, (if a then (i.2 : ℝ) else (i.1 : ℝ)) *
    ∑ j, (g j).1 * limUnder atTop (fun β => paired H β (g j).2 (N i) (N 0))

def probeVolume (n : ℕ) : ℝ := (((4 * (16^n)^2 : ℕ) : ℝ))^2

end DirtyBH
