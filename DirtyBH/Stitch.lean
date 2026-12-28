module

public import DirtyBH.PairHeat
public import DirtyBH.Arcs

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Wire


variable {I : Type} [Fintype I] [DecidableEq I] {D : Finset I} {s : Ports}
  {X Y : Paint → Twin I} {x y : I} {H K : Mat I} {M : Twin I} {u β : ℝ}

def stitched (H K : Mat I) (β u : ℝ) (L R : Twin I) :=
  trace (hot H K (β-u) * L * hot H K u * R)

def crossing (H K : Mat I) (M : Twin I) (β u : ℝ) (x y : I) :=
  trace (hot H K (β-u) * first (lower y) * markTime H K M u * other ((lower x)ᵀ)) +
  trace (markTime H K M (β-u) * first (lower y) * hot H K u * other ((lower x)ᵀ))

theorem double_source (hx : x ∈ D) (hy : y ∈ D)
    (hu : Apply D (hot H K u) (markTime H K M u))
    (hv : Apply D (hot H K (β-u)) (markTime H K M (β-u))) :
    |stitched H K β u (first (lower y)) (first ((lower x)ᵀ)) -
      stitched H K β u (other (lower y)) (other ((lower x)ᵀ))| ≤ crossing H K M β u x y := by
  let X : Paint → Twin I := fun c => choose true x (c 0)
  have h₀ : Stable D {0} X 0 := by
    simpa using! (Stable.one D).left (choose_probe hx true 0) (by simp)
  have h := hv ((hu h₀).left (choose_probe hy false 1) (by simp))
  rw [show ({1} ∪ {0} : Ports) = {0,1} by ext; simp; tauto] at h
  have hh := h.out.switch.two (fun c d e => congrArg trace (h.loc c d e))
    (fun c d e => congrArg trace (h.loc' c d e))
  simpa [stitched,crossing,same,X,choose,tool,colours,mul_assoc,mul_add] using hh

theorem single_source (hx : x ∈ D) (hy : y ∉ D)
    (hu : Apply D (hot H K u) (markTime H K M u))
    (hv : Apply D (hot H K (β-u)) (markTime H K M (β-u))) :
    |stitched H K β u (first (lower y)) (first ((lower x)ᵀ))| ≤ crossing H K M β u x y := by
  have h₀ : Stable D {0} (fun c => choose true x (c 0)) 0 := by
    simpa using! (Stable.one D).left (choose_probe hx true 0) (by simp)
  have h := hv ((hu h₀).left (external_probe hy false) (by simp))
  rw [empty_union] at h
  obtain ⟨hp,hh⟩ := h.out.switch.only_one
  rw [← abs_of_nonneg hp] at hh
  simpa [stitched,crossing,same,choose,tool,colours,mul_assoc,mul_add] using hh

theorem expand_first (H K : Mat I) (β u : ℝ) (x y : I) :
    stitched H K β u (first (lower y)) (first ((lower x)ᵀ)) =
      rawG H β u x y * trace (heat K (β-u) * heat K u) := by
  simp [stitched,rawG,hot,first,← mul_kronecker_mul,trace_kronecker]

theorem expand_other (H K : Mat I) (β u : ℝ) (x y : I) :
    stitched H K β u (other (lower y)) (other ((lower x)ᵀ)) =
      trace (heat H (β-u) * heat H u) * rawG K β u x y := by
  simp [stitched,rawG,hot,other,← mul_kronecker_mul,trace_kronecker]

end DirtyBH.Wire
