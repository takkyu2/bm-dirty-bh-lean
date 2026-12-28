module

public import DirtyBH.Lever

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

open Set
variable {dist : I → I → ℕ} {J₀ : I → I → ℝ} {v X : I → ℝ} {x y : I}
    {n : ℕ} {q a b p c δ K L₀ : ℝ} {f : ℝ → ℝ}

/-- Data on the cut system during a change of one site potential. -/
def ramp (dist : I → I → ℕ) (J : I → I → ℝ) (v : I → ℝ) (μ t : ℝ) (n : ℕ)
    (x y : I) (X : I → ℝ) (q b a c K : ℝ) :=
  ∃ (L₀ : ℝ) (f : ℝ → ℝ) (J₀ : I → I → ℝ),
    L₀ ≤ 0 ∧ -L₀ ≤ K*b ∧ f L₀ ≤ -b/2 ∧ 2*b ≤ f 0 ∧
    ∀ z ∈ Icc L₀ 0, Shield dist (adjust v x z) μ t J J₀ n ∧
      equipped (ham (adjust v x z) μ J₀) x y X q b a (f z) c

theorem ramp.ready (u : ramp dist J v μ t n x y X q b a c K)
    (hr : Resolution I t b δ p n) {T ζ ε : ℝ} (s : Precision p T c ζ ε) (ha : 2*δ ≤ a)
    (B : Basis (ham v μ J)) : Res.ready B y q b a δ c := by
  obtain ⟨_,_,_,hl,-,-,he,hh⟩ := u
  obtain ⟨hs,hu⟩ := hh 0 ⟨hl,le_rfl⟩
  rw [adjust_zero] at hs hu
  exact hu.ready hs hr s ha he B

end DirtyBH.Res
