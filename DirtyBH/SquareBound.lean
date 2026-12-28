module

public import DirtyBH.FitRoute

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

open Band
variable {k n m L A F U P₀ : ℕ} {τ b c w u K σ h δ p C r : ℝ} {g : Packet P₀}
    {s : Tolerances b p c K r w h η}

/-- Explicit finite-scale lower bound for the actual dipole on a square
patch. The hypotheses other than the window are scalar inequalities. -/
theorem square_bound (a : Bool) (o : Visible n g s)
    (hw : Interior W μ t τ) (ht : t ≤ W/850) (hm : 41 ≤ m) (hk : WideCore t τ k)
    (f : Fit n (len m) L A k)
    (hs : Sampling (Patch (n+1)) W μ t τ b c w u K σ h δ p C r (2*k) (cap (k+1))
      m A (8*len m) L F U)
    (hc : Scale.cost t (L*(8*len m)) * (2*u) ≤ C) :
    η^14/2048 ≤ ((F:ℝ)+1)^((L+1)*cap (3*A)) * ((Fintype.card (Patch (n+1)):ℝ)+1) *
      L*((U:ℝ)+1)^2 * ∫ v, localDip g t μ a n v ^ 2 ∂iid (Patch (n+1)) W := by
  let R := f.route a hw.ht hk hw.pos
  have hh := R.bound o hw ht hm hs (by rw [axis_rad f.space]; exact hc)
  have ha : (rowBuffer a n (len m) L A).card ≤ (L+1)*cap (3*A) := by
    simpa only [Fintype.card_fin,rowBuffer] using
      halo_card (patch_g hw.ht _) (points a n (len m) L)
        (show 0 < A from (Nat.zero_le _).trans_lt f.thick)
  have hi : 0 ≤ ∫ v, localDip g t μ a n v ^ 2 ∂iid (Patch (n+1)) W :=
    integral_nonneg fun _ => sq_nonneg _
  refine hh.trans ?_
  gcongr
  · exact le_add_of_nonneg_left (by positivity)

end DirtyBH.Res
