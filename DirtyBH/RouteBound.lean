module

public import DirtyBH.Sampling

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
variable {n m d N M L F U P₀ : ℕ} {τ b c w u K σ h δ p C r : ℝ}
    {a : Bool} {v : Patch (n+1) → ℝ} {path : ℕ → Patch (n+1)}
    {P : Finset (Patch (n+1))} {D : Fin (L+1) → Finset (Patch (n+1))}
    {g : Packet P₀} {g₀ : Layout (localD (n+1)) (localJ t (n+1)) t}
    {s : Tolerances b p c K r w h η}

variable {a₀ : ℕ}

set_option maxHeartbeats 600000 in
theorem Route.bound (u₀ : Route g₀ path (lever a n) D P (root _) τ a₀ d N M m)
    (o : Visible n g s) (hw : Interior W μ t τ) (ht : t ≤ W/850) (hm : 41 ≤ m)
    (hs : Sampling (Patch (n+1)) W μ t τ b c w u K σ h δ p C r d N m a₀ M L F U)
    (hc : Scale.cost t (localD _ (root _) (path (L*M))) * (2*u) ≤ C) :
    η^14/2048 ≤ ((F:ℝ)+1)^P.card * ((Fintype.card (Patch (n+1)):ℝ)+1)*L*((U:ℝ)+1)^2 *
      ∫ v, localDip g t μ a n v ^ 2 ∂iid (Patch (n+1)) W := by
  have hf := dip_integrable o.window hw.width hw.ht μ a n
  have hh := ordinary_prob g₀ hw.width hw.ht ht
    (show 0 ≤ 2*u from mul_nonneg (by norm_num) hs.reach.time) μ hm hs.scale.gap
    (hs.inside.trans (by linarith only [hw.small,hw.weak,hw.ht])) hs.ordinary hs.uniform
  let f : Address P F L U → Patch (n+1) → ℝ := keyShift W b σ h D P path M
  have he := packing_integral (D := ordinary (localD _) (localJ t _) W t μ (2*u) b m)
    hw.width f hf (fun _ => sq_nonneg _) (sq_nonneg (η^7/32)) (by
      intro v hv
      obtain ⟨key,h₀,h₁⟩ := u₀.select o hw hs hc hv
      exact ⟨key,by simpa only [sq_abs] using
        pow_le_pow_left₀ (by have := o.positive; positivity) h₀ 2,h₁⟩)
  rw [address_size] at he
  refine le_trans ?_ he
  exact le_trans (by apply le_of_eq; ring) (mul_le_mul_of_nonneg_left hh (sq_nonneg (η^7/32)))

end DirtyBH.Res
