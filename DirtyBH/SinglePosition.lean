module

public import DirtyBH.MobileInterval

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {τ b c K σ : ℝ} {d N : ℕ} {dist : I → I → ℕ} {x : I} {S : Finset I}
    {v : I → ℝ} {s z : ℝ}

variable {B : Basis H} {j : Conf I} {D : ℝ}

theorem single_upper (hj : B.q j = 1) (hv : ∀ x, v x ≤ D) :
    moment B v j ≤ D := by
  rw [moment]
  refine le_trans (sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_right (hv x) (density_mem B x j).1) ?_
  rw [← mul_sum,density_total,hj,mul_one]

theorem single_lower (hj : B.q j = 1) (hv : ∀ x, D ≤ v x) :
    D ≤ moment B v j := by
  rw [moment]
  refine le_trans ?_ (sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_right (hv x) (density_mem B x j).1)
  rw [← mul_sum,density_total,hj,mul_one]

theorem Tuned.central (h : Interior W μ t τ) (g : Layout dist J t)
    (r : WellScale W t τ d N b c K σ) (u : Chamber J x S t τ d N)
    (hv : Tuned v S W μ t g.symm x (3*σ) σ τ) :
    siteEnergy μ g.symm x v ∈ Set.Icc (2*σ) (4*σ) ∧
    supplied (ham v μ J) b (siteEnergy μ g.symm x v) c x :=
  ⟨by constructor <;> linarith only [hv.energy.1,hv.energy.2],
    hv.supply h g r u (by linarith only [r.width]) (by linarith only [r.fine,r.gap])⟩

end DirtyBH.Res
