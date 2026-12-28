module

public import DirtyBH.Tune

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {v : I → ℝ} {B : Basis (ham v μ J)} {i j k l : Conf I} {x : I} {g b a u : ℝ}

theorem Cross.reserve (h : Cross B i j) (hk : Second B j k g)
    (hJ : ∀ p q, 0 ≤ J p q) (ha : 0 < a) (hu : 0 ≤ u) (he : Real.exp (-u) ≤ a)
    (hg : B.e k-B.e j ≤ g) (h₁ : source B x i j^2 ≤ a)
    (h₂ : 10*a ≤ source B x j l^2) :
    B.e k-B.e j < 2*u*(B.e l-B.e i) := by
  let Δ := B.e k-B.e j
  have hp : 0 < Δ := sub_pos.mpr hk.pos
  by_contra! hn
  have hh := h.second_add hk hJ x l (div_nonneg hu hp.le)
  have h₃ : 1/2 ≤ Real.exp (-(u/Δ)*(B.e l-B.e i)) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [neg_mul,div_mul_eq_mul_div]
    have hb := (div_le_iff₀ hp).mpr (show u*(B.e l-B.e i) ≤ 1/2*Δ by unfold Δ; linarith)
    linarith only [hb]
  have h₄ : Real.exp (-(u/Δ)*g) ≤ a := by
    apply le_trans _ he
    rw [Real.exp_le_exp,neg_mul,neg_le_neg_iff,div_mul_eq_mul_div]
    exact (le_div_iff₀ hp).mpr (mul_le_mul_of_nonneg_left hg hu)
  have h₅ : source B x i k ^ 2 ≤ 1 := (source_sq _ _ _ _).trans (density_mem _ _ _).2
  have h₆ := mul_le_mul h₅ he (Real.exp_pos _).le zero_le_one
  have h₇ := mul_le_mul h₂ h₃ (by norm_num) (sq_nonneg _)
  rw [show -(u/Δ)*(B.e k-B.e j) = -u by change -(u/Δ)*Δ = -u; rw [neg_mul,div_mul_cancel₀ _ hp.ne']] at hh
  linarith only [h₆,h₇,h₄,h₁,hh,ha]

theorem Cross.forced (h : Cross B i j) (hk : Second B j k g)
    (hJ : ∀ p q, 0 ≤ J p q) (h₀ : source B x i j ≠ 0)
    (h₁ : density B x i + density B x j ≤ a) (h₂ : 8*a ≤ source B x i k^2)
    (hu : 0 ≤ u) (hd : u*(B.e k-B.e j) ≤ 1/2)
    (he : Real.exp (-u*g) ≤ |source B x i j| * a) :
    |source B x i j| * a ≤ |occ B x j k| := by
  have hp := h.local_mixing hk hJ h₀ hu
  have hb : 1/2 ≤ Real.exp (-u*(B.e k-B.e j)) :=
    le_trans (by linarith only [hd]) (Real.add_one_le_exp _)
  have hh := mul_le_mul h₂ hb (by norm_num) (sq_nonneg _)
  have h₃ : 2*a ≤ source B x i k^2 * Real.exp (-u*(B.e k-B.e j)) -
      2*(density B x i+density B x j) := by linarith only [h₁,hh]
  linarith only [hp,he,mul_le_mul_of_nonneg_left h₃ (abs_nonneg (source B x i j))]

end DirtyBH.Res
