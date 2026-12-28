module

public import DirtyBH.Reserve

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {B : Basis H} {i j : Conf I} {x : I} {d L a : ℝ}

theorem err_bound (B : Basis H) (hd : 0 < d) (hL : 0 ≤ L) (_ha : 0 ≤ a)
    (hs : source B x i j ≠ 0)
    (hl : 3 * Real.exp (-L) ≤ a*|source B x i j|)
    (hm : 6*L*(density B x i+density B x j) ≤ a) :
    err B x i j d (L/d) ≤ 2*a/d := by
  have hp := abs_pos.mpr hs
  have h₁ := source_sq B x i j
  have h₂ := (density_mem B x i).1
  have h₃ : L*(3*(density B x i+density B x j+source B x i j^2)) ≤ a := by
    linarith only [hm,mul_le_mul_of_nonneg_left (show source B x i j^2 ≤
      density B x i + density B x j by linarith only [h₁,h₂]) hL]
  have h₄ : 2*Real.exp (-L)/|source B x i j| + Real.exp (-L) ≤ a := by
    rw [← le_sub_iff_add_le,div_le_iff₀ hp]
    linarith only [hl,mul_le_mul_of_nonneg_left (source_le B x i j) (Real.exp_pos (-L)).le]
  unfold err
  dsimp only
  rw [neg_mul,div_mul_cancel₀ _ hd.ne',div_mul_eq_mul_div,← mul_div_assoc,div_right_comm,
    ← add_div,← add_div]
  exact (div_le_div_of_nonneg_right (by linarith only [h₃,h₄]) hd.le)

theorem err_far_scalar {a b K : ℝ} (ha : 2*a ≤ 1) (hb : 0 < b) (hk : 2/b ≤ K) :
    2*a/b+1/b ≤ K := by
  rw [← add_div]
  exact (div_le_div_of_nonneg_right (by linarith only [ha]) hb.le).trans hk

theorem err_near_scalar {z g K ε c : ℝ} (hd : 0 < d) (_hg : 0 < g) (hk : 1/g ≤ K)
    (he : 0 ≤ ε) (hz : c ≤ z) (ha : 3*a ≤ ε*c) :
    2*a/d+1/g+a/d ≤ K+ε*(z/d) := by
  have h := div_le_div_of_nonneg_right (ha.trans (mul_le_mul_of_nonneg_left hz he)) hd.le
  rw [mul_div_assoc] at h
  rw [show 2*a/d+1/g+a/d = 1/g + 3*(a/d) by ring]
  rw [← mul_div_assoc ε]
  exact add_le_add hk h

end DirtyBH.Res
