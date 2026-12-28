module

public import DirtyBH.PlaneBound

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {v : I → ℝ} {B : Basis (ham v μ J)} {j k : Conf I} {F : Vec I} {g d C : ℝ}

theorem Second.leakage (h : Second B j k g) (hJ : ∀ a b, 0 ≤ J a b) (hg : 0 < g)
    (hd : B.e k - B.e j ≤ d^2*g) :
    1 - (mode B (absolute (B.ket k)) j ^ 2 + mode B (absolute (B.ket k)) k ^ 2) ≤ d^2 := by
  have he := h.ray (h.sector ▸ (B.fixed k).abs : inSector (absolute (B.ket k)) (B.q j)) hg.le
  have hh := abs_energy (v := v) (μ := μ) hJ (B.ket k)
  rw [abs_norm,B.normal] at he
  rw [B.energy] at hh
  apply le_of_mul_le_mul_right _ hg
  linarith only [hd,he,hh]

theorem Second.over (h : Second B j k g) (hJ : ∀ a b, 0 ≤ J a b) (hg : 0 < g)
    (x : I) : |occ B x j k| ≤ |mode B (absolute (B.ket k)) j| := by
  have h₁ := h.stays (d := min g (B.e k-B.e j)) (min_le_left _ _) (min_le_right _ _)
  rw [← abs_vector h₁ (lt_min hg (sub_pos.mpr h.pos)) hJ,occ,hop,occupied,B.element,dotProduct]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ => ?_)
  rw [mulVec_diagonal,pop]
  split <;> simp
  positivity

/-- In a low doublet, a local density transition and a diagonal contrast
force a transition of the full diagonal observable. -/
theorem Second.contrast (h : Second B j k g) (hJ : ∀ a b, 0 ≤ J a b) (hg : 0 < g)
    (hd : B.e k - B.e j ≤ d^2*g) (hd₀ : 0 ≤ d) (hs : d ≤ 1)
    (hf : ∀ m, |F m| ≤ C) (hc : 0 ≤ C) (x : I) :
    occ B x j k^2 * |rotate B.U (diagonal F) k k - rotate B.U (diagonal F) j j| ≤
    2*|rotate B.U (diagonal F) j k| + 3*d*C := by
  let w := absolute (B.ket k)
  have hw : w ⬝ᵥ w = 1 := (abs_norm _).trans (B.normal k)
  have hp (l) : |mode B w l| ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [sq_abs,one_pow,← hw]
    exact mode_one _ _ _
  have hn := dot_nn (w-plane B j k w)
  rw [plane_err B h.diff,hw] at hn
  have hb := h.leakage hJ hg hd
  have hm : |rotate B.U (diagonal F) k k| ≤ C := by
    rw [B.element]
    simpa using diag_bounded hf hc (f := B.ket k) (g := B.ket k) (a := 1) (b := 1)
      (by simp) (by simp) zero_le_one zero_le_one
  have hh := diag_change hf hc hw.le (g := plane B j k w) (by
    rw [plane_sq B h.diff]; linarith only [hn]) hd₀ (by rw [plane_err B h.diff,hw]; exact hb)
  rw [plane_element,show w ⬝ᵥ diagonal F *ᵥ w = rotate B.U (diagonal F) k k by
    rw [B.element]; exact diag_abs _ _] at hh
  exact (mul_le_mul_of_nonneg_right (sq_le_sq.mpr (h.over hJ hg x))
    (abs_nonneg _)).trans (plane_scalar (hp j) (hp k) hn hb hd₀ hs hm hh)

end DirtyBH.Res
