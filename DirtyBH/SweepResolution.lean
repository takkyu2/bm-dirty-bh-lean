module

public import DirtyBH.SweepVisible

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

open Band Real
variable {τ c K B s v u z : ℝ} {k n m L : ℕ}
attribute [local simp] log_mul log_div log_inv log_pow
variable (x : Sweep W μ t τ c K B s v k n u z)

theorem one10 (n : ℕ) : 1 ≤ exp (10*n) := one_le_exp_iff.mpr (by positivity)

include x in
theorem Sweep.resolution : Resolution (Patch (n+3+1)) t (exp (-200*n))
    (exp (-600*n)) (exp (-300*n)) (n^2) := by
  have ht := x.hw.ht
  constructor
  · refine (mul_le_mul_of_nonneg_right (show 102+5*(Fintype.card (Patch (n+3+1)):ℝ) ≤
      107*exp (10*n) by linarith only [x.card,one10 n]) (exp_pos _).le).trans ?_
    rw [← log_le_log_iff (by positivity) (by positivity)]
    simp (disch := positivity)
    linarith only [x.big,x.hop', logBound (show (0:ℝ) < 107 by norm_num)]
  · calc
      _ ≤ exp (10*n)^2*t*(1/2:ℝ)^(n^2) := by gcongr; exact x.card
      _ ≤ _ := by
        rw [← log_le_log_iff (by positivity) (by positivity)]
        simp (disch := positivity)
        have h : 10000*(n:ℝ) ≤ (n:ℝ)^2 := by
          nlinarith only [x.big]
        linarith only [x.big,h,x.hop,mul_le_mul_of_nonneg_left log_two_gt_d9.le
          (sq_nonneg (n:ℝ))]
  · rw [← log_le_log_iff (by positivity) (by positivity)]
    simp (disch := positivity)
    linarith only [x.big, logBound (show (0:ℝ) < 100 by norm_num)]
  · rw [← log_le_log_iff (by positivity) (by positivity)]
    simp (disch := positivity)
    linarith only [x.big, logBound (show (0:ℝ) < 8 by norm_num)]
  · rw [← log_lt_log_iff (by positivity) (by positivity)]
    simp (disch := positivity)
    linarith only [x.big, logBound (show (0:ℝ) < 4 by norm_num)]

include x in
theorem Sweep.allow :
    allowance (Patch (n+3+1)) (exp (-200*n)) ≤ exp (-170*n) := by
  refine le_trans (b := 132*exp (10*n)*exp (-200*n)) ?_ ?_
  · unfold allowance
    rw [← add_mul]
    gcongr
    linarith only [x.card,one10 n]
  rw [← log_le_log_iff (by positivity) (by positivity)]
  simp (disch := positivity)
  linarith only [x.big, logBound (show (0:ℝ) < 132 by norm_num)]

include x in
theorem Sweep.inside :
    allowance (Patch (n+3+1)) (exp (-200*n)) ≤ τ := by
  have hτ := x.hw.pos
  refine x.allow.trans ?_
  rw [← log_le_log_iff (by positivity) (by positivity)]
  simp (disch := positivity)
  linarith only [x.big,x.toll]

include x in
theorem Sweep.ordinary : Fintype.card (Patch (n+3+1)) *
    (allowance (Patch (n+3+1)) (exp (-200*n))/W) ≤ 1/4 := by
  have hW := x.hw.width
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right x.allow hW.le)
    (Nat.cast_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_right x.card (by positivity)).trans ?_
  rw [← log_le_log_iff (by positivity) (by positivity)]
  simp (disch := positivity)
  linarith only [x.big,x.width', logBound (show (0:ℝ) < 4 by norm_num)]

end DirtyBH.Res
