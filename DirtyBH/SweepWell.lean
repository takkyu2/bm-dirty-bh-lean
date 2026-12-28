module

public import DirtyBH.Sweep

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

include x in
theorem Sweep.prec : Precision (exp (-300*n)) (exp (-100*n)) c (exp (-180*n)) (exp (-80*n)) := by
  have hc := x.pos
  refine ⟨hc,by positivity,?_,?_,?_,?_,?_,by positivity,?_⟩
  · rw [← log_le_log_iff (by positivity) (by positivity)]
    simp (disch := positivity)
    linarith only [x.cost', x.big]
  · rw [← log_le_log_iff (by positivity) (by positivity)]
    simp (disch := positivity)
    linarith only [x.cost', x.big]
  · rw [← log_le_log_iff (by positivity) (by positivity)]
    simp (disch := positivity)
    linarith only [x.big, logBound (show (0:ℝ) < 2 by norm_num)]
  · rw [← log_le_log_iff (by positivity) (by positivity)]
    simp (disch := positivity)
    linarith only [x.big, x.cost', log_nonneg (by norm_num : (1:ℝ) ≤ 32), logBound (show (0:ℝ) < 9 by norm_num)]
  · have hp : 4*exp (-300*n) ≤ exp (-80*n)^2/2 := by
      rw [← log_le_log_iff (by positivity) (by positivity)]
      simp (disch := positivity)
      linarith only [x.big, logBound (show (0:ℝ) < 4 by norm_num), logBound (show (0:ℝ) < 2 by norm_num)]
    have hq : 2*exp (-180*n) ≤ exp (-80*n)^2/2 := by
      rw [← log_le_log_iff (by positivity) (by positivity)]
      simp (disch := positivity)
      linarith only [x.big, logBound (show (0:ℝ) < 2 by norm_num)]
    linarith only [hp,hq]
  · rw [← log_le_log_iff (by positivity) (by positivity)]
    simp (disch := positivity)
    linarith only [x.big, x.cost', logBound (show (0:ℝ) < 4 by norm_num)]

include x in
theorem Sweep.well : WellScale W t τ (2*k) (cap (k+1)) (exp (-200*n)) c K (exp (-400*n)) := by
  have hW := x.hw.width
  have hτ := x.hw.pos
  have hK := x.kpos
  have hr := coreCost_pos x.hw.ht (show 0 < 4*W by positivity) (2*k) (cap (k+1))
  have hd := x.cost
  rw [log_mul hr.ne' (by positivity)] at hd
  refine ⟨by positivity,by positivity,?_,?_,x.large,?_,?_,x.see,x.shift⟩
  · rw [← log_le_log_iff (by positivity) (by positivity)]
    simp (disch := positivity)
    linarith only [x.big, logBound (show (0:ℝ) < 400 by norm_num)]
  · rw [← log_le_log_iff (by positivity) (by positivity)]
    simp (disch := positivity)
    linarith only [x.big,x.toll, logBound (show (0:ℝ) < 110 by norm_num)]
  · rw [← log_le_log_iff (by positivity) (by positivity)]
    simp (disch := positivity)
    linarith only [x.big,x.work,x.toll,logBound hK]
  · rw [← log_le_log_iff (by positivity) (by positivity)]
    simp (disch := positivity)
    linarith only [x.big,hd, logBound (show (0:ℝ) < 160 by norm_num)]

include x in
theorem Sweep.half : exp (-z) ≤ 1/2 := by
  rw [← log_le_log_iff (by positivity) (by positivity)]
  simp (disch := positivity)
  linarith only [x.big,x.gap, logBound (show (0:ℝ) < 2 by norm_num)]

include x in
theorem Sweep.twice : 2*exp (v-u-z) ≤ exp (v-u) := by
  rw [← log_le_log_iff (by positivity) (by positivity)]
  simp (disch := positivity)
  linarith only [x.big,x.gap, logBound (show (0:ℝ) < 2 by norm_num)]

include x in
theorem Sweep.band : exp (v-u)+2*exp (v-u-z) ≤ exp (-200*n) := by
  have h : 2*exp (v-u) ≤ exp (-200*n) := by
    rw [← log_le_log_iff (by positivity) (by positivity)]
    simp (disch := positivity)
    linarith only [x.big,x.gap,x.tiny,x.above, logBound (show (0:ℝ) < 2 by norm_num)]
  linarith only [x.twice,h]

end DirtyBH.Res
