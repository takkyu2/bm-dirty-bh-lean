module

public import DirtyBH.SweepWell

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
theorem Sweep.long : 4*u ≤ exp (3*n) := by
  refine (mul_le_mul_of_nonneg_left x.time (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  rw [← log_le_log_iff (by positivity) (by positivity)]
  simp (disch := positivity)
  linarith only [x.big, logBound (show (0:ℝ) < 4 by norm_num)]

include x in
theorem Sweep.total :
    2*K+exp (-5*n)*(log (exp (-200*n))-log (exp (v-u))) ≤ 2*K+1 := by
  rw [log_exp,log_exp]
  apply add_le_add_right
  refine (mul_le_mul_of_nonneg_left (show -200*(n:ℝ)-(v-u) ≤ exp (2*n) by
    linarith only [x.big,x.below,x.time]) (exp_pos _).le).trans ?_
  rw [← log_le_log_iff (by positivity) (by positivity)]
  simp (disch := positivity)
  linarith only [x.big]

include x in
theorem Sweep.tail :
    3*exp (-exp (3*n)) ≤ exp (-10*n)*exp (-2*u) := by
  rw [← log_le_log_iff (by positivity) (by positivity)]
  simp (disch := positivity)
  linarith only [x.big,x.tiny,x.gap,x.long, logBound (show (0:ℝ) < 3 by norm_num)]

/-- Explicit simultaneous choices for both grids, the differential estimate
and the amplitude and projection thresholds. -/
def Sweep.tolerances : Tolerances (exp (-200*n)) (exp (-300*n)) c K
    (exp (v-u)) (exp (-z/2)) (exp (v-u-z)) (exp (-z)) where
  T := exp (-100*n)
  ε := exp (-80*n)
  ζ := exp (-180*n)
  L := exp (3*n)
  M := 2*K+1
  a := exp (-10*n)
  e := exp (-5*n)
  α := exp (-2*u)
  m := exp (v-u)/(2*B)
  u := B
  prec := x.prec
  positive := exp_pos _
  width := exp_pos _
  fine := by
    have hb := x.bpos
    rw [← log_lt_log_iff (by positivity) (by positivity)]
    simp (disch := positivity)
    linarith only [x.gap,x.big,x.scale,logBound hb, logBound (show (0:ℝ) < 2 by norm_num)]
  small := by
    have hb := x.bpos
    rw [← log_le_log_iff (by positivity) (by positivity)]
    simp (disch := positivity)
    linarith only [x.gap,x.tiny,x.big,x.above,log_nonneg x.reserve]
  band := x.band
  twice := x.twice
  time := by positivity
  absErr := by positivity
  half := by
    rw [← log_le_log_iff (by positivity) (by positivity)]
    simp (disch := positivity)
    linarith only [x.big, logBound (show (0:ℝ) < 2 by norm_num)]
  relative := by positivity
  shift := by
    have hc := x.pos
    rw [← log_le_log_iff (by positivity) (by positivity)]
    simp (disch := positivity)
    linarith only [x.big,x.cost', logBound (show (0:ℝ) < 3 by norm_num)]
  floor := by positivity
  tail := x.tail
  contact := by
    rw [← log_le_log_iff (by positivity) (by positivity)]
    simp (disch := positivity)
    linarith only [x.big, logBound (show (0:ℝ) < 4 by norm_num), logBound (show (0:ℝ) < 6 by norm_num)]
  transfer := by
    rw [← log_le_log_iff (by positivity) (by positivity)]
    simp (disch := positivity)
    linarith only [x.big, logBound (show (0:ℝ) < 8 by norm_num)]
  reserve := x.bpos.le
  loss := x.loss
  margin := by
    have hb := x.bpos
    field_simp
    exact le_rfl
  exponent := by linarith only [x.large]
  total := x.total
  initial := by
    rw [← log_lt_log_iff (by positivity) (by positivity)]
    simp (disch := positivity)
    linarith only [x.work,x.below,x.tiny,x.big,x.gap]
  final := by
    rw [← log_lt_log_iff (by positivity) (by positivity)]
    simp (disch := positivity)
    linarith only [x.work,x.big]
  gain := by
    have hc := x.pos
    rw [← log_le_log_iff (by positivity) (by positivity)]
    simp (disch := positivity)
    linarith only [x.big,x.gap,x.work,x.cost', logBound (show (0:ℝ) < 2 by norm_num)]

end DirtyBH.Res
