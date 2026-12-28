module

public import DirtyBH.SweepFilter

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
theorem Sweep.card : (Fintype.card (Patch (n+3+1)):ℝ) ≤ exp (10*n) := by
  refine (Nat.cast_le.mpr (patch_size _)).trans ?_
  rw [cap_len]
  refine (powBound _).trans (exp_le_exp.mpr ?_)
  push_cast
  linarith only [x.big]

include x in
theorem Sweep.budget : Band.budget (n+3) ≤ exp (20*n) := by
  rw [Band.budget,cap_len,← pow_mul]
  refine (powBound _).trans (exp_le_exp.mpr ?_)
  push_cast
  linarith only [x.big]

def Sweep.visible {g : Packet L} (hg : windowed g)
    (hf : ∀ E, wave g E = bump (s/exp (-u)) E ^ ((2^n:ℕ)+1)) :
    Visible (n+3) g x.tolerances where
  σ := exp (-u/3)
  time := exp (210*n)
  leak := exp (-u)
  window := hg
  inBand := by intro E he; rw [hf]; exact x.near he
  outBand := by intro E he; rw [hf]; exact x.far he
  nn := by positivity
  residual := by
    refine (mul_le_mul_of_nonneg_right x.budget (exp_pos _).le).trans ?_
    rw [← log_le_log_iff (by positivity) (by positivity)]
    simp (disch := positivity)
    linarith only [x.big,x.tiny,x.gap, logBound (show (0:ℝ) < 32 by norm_num)]
  positive := by positivity
  half := x.half
  small := by
    have hc := x.pos
    rw [← log_le_log_iff (by positivity) (by positivity)]
    simp (disch := positivity)
    linarith only [x.gap,x.big,x.cost']
  position := by
    change 4*exp (-80*n)*_ ≤ _
    refine (mul_le_mul_of_nonneg_left x.budget (by positivity)).trans ?_
    rw [← log_le_log_iff (by positivity) (by positivity)]
    simp (disch := positivity)
    linarith only [x.big, logBound (show (0:ℝ) < 4 by norm_num), logBound (show (0:ℝ) < 2 by norm_num)]
  splitting := by
    refine (show exp (v-u)+2*exp (v-u-z) ≤ 2*exp (v-u) by
      linarith only [x.twice]).trans ?_
    rw [← log_le_log_iff (by positivity) (by positivity)]
    simp (disch := positivity)
    linarith only [x.above,x.gap,x.tiny,x.big,log_nonneg (by norm_num : (1:ℝ) ≤ 4), logBound (show (0:ℝ) < 2 by norm_num)]
  ratio := ⟨(exp_pos _).le,exp_le_one_iff.mpr (by linarith only [x.toFine.upos])⟩
  error := by
    refine (mul_le_mul_of_nonneg_left x.budget (by positivity)).trans ?_
    rw [← log_le_log_iff (by positivity) (by positivity)]
    simp (disch := positivity)
    linarith only [x.big,x.gap,x.tiny, logBound (show (0:ℝ) < 3 by norm_num), logBound (show (0:ℝ) < 2 by norm_num)]
  past := by positivity
  short := by
    refine (mul_le_mul_of_nonneg_left (show exp (v-u)+2*exp (v-u-z) ≤ 2*exp (v-u) by
      linarith only [x.twice]) (by positivity)).trans ?_
    rw [← log_le_log_iff (by positivity) (by positivity)]
    simp (disch := positivity)
    linarith only [x.above,x.gap,x.tiny,x.big, logBound (show (0:ℝ) < 2 by norm_num)]
  tiny := by
    have h : exp (2*n) ≤ exp (210*n)*(4*exp (-200*n)) := by
      rw [← log_le_log_iff (by positivity) (by positivity)]
      simp (disch := positivity)
      linarith only [x.big,log_nonneg (by norm_num : (1:ℝ) ≤ 4)]
    rw [exp_le_exp]
    linarith only [h,x.time,x.tiny,x.gap,x.big]

end DirtyBH.Res
