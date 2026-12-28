module

public import DirtyBH.SweepResolution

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

theorem delta_le (n : ℕ) : exp (-600*n) ≤ exp (-400*n) :=
  exp_le_exp.mpr (by linarith only [Nat.cast_nonneg (α := ℝ) n])

include x in
theorem Sweep.count : (2:ℝ)^(Fintype.card (Patch (n+3+1))) ≤ exp (exp (10*n)) :=
  (powBound _).trans (exp_le_exp.mpr x.card)

include x in
theorem Sweep.speed : 10*exp (10*n) ≤ exp (300*n)*exp (-200*n) := by
  rw [← log_le_log_iff (by positivity) (by positivity)]
  simp (disch := positivity)
  linarith only [x.big, logBound (show (0:ℝ) < 10 by norm_num)]

include x in
theorem Sweep.jump : jumpCost (Patch (n+3+1)) W μ t ≤ exp (14*n) := by
  have ht := x.hw.ht
  have hw := x.hw.width
  unfold jumpCost
  refine le_trans (b := 4 * (exp (10*n) * (W+|μ|+4*t))/t) (by gcongr; exact x.card) ?_
  rw [← log_le_log_iff (by positivity) (by positivity)]
  simp (disch := positivity)
  linarith only [x.big,x.slope,x.hop', logBound (show (0:ℝ) < 4 by norm_num)]

include x in
theorem Sweep.reach (h : (8*len m:ℕ)*(14*(n:ℝ)) ≤ z/2) :
    Reach (Patch (n+3+1)) W μ t (exp (-200*n)) (4*exp (-400*n)) (exp (-600*n)) c
      (exp (300*n)) (exp (v-u)) (exp (-z/2)) (8*len m) := by
  have speed := x.speed
  rw [neg_mul] at speed
  have hc := x.pos
  refine ⟨x.hw.ht,x.hw.width,exp_pos _,?_,?_,by positivity,?_,?_,?_,?_⟩
  · rw [← log_lt_log_iff (by positivity) (by positivity)]
    simp (disch := positivity)
    linarith only [x.big,x.above,x.tiny,x.gap,x.cost']
  · rw [← log_le_log_iff (by positivity) (by positivity)]
    simp (disch := positivity)
    linarith only [x.big,x.above,x.tiny,x.gap,x.cost', logBound (show (0:ℝ) < 4 by norm_num)]
  · refine (mul_le_mul_of_nonneg_left (show 4*exp (-400*n)+2*exp (-600*n) ≤
      6*exp (-400*n) by linarith only [delta_le n]) (exp_pos _).le).trans ?_
    rw [← log_le_log_iff (by positivity) (by positivity)]
    simp (disch := positivity)
    linarith only [x.big, logBound (show (0:ℝ) < 6 by norm_num)]
  · refine (mul_le_mul_of_nonneg_right x.count (exp_pos _).le).trans ?_
    rw [← log_le_log_iff (by positivity) (by positivity)]
    simp (disch := positivity)
    linarith only [speed,one10 n]
  · have hu : u ≤ exp (10*n) := x.time.trans (exp_le_exp.mpr (by linarith only [x.big]))
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) x.count 2)
      (exp_pos _).le).trans ?_
    rw [← log_le_log_iff (by positivity) (by positivity)]
    simp (disch := positivity)
    linarith only [speed,one10 n,hu,x.below,x.tiny,x.gap,x.big]
  · have ht := jump_nn (Patch (n+3+1)) x.hw.width.le x.hw.ht.le μ
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht x.jump _) (exp_pos _).le).trans ?_
    rw [← exp_nat_mul,← exp_add,exp_le_one_iff]
    linarith only [h]

end DirtyBH.Res
