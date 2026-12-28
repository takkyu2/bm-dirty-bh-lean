module

public import DirtyBH.SweepReach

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

def coarseGrid (n : ℕ) := ⌈exp (402*n)⌉₊

def fineGrid (u z : ℝ) := ⌈exp (u+2*z)⌉₊

theorem grid_cost {a b : ℝ} (ha : 0 ≤ a) (hb : 3 ≤ b) :
    (⌈exp a⌉₊:ℝ) + 1 ≤ exp (a+b) := by
  have h₁ : 1 ≤ exp a := one_le_exp_iff.mpr ha
  have h₂ : 3 ≤ exp b := by linarith only [hb,add_one_le_exp b]
  rw [exp_add]
  linarith only [mul_le_mul_of_nonneg_left h₂ (exp_pos a).le,h₁,
    Nat.ceil_lt_add_one (exp_pos a).le]

include x in
theorem Sweep.coarse : (coarseGrid n:ℝ) + 1 ≤ exp (403*n) := by
  rw [show 403*(n:ℝ) = 402*n+n by ring]
  exact grid_cost (by positivity) (by linarith only [x.big])

include x in
theorem Sweep.fine : (fineGrid u z:ℝ) + 1 ≤ exp (u+3*z) := by
  rw [show u+3*z = u+2*z+z by ring]
  exact grid_cost (by linarith only [x.big,x.gap,x.tiny]) (by linarith only [x.gap,x.big])

include x in
theorem Sweep.cover : 4*W ≤ coarseGrid n * exp (-400*n) := by
  have hW := x.hw.width
  unfold coarseGrid
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (exp_pos _).le)
  rw [← log_le_log_iff (by positivity) (by positivity)]
  simp (disch := positivity)
  linarith only [x.big,x.width, logBound (show (0:ℝ) < 4 by norm_num)]

include x in
theorem Sweep.steps : K*exp (-200*n) ≤ fineGrid u z * exp (v-u-z) := by
  have hk := x.kpos
  unfold fineGrid
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (exp_pos _).le)
  rw [← log_le_log_iff (by positivity) (by positivity)]
  simp (disch := positivity)
  linarith only [x.big,x.work,x.below,x.gap,logBound hk]

end DirtyBH.Res
