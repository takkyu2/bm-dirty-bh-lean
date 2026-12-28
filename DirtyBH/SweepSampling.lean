module

public import DirtyBH.Lane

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
variable (y : Lane k n m L u z)

include x y in
theorem Sweep.failure : fail m ≤ exp (-100*n) := by
  rw [fail,← log_le_log_iff (by positivity) (by positivity),log_exp,log_inv,log_pow]
  have hh : 10000*(n:ℝ) ≤ (Scale.P m:ℝ) := by
    refine y.depth.trans ?_
    exact_mod_cast (by unfold Scale.P; omega : 2^m ≤ Scale.P m)
  linarith only [hh,x.big,mul_le_mul_of_nonneg_left log_two_gt_d9.le
    (Nat.cast_nonneg (α := ℝ) (Scale.P m))]

include x in
theorem Sweep.card' : (Fintype.card (Patch (n+3+1)):ℝ) + 1 ≤ 2*exp (10*n) := by
  linarith only [x.card,one10 n]

include x y in
theorem Sweep.uniform : ((Fintype.card (Patch (n+3+1)):ℝ)+1) *
    (Fintype.card (Patch (n+3+1))*fail m) ≤ 1/4 := by
  have hp := fail_pos m
  calc
    _ ≤ 2*exp (10*n)*(exp (10*n)*exp (-100*n)) := by
      gcongr
      · exact x.card'
      · exact x.card
      · exact x.failure y
    _ ≤ _ := by
      rw [← log_le_log_iff (by positivity) (by positivity)]
      simp (disch := positivity)
      linarith only [x.big, logBound (show (0:ℝ) < 2 by norm_num), logBound (show (0:ℝ) < 4 by norm_num)]

include x y in
theorem Sweep.sampling :
    Sampling (Patch (n+3+1)) W μ t τ (exp (-200*n)) c (exp (-z/2)) (exp (300*n)) K
      (exp (-400*n)) (exp (v-u-z)) (exp (-600*n)) (exp (-300*n)) (exp (400*n))
      (exp (v-u)) (2*k) (cap (k+1)) m (n^2) (8*len m) L (coarseGrid n) (fineGrid u z) :=
  ⟨x.well,x.resolution,x.reach (x.step y),delta_le n,x.inside,x.cover,x.steps,
    (exp_pos _).le,x.endpoint y,x.ordinary,x.uniform y⟩

end DirtyBH.Res
