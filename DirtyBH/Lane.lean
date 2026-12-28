module

public import DirtyBH.SweepGrids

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

/-- Numerical conditions on the spacing scale m and number of steps L. -/
structure Lane (k n m L : ℕ) (u z : ℝ) : Prop where
  fit : Fit (n+3) (len m) L (n^2) k
  rate : 4*u ≤ (L:ℝ)*4^m
  depth : 10000*(n:ℝ) ≤ (2:ℝ)^m
  short : len m ≤ L
  size : (L:ℝ) ≤ exp n
  cheap : 1000000*(n:ℝ)^5*L ≤ z

variable (y : Lane k n m L u z)

include x y in
theorem Sweep.axis :
    Scale.cost t (L*(8*len m)) * (2*exp (300*n)) ≤ exp (400*n) := by
  have ht := x.hw.ht
  have hh : (cap (L*(8*len m)):ℝ) ≤ exp (10*n) := by
    refine le_trans (b := (cap (len (n+3)):ℝ)) ?_ ?_
    · norm_cast
      unfold cap
      have := y.fit.inner
      gcongr
      omega
    rw [cap_len]
    refine (powBound _).trans (exp_le_exp.mpr ?_)
    push_cast
    linarith only [x.big]
  unfold Scale.cost
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh (by positivity)) (by positivity)).trans ?_
  rw [← log_le_log_iff (by positivity) (by positivity)]
  simp (disch := positivity)
  linarith only [x.big,x.hop, logBound (show (0:ℝ) < 4 by norm_num), logBound (show (0:ℝ) < 2 by norm_num)]

include x y in
theorem Sweep.step : (8*len m:ℕ)*(14*(n:ℝ)) ≤ z/2 := by
  have h₁ : (len m:ℝ) ≤ L := by exact_mod_cast y.short
  have h₂ : (n:ℝ) ≤ (n:ℝ)^5 := le_self_pow₀ (by linarith only [x.big]) (by decide)
  push_cast
  linarith only [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) L),y.cheap,x.toFine.zpos]

include x y in
theorem Sweep.endpoint :
    (exp (400*n)*Scale.rate m)^L ≤ exp (v-u)^2 := by
  have h : 10000*(n:ℝ) ≤ (4:ℝ)^m := y.depth.trans
    (pow_le_pow_left₀ (by norm_num) (by norm_num) m)
  have hs : exp (400*n)*Scale.rate m ≤ exp (-(4:ℝ)^m) := by
    unfold Scale.rate Scale.A
    rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity)
      (by positivity),log_exp,log_inv,log_pow,log_exp]
    push_cast
    linarith only [h,x.big,mul_le_mul_of_nonneg_left log_two_gt_d9.le
      (show 0 ≤ (4:ℝ)^m by positivity)]
  have hr : 0 < Scale.rate m := rate_pos m
  refine (pow_le_pow_left₀ (by positivity) hs L).trans ?_
  rw [← exp_nat_mul,← exp_nat_mul,exp_le_exp]
  push_cast
  linarith only [y.rate,x.below,x.tiny,x.gap,x.big]

end DirtyBH.Res
