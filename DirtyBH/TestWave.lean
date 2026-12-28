module

public import DirtyBH.Harmonic

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Band

open HC Wire Scale Pressure Optics Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {L k n : ℕ} {u r : ℝ} {R : Measure ℝ} {a : Bool}

def cosTest (a : Bool) (z : Torus L → ℝ) (x : Torus L) :=
  Real.cos (arg a x) / freq L + z x * Real.sin (arg a x)

def sinTest (a : Bool) (z : Torus L → ℝ) (x : Torus L) :=
  Real.sin (arg a x) / freq L - z x * Real.cos (arg a x)

def score (q d z c : ℝ) := c * (second q d + 2 * z * first q d) - |c| * z^2

theorem test_eq (a : Bool) (z : Torus L → ℝ) (x y : Torus L) :
    cosTest a z x * cosTest a z y + sinTest a z x * sinTest a z y =
      1 / (freq L)^2 - second (freq L) (direction a y x) +
      (z y - z x) * first (freq L) (direction a y x) +
      z x * z y * Real.cos (freq L * direction a y x) := by
  have h := freq_pos (Nat.zero_lt_of_lt x.1.isLt)
  rw [first_eq h,second_eq h,(phase a x y).1,(phase a x y).2,Real.cos_sub,Real.sin_sub]
  unfold cosTest sinTest
  ring

theorem cross_bound (x y c d : ℝ) :
    2 * (c * (x*y*Real.cos d)) ≤ |c| * x^2 + |c| * y^2 := by
  calc
    _ ≤ 2*|c * (x*y*Real.cos d)| := mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)
    _ ≤ 2*(|c| * |x*y|) := by
      rw [abs_mul,abs_mul (x*y)]
      gcongr
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    _ ≤ _ := by
      have h : 2*|x*y| ≤ x^2+y^2 := by
        rw [abs_mul]
        nlinarith [sq_nonneg (|x|-|y|),sq_abs x,sq_abs y]
      linarith only [mul_le_mul_of_nonneg_left h (abs_nonneg c)]

theorem pair_score (a : Bool) (z : Torus L → ℝ) (x y : Torus L) (c : ℝ) :
    score (freq L) (direction a y x) (z x) c + score (freq L) (direction a x y) (z y) c +
      2 * c * (cosTest a z x * cosTest a z y + sinTest a z x * sinTest a z y) ≤
      c * (2 * (1 / (freq L)^2)) := by
  have ht := freq_pos (Nat.zero_lt_of_lt x.1.isLt)
  rw [test_eq,score,score,dir_skew a x y]
  have h := cross_bound (z x) (z y) c (freq L * direction a y x)
  rw [show first (freq L) (-direction a y x) = -first (freq L) (direction a y x) by
        rw [first_eq ht,first_eq ht,mul_neg,Real.sin_neg,neg_div],
      show second (freq L) (-direction a y x) = second (freq L) (direction a y x) by
        rw [second_eq ht,second_eq ht,mul_neg,Real.cos_neg]]
  linarith only [h]

theorem score_sum {C : Torus L → Torus L → ℝ}
    (hs : ∀ x y, C x y = C y x)
    (hz : ∀ x, ∑ y, C x y = 0)
    (hp : ∀ f : Torus L → ℝ, 0 ≤ ∑ x, ∑ y, C x y * (f x * f y))
    (a : Bool) (z : Torus L → ℝ) :
    (∑ x, ∑ y, score (freq L) (direction a y x) (z x) (C x y)) ≤ 0 := by
  let F x y := score (freq L) (direction a y x) (z x) (C x y)
  let A := cosTest a z
  let B := sinTest a z
  have h : (∑ x, ∑ y, (F x y + F y x + 2 * (C x y * (A x * A y)) +
      2 * (C x y * (B x * B y)))) ≤
      ∑ x, ∑ y, C x y * (2 * (1/(freq L)^2)) := by
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    unfold F A B
    rw [hs y x]
    linarith only [pair_score a z x y (C x y)]
  have hc : (∑ x, ∑ y, F y x) = ∑ x, ∑ y, F x y := sum_comm
  simp only [sum_add_distrib,← Finset.mul_sum,← sum_mul,hz,zero_mul,sum_const_zero,hc] at h
  change (∑ x, ∑ y, F x y) ≤ 0
  linarith only [hp A,hp B,h]

end DirtyBH.Band
