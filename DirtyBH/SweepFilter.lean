module

public import DirtyBH.SweepTail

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
theorem Sweep.edge {E : ℝ} (he : E ∈ Set.Icc (exp (v-u)) (exp (v-u)+2*exp (v-u-z))) :
    exp (-2*exp (-z)) ≤ bump (s/exp (-u)) E := by
  have hs := x.sp
  have hp : 0 < s/exp (-u) := by positivity
  have h : exp (v-u)*(s/exp (-u)) = log 2 := by
    rw [sub_eq_add_neg,exp_add,← x.centre]
    field_simp
  have h₁ : kernel (s/exp (-u)) E ≤ 1/2 := by
    rw [kernel,one_div,← exp_log (by norm_num : (0:ℝ)<2),← exp_neg,exp_le_exp]
    linarith only [h,mul_le_mul_of_nonneg_right he.1 hp.le]
  have h₂ : exp (-2*exp (-z))/2 ≤ kernel (s/exp (-u)) E := by
    rw [kernel,div_eq_mul_one_div,show (1:ℝ)/2 = exp (-log 2) by
      rw [exp_neg, exp_log (by norm_num), one_div],← exp_add,exp_le_exp]
    have hh := mul_le_mul_of_nonneg_right he.2 hp.le
    rw [add_mul,h,show exp (v-u-z) = exp (v-u)*exp (-z) by rw [← exp_add]; ring_nf,
      show 2*(exp (v-u)*exp (-z))*(s/exp (-u)) = 2*exp (-z)*log 2 by rw [← h]; ring] at hh
    linarith only [hh,mul_le_mul_of_nonneg_left log_two_lt_d9.le (exp_pos (-z)).le,exp_pos (-z)]
  unfold bump
  nlinarith only [h₂,mul_le_mul_of_nonneg_left h₁ (show 0 ≤ kernel (s/exp (-u)) E from (exp_pos _).le)]

theorem powBound (n : ℕ) : (2:ℝ)^n ≤ exp n := by
  rw [← log_le_log_iff (by positivity) (by positivity),log_exp,log_pow]
  exact mul_le_of_le_one_right (by positivity) (by linarith only [log_two_lt_d9])

include x in
theorem Sweep.near {E : ℝ} (he : E ∈ Set.Icc (exp (v-u)) (exp (v-u)+2*exp (v-u-z))) :
    exp (-z) ≤ bump (s/exp (-u)) E ^ ((2^n:ℕ)+1) := by
  have h₁ : (2:ℝ)^n + 1 ≤ 2*exp n := by
    linarith only [powBound n,one_le_exp_iff.mpr (show 0 ≤ (n:ℝ) by positivity)]
  have h₂ : 2*exp n * (2*exp (-z)) ≤ 1 := by
    rw [← log_le_log_iff (by positivity) (by positivity)]
    simp (disch := positivity)
    linarith only [x.gap,x.big, logBound (show (0:ℝ) < 2 by norm_num)]
  refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le (x.edge he) _)
  rw [← exp_nat_mul,exp_le_exp]
  push_cast
  linarith only [x.gap,x.big,h₂,mul_le_mul_of_nonneg_right h₁
    (show 0 ≤ 2*exp (-z) by positivity)]

include x in
theorem Sweep.far {E : ℝ} (he : 4*exp (-200*n) ≤ E) :
    |bump (s/exp (-u)) E ^ ((2^n:ℕ)+1)| ≤ exp (-u) := by
  have hs := x.sp
  have hp : 0 < s/exp (-u) := by positivity
  have hi := bump_range hp (le_trans (by positivity) he)
  rw [abs_of_nonneg (pow_nonneg hi.1 _),pow_succ]
  apply le_trans (mul_le_of_le_one_left hi.1 (pow_le_one₀ hi.1 hi.2))
  have hh : exp (3*n) ≤ 4*exp (-200*n)*(s/exp (-u)) := by
    rw [← log_le_log_iff (by positivity) (by positivity)]
    simp (disch := positivity)
    linarith only [x.freq,x.gap,x.tiny,x.big,log_nonneg (by norm_num : (1:ℝ) ≤ 4)]
  have hh' := hh.trans (mul_le_mul_of_nonneg_right he hp.le)
  unfold bump kernel
  apply le_trans (mul_le_of_le_one_right (by positivity)
    (sub_le_self _ (exp_pos _).le))
  rw [← log_le_log_iff (by positivity) (by positivity)]
  simp (disch := positivity)
  linarith only [x.long,x.tiny,x.gap,x.big,hh', logBound (show (0:ℝ) < 4 by norm_num)]

end DirtyBH.Res
