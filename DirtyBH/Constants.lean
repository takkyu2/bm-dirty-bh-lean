module

public import DirtyBH.Geometry

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Scale

open HC Wire ProbabilityTheory

/-- Every stage starts from a concrete integer scale. -/
def len (n : ℕ) := 16^n
def P (n : ℕ) := 40 + 16*n + 2^n
def A (n : ℕ) := 10 * 4^n
def T (n : ℕ) := 6 + 16*n + P n
def fail (n : ℕ) : ℝ := (2^P n)⁻¹
def rate (n : ℕ) : ℝ := (2^A n)⁻¹
def width (W : ℝ) (n : ℕ) := W / 2^T n

theorem len_succ (n : ℕ) : len (n+1) = 16 * len n := pow_succ' _ _
theorem len_pos (n : ℕ) : 0 < len n := by unfold len; positivity
theorem rate_pos (n : ℕ) : 0 < rate n := by unfold rate; positivity
theorem fail_pos (n : ℕ) : 0 < fail n := by unfold fail; positivity

theorem width_pos {W : ℝ} (hW : 0 < W) (n : ℕ) : 0 < width W n := by
  unfold width; positivity

theorem width_le {W : ℝ} (hW : 0 < W) (n : ℕ) : width W n ≤ W :=
  div_le_self hW.le (one_le_pow₀ (by norm_num))

theorem cap_len (n : ℕ) : (cap (len n) : ℝ) = 2^(2+8*n) := by
  simp only [cap,len,Nat.cast_mul,Nat.cast_pow]
  rw [pow_add,pow_mul,← pow_mul, Nat.mul_comm n 2, pow_mul]
  norm_num

theorem fail_cost (n : ℕ) :
    (cap (len (n+1)) : ℝ)^2 * (fail n)^2 ≤ fail (n+1) / 2 := by
  rw [cap_len,fail,fail,inv_pow,← pow_mul,← pow_mul]
  rw [← div_eq_mul_inv,inv_eq_one_div,← div_mul_eq_div_div,div_le_div_iff₀ (by positivity)
    (by positivity)]
  simp only [one_mul,← pow_succ,← pow_add]
  apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
  unfold P
  rw [pow_succ]
  omega

theorem tail_cost {W : ℝ} (hW : 0 < W) (n : ℕ) :
    2 * (cap (len n):ℝ)^2 * (width W n/W) ≤ fail n / 2 := by
  rw [cap_len,width,fail,← pow_mul,show W / 2^T n / W = (2^T n)⁻¹ by field_simp]
  rw [← pow_succ',← div_eq_mul_inv,inv_eq_one_div,← div_mul_eq_div_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  simp only [one_mul,← pow_succ,← pow_add]
  apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
  unfold T
  omega

theorem decay_exponent (n : ℕ) :
    4 + 8*(n+1) + 3 + T (n+1) + A (n+1) ≤ 64 + A n * 8 := by
  unfold A T P
  simp only [pow_succ]
  induction n with
  | zero => norm_num
  | succ n ih => rw [pow_succ,pow_succ]; omega

theorem decay_cost {W t : ℝ} (hW : 0 < W) (ht : t ≤ W/2^64) {n k : ℕ}
    (hk : 4 + 8*n + 3 + T n + A n ≤ 64 + k) :
    cost t (len n) * ((2^k)⁻¹ * (8/width W n)) ≤ rate n := by
  rw [cost,cap_len,rate,width]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 4)) (by positivity)) (by positivity)) ?_
  have eq : 4 * (W / 2^64) * 2^(2+8*n) * ((2^k)⁻¹ * (8/(W/2^T n))) =
      (2:ℝ)^(4+8*n+3+T n) / 2^(64+k) := by
    simp only [pow_add]
    field_simp
    ring
  rw [eq,inv_eq_one_div,div_le_div_iff₀ (by positivity) (by positivity),← pow_add,one_mul]
  exact pow_le_pow_right₀ (by norm_num) hk

theorem start_cost {W t : ℝ} (hW : 0 < W) (ht : t ≤ W/2^64) :
    cost t (len 0) * (8/width W 0) ≤ rate 0 := by
  simpa using decay_cost (n := 0) (k := 0) hW ht (by decide)

theorem step_cost {W t : ℝ} (hW : 0 < W) (ht : t ≤ W/2^64) (n : ℕ) :
    cost t (len (n+1)) * ((rate n)^8 * (8/width W (n+1))) ≤ rate (n+1) := by
  rw [rate,inv_pow,← pow_mul]
  exact decay_cost hW ht (decay_exponent n)

end DirtyBH.Scale
