module

public import DirtyBH.Relative

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {α : Type} [Fintype α] [DecidableEq α] {a e : α → ℝ} {d u L : ℝ}

def integralCost (s : Finset α) (e a : α → ℝ) := ∑ k ∈ s, a k / e k
def atTime (s : Finset α) (e a : α → ℝ) (u : ℝ) :=
  ∑ k ∈ s, a k * Real.exp (-u*e k)

omit [Fintype α] [DecidableEq α] in
theorem atTime_ct (s : Finset α) (e a : α → ℝ) : Continuous (atTime s e a) := by
  unfold atTime
  fun_prop

theorem atTime_sub (a e : α → ℝ) (i : α) (u : ℝ) (hi : e i = 0) :
    atTime (univ.erase i) e a u = (∑ k, a k * Real.exp (-u*e k)) - a i := by
  rw [← add_sum_erase _ (fun k => a k * Real.exp (-u*e k)) (mem_univ i)]
  simp [atTime,hi]

def supported (s : Finset α) (e a : α → ℝ) (d : ℝ) :=
  (∀ k ∈ s, a k ≠ 0 → d ≤ e k) ∧ (∑ k ∈ s, |a k|) ≤ 1

omit [Fintype α] [DecidableEq α] in
theorem supported.tail {s : Finset α} (h : supported s e a d) (hu : 0 ≤ u) :
    |atTime s e a u| ≤ Real.exp (-u*d) := by
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_of_le_one_left (Real.exp_pos _).le h.2))
  rw [Finset.sum_mul]
  refine sum_le_sum fun k hk => ?_
  by_cases he : a k = 0
  · simp [he]
  rw [abs_mul,abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left (h.1 k hk he) (neg_nonpos.mpr hu)

theorem integral_piece {a e : ℝ} (h : a ≠ 0 → 0 < e) (L : ℝ) :
    (∫ u in (0:ℝ)..L, a*Real.exp (-u*e)) = a/e - (a*Real.exp (-L*e))/e := by
  by_cases ha : a = 0
  · simp [ha]
  have he := h ha
  have hh (u : ℝ) : -u*e = -e*u := by ring
  simp only [hh,intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_comp_mul_left _ (neg_ne_zero.mpr he.ne'),
    integral_exp,mul_zero,Real.exp_zero,smul_eq_mul]
  field_simp
  ring

omit [Fintype α] [DecidableEq α] in
theorem supported.residual {s : Finset α} (h : supported s e a d)
    (hd : 0 < d) (hl : 0 ≤ L) :
    |integralCost s e a - ∫ u in (0:ℝ)..L, atTime s e a u| ≤ Real.exp (-L*d)/d := by
  unfold integralCost atTime
  rw [intervalIntegral.integral_finsetSum (f := fun k u => a k * Real.exp (-u*e k))
    (fun _ _ => by apply Continuous.intervalIntegrable; fun_prop),← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_of_le_one_left (by positivity : 0 ≤ Real.exp (-L*d)/d) h.2))
  rw [Finset.sum_mul]
  refine sum_le_sum fun k hk => ?_
  rw [integral_piece (fun ha => hd.trans_le (h.1 k hk ha)),sub_sub_cancel]
  by_cases ha : a k = 0
  · simp [ha]
  have he := h.1 k hk ha
  rw [abs_div,abs_mul,abs_of_pos (Real.exp_pos _),abs_of_pos (hd.trans_le he),mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (div_le_div_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left he (neg_nonpos.mpr hl))) (hd.le.trans he)).trans
    (div_le_div_of_nonneg_left (Real.exp_pos _).le hd he)

end DirtyBH.Res
