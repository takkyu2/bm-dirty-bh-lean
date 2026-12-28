module

public import DirtyBH.PairHeat

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Wire


open NormedSpace
open scoped Matrix.Norms.Operator

variable {α : Type} [Fintype α] [DecidableEq α]

def NN (A : Sq α) := ∀ m n, 0 ≤ A m n

variable {A B : Sq α}

omit [Fintype α] [DecidableEq α] in
theorem NN.add (h : NN A) (k : NN B) : NN (A+B) :=
  fun m n => add_nonneg (h m n) (k m n)

omit [Fintype α] [DecidableEq α] in
theorem NN.scale {t : ℝ} (ht : 0 ≤ t) (h : NN A) : NN (t • A) :=
  fun m n => mul_nonneg ht (h m n)

omit [DecidableEq α] in
theorem NN.mul (h : NN A) (k : NN B) : NN (A*B) := by
  intro m n
  rw [Matrix.mul_apply]
  exact sum_nonneg fun i _ => mul_nonneg (h _ _) (k _ _)

omit [DecidableEq α] in
theorem NN.tr (h : NN A) : 0 ≤ trace A := sum_nonneg fun m _ => h m m

omit [Fintype α] in
theorem NN.one : NN (1 : Sq α) := by
  intro m n; simp [Matrix.one_apply]; split <;> norm_num

theorem NN.pow (h : NN A) (k : ℕ) : NN (A ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact .one
  | succ _ ih => rw [pow_succ]; exact ih.mul h

theorem NN.exp_ge (h : NN A) (m n : α) : (1 : Sq α) m n ≤ exp A m n := by
  have ct : Continuous fun X : Sq α => X m n := continuous_id.matrix_elem _ _
  refine ge_of_tendsto ((ct.tendsto _).comp (pol_lim A)) ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  simp only [Function.comp_apply,pol,Matrix.sum_apply]
  have hp (i : ℕ) (_ : i ∈ range k) : 0 ≤ ((i.factorial : ℝ)⁻¹ • A^i) m n :=
    NN.scale (by positivity) (h.pow i) _ _
  simpa using single_le_sum hp (mem_range.mpr hk)

variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}

theorem lower_nn (i : I) : NN (lower i) := by
  intro m n; unfold lower; split <;> norm_num

theorem upper_nn (i : I) : NN (lower i)ᵀ := fun m n => lower_nn i n m

omit [Fintype I] in
theorem nonneg_restrict (D : Finset I) (hJ : ∀ i j, 0 ≤ J i j) (i j : I) :
    0 ≤ restrictJ D J i j := by
  unfold restrictJ; split
  · exact hJ i j
  · exact le_rfl

theorem shift_nn (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j) :
    NN (shiftH v μ J) := by
  have he : shiftH v μ J = ∑ i, localV i (v i - μ) + ∑ i, ∑ j, J i j • hop i j := by
    rw [diagonal_sum,shiftH,ham]; abel
  rw [he]; apply NN.add
  · intro m n
    rw [Matrix.sum_apply]
    refine sum_nonneg fun i _ => ?_
    rw [localV,diagonal_apply]
    split
    · unfold pop; split
      · simpa using sub_nonneg.mpr (le_abs_self (v i - μ))
      · simp
    · exact le_rfl
  · intro m n
    simp only [Matrix.sum_apply]
    exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
      NN.scale (hJ i j) ((upper_nn i).mul (lower_nn j)) m n

theorem heat_scaled (v : I → ℝ) (μ : ℝ) (J : I → I → ℝ) (u : ℝ) :
    exp (u • shiftH v μ J) = Real.exp (u * shift v μ) • heat (ham v μ J) u := by
  rw [shiftH,sub_eq_add_neg,exp_time_shift,heat,neg_smul,smul_neg]

theorem heat_nn (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j) {u : ℝ} (hu : 0 ≤ u) :
    NN (heat (ham v μ J) u) := by
  intro m n
  have hh := (NN.one m n).trans ((NN.scale hu (shift_nn v μ hJ)).exp_ge m n)
  rw [heat_scaled,Matrix.smul_apply,smul_eq_mul] at hh
  exact nonneg_of_mul_nonneg_right hh (Real.exp_pos _)

theorem part_pos (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j) {β : ℝ} (hb : 0 ≤ β) :
    0 < part (ham v μ J) β := by
  refine sum_pos (fun m _ => ?_) univ_nonempty
  have hh := (NN.scale hb (shift_nn v μ hJ)).exp_ge m m
  rw [Matrix.one_apply_eq,heat_scaled,Matrix.smul_apply,smul_eq_mul] at hh
  exact pos_of_mul_pos_right (zero_lt_one.trans_le hh) (Real.exp_pos _).le

theorem raw_nn (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j) {β u : ℝ}
    (hu : 0 ≤ u) (hb : u ≤ β) (x y : I) : 0 ≤ rawG (ham v μ J) β u x y :=
  ((((heat_nn v μ hJ (sub_nonneg.mpr hb)).mul (lower_nn y)).mul
    (heat_nn v μ hJ hu)).mul (upper_nn x)).tr

end DirtyBH.Wire
