module

public import DirtyBH.Number

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.HC

open Wire
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}


theorem unit_ineq {a r : ℝ} (ha : 1 ≤ a) (hr : r ≤ 0 ∨ 1 ≤ r) :
    (1-r) * Real.exp (a*r) ≤ 1 := by
  rw [← le_div_iff₀ (Real.exp_pos _),one_div,← Real.exp_neg]
  rcases hr with hr | hr
  · exact le_trans (by nlinarith) (Real.add_one_le_exp _)
  · exact (sub_nonpos.mpr hr).trans (Real.exp_pos _).le

omit [DecidableEq I] in
theorem charge_step (m : Conf I) (k : ℤ) {d : ℝ} (hd : d = 1 ∨ d = -1) :
    d * (mass m - k) ≤ 0 ∨ 1 ≤ d * (mass m - k) := by
  obtain ⟨j, hj⟩ := mass_int m
  rw [hj]
  rcases hd with rfl|rfl
  · rw [one_mul]; exact_mod_cast (show j-k ≤ 0 ∨ 1 ≤ j-k by omega)
  · rw [neg_one_mul]; exact_mod_cast (show -(j-k) ≤ 0 ∨ 1 ≤ -(j-k) by omega)

theorem shift_sum (H : Mat I) (β k d : ℝ) (hp : 0 < part H β) :
    (∑ m, (1 - d * (mass m - k)) * heat H β m m) =
      (1 - d * (mean H β - k)) * part H β := by
  have h : mean H β * part H β = ∑ m, mass m * heat H β m m :=
    div_mul_cancel₀ _ hp.ne'
  simp only [sub_mul,one_mul,mul_assoc,sum_sub_distrib,← Finset.mul_sum,h]
  rfl

theorem ratio_bound (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    {β η d : ℝ} (hb : 0 ≤ β) (ha : 1 ≤ β * η) (hd : d = 1 ∨ d = -1) (k : ℤ)
    (hk : d * (mean (ham v (μ+d*η) J) β - k) ≤ 3 / 4) :
    Real.exp (-(β*(d*η))*k) * part (ham v (μ+d*η) J) β ≤ 4 * part (ham v μ J) β := by
  let H := ham v μ J
  let K := ham v (μ+d*η) J
  let w := Real.exp (-(β*(d*η))*k)
  have hp : 0 < part K β := part_pos _ _ hJ hb
  have hw : 0 < w := Real.exp_pos _
  have hi (m : Conf I) :
      w * ((1 - d*(mass m-k)) * heat K β m m) ≤ heat H β m m := by
    have h := mul_le_mul_of_nonneg_right (unit_ineq ha (charge_step m k hd))
      (heat_nn v μ hJ hb m m)
    rw [one_mul] at h
    refine le_trans (le_of_eq ?_) h
    unfold K w
    rw [tilt_heat,fugacity,diagonal_mul,
      show β*η*(d*(mass m-k)) = -(β*(d*η))*k+β*(d*η)*mass m by ring,Real.exp_add]
    ring
  have hsum := sum_le_sum (s := univ) (fun m _ => hi m)
  rw [← Finset.mul_sum,shift_sum K β k d hp] at hsum
  change w * ((1 - d * (mean K β - k)) * part K β) ≤ part H β at hsum
  change w * part K β ≤ 4 * part H β
  have he : (1:ℝ) / 4 ≤ 1 - d * (mean K β - k) := by unfold K; linarith
  linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he hp.le) hw.le]

theorem source_tilt (v : I → ℝ) (μ : ℝ) (J : I → I → ℝ) (β u η d : ℝ)
    (x y : I) (k : ℤ) (m : Conf I) :
    Real.exp (-(β*(d*η))*k) * sourceMat (ham v (μ+d*η) J) β u x y m m =
      Real.exp (η * (d*u + β * d * (mass m - k))) * sourceMat (ham v μ J) β u x y m m := by
  rw [tilt_insert,fugacity,Matrix.smul_apply,smul_eq_mul,diagonal_mul]
  simp only [← mul_assoc,← Real.exp_add]
  congr 2
  ring

theorem source_split (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    {β u η : ℝ} (hu : 0 ≤ u) (hb : u ≤ β) (he : 0 ≤ η) (x y : I) (k : ℤ) :
    rawG (ham v μ J) β u x y ≤
    Real.exp (-η*u) * (Real.exp (-(β*(1*η))*k) * rawG (ham v (μ+1*η) J) β u x y) +
    Real.exp (-η*(β-u)) * (Real.exp (-(β*(-1*η))*k) * rawG (ham v (μ+ -1*η) J) β u x y) := by
  have htr (H : Mat I) : rawG H β u x y = trace (sourceMat H β u x y) := rfl
  simp only [htr]
  simp only [trace,diag_apply,Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun m _ => ?_
  rw [source_tilt,source_tilt,← mul_assoc,← mul_assoc,← Real.exp_add,← Real.exp_add,← add_mul]
  refine le_mul_of_one_le_left (ins_nn v μ hJ hu hb x y m m) ?_
  have hβ := hu.trans hb
  rcases charge_step m k (Or.inr rfl : (-1:ℝ) = 1 ∨ (-1:ℝ) = -1) with h|h
  · refine le_add_of_le_of_nonneg (Real.one_le_exp_iff.mpr ?_) (Real.exp_pos _).le
    have hm : 0 ≤ mass m - k := by linarith
    linarith [mul_nonneg (mul_nonneg he hβ) hm]
  · refine le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.one_le_exp_iff.mpr ?_)
    have hm : 0 ≤ k - mass m - 1 := by linarith
    linarith [mul_nonneg (mul_nonneg he hβ) hm]

theorem tilt_decay (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (hs : ∀ i j, J i j = J j i) {β u η : ℝ} (hu : 0 ≤ u) (hb : u ≤ β)
    (he : 0 < η) (ha : 1 ≤ β * η)
    (hm : mean (ham v (μ+η) J) β - mean (ham v (μ-η) J) β ≤ 1/2)
    (x y : I) :
    green (ham v μ J) β u x y ≤ 4 * (Real.exp (-η*u) + Real.exp (-η*(β-u))) := by
  let k := round ((mean (ham v (μ+η) J) β + mean (ham v (μ-η) J) β) / 2)
  have hr : |(mean (ham v (μ+η) J) β + mean (ham v (μ-η) J) β) / 2 - k| ≤ 1/2 :=
    abs_sub_round _
  have hc (d : ℝ) (hd : d = 1 ∨ d = -1) :
      Real.exp (-(β*(d*η))*k) * rawG (ham v (μ+d*η) J) β u x y ≤
        4 * part (ham v μ J) β := by
    refine (mul_le_mul_of_nonneg_left (raw_bound (ham_symm v _ hs) hu hb x y)
      (Real.exp_pos _).le).trans (ratio_bound v μ hJ (hu.trans hb) ha hd k ?_)
    rcases abs_le.mp hr with ⟨h₁,h₂⟩
    rcases hd with rfl|rfl
    · rw [one_mul,one_mul]; linarith
    · rw [neg_one_mul,neg_one_mul,← sub_eq_add_neg]; linarith
  refine (div_le_iff₀ (part_pos v μ hJ (hu.trans hb))).mpr ?_
  refine (source_split v μ hJ hu hb he.le x y k).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left (hc 1 (.inl rfl)) (Real.exp_pos _).le)
    (mul_le_mul_of_nonneg_left (hc (-1) (.inr rfl)) (Real.exp_pos _).le)).trans_eq ?_
  ring

theorem decay_int (β : ℝ) {η : ℝ} (he : 0 < η) :
    (∫ u in (0:ℝ)..β, 4 * (Real.exp (-η*u) + Real.exp (-η*(β-u)))) ≤ 8/η := by
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_comp_sub_left (fun x => Real.exp (-η*x)) β,
    sub_self,sub_zero,intervalIntegral.integral_comp_mul_left _ (neg_ne_zero.mpr he.ne'),
    integral_exp,mul_zero,Real.exp_zero,smul_eq_mul]
  field_simp
  linarith [Real.exp_pos (-(η * β))]

theorem response_control (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (hs : ∀ i j, J i j = J j i) {β η : ℝ} (hb : 0 ≤ β) (he : 0 < η)
    (hm : mean (ham v (μ+η) J) β - mean (ham v (μ-η) J) β ≤ 1/2)
    (x y : I) : susc (ham v μ J) β x y ≤ 8/η := by
  by_cases ha : 1 ≤ β * η
  · refine (intervalIntegral.integral_mono_on hb
      ((green_cont _ _ _ _).intervalIntegrable _ _) ?_ ?_).trans (decay_int β he)
    · apply Continuous.intervalIntegrable; fun_prop
    · exact fun _ hu => tilt_decay v μ hJ hs hu.1 hu.2 he ha hm x y
  · exact (susc_le_time v μ hJ hs hb x y).trans ((le_div_iff₀ he).mpr (by linarith))

end DirtyBH.HC
