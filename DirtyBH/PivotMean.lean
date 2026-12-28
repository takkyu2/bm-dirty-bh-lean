module

public import DirtyBH.Envelope

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Barrier

open HC Wire Scale
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

open Real

def frac (r : ℝ) := r ^ (3/4:ℝ)

def kernelFrac (r : ℝ) := (max r 0)^(-(3/4:ℝ))

theorem frac_nn {x : ℝ} (hx : 0 ≤ x) : 0 ≤ frac x := Real.rpow_nonneg hx _

theorem frac_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : frac x ≤ frac y :=
  rpow_le_rpow hx h (by norm_num)

theorem frac_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    frac (x*y) = frac x * frac y := mul_rpow hx hy

theorem frac_div {x y : ℝ} (hx : 0 ≤ x) :
    frac (x/max y 0) = kernelFrac y * frac x := by
  rw [frac,div_rpow hx (le_max_right _ _),kernelFrac,frac,rpow_neg (le_max_right _ _),
    div_eq_mul_inv,mul_comm]

theorem frac_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    frac (x+y) ≤ frac x + frac y := rpow_add_le_add_rpow hx hy (by norm_num) (by norm_num)

@[fun_prop] theorem frac_meas : Measurable frac := by unfold frac; fun_prop

theorem kernelFrac_nn (r : ℝ) : 0 ≤ kernelFrac r := rpow_nonneg (le_max_right _ _) _

theorem kernel_on : Set.EqOn kernelFrac (fun r => r^(-(3/4:ℝ))) (Set.Ioc (0:ℝ) 1) :=
  fun _ hr => by rw [kernelFrac,max_eq_left hr.1.le]

theorem pivot_mean (hW : 0 < W) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun v => kernelFrac (level W μ v-r)) (flat W) ∧
    (∫ v, kernelFrac (level W μ v-r) ∂flat W) ≤ 4 := by
  have h : IntervalIntegrable kernelFrac volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1:ℝ) < -(3/4:ℝ)))).congr_fun
      kernel_on.symm measurableSet_Ioc
  have hk : (∫ r in (0:ℝ)..1, kernelFrac r) = 4 := by
    rw [intervalIntegral.integral_of_le zero_le_one,
      setIntegral_congr_fun measurableSet_Ioc kernel_on,
      ← intervalIntegral.integral_of_le zero_le_one,integral_rpow (Or.inl (by norm_num))]
    norm_num
  rw [← hk]
  apply envelope (C := 1) hW hr (by unfold kernelFrac; fun_prop) h kernelFrac_nn
  · intro a ha
    rw [kernelFrac,max_eq_left ha.1.le,rpow_neg ha.1.le]
    exact one_le_inv₀ (rpow_pos_of_pos ha.1 _) |>.mpr
      (rpow_le_one ha.1.le ha.2 (by norm_num))
  · intro a ha
    by_cases he : a ≤ 0
    · rw [kernelFrac,max_eq_right he,Real.zero_rpow (by norm_num)]
      exact zero_le_one
    have hl : 1 ≤ a := le_of_not_ge fun hv => ha ⟨lt_of_not_ge he,hv⟩
    have hn := zero_le_one.trans hl
    rw [kernelFrac,max_eq_left hn,rpow_neg hn]
    exact inv_le_one_of_one_le₀ (one_le_rpow hl (by norm_num))

end DirtyBH.Barrier
