module

public import DirtyBH.Clip

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Barrier

open HC Wire Scale
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {D E : Finset I} {x y : I} {u w f b c : I → ℝ} {n : ℕ}

open Real Pressure

def weight (r : ℝ) := (4.01/850) * clip (4.01/850) r
def risk (r : ℝ) := clip (1/3400) r

theorem weight_nn (r : ℝ) : 0 ≤ weight r := mul_nonneg (by norm_num) (clip_nn _ _)
theorem risk_nn (r : ℝ) : 0 ≤ risk r := clip_nn _ _

theorem weight_range (r : ℝ) : weight r ≤ 1 := by
  unfold weight clip
  split
  · rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul]
    exact le_max_right _ _
  · norm_num

theorem risk_avg (hW : 0 < W) :
    Integrable (fun v => risk (level W μ v)) (flat W) ∧
    (∫ v, risk (level W μ v) ∂flat W) ≤ 9.33 := by
  obtain ⟨hi,h⟩ := clip_mean (μ := μ) hW (a := 1/3400) (by norm_num) (by norm_num)
  have hp := log_le_log (by norm_num : (0:ℝ) < 1/(1/3400))
    (by norm_num : (1:ℝ)/(1/3400) ≤ 2^12)
  rw [log_pow] at hp
  push_cast at hp
  exact ⟨hi,h.trans (by linarith only [hp,log_two_lt_d9])⟩

theorem weight_avg (hW : 0 < W) :
    Integrable (fun v => weight (level W μ v)) (flat W) ∧
    (∫ v, weight (level W μ v) ∂flat W) ≤ 0.031 := by
  obtain ⟨hi,h⟩ := clip_mean (μ := μ) hW (a := 4.01/850) (by norm_num) (by norm_num)
  have hp := log_le_log (by norm_num : (0:ℝ) < 1/(4.01/850))
    (by norm_num : (1:ℝ)/(4.01/850) ≤ 2^8)
  rw [log_pow] at hp
  push_cast at hp
  unfold weight
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul]
  linarith only [h,hp,log_two_lt_d9]

omit [DecidableEq I] in
theorem weight_int (hW : 0 < W) (i : I) :
    Integrable (fun v => weight (energy W μ v i)) (iid I W) ∧
    (∫ v, weight (energy W μ v i) ∂iid I W) ≤ 0.031 := by
  let _ := flat_prob hW
  have hm : MeasurePreserving (fun v : I → ℝ => v i) (iid I W) (flat W) :=
    measurePreserving_eval (fun _ : I => flat W) i
  obtain ⟨hi,he⟩ := weight_avg (μ := μ) hW
  refine ⟨hm.integrable_comp_of_integrable hi,?_⟩
  have hx : Measurable (fun v => weight (level W μ v)) := by unfold weight level; fun_prop
  have eq := integral_map (μ := iid I W) hm.measurable.aemeasurable hx.aestronglyMeasurable
  rw [hm.map_eq] at eq
  exact eq.symm.le.trans he

end DirtyBH.Barrier
