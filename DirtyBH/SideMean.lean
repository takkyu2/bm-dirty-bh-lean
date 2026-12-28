module

public import DirtyBH.GuardAt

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

open Pressure

theorem side_int (hW : 0 < W) (g : Sparse J) (h : y ∈ mates J x) :
    Integrable (fun v => side J (energy W μ v) x y) (iid I W) ∧
    (∫ v, side J (energy W μ v) x y ∂iid I W) ≤ 1.103 := by
  let _ := iid_prob (I := I) hW
  let D := (mates J y).erase x
  have he (i : I) := weight_int (μ := μ) hW i
  have hi := integrable_finsetSum D fun i _ => (he i).1
  unfold side
  refine ⟨(integrable_const _).add hi,?_⟩
  rw [integral_add (integrable_const _) hi,integral_const,probReal_univ,one_smul,
    integral_finsetSum _ fun i _ => (he i).1]
  have hh := sum_le_sum (s := D) fun i _ => (he i).2
  rw [sum_const,nsmul_eq_mul] at hh
  have hc : (D.card:ℝ) ≤ 3 := by exact_mod_cast g.rest h
  linarith only [hh,hc]

theorem side_fresh (g : Sparse J) (v : I → ℝ) (r : ℝ) :
    side J (energy W μ (lock y r v)) x y = side J (energy W μ v) x y := by
  unfold side
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have hn : i ≠ y := by rintro rfl; exact g.out _ (mem_of_mem_erase hi)
  simp [energy,lock,hn]

theorem risk_int (hW : 0 < W) (g : Sparse J) (h : y ∈ mates J x) :
    Integrable (fun v => risk (energy W μ v y) * side J (energy W μ v) x y) (iid I W) ∧
    (∫ v, risk (energy W μ v y) * side J (energy W μ v) x y ∂iid I W) ≤ 9.33*1.103 := by
  obtain ⟨hi,hh⟩ := side_int (μ := μ) hW g h
  have hm : Measurable (fun v => risk (energy W μ v y)*side J (energy W μ v) x y) := by
    unfold risk side weight energy level
    fun_prop
  have hl := by_row hW y hm
    (fun v => mul_nonneg (risk_nn _) (zero_le_one.trans (side_ge ..)))
    (hi.const_mul 9.33)
  have hr (v : I → ℝ) (r : ℝ) : energy W μ (lock y r v) y = level W μ r := by
    simp [energy,lock]
  obtain ⟨h₁,h₂⟩ := hl (fun v => by
    simp only [hr,side_fresh g]
    obtain ⟨ha,hb⟩ := risk_avg (μ := μ) hW
    refine ⟨ha.mul_const _,?_⟩
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right hb (zero_le_one.trans (side_ge ..)))
  refine ⟨h₁,h₂.trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hh (by norm_num)

end DirtyBH.Barrier
