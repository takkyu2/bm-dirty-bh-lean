module

public import DirtyBH.SideMean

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

theorem burden_int (hW : 0 < W) (g : Sparse J) (x : I) :
    Integrable (fun v => burden J (energy W μ v) x) (iid I W) ∧
    (∫ v, burden J (energy W μ v) x ∂iid I W) ≤ 0.000057 := by
  have h₁ := integrable_finsetSum (mates J x) fun _ hi => (risk_int (μ := μ) hW g hi).1
  unfold burden
  refine ⟨h₁.div_const _,?_⟩
  rw [integral_div,integral_finsetSum _ fun _ hi => (risk_int hW g hi).1]
  have ht := sum_le_sum (s := mates J x) (fun _ hi => (risk_int (μ := μ) hW g hi).2)
  rw [sum_const,nsmul_eq_mul] at ht
  have hc : ((mates J x).card:ℝ) ≤ 4 := by
    exact_mod_cast (show (mates J x).card ≤ 4 from g.deg _)
  linarith only [ht,hc]

theorem burden_fresh (g : Sparse J) (v : I → ℝ) (r : ℝ) :
    burden J (energy W μ (lock x r v)) x = burden J (energy W μ v) x := by
  unfold burden
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have h : j ≠ x := by rintro rfl; exact g.out _ hj
  rw [show energy W μ (lock x r v) j = energy W μ v j by simp [energy,lock,h]]
  unfold side
  congr 2
  refine sum_congr rfl fun i hi => ?_
  simp [energy,lock,(mem_erase.mp hi).1]

theorem interval_hit (hW : 0 < W) {p : ℝ} (hp : 0 ≤ p) :
    Integrable (fun r => if level W μ r ≤ p then (1:ℝ) else 0) (flat W) ∧
    (∫ r, if level W μ r ≤ p then (1:ℝ) else 0 ∂flat W) ≤ p := by
  let _ := flat_prob hW
  let S := Set.Icc (μ - p*W) (μ+p*W)
  have h : (fun r => if level W μ r ≤ p then (1:ℝ) else 0) = S.indicator (fun _ => 1) := by
    funext r
    have he : level W μ r ≤ p ↔ r ∈ S := by
      rw [level,div_le_iff₀ hW,abs_le]
      unfold S
      rw [Set.mem_Icc]
      constructor <;> intro h <;> constructor <;> linarith
    simp [he,Set.indicator]
  rw [h]
  refine ⟨(integrable_const _).indicator measurableSet_Icc,?_⟩
  rw [integral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul,mul_one,
    measureReal_def,flat,_root_.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity),← div_eq_inv_mul,div_le_iff₀ (by positivity)]
  have hh : (volume.restrict (Set.Icc (-W) W)).real S ≤ volume.real S :=
    ENNReal.toReal_mono (by unfold S; rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (Measure.restrict_le_self S)
  refine hh.trans ?_
  unfold S
  rw [Real.volume_real_Icc,max_le_iff]
  exact ⟨by linarith,by positivity⟩

theorem obstacle_prob (hW : 0 < W) (g : Sparse J) (x : I) :
    (iid I W).real {v | obstacle J (energy W μ v) x} ≤ 0.000057 := by
  let S := {v | obstacle J (energy W μ v) x}
  have hs : MeasurableSet S := by
    unfold S obstacle
    apply measurableSet_le
    · unfold energy level
      fun_prop
    unfold burden side risk weight energy level
    fun_prop
  obtain ⟨hi,hh⟩ := burden_int (μ := μ) hW g x
  have h := by_row hW x (measurable_const (a := (1:ℝ)) |>.indicator hs)
    (fun _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _) hi
  rw [← setIntegral_one_eq_measureReal,← integral_indicator hs]
  refine le_trans (h ?_).2 hh
  intro v
  have he (r : ℝ) : S.indicator (fun _ => (1:ℝ)) (lock x r v) =
      if level W μ r ≤ burden J (energy W μ v) x then 1 else 0 := by
    simp only [Set.indicator,S,Set.mem_ofPred_eq,obstacle,burden_fresh g]
    simp [energy,lock]
  simp only [he]
  exact interval_hit hW (burden_nn ..)

end DirtyBH.Barrier
