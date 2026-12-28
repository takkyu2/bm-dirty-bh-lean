module

public import DirtyBH.SchurTrap

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Barrier

open HC Wire Scale
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

open Set

/-- A site variable in units of the disorder half-width. -/
def level (W μ v : ℝ) := |v-μ|/W

variable {a : ℝ} {g : ℝ → ℝ}

theorem radial (hW : 0 < W) (ha : 0 ≤ a) (hi : Integrable g)
    (hp : ∀ r, 0 ≤ g r) (hz : ∀ r, r ≤ 0 → g r = 0) :
    Integrable (fun v => g (level W μ v-a)) (flat W) ∧
    (∫ v, g (level W μ v-a) ∂flat W) ≤ ∫ r, g r := by
  let f := fun t : ℝ => g (t/W-a)
  have hf : Integrable f := by
    simp only [f,div_eq_mul_inv]
    exact (integrable_comp_mul_right_iff (fun x => g (x-a)) (inv_ne_zero hW.ne')).mpr
      (hi.comp_sub_right a)
  have h₁ : (∫ t, f t) = W*(∫ r, g r) := by
    have h := Measure.integral_comp_mul_right (fun x => g (x-a)) W⁻¹
    simp only [inv_inv, abs_of_pos hW, smul_eq_mul,integral_sub_right_eq_self] at h
    simpa only [f,div_eq_mul_inv] using h
  have ho : (fun v => g (level W μ v-a)) = fun v => f (v-μ) + f (μ-v) := by
    funext v
    unfold level f
    rcases le_total μ v with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h),
        hz _ (sub_nonpos.mpr ((div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hW.le).trans ha)),
        add_zero]
    rw [abs_of_nonpos (sub_nonpos.mpr h),neg_sub,
      hz ((v-μ)/W-a) (sub_nonpos.mpr
        ((div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hW.le).trans ha)),zero_add]
  have hr := hf.comp_sub_right μ
  have hl := hf.comp_sub_left μ
  rw [ho,flat]
  refine ⟨(hr.add hl).integrableOn.integrable.smul_measure (by finiteness),?_⟩
  rw [integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul,← div_eq_inv_mul,div_le_iff₀ (by positivity)]
  refine (integral_mono_measure Measure.restrict_le_self
    (ae_of_all _ fun _ => add_nonneg (hp _) (hp _)) (hr.add hl)).trans_eq ?_
  rw [integral_add hr hl,integral_sub_right_eq_self,integral_sub_left_eq_self,h₁]
  ring

end DirtyBH.Barrier
